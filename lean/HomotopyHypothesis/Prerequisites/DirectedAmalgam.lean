import HomotopyHypothesis.Prerequisites.PresheafDirected
import HomotopyHypothesis.Prerequisites.PresheafLimit
import HomotopyHypothesis.Prerequisites.CoconeData

/-!
# Amalgamations in colimits over a directed set

This file formalizes the directed part of the section "Amalgamations in colimits over a directed
set" (`sec:chain-amalgam`) of the Prerequisites chapter: for a diagram `F` of presheaves over a
directed set `I` with a colimit cocone `c` of vertex `X`, amalgamations of compatible families in
`X` exist when the diagram eventually fills them (blueprint `lem:directed-colimit-amalgam-exists`),
are unique when the diagram eventually identifies elements with equal restrictions
(`lem:directed-colimit-amalgam-unique`), and so `X` sends finite cocone data to limits under the
two conditions together (`thm:directed-colimit-sends-to-limits`). The colimits of chains of
`Prerequisites/ChainAmalgam.lean` are the case of the directed set ℕ, with the later stage the
next one; the colimits of diagrams of models (`Models/DirectedColimit.lean`) are the case where
every stage sends the cocone data to limits, with the later stage the same one.

Both proofs rest on finiteness: finitely many elements of `X`, and finitely many equations between
images of elements of one stage, are taken at one stage (`lem:presheaf-directed-finite`). A
compatible family over a diagram indexed by the free category on a finite graph is a finite family
of elements satisfying one equation for every edge, so it comes from a family at one stage
satisfying these equations (`lem:presheaf-directed-system`), which is a compatible family there
(`lem:compatible-of-edges`).

## Background

Recall from `Prerequisites/PresheafLimit.lean` that a family `s` with `s_v ∈ X(D(v))` is
compatible over a diagram `D` (`Presheaf.IsCompatible`, `def:compatible-family`) when
`X(D(f))(s_b) = s_a` for every morphism `f : a → b`; from `Prerequisites/CoconeData.lean` that
cocone data `Φ` are cocones `c_k` under diagrams `D_k` indexed by free categories on graphs, finite
when every graph is (`CoconeData.IsFinite`, `def:finite-cocone-data`), that a family over `Φ` in a
presheaf `Y` (`CoconeData.Family`, `def:cocone-data-family`) is an index `k` with a compatible family
over `D_k` in `Y`, and that `Y` sends `Φ` to limits (`Presheaf.SendsAllToLimits`) when every such
family has exactly one amalgamation. The morphism `i → j` of the category of `I` given by a proof
`h` of `i ≤ j` is `PLift.up h`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

variable {C : SmallCategory} {I : Type} {O : DirectedOrder I}
  {F : Functor O.cat (presheafCat C)} {c : Cocone F}

/-- **Amalgamations exist in a colimit over a directed set** (blueprint
`lem:directed-colimit-amalgam-exists`). Let `c` be a colimit cocone, with vertex `X`, under a
diagram `F` of presheaves over a directed set; let `G` be a finite graph, `D : Fr(G) → C` a functor,
`P` an object of `C` and `ℓ_v : D(v) → P` a morphism for every vertex `v`. Suppose that for every
`i` and every compatible family `t` over `D` in `F(i)` there are `j ≥ i` and `y ∈ F(j)(P)` with
`ℓ_v^* y = F(i ≤ j)(t_v)` for every `v`. Then every compatible family `s` over `D` in `X` has an
element `z ∈ X(P)` with `ℓ_v^* z = s_v` for every `v`. The morphisms `ℓ_v` need not form a cocone.
The two steps of the blueprint proof are marked in the proof. -/
theorem IsColimit.exists_presheaf_amalgam (hc : IsColimit c) {G : Graph} (hG : G.IsFinite)
    {D : Functor G.free C} {P : C.Obj} (leg : (v : G.Vert) → C.Hom (D.obj v) P)
    (hfill : ∀ (i : I) (t : (v : G.Vert) → (F.obj i).obj (D.obj v)),
      (F.obj i).IsCompatible D t →
        ∃ (j : I) (h : O.le i j) (y : (F.obj j).obj P),
          ∀ v : G.Vert, (F.obj j).restrict (leg v) y = (F.map (PLift.up h)).app _ (t v))
    (s : (v : G.Vert) → c.pt.obj (D.obj v)) (hs : c.pt.IsCompatible D s) :
    ∃ z : c.pt.obj P, ∀ v : G.Vert, c.pt.restrict (leg v) z = s v := by
  -- Step 1: the entries, and the compatibility equations along the edges, come from one stage
  -- `N` (`lem:presheaf-directed-system`); the equation of an edge `e : a → b` is
  -- `D(e)^* s_b = id^* s_a`. At `N` the family is compatible, since over a free category
  -- compatibility along the edges suffices (`Presheaf.isCompatible_of_edge`).
  obtain ⟨N, x, hx, he⟩ := hc.exists_presheaf_stage_system hG.vert hG.edge (fun v => D.obj v)
    (fun e : (Σ a b : G.Vert, G.Edge a b) => e.2.1) (fun e => e.1) (fun e => D.obj e.1)
    (fun e => D.map (Path.cons e.2.2 (Path.nil (G := G) e.2.1))) (fun e => C.id (D.obj e.1)) s
    (fun e => Eq.trans (hs _) (c.pt.restrict_id _ (s e.1)).symm)
  have ht : (F.obj N).IsCompatible D x :=
    @Presheaf.isCompatible_of_edge G C (F.obj N) _ _
      (fun {a b} e => Eq.trans (he ⟨a, b, e⟩) ((F.obj N).restrict_id _ (x a)))
  -- Step 2: the diagram fills the family at a stage `j ≥ N`, and the leg at `j` sends the filler
  -- to an element that restricts to `s`.
  obtain ⟨j, hNj, y, hy⟩ := hfill N _ ht
  refine ⟨(c.leg j).app _ y, fun v => ?_⟩
  refine Eq.trans ((c.leg j).naturality _ y).symm ?_
  refine Eq.trans (congrArg ((c.leg j).app _) (hy v)) ?_
  exact Eq.trans (directed_leg_map (c := c) _ hNj (x v)) (hx v)

/-- **Amalgamations in a colimit over a directed set are unique** (blueprint
`lem:directed-colimit-amalgam-unique`). Let `c` be a colimit cocone, with vertex `X`, under a
diagram `F` of presheaves over a directed set; let `V` be a finite set, `P` an object of `C` and
`ℓ_v : b_v → P` a morphism for every `v ∈ V`. Suppose that for every `i` and all `y, y' ∈ F(i)(P)`
with `ℓ_v^* y = ℓ_v^* y'` for every `v` there is `j ≥ i` with `F(i ≤ j)(y) = F(i ≤ j)(y')`. Then
any two elements of `X(P)` with equal restrictions along all the `ℓ_v` are equal. No diagram is
involved: the `ℓ_v` are any finitely many morphisms into `P`. The four steps of the blueprint proof
are marked in the proof. -/
theorem IsColimit.presheaf_amalgam_unique (hc : IsColimit c) {V : Type} (hV : IsFinite V)
    {b : V → C.Obj} {P : C.Obj} (leg : (v : V) → C.Hom (b v) P)
    (hident : ∀ (i : I) (y y' : (F.obj i).obj P),
      (∀ v : V, (F.obj i).restrict (leg v) y = (F.obj i).restrict (leg v) y') →
        ∃ (j : I) (h : O.le i j), (F.map (PLift.up h)).app _ y = (F.map (PLift.up h)).app _ y')
    (z z' : c.pt.obj P)
    (h : ∀ v : V, c.pt.restrict (leg v) z = c.pt.restrict (leg v) z') : z = z' := by
  -- Step 1: both elements come from one stage `m`.
  obtain ⟨n, u, hu⟩ := hc.exists_presheaf_leg P z
  obtain ⟨n', u', hu'⟩ := hc.exists_presheaf_leg P z'
  obtain ⟨m, h₁, h₂⟩ := O.upper n n'
  have hw : (c.leg m).app P ((F.map (PLift.up h₁)).app P u) = z :=
    Eq.trans (directed_leg_map (c := c) P h₁ u) hu
  have hw' : (c.leg m).app P ((F.map (PLift.up h₂)).app P u') = z' :=
    Eq.trans (directed_leg_map (c := c) P h₂ u') hu'
  -- Step 2: the restrictions, which agree in the colimit by `h`, agree at one stage `N ≥ m`, since
  -- `V` is finite.
  obtain ⟨N, hmN, he⟩ := hc.exists_presheaf_stage_eq hV b
    (fun v => (F.obj m).restrict (leg v) ((F.map (PLift.up h₁)).app P u))
    (fun v => (F.obj m).restrict (leg v) ((F.map (PLift.up h₂)).app P u')) (fun v => by
      refine Eq.trans ((c.leg m).naturality _ _) ?_
      refine Eq.trans (congrArg (c.pt.restrict _) hw) ?_
      refine Eq.trans (h v) ?_
      refine Eq.trans (congrArg (c.pt.restrict _) hw').symm ?_
      exact ((c.leg m).naturality _ _).symm)
  -- Step 3: the diagram identifies the two representatives at a stage `j ≥ N`.
  obtain ⟨j, hNj, hid⟩ := hident N _ _ (fun v =>
    Eq.trans ((F.map (PLift.up hmN)).naturality _ _).symm
      (Eq.trans (he v) ((F.map (PLift.up hmN)).naturality _ _)))
  -- Step 4: back to `z` and `z'` along the legs at `j`, `N` and `m`.
  refine Eq.trans hw.symm (Eq.trans ?_ hw')
  refine Eq.trans (directed_leg_map (c := c) P hmN _).symm ?_
  refine Eq.trans (directed_leg_map (c := c) P hNj _).symm ?_
  refine Eq.trans (congrArg ((c.leg j).app P) hid) ?_
  refine Eq.trans (directed_leg_map (c := c) P hNj _) ?_
  exact directed_leg_map (c := c) P hmN _

/-- **When a colimit over a directed set sends cocone data to limits** (blueprint
`thm:directed-colimit-sends-to-limits`). Let `Φ` be finite cocone data in `C`, with cocones `c_k`
under diagrams `D_k`, and `c` a colimit cocone, with vertex `X`, under a diagram `F` of presheaves
over a directed set, satisfying two conditions at the cocones of `Φ`: (fill) for every `i` and
every family `(k, s)` over `Φ` in `F(i)` there are `j ≥ i` and an element of `F(j)(|c_k|)` that
restricts along the legs of `c_k` to `F(i ≤ j)(s)`; (identify) for every `i`, every index `k` and
all elements of `F(i)(|c_k|)` with equal restrictions along the legs of `c_k`, their images under
`F(i ≤ j)` are equal for some `j ≥ i`. Then `X` sends `Φ` to limits. Proof: at the cocone `c_k`,
`IsColimit.exists_presheaf_amalgam` gives every compatible family an amalgamation and
`IsColimit.presheaf_amalgam_unique` shows that it is the only one. -/
theorem IsColimit.presheaf_sendsAllToLimits (hc : IsColimit c) (Φ : CoconeData C)
    (hΦ : Φ.IsFinite)
    (hfill : ∀ (i : I) (p : Φ.Family (F.obj i)),
      ∃ (j : I) (h : O.le i j) (y : (F.obj j).obj (Φ.cocone p.index).pt),
        ∀ v : (Φ.graph p.index).Vert, (F.obj j).restrict ((Φ.cocone p.index).leg v) y
          = (F.map (PLift.up h)).app _ (p.family v))
    (hident : ∀ (i : I) (k : Φ.Index) (y y' : (F.obj i).obj (Φ.cocone k).pt),
      (∀ v : (Φ.graph k).Vert,
        (F.obj i).restrict ((Φ.cocone k).leg v) y = (F.obj i).restrict ((Φ.cocone k).leg v) y') →
        ∃ (j : I) (h : O.le i j), (F.map (PLift.up h)).app _ y = (F.map (PLift.up h)).app _ y') :
    c.pt.SendsAllToLimits Φ := by
  intro k s hs
  obtain ⟨z, hz⟩ := hc.exists_presheaf_amalgam (hΦ k) (Φ.cocone k).leg
    (fun i t ht => hfill i ⟨k, t, ht⟩) s hs
  refine ⟨z, hz, fun z' hz' => ?_⟩
  exact hc.presheaf_amalgam_unique (hΦ k).vert (Φ.cocone k).leg (fun i => hident i k) z' z
    (fun v => Eq.trans (hz' v) (hz v).symm)

end HomotopyHypothesis.CategoryTheory
