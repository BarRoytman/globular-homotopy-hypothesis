import HomotopyHypothesis.Globular.ExtColimUniversal
import HomotopyHypothesis.Globular.ExtColimNormal
import HomotopyHypothesis.Globular.TableCocone

/-!
# The colimit of a diagram of globular extensions: the legs preserve colimits of table diagrams

This file formalizes blueprint `lem:ext-colim-leg-tables` of the section "Colimits of diagrams of
globular extensions" (`sec:ext-colimits`). In the setting of the section
(`Globular/ExtColimObjects.lean`), `I` is a directed set and `E` a diagram of globular extensions
over `I`, with stages `E_i` and morphisms `F_{ij} : E_i → E_j`; `L_∞` is the colimit category and
`λ_i : E_i → L_∞` are its legs (`Globular/ExtColimCategory.lean`). For a morphism `f : a → b` of a
stage `E_M` and objects `q`, `q'` of `L_∞` with `λ_M(a) = q` and `λ_M(b) = q'`, `[f] : q → q'` is
the morphism given by `f` (blueprint `def:ext-colim-stage-hom`, in `Globular/ExtColimNormal.lean`).

For an index `i`, a table `T` of width `w` and a colimit cocone `c` under `ι_{E_i} ∘ Δ_T` in `E_i`,
with vertex `P`, the image `λ_i(c)` is a colimit cocone under `λ_i ∘ ι_{E_i} ∘ Δ_T` in `L_∞`
(`leg_isColimit`). The proof is that of the blueprint, in two halves stated separately, with no
blueprint node of their own: uniqueness (`leg_hom_ext_long`), that two morphisms `λ_i(P) → Z`
agreeing after the images of the `w + 1` long legs of `c` are equal; and existence at the long
vertices (`leg_exists_desc`). Both bring finitely many morphisms of `L_∞`, and finitely many
equations between them, to one stage (blueprint `lem:ext-colim-normal-form` (2),
`lem:ext-colim-stage-hom` (3) and `lem:directed-eventually`), where the image of `c` under a
morphism of the diagram is a colimit cocone. At the short vertices the equations follow, since the
short legs of a cocone under a table diagram are determined by its long legs (blueprint
`lem:cocone-short-leg`).

This file is used by `Globular/ExtColimit.lean`, where `L_∞` becomes a globular extension (blueprint
`def:ext-colim-extension`) and the legs become morphisms of globular extensions (blueprint
`def:ext-colim-cocone`).

## Background

Recall from `Globular/ExtColimObjects.lean`, `Globular/ExtColimCategory.lean` and
`Globular/ExtColimUniversal.lean`, where the functor `S` is the diagram `E`, that `Obj S` is the set
of objects of `L_∞`; `cat S` is the category `L_∞`, in which the composite of `α : q → q'` and
`β : q' → q''` is `(cat S).comp β α`; and `leg S i` is the leg `λ_i`. Recall from
`Globular/Table.lean` that a table `T` (blueprint `def:table`) has a width `w` (`T.width`) and a
label `T(X)` (`T.label X`) at each vertex `X` of the zigzag of width `w`; the vertices are the long
vertices `L_0, …, L_w` (`Sum.inl v`, for `v < w + 1`) and the short vertices `S_0, …, S_{w-1}`
(`Sum.inr j`) (`Zigzag.Vert`, blueprint `def:zigzag`). For a globular extension `E'`, the diagram of
`T` in `E'` is `ι_{E'} ∘ Δ_T` (`Functor.comp E'.incl T.functor`, blueprint `def:table-diagram`),
where `ι_{E'}` is the functor from the globes (`E'.incl`). Recall from `Prerequisites/Colimit.lean`
that a cocone `c` (`Cocone`, blueprint `def:cocone`) has a vertex `c.pt` and legs `c.leg X`, that
`IsColimit c` says that it is a colimit cocone (blueprint `def:colimit`), and that `Cocone.map G c`
is its image `G(c)` under a functor `G`, with vertex `G(c.pt)` and legs `G(c.leg X)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.ExtColim

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

/-- Morphisms out of the image of a colimit of a table diagram are determined by the long legs (the
uniqueness half of the proof of blueprint `lem:ext-colim-leg-tables`; no node of its own): for a
diagram `E` of globular extensions over a directed set `I`, an index `i`, a table `T` of width `w`,
a colimit cocone `c` under `ι_{E_i} ∘ Δ_T` in `E_i` with vertex `P` and legs `c_X`, an object `q` of
`L_∞`, and morphisms `m, m' : λ_i(P) → q` of `L_∞` with `m ∘ λ_i(c_{L_v}) = m' ∘ λ_i(c_{L_v})` at
each of the `w + 1` long vertices `L_v`, `m = m'`. Write `q = λ_k(z)`, and `m = [f₁]`, `m' = [f₂]`
for morphisms `f₁, f₂ : F_{iK}(P) → F_{kK}(z)` of one stage `K` (blueprint
`lem:ext-colim-normal-form` (2)). Each of the `w + 1` equations
`[f₁ ∘ F_{iK}(c_{L_v})] = [f₂ ∘ F_{iK}(c_{L_v})]` holds after `F_{KM}` at every stage `M` past a
threshold (blueprint `lem:ext-colim-stage-hom` (3)), and all of them at one stage `K'` (blueprint
`lem:directed-eventually`). There `F_{KK'}(f₁)` and `F_{KK'}(f₂)` agree after the long legs of the
image of `c` under `F_{KK'} ∘ F_{iK}`, which is a colimit cocone (blueprint `def:globular-functor`),
so they are equal (blueprint `lem:hom-ext-long`), and `m = [F_{KK'}(f₁)] = [F_{KK'}(f₂)] = m'`. -/
theorem leg_hom_ext_long (i : I) (T : Table)
    {c : Cocone (Functor.comp (S.obj i).incl T.functor)} (hc : IsColimit c) {q : Obj S}
    (m m' : (cat S).Hom ((leg S i).obj c.pt) q)
    (h : ∀ v : Fin (T.width + 1),
      (cat S).comp m ((leg S i).map (c.leg (Sum.inl v)))
        = (cat S).comp m' ((leg S i).map (c.leg (Sum.inl v)))) : m = m' := by
  -- Step 1 of the uniqueness half of the blueprint proof: `q = λ_k(z)`, and `m = [f₁]`,
  -- `m' = [f₂]` at one stage `K` with `i ≤ K` and `k ≤ K`.
  obtain ⟨k, z, hz⟩ := exists_leg_obj S q
  obtain ⟨k₁, hk₁⟩ := exists_normal S m (rfl : objOf S i c.pt = _) hz
  obtain ⟨k₂, hk₂⟩ := exists_normal S m' (rfl : objOf S i c.pt = _) hz
  obtain ⟨j₀, a₀, b₀⟩ := O.upper k₁ k₂
  obtain ⟨j₁, a₁, b₁⟩ := O.upper i k
  obtain ⟨K, cK₁, cK₂⟩ := O.upper j₀ j₁
  have hiK : O.le i K := O.le_trans a₁ cK₂
  have hkK : O.le k K := O.le_trans b₁ cK₂
  have p₀ : objOf S K ((transition S hiK).obj c.pt) = (leg S i).obj c.pt := objOf_push S hiK c.pt
  have pz : objOf S K ((transition S hkK).obj z) = q := (objOf_push S hkK z).trans hz
  obtain ⟨f₁, hf₁⟩ := hk₁ K (O.le_trans a₀ cK₁) hiK hkK
  obtain ⟨f₂, hf₂⟩ := hk₂ K (O.le_trans b₀ cK₁) hiK hkK
  -- Step 2: the equation at each long leg, read at `K`, holds after `F_{KM}` at every stage `M`
  -- past a threshold.
  have hK : ∀ v : Fin (T.width + 1), ∃ n : I, ∀ (M : I), O.le n M → ∀ (hKM : O.le K M),
      (transition S hKM).map ((S.obj K).cat.comp f₁ ((transition S hiK).map (c.leg (Sum.inl v))))
        = (transition S hKM).map
          ((S.obj K).cat.comp f₂ ((transition S hiK).map (c.leg (Sum.inl v)))) := by
    intro v
    have p₁ : objOf S K ((transition S hiK).obj ((S.obj i).incl.obj (T.label (Sum.inl v))))
        = (leg S i).obj ((S.obj i).incl.obj (T.label (Sum.inl v))) :=
      objOf_push S hiK _
    have hcv : (leg S i).map (c.leg (Sum.inl v))
        = stageHom S K ((transition S hiK).map (c.leg (Sum.inl v))) p₁ p₀ :=
      stageHom_push S hiK (c.leg (Sum.inl v)) rfl rfl
    have e₁ : (cat S).comp m ((leg S i).map (c.leg (Sum.inl v)))
        = stageHom S K
            ((S.obj K).cat.comp f₁ ((transition S hiK).map (c.leg (Sum.inl v)))) p₁ pz := by
      rw [hf₁, hcv]
      exact stageHom_comp S K _ f₁ p₁ p₀ pz
    have e₂ : (cat S).comp m' ((leg S i).map (c.leg (Sum.inl v)))
        = stageHom S K
            ((S.obj K).cat.comp f₂ ((transition S hiK).map (c.leg (Sum.inl v)))) p₁ pz := by
      rw [hf₂, hcv]
      exact stageHom_comp S K _ f₂ p₁ p₀ pz
    exact stageHom_eq_eventually S (e₁.symm.trans ((h v).trans e₂))
  -- Step 3: all of them hold together at one stage `K'` with `K ≤ K'` (blueprint
  -- `lem:directed-eventually`).
  obtain ⟨n, hn⟩ := O.eventually_forall_fin (T.width + 1) _ hK
  obtain ⟨K', hnK', hKK'⟩ := O.upper n K
  have hall : ∀ v : Fin (T.width + 1),
      (transition S hKK').map
          ((S.obj K).cat.comp f₁ ((transition S hiK).map (c.leg (Sum.inl v))))
        = (transition S hKK').map
          ((S.obj K).cat.comp f₂ ((transition S hiK).map (c.leg (Sum.inl v)))) :=
    fun v => hn K' hnK' v hKK'
  -- Step 4: the image of `c` under `F_{KK'} ∘ F_{iK}` is a colimit cocone, and `F_{KK'}(f₁)`,
  -- `F_{KK'}(f₂)` agree after its long legs (blueprint `lem:hom-ext-long`).
  let G := GlobularFunctor.comp (S.map (X := K) (Y := K') ⟨hKK'⟩) (S.map (X := i) (Y := K) ⟨hiK⟩)
  have hG : IsColimit (Cocone.map G.functor c) := G.preserves T c hc
  have hext : (transition S hKK').map f₁ = (transition S hKK').map f₂ := by
    refine cocone_hom_ext_long (Functor.comp G.functor (S.obj i).incl) T hG _ _ (fun v => ?_)
    have e₁ : (transition S hKK').map
          ((S.obj K).cat.comp f₁ ((transition S hiK).map (c.leg (Sum.inl v))))
        = (S.obj K').cat.comp ((transition S hKK').map f₁)
          ((transition S hKK').map ((transition S hiK).map (c.leg (Sum.inl v)))) :=
      (transition S hKK').map_comp _ _
    have e₂ : (transition S hKK').map
          ((S.obj K).cat.comp f₂ ((transition S hiK).map (c.leg (Sum.inl v))))
        = (S.obj K').cat.comp ((transition S hKK').map f₂)
          ((transition S hKK').map ((transition S hiK).map (c.leg (Sum.inl v)))) :=
      (transition S hKK').map_comp _ _
    exact e₁.symm.trans ((hall v).trans e₂)
  -- Step 5: `m = [F_{KK'}(f₁)] = [F_{KK'}(f₂)] = m'`.
  have hm : m = stageHom S K' ((transition S hKK').map f₁)
      ((objOf_push S hKK' _).trans p₀) ((objOf_push S hKK' _).trans pz) :=
    hf₁.trans (stageHom_push S hKK' f₁ p₀ pz)
  have hm' : m' = stageHom S K' ((transition S hKK').map f₂)
      ((objOf_push S hKK' _).trans p₀) ((objOf_push S hKK' _).trans pz) :=
    hf₂.trans (stageHom_push S hKK' f₂ p₀ pz)
  have hK' : stageHom S K' ((transition S hKK').map f₁)
        ((objOf_push S hKK' _).trans p₀) ((objOf_push S hKK' _).trans pz)
      = stageHom S K' ((transition S hKK').map f₂)
        ((objOf_push S hKK' _).trans p₀) ((objOf_push S hKK' _).trans pz) :=
    Subtype.ext (congrArg (fun t => arrOf S K' t) hext)
  exact hm.trans (hK'.trans hm'.symm)

/-- A cocone under the image of a table diagram factors through the image of a colimit at the long
legs (the existence half of the proof of blueprint `lem:ext-colim-leg-tables`, at the long vertices;
no node of its own): for a diagram `E` of globular extensions over a directed set `I`, an index `i`,
a table `T` of width `w`, a colimit cocone `c` under `ι_{E_i} ∘ Δ_T` in `E_i` with vertex `P` and
legs `c_X`, and a cocone `d` under `λ_i ∘ ι_{E_i} ∘ Δ_T` in `L_∞` with vertex `Z` and legs `d_X`,
there is a morphism `m : λ_i(P) → Z` of `L_∞` with `m ∘ λ_i(c_{L_v}) = d_{L_v}` at each of the
`w + 1` long vertices `L_v`. Write `Z = λ_k(z)`. Step 1: `d_{L_v} = [g_v]` for morphisms
`g_v : F_{iM}(ι_{E_i}(D_{T(L_v)})) → F_{kM}(z)` of one stage `M`, where `D_n` is the `n`-globe
(blueprint `lem:ext-colim-normal-form` (2), `lem:directed-eventually`). Step 2: the gluing equation
of `d` at each of the `w` short vertices (blueprint `lem:cocone-glue`), read at `M`, holds after
`F_{MM'}` at every stage `M'` past a threshold (blueprint `lem:ext-colim-stage-hom` (3)), and all of
them at one stage `M'`. Step 3: the morphisms `F_{MM'}(g_v)` are then the long legs of a cocone with
vertex `F_{MM'}(F_{kM}(z))` under the image of the diagram of `T` under `F_{MM'} ∘ F_{iM}`
(blueprint `lem:cocone-of-long`), and the image of `c` is a colimit cocone (blueprint
`def:globular-functor`); let `h` be the mediating morphism. Step 4: `m = [h]` satisfies
`[h] ∘ λ_i(c_{L_v}) = [h ∘ F_{MM'}(F_{iM}(c_{L_v}))] = [F_{MM'}(g_v)] = [g_v] = d_{L_v}` (blueprint
`lem:ext-colim-stage-hom-leg` (1) and `lem:ext-colim-stage-hom`). -/
theorem leg_exists_desc (i : I) (T : Table)
    {c : Cocone (Functor.comp (S.obj i).incl T.functor)} (hc : IsColimit c)
    (d : Cocone (Functor.comp (leg S i) (Functor.comp (S.obj i).incl T.functor))) :
    ∃ m : (cat S).Hom ((leg S i).obj c.pt) d.pt,
      ∀ v : Fin (T.width + 1),
        (cat S).comp m ((leg S i).map (c.leg (Sum.inl v))) = d.leg (Sum.inl v) := by
  obtain ⟨k, z, hz⟩ := exists_leg_obj S d.pt
  -- Step 1 of the existence half of the blueprint proof: the long legs of `d` are morphisms
  -- `[g_v]` given by morphisms `g_v` of one stage `M`.
  have hn : ∀ v : Fin (T.width + 1), ∃ kv : I, ∀ (M : I), O.le kv M →
      ∀ (hi : O.le i M) (hk : O.le k M),
        ∃ f : (S.obj M).cat.Hom
            ((transition S hi).obj ((S.obj i).incl.obj (T.label (Sum.inl v))))
            ((transition S hk).obj z),
          d.leg (Sum.inl v) = stageHom S M f ((objOf_push S hi _).trans rfl)
            ((objOf_push S hk z).trans hz) :=
    fun v => exists_normal S (d.leg (Sum.inl v)) rfl hz
  obtain ⟨n₀, hn₀⟩ := O.eventually_forall_fin (T.width + 1) _ hn
  obtain ⟨j₀, hij₀, hkj₀⟩ := O.upper i k
  obtain ⟨M, hn₀M, hj₀M⟩ := O.upper n₀ j₀
  have hiM : O.le i M := O.le_trans hij₀ hj₀M
  have hkM : O.le k M := O.le_trans hkj₀ hj₀M
  have pz : objOf S M ((transition S hkM).obj z) = d.pt := (objOf_push S hkM z).trans hz
  let g := fun v => Classical.choose (hn₀ M hn₀M v hiM hkM)
  have hgv : ∀ v : Fin (T.width + 1),
      d.leg (Sum.inl v) = stageHom S M (g v) (objOf_push S hiM _) pz :=
    fun v => Classical.choose_spec (hn₀ M hn₀M v hiM hkM)
  -- Step 2: the gluing equations of `d`, each after `F_{MM'}` from some stage on, then all of
  -- them at one stage `M'`.
  have hpush : ∀ {x y : Nat} (e : Globe.Hom x y),
      (leg S i).map ((S.obj i).incl.map e)
        = stageHom S M ((transition S hiM).map ((S.obj i).incl.map e))
          (objOf_push S hiM _) (objOf_push S hiM _) :=
    fun e => stageHom_push S hiM _ rfl rfl
  have hglueM : ∀ j : Fin T.width, ∃ n : I, ∀ (M' : I), O.le n M' → ∀ (hMM' : O.le M M'),
      (transition S hMM').map ((S.obj M).cat.comp (g j.castSucc)
          ((transition S hiM).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j)))))
        = (transition S hMM').map ((S.obj M).cat.comp (g j.succ)
          ((transition S hiM).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j))))) := by
    intro j
    -- Each side of the gluing equation at `j`, read at the stage `M`.
    have hl : (cat S).comp (d.leg (Sum.inl j.castSucc))
          ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j))))
        = stageHom S M ((S.obj M).cat.comp (g j.castSucc)
            ((transition S hiM).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j)))))
          (objOf_push S hiM _) pz := by
      have s₁ : (cat S).comp (d.leg (Sum.inl j.castSucc))
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j))))
          = (cat S).comp (stageHom S M (g j.castSucc) (objOf_push S hiM _) pz)
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j)))) :=
        congrArg (fun t => (cat S).comp t
          ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j)))))
          (hgv j.castSucc)
      have s₂ : (cat S).comp (stageHom S M (g j.castSucc) (objOf_push S hiM _) pz)
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j))))
          = (cat S).comp (stageHom S M (g j.castSucc) (objOf_push S hiM _) pz)
            (stageHom S M ((transition S hiM).map
              ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j))))
              (objOf_push S hiM _) (objOf_push S hiM _)) :=
        congrArg
          (fun t => (cat S).comp (stageHom S M (g j.castSucc) (objOf_push S hiM _) pz) t)
          (hpush (T.edgeHom (Zigzag.Edge.left j)))
      exact s₁.trans (s₂.trans
        (stageHom_comp S M _ _ (objOf_push S hiM _) (objOf_push S hiM _) pz))
    have hr : (cat S).comp (d.leg (Sum.inl j.succ))
          ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j))))
        = stageHom S M ((S.obj M).cat.comp (g j.succ)
            ((transition S hiM).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j)))))
          (objOf_push S hiM _) pz := by
      have s₁ : (cat S).comp (d.leg (Sum.inl j.succ))
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j))))
          = (cat S).comp (stageHom S M (g j.succ) (objOf_push S hiM _) pz)
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j)))) :=
        congrArg (fun t => (cat S).comp t
          ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j)))))
          (hgv j.succ)
      have s₂ : (cat S).comp (stageHom S M (g j.succ) (objOf_push S hiM _) pz)
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j))))
          = (cat S).comp (stageHom S M (g j.succ) (objOf_push S hiM _) pz)
            (stageHom S M ((transition S hiM).map
              ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j))))
              (objOf_push S hiM _) (objOf_push S hiM _)) :=
        congrArg
          (fun t => (cat S).comp (stageHom S M (g j.succ) (objOf_push S hiM _) pz) t)
          (hpush (T.edgeHom (Zigzag.Edge.right j)))
      exact s₁.trans (s₂.trans
        (stageHom_comp S M _ _ (objOf_push S hiM _) (objOf_push S hiM _) pz))
    have hd : (cat S).comp (d.leg (Sum.inl j.castSucc))
          ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j))))
        = (cat S).comp (d.leg (Sum.inl j.succ))
          ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.right j)))) :=
      cocone_glue (Functor.comp (leg S i) (S.obj i).incl) T d j
    exact stageHom_eq_eventually S (hl.symm.trans (hd.trans hr))
  obtain ⟨n₁, hn₁⟩ := O.eventually_forall_fin T.width _ hglueM
  obtain ⟨M', hn₁M', hMM'⟩ := O.upper n₁ M
  -- Step 3: the pushed morphisms `F_{MM'}(g_v)` are the long legs of a cocone `e` under the image
  -- of the diagram of `T` under `F_{MM'} ∘ F_{iM}`, and the image of `c` is a colimit; `h₀` is
  -- the mediating morphism.
  let H := GlobularFunctor.comp (S.map (X := M) (Y := M') ⟨hMM'⟩)
    (S.map (X := i) (Y := M) ⟨hiM⟩)
  have hH : IsColimit (Cocone.map H.functor c) := H.preserves T c hc
  let G : (v : Fin (T.width + 1)) →
      (S.obj M').cat.Hom ((Functor.comp H.functor (S.obj i).incl).obj (T.label (Sum.inl v)))
        ((transition S hMM').obj ((transition S hkM).obj z)) :=
    fun v => (transition S hMM').map (g v)
  have hG : ∀ j : Fin T.width,
      (S.obj M').cat.comp (G j.castSucc)
          ((Functor.comp H.functor (S.obj i).incl).map (T.edgeHom (Zigzag.Edge.left j)))
        = (S.obj M').cat.comp (G j.succ)
          ((Functor.comp H.functor (S.obj i).incl).map (T.edgeHom (Zigzag.Edge.right j))) :=
    fun j => ((transition S hMM').map_comp _ _).symm.trans
      ((hn₁ M' hn₁M' j hMM').trans ((transition S hMM').map_comp _ _))
  let e : Cocone (Functor.comp H.functor (Functor.comp (S.obj i).incl T.functor)) :=
    coconeOfLong (Functor.comp H.functor (S.obj i).incl) T
      ((transition S hMM').obj ((transition S hkM).obj z)) G hG
  let h₀ := hH.desc e
  have p₀ : objOf S M' ((transition S hMM').obj ((transition S hiM).obj c.pt))
      = (leg S i).obj c.pt :=
    (objOf_push S hMM' _).trans (objOf_push S hiM c.pt)
  have p₂ : objOf S M' ((transition S hMM').obj ((transition S hkM).obj z)) = d.pt :=
    (objOf_push S hMM' _).trans pz
  refine ⟨stageHom S M' h₀ p₀ p₂, fun v => ?_⟩
  -- Step 4: the equation at the long vertex `L_v`.
  have p₁ : objOf S M' ((transition S hMM').obj
        ((transition S hiM).obj ((S.obj i).incl.obj (T.label (Sum.inl v)))))
      = (leg S i).obj ((S.obj i).incl.obj (T.label (Sum.inl v))) :=
    (objOf_push S hMM' _).trans (objOf_push S hiM _)
  have hcv : (leg S i).map (c.leg (Sum.inl v))
      = stageHom S M' ((transition S hMM').map ((transition S hiM).map (c.leg (Sum.inl v))))
        p₁ p₀ :=
    (stageHom_push S hiM _ rfl rfl).trans (stageHom_push S hMM' _ _ _)
  have hdesc : (S.obj M').cat.comp h₀
        ((transition S hMM').map ((transition S hiM).map (c.leg (Sum.inl v))))
      = G v :=
    hH.desc_leg e (Sum.inl v)
  have hfin : stageHom S M' ((S.obj M').cat.comp h₀
        ((transition S hMM').map ((transition S hiM).map (c.leg (Sum.inl v))))) p₁ p₂
      = stageHom S M' (G v) p₁ p₂ :=
    Subtype.ext (congrArg (fun t => arrOf S M' t) hdesc)
  have hpushv : stageHom S M (g v) (objOf_push S hiM _) pz = stageHom S M' (G v) p₁ p₂ :=
    stageHom_push S hMM' (g v) (objOf_push S hiM _) pz
  have hcomp : (cat S).comp (stageHom S M' h₀ p₀ p₂) ((leg S i).map (c.leg (Sum.inl v)))
      = stageHom S M' ((S.obj M').cat.comp h₀
        ((transition S hMM').map ((transition S hiM).map (c.leg (Sum.inl v))))) p₁ p₂ := by
    rw [hcv]
    exact stageHom_comp S M' _ _ p₁ p₀ p₂
  exact hcomp.trans (hfin.trans (hpushv.symm.trans (hgv v).symm))

/-- The legs carry colimits of table diagrams to colimits (blueprint `lem:ext-colim-leg-tables`):
for a diagram `E` of globular extensions over a directed set `I`, an index `i`, a table `T` and a
colimit cocone `c` under `ι_{E_i} ∘ Δ_T` in `E_i`, the image `λ_i(c)` is a colimit cocone under
`λ_i ∘ ι_{E_i} ∘ Δ_T` in `L_∞`. For a cocone `d`, `leg_exists_desc` gives a morphism `m` with
`m ∘ λ_i(c_{L_v}) = d_{L_v}` at the long vertices `L_v`. At a short vertex `S_j` the equation
follows, since the leg of a cocone under a table diagram at `S_j` is its leg at `L_j` after the
σ-face (blueprint `lem:cocone-short-leg`), for `c` and for `d`. The morphism is unique by
`leg_hom_ext_long`. -/
theorem leg_isColimit (i : I) (T : Table)
    {c : Cocone (Functor.comp (S.obj i).incl T.functor)} (hc : IsColimit c) :
    IsColimit (Cocone.map (leg S i) c) := by
  intro d
  obtain ⟨m, hm⟩ := leg_exists_desc S i T hc d
  have hall : ∀ X : Zigzag.Vert T.width,
      (cat S).comp m ((Cocone.map (leg S i) c).leg X) = d.leg X := by
    intro X
    cases X with
    | inl v => exact hm v
    | inr j =>
      have hcj : (S.obj i).cat.comp (c.leg (Sum.inl j.castSucc))
            ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j)))
          = c.leg (Sum.inr j) :=
        cocone_leg_left (S.obj i).incl T c j
      have hdj : (cat S).comp (d.leg (Sum.inl j.castSucc))
            ((leg S i).map ((S.obj i).incl.map (T.edgeHom (Zigzag.Edge.left j))))
          = d.leg (Sum.inr j) :=
        cocone_leg_left (Functor.comp (leg S i) (S.obj i).incl) T d j
      show (cat S).comp m ((leg S i).map (c.leg (Sum.inr j))) = d.leg (Sum.inr j)
      -- At a short vertex: `c_{S_j} = c_{L_j} ∘ ι(σ)` and `d_{S_j} = d_{L_j} ∘ λ_i(ι(σ))`
      -- (blueprint `lem:cocone-short-leg`), and the equation at `L_j`.
      refine (congrArg (fun t => (cat S).comp m ((leg S i).map t)) hcj.symm).trans ?_
      refine (congrArg (fun t => (cat S).comp m t) ((leg S i).map_comp _ _)).trans ?_
      refine ((cat S).assoc _ _ _).symm.trans ?_
      refine (congrArg (fun t => (cat S).comp t _) (hm j.castSucc)).trans ?_
      exact hdj
  exact ⟨m, hall, fun m' hm' => leg_hom_ext_long S i T hc m' m
    (fun v => (hm' (Sum.inl v)).trans (hall (Sum.inl v)).symm)⟩

end HomotopyHypothesis.Globular.ExtColim
