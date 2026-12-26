import HomotopyHypothesis.Globular.Cell
import HomotopyHypothesis.Prerequisites.Equivalence

/-!
# Cocones under table diagrams, globular sums and tabular extensions

This file formalizes items from three sections of the blueprint chapter on globular extensions:

* "Tables and their diagrams" (`sec:tables`): the cocone of the long legs (`def:cocone-of-long`,
  `lem:cocone-of-long`), the legs at the short vertices (`lem:cocone-short-leg`), the gluing
  equation (`lem:cocone-glue`), and morphisms out of a colimit determined by the long legs
  (`lem:hom-ext-long`);
* "Globular extensions" (`sec:extensions`): globular sums (`def:globular-sum`), tabular extensions
  (`def:tabular`), and invariance of globular sums under isomorphism (`lem:table-colimit-iso`);
* "Cells, parallel pairs and fillers" (`sec:cells`): images of globular sums
  (`lem:table-colimit-map`), tabularity carried along essentially surjective morphisms and along
  morphisms surjective on objects (`lem:tabular-of-ess-surj`, `lem:tabular-of-obj-surjective`), and
  globes received by the objects of a tabular extension (`lem:tabular-receives-globe`).

A cocone under a table diagram is determined by its legs at the long vertices, subject to one gluing
equation at each short vertex: the leg at `L_j` after the source face equals the leg at `L_{j+1}`
after the target face. An object is a globular sum of a table when it is the vertex of a colimit
cocone under the diagram of the table, and an extension is tabular when every object is a globular
sum of some table. A morphism of globular extensions whose underlying functor is essentially
surjective carries tabularity (`IsTabular.of_essSurj`), since morphisms preserve the colimits of
tables and an object isomorphic to a globular sum of a table is a globular sum of the same table. A
morphism that is surjective on objects is essentially surjective, with identity isomorphisms, and
so carries tabularity too (`IsTabular.of_obj_surjective`).

A globular sum structure on an object `Z` (`GlobularSumOn`, `def:globular-sum-structure`, in
`Globular/GlobularSumOn.lean`) is a table together with the legs of a colimit cocone under its
diagram with vertex `Z`: a globular sum asserts that such a cocone exists, and a globular sum
structure is one.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

universe u

/-- The extension of a family of long legs to all vertices (blueprint `def:cocone-of-long`): for a
functor `ι : 𝔾 → C` (`incl`), a table `T` and morphisms `c_i : ι(D_{T(L_i)}) → Z` at the long
vertices (`leg`), the family `d` with `d_{L_i} = c_i` and `d_{S_j} = c_j ∘ ι(Δ_T(λ_j))`. -/
def longLeg {C : Category.{u}} (incl : Functor Globe.category C) (T : Table) {Z : C.Obj}
    (leg : (i : Fin (T.width + 1)) → C.Hom (incl.obj (T.label (Sum.inl i))) Z) :
    (X : Zigzag.Vert T.width) → C.Hom (incl.obj (T.label X)) Z
  | Sum.inl i => leg i
  | Sum.inr j => C.comp (leg j.castSucc) (incl.map (T.edgeHom (Zigzag.Edge.left j)))

/-- The cocone condition along a single edge, a step of the proof of `def:cocone-of-long` with no
blueprint node of its own. For a functor `ι : 𝔾 → C` (`incl`), a table `T` of width `k` and
morphisms `c_i : ι(D_{T(L_i)}) → Z` at the long vertices (`leg`), let `d = longLeg incl T leg`. If
`c_j ∘ ι(Δ_T(λ_j)) = c_{j+1} ∘ ι(Δ_T(ρ_j))` for every `j < k` (`h`), then `d_W ∘ ι(Δ_T(e)) = d_X`
for every edge `e : X → W` of the zigzag. On a left edge this is the definition of the leg at the
short vertex, on a right edge it is the hypothesis. -/
theorem longLeg_edge {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    {Z : C.Obj} (leg : (i : Fin (T.width + 1)) → C.Hom (incl.obj (T.label (Sum.inl i))) Z)
    (h : ∀ j : Fin T.width,
      C.comp (leg j.castSucc) (incl.map (T.edgeHom (Zigzag.Edge.left j)))
        = C.comp (leg j.succ) (incl.map (T.edgeHom (Zigzag.Edge.right j)))) :
    ∀ {X W : Zigzag.Vert T.width} (e : Zigzag.Edge T.width X W),
      C.comp (longLeg incl T leg W) (incl.map (T.edgeHom e)) = longLeg incl T leg X
  | _, _, Zigzag.Edge.left _ => rfl
  | _, _, Zigzag.Edge.right j => (h j).symm

/-- The cocone condition along every path, the induction of the proof of `def:cocone-of-long` with
no blueprint node of its own. Under the hypotheses of `longLeg_edge`, `d_Y ∘ ι(Δ_T(p)) = d_X` for
every path `p` of the zigzag from `X` to `Y`, where `d = longLeg incl T leg`. The proof is an
induction on `p`, with `longLeg_edge` at each edge. -/
theorem longLeg_comp {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    {Z : C.Obj} (leg : (i : Fin (T.width + 1)) → C.Hom (incl.obj (T.label (Sum.inl i))) Z)
    (h : ∀ j : Fin T.width,
      C.comp (leg j.castSucc) (incl.map (T.edgeHom (Zigzag.Edge.left j)))
        = C.comp (leg j.succ) (incl.map (T.edgeHom (Zigzag.Edge.right j)))) :
    ∀ {X Y : Zigzag.Vert T.width} (p : Path (Zigzag.graph T.width) X Y),
      C.comp (longLeg incl T leg Y) (incl.map (T.mapPath p)) = longLeg incl T leg X
  | _, _, Path.nil _ =>
      Eq.trans (congrArg (fun t => C.comp (longLeg incl T leg _) t) (incl.map_id _))
        (C.comp_id (longLeg incl T leg _))
  | _, _, Path.cons e p => by
    refine Eq.trans (congrArg (fun t => C.comp (longLeg incl T leg _) t)
      (incl.map_comp (T.mapPath p) (T.edgeHom e))) ?_
    refine Eq.trans (C.assoc (longLeg incl T leg _) (incl.map (T.mapPath p))
      (incl.map (T.edgeHom e))).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (incl.map (T.edgeHom e)))
      (longLeg_comp incl T leg h p)) ?_
    exact longLeg_edge incl T leg h e

/-- **The cocone of the long legs** (blueprint `def:cocone-of-long`): for a functor `ι : 𝔾 → C`
(`incl`), a table `T` of width `k`, an object `Z` and morphisms `c_i : ι(D_{T(L_i)}) → Z` with
`c_j ∘ ι(Δ_T(λ_j)) = c_{j+1} ∘ ι(Δ_T(ρ_j))` for every `j < k` (`h`), the cocone under `ι ∘ Δ_T` with
vertex `Z` and legs `longLeg incl T leg`. The cocone condition is `longLeg_comp`. -/
def coconeOfLong {C : Category.{u}} (incl : Functor Globe.category C) (T : Table) (Z : C.Obj)
    (leg : (i : Fin (T.width + 1)) → C.Hom (incl.obj (T.label (Sum.inl i))) Z)
    (h : ∀ j : Fin T.width,
      C.comp (leg j.castSucc) (incl.map (T.edgeHom (Zigzag.Edge.left j)))
        = C.comp (leg j.succ) (incl.map (T.edgeHom (Zigzag.Edge.right j)))) :
    Cocone (Functor.comp incl (Table.functor T)) where
  pt := Z
  leg := longLeg incl T leg
  leg_comp p := longLeg_comp incl T leg h p

/-- **Cocones from long legs** (blueprint `lem:cocone-of-long`): the cocone of the long legs `c` has
leg `c_i` at `L_i` for every `i ≤ k`. -/
theorem coconeOfLong_leg {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    (Z : C.Obj) (leg : (i : Fin (T.width + 1)) → C.Hom (incl.obj (T.label (Sum.inl i))) Z)
    (h : ∀ j : Fin T.width,
      C.comp (leg j.castSucc) (incl.map (T.edgeHom (Zigzag.Edge.left j)))
        = C.comp (leg j.succ) (incl.map (T.edgeHom (Zigzag.Edge.right j))))
    (i : Fin (T.width + 1)) : (coconeOfLong incl T Z leg h).leg (Sum.inl i) = leg i := rfl

/-- **Legs at the short vertices**, left edge (blueprint `lem:cocone-short-leg`): for a cocone `d`
under `ι ∘ Δ_T` and `j < k`, `d_{L_j} ∘ ι(Δ_T(λ_j)) = d_{S_j}`. -/
theorem cocone_leg_left {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    (d : Cocone (Functor.comp incl (Table.functor T))) (j : Fin T.width) :
    C.comp (d.leg (Sum.inl j.castSucc)) (incl.map (T.edgeHom (Zigzag.Edge.left j)))
      = d.leg (Sum.inr j) :=
  Eq.trans (congrArg (fun t => C.comp (d.leg (Sum.inl j.castSucc)) (incl.map t))
      (T.mapPath_edge (Zigzag.Edge.left j)).symm)
    (d.leg_comp (Path.cons (Zigzag.Edge.left j)
      (Path.nil (G := Zigzag.graph T.width) (Sum.inl j.castSucc))))

/-- **Legs at the short vertices**, right edge (blueprint `lem:cocone-short-leg`): for a cocone `d`
under `ι ∘ Δ_T` and `j < k`, `d_{L_{j+1}} ∘ ι(Δ_T(ρ_j)) = d_{S_j}`. -/
theorem cocone_leg_right {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    (d : Cocone (Functor.comp incl (Table.functor T))) (j : Fin T.width) :
    C.comp (d.leg (Sum.inl j.succ)) (incl.map (T.edgeHom (Zigzag.Edge.right j)))
      = d.leg (Sum.inr j) :=
  Eq.trans (congrArg (fun t => C.comp (d.leg (Sum.inl j.succ)) (incl.map t))
      (T.mapPath_edge (Zigzag.Edge.right j)).symm)
    (d.leg_comp (Path.cons (Zigzag.Edge.right j)
      (Path.nil (G := Zigzag.graph T.width) (Sum.inl j.succ))))

/-- **The gluing equation** (blueprint `lem:cocone-glue`): for a cocone `d` under `ι ∘ Δ_T` and
`j < k`, `d_{L_j} ∘ ι(Δ_T(λ_j)) = d_{L_{j+1}} ∘ ι(Δ_T(ρ_j))`. -/
theorem cocone_glue {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    (d : Cocone (Functor.comp incl (Table.functor T))) (j : Fin T.width) :
    C.comp (d.leg (Sum.inl j.castSucc)) (incl.map (T.edgeHom (Zigzag.Edge.left j)))
      = C.comp (d.leg (Sum.inl j.succ)) (incl.map (T.edgeHom (Zigzag.Edge.right j))) :=
  Eq.trans (cocone_leg_left incl T d j) (cocone_leg_right incl T d j).symm

/-- **Morphisms out of a colimit are determined by the long legs** (blueprint `lem:hom-ext-long`):
for a colimit cocone `d` under `ι ∘ Δ_T` with vertex `V` and morphisms `α, β : V → P` with
`α ∘ d_{L_i} = β ∘ d_{L_i}` for every `i ≤ k`, `α = β`. At a short vertex the legs are long legs
after a face (`cocone_leg_left`). -/
theorem cocone_hom_ext_long {C : Category.{u}} (incl : Functor Globe.category C) (T : Table)
    {d : Cocone (Functor.comp incl (Table.functor T))} (hd : IsColimit d) {P : C.Obj}
    (α β : C.Hom d.pt P)
    (h : ∀ i : Fin (T.width + 1),
      C.comp α (d.leg (Sum.inl i)) = C.comp β (d.leg (Sum.inl i))) : α = β := by
  refine hd.hom_ext α β (fun X => ?_)
  match X with
  | Sum.inl i => exact h i
  | Sum.inr j =>
    refine Eq.trans (congrArg (fun t => C.comp α t) (cocone_leg_left incl T d j).symm) ?_
    refine Eq.trans (C.assoc α _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t _) (h j.castSucc)) ?_
    refine Eq.trans (C.assoc β _ _) ?_
    exact congrArg (fun t => C.comp β t) (cocone_leg_left incl T d j)

/-- **Globular sum** (blueprint `def:globular-sum`): an object `X` of a globular extension `E` is a
globular sum of a table `T` if there is a colimit cocone under `ι ∘ Δ_T` with vertex `X`. Only the
existence of the cocone is recorded; a chosen cocone is a globular sum structure
(`GlobularSumOn`). -/
def IsTableColimit (E : GlobularExtension) (T : Table) (X : E.cat.Obj) : Prop :=
  ∃ c : Cocone (Functor.comp E.incl T.functor), IsColimit c ∧ c.pt = X

/-- **Tabular globular extension** (blueprint `def:tabular`): every object of `E` is a globular sum
of some table. -/
def IsTabular (E : GlobularExtension) : Prop :=
  ∀ X : E.cat.Obj, ∃ T : Table, IsTableColimit E T X

/-- **Globular sums are invariant under isomorphism** (blueprint `lem:table-colimit-iso`): if `X` is
a globular sum of `T` and `e : X ≅ Y` is an isomorphism of `E`, then `Y` is a globular sum of `T`.
The colimit cocone is pushed forward along `e`. -/
theorem IsTableColimit.of_iso {E : GlobularExtension} {T : Table} {X Y : E.cat.Obj}
    (h : IsTableColimit E T X) (e : Iso X Y) : IsTableColimit E T Y := by
  refine Exists.elim h fun c hc => ?_
  have hpt := hc.right
  subst hpt
  exact ⟨c.push e.hom, hc.left.push e, rfl⟩

/-- **Images of globular sums** (blueprint `lem:table-colimit-map`): for a morphism of globular
extensions `F : E → E'`, if `X` is a globular sum of `T` in `E`, then `F(X)` is a globular sum of
`T` in `E'`. The image cocone is a colimit because `F` preserves colimits of table diagrams. -/
theorem IsTableColimit.map {E E' : GlobularExtension} (F : GlobularFunctor E E') {T : Table}
    {X : E.cat.Obj} (h : IsTableColimit E T X) : IsTableColimit E' T (F.obj X) := by
  refine Exists.elim h fun c hc => ?_
  have hpt := hc.right
  subst hpt
  exact ⟨F.mapCocone c, F.mapCocone_isColimit hc.left, rfl⟩

/-- **Objects of a tabular extension receive a globe** (blueprint `lem:tabular-receives-globe`): in
a tabular globular extension every object `b` receives a globe. The object is the vertex of a cocone
under the diagram of some table `T`, and the leg of that cocone at `L_0` is a morphism into it from
the globe `ι(D_{T(L_0)})`. -/
theorem IsTabular.receivesGlobe {E : GlobularExtension} (hE : IsTabular E) (b : E.cat.Obj) :
    ReceivesGlobe E b := by
  refine Exists.elim (hE b) (fun T hT => Exists.elim hT (fun c hc => ?_))
  have hpt := hc.right
  subst hpt
  exact ⟨T.label (Sum.inl ⟨0, Nat.zero_lt_succ T.width⟩),
    ⟨c.leg (Sum.inl ⟨0, Nat.zero_lt_succ T.width⟩)⟩⟩

/-- **Essentially surjective morphisms carry tabularity** (blueprint `lem:tabular-of-ess-surj`): let
`E` be a tabular globular extension and `F : E → E'` a morphism of globular extensions whose
underlying functor is essentially surjective, that is, every object of `E'` is isomorphic to `F(y)`
for some object `y` of `E` (`Functor.EssSurj`, `def:ess-surj`, in
`Prerequisites/Equivalence.lean`). Then `E'` is tabular. For an object `x` of `E'` and an
isomorphism `F(y) ≅ x`, the object `y` is a globular sum of a table `T` in `E`, so `F(y)` is a
globular sum of `T` in `E'` (`lem:table-colimit-map`), and so is `x` (`lem:table-colimit-iso`).

The tabularity of an extension satisfying the first two conditions of a completion
(`lem:completion-tabular-two`, in `Globular/Completion.lean`) is proved with this lemma: a two-cell
`α : Φ ∘ Ψ ⇒ id` has components `Φ(Ψ(X)) ≅ X`, which make `Φ` essentially surjective. The
invariance of tabularity under isomorphism up to two-cells, which the blueprint draws after
`prop:iso-up-to-equiv`, follows in the same way: the components `ε_x : F(G(x)) ≅ x` of the counit
of an equivalence `(F, G, η, ε)` make `F` essentially surjective. It has no declaration (see
`Globular/ClassIso.lean`). -/
theorem IsTabular.of_essSurj {E E' : GlobularExtension} (hE : IsTabular E)
    (F : GlobularFunctor E E') (hF : F.functor.EssSurj) : IsTabular E' := by
  intro x
  refine Exists.elim (hF x) (fun y hy => Nonempty.elim hy (fun e => ?_))
  refine Exists.elim (hE y) (fun T hT => ⟨T, ?_⟩)
  exact IsTableColimit.of_iso (IsTableColimit.map F hT) e

/-- **Morphisms surjective on objects carry tabularity** (blueprint
`lem:tabular-of-obj-surjective`): for a morphism `F : E → E'` of globular extensions that is
surjective on objects, with `E` tabular, `E'` is tabular. The underlying functor of `F` is
essentially surjective with identity isomorphisms: every object `b` of `E'` is `F(a)` for an object
`a` of `E`, and the identity of `F(a)` is an isomorphism `F(a) ≅ b`. So `lem:tabular-of-ess-surj`
applies. -/
theorem IsTabular.of_obj_surjective {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : Function.Surjective F.functor.obj) (hE : IsTabular E) : IsTabular E' :=
  hE.of_essSurj F (fun b => Exists.elim (hF b)
    (fun a ha => ⟨a, ⟨ha ▸ Iso.refl (F.functor.obj a)⟩⟩))

end HomotopyHypothesis.Globular
