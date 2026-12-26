import HomotopyHypothesis.RelativeCylinder.PairCylinder

/-!
# Cylinders along morphisms of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, and `Φ` a filler set on `E`; values and compatibility are taken relative
to `Φ`. Let `(Z, A)` and `(Z', A')` be pairs over `E` relative to one model `B`, with base maps
`i_Z`, `i_{Z'}` and attached cells `z_a`. A *morphism of pairs under `B`* is a morphism of models
`j : Z → Z'` with `j ∘ i_Z = i_{Z'}` such that a cell `z` of `Z` lies in `Z_A` if and only if `j(z)`
lies in `Z'_{A'}` (`ComplexPair.IsMorphismUnder`, blueprint `def:pair-morphism-under`). This file
formalizes the subsection "Morphisms of pairs" of the section "Cylinders of pairs"
(`sec:relcylinders-paircylinders`).

For a cylinder datum `d' = (f'₀, f'₁, x')` for `(Z', A')` in a model `Y`, the datum pulled back
along `j` is `j^* d' = (f'₀ ∘ j, f'₁ ∘ j, (d̂'(j(z_a)))_{a ∉ A})`, whose component at `a` is the value
of `d'` at `j(z_a)`, or the identity cell of `f'₀(j(z_a))` where that value is undefined
(`pullAlong`, `def:pair-datum-along`). If `d'` is compatible at `j(z_a)` and its faces for every
index `a ∉ A`, then the components of `j^* d'` are values of `d'`, the values of `j^* d'` are those of
`d'` along `j`, and `j^* d'` is compatible (`value_pullAlong_cellOf`, `value_pullAlong`,
`isCompatible_pullAlong`, `lem:pair-datum-along`). For cylinders `C` of `(Z, A)` and `C'` of
`(Z', A')`, the map along `j` is the lift `j_♯ : C → C'` of `j^* d_{C'}` (`PairCylinder.mapAlong`,
`def:pair-cylinder-map`). It carries the datum of `C` to `j^* d_{C'}` and the canonical cell of `C` at
a cell `z` to the canonical cell of `C'` at `j(z)` (`PairCylinder.mapAlong_carries`,
`PairCylinder.value_mapAlong`, `lem:pair-cylinder-map`). A lift out of `C'` composed with `j_♯` is the
lift out of `C` of the pulled-back datum (`PairCylinder.isCompatibleAtFaces_of_lift`,
`PairCylinder.lift_comp_mapAlong`, `lem:pair-cylinder-map-lift`); this gives the functoriality
(`PairCylinder.mapAlong_id`, `PairCylinder.mapAlong_comp`, `lem:pair-cylinder-map-functor`).

The proofs follow the blueprint. The component of `j^* d'` is formed with `Option.getD`, as the
middle cells of `PairCylDatum.pull` are; under the hypothesis of compatibility at the cells `j(z_a)`
the value is defined, so the identity cell never occurs (`value_pullAlong_cellOf`).

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is the composite `g ∘ f` and `g.app _ y` is the cell `g(y)`. A pair
`P : ComplexPair E.ext B` (`def:complex-pair`) is `(Z, A)`: `P.cx` is the complex `Z` relative to
`B`, with base map `P.cx.base`, presentation `P.cx.pres` and attached cells
`P.cx.pres.cellOf a = ⟨k, z_a⟩`; `P.sub` is `A`; and `P.Mem z` says that `z` lies in `Z_A`. A
cylinder datum `d : PairCylDatum P Y` (`def:pair-cylinder-datum`) has bottom `d.bot`, top `d.top`
and components `d.comp a ha`; `d.map g` is its image under `g`, and `d.Carries d' g` says that `g`
carries `d` to `d'`. The value `value hΘ Φ d z` is `d̂(z)`, `none` where it is undefined
(`def:pair-values`), and `IsCompatibleAtFaces hΘ Φ d z` says that `d` is compatible at `z` and its
faces (`def:pair-compatible` (1)). A cylinder `C : PairCylinder hΘ Φ P` (`def:pair-cylinder`) has the
complex `C.cx`, whose model is also written `C`, the datum `C.datum`, and the lift `C.lift d hd` of a
compatible datum (`def:pair-cylinder-lift`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

/-! ### Morphisms of pairs under a model -/

/-- **Morphisms of pairs under a model** (blueprint `def:pair-morphism-under`). Let `E` be a globular
extension, `B` a model of `E`, and `(Z, A)`, `(Z', A')` pairs over `E` relative to `B` (`P` and
`P'`), with base maps `i_Z` and `i_{Z'}`. A morphism of models `j : Z → Z'` is a morphism of pairs
under `B` if `j ∘ i_Z = i_{Z'}` and a cell `z` of `Z` lies in `Z_A` if and only if `j(z)` lies in
`Z'_{A'}`. -/
def _root_.HomotopyHypothesis.Model.ComplexPair.IsMorphismUnder {E : GlobularExtension}
    {B : Mod E} (P P' : ComplexPair E B) (j : (modelCat E).Hom P.cx.model P'.cx.model) : Prop :=
  (modelCat E).comp j P.cx.base = P'.cx.base ∧
    ∀ {k : Nat} (z : P.cx.model.val.Cell k), P.Mem z ↔ P'.Mem (j.app _ z)

/-- The identity of a pair is a morphism of pairs under its model (a clause of
`lem:pair-cylinder-map-functor` (1); no node of its own). -/
theorem _root_.HomotopyHypothesis.Model.ComplexPair.IsMorphismUnder.id {E : GlobularExtension}
    {B : Mod E} (P : ComplexPair E B) : P.IsMorphismUnder P ((modelCat E).id P.cx.model) :=
  ⟨(modelCat E).id_comp _, fun _ => Iff.rfl⟩

/-- Composites of morphisms of pairs under a model are morphisms of pairs under it (a clause of
`lem:pair-cylinder-map-functor` (2); no node of its own): `j' ∘ j ∘ i_Z = j' ∘ i_{Z'} = i_{Z''}`, and
the two equivalences of membership compose. -/
theorem _root_.HomotopyHypothesis.Model.ComplexPair.IsMorphismUnder.comp {E : GlobularExtension}
    {B : Mod E} {P P' P'' : ComplexPair E B} {j : (modelCat E).Hom P.cx.model P'.cx.model}
    {j' : (modelCat E).Hom P'.cx.model P''.cx.model} (hj : P.IsMorphismUnder P' j)
    (hj' : P'.IsMorphismUnder P'' j') : P.IsMorphismUnder P'' ((modelCat E).comp j' j) :=
  ⟨Eq.trans ((modelCat E).assoc j' j P.cx.base)
      (Eq.trans (congrArg ((modelCat E).comp j') hj.1) hj'.1),
    fun z => Iff.trans (hj.2 z) (hj'.2 (j.app _ z))⟩

/-! ### The datum pulled back along a morphism of pairs -/

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The datum pulled back along a morphism of pairs** (blueprint `def:pair-datum-along`). Let `Θ`
be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a filler set on `E`, `B` a model of `E`, `(Z, A)` and `(Z', A')` pairs over
`E` relative to `B` (`P` and `P'`), with attached cells `z_a`, and `j : Z → Z'` a morphism of pairs
under `B` (`hj`). For a cylinder datum `d' = (f'₀, f'₁, x')` for `(Z', A')` in a model `Y`, the datum
pulled back along `j` is the cylinder datum `j^* d' = (f'₀ ∘ j, f'₁ ∘ j, x)` for `(Z, A)` in `Y` whose
component `x_a` at an index `a ∉ A` is the value `d̂'(j(z_a))` relative to `Φ` where it is defined,
and the identity cell of `f'₀(j(z_a))` otherwise. The bottom and the top agree on the base since
`j ∘ i_Z = i_{Z'}`, and at `z_a` for `a ∈ A` since `j(z_a)` lies in `Z'_{A'}`, where `f'₀` and `f'₁`
agree (`lem:pair-cylinder-datum` (a)). -/
noncomputable def pullAlong (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P P' : ComplexPair E.ext B} (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j) {Y : Mod E.ext} (d' : PairCylDatum P' Y) : PairCylDatum P Y where
  bot := (modelCat E.ext).comp d'.bot j
  top := (modelCat E.ext).comp d'.top j
  comp a _ := (value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2)).getD
    (O.identity Y (d'.bot.app _ (j.app _ (P.cx.pres.cellOf a).2)))
  agree_base := by
    rw [(modelCat E.ext).assoc, (modelCat E.ext).assoc, hj.1]
    exact d'.agree_base
  agree a ha := d'.agree_mem ((hj.2 _).mp (P.cx.pres.cellOf_mem_submodelOn ha))

/-- **The datum pulled back along a morphism of pairs**, components (blueprint `lem:pair-datum-along`
(c)). Under the hypotheses of `pullAlong`, if `d'` is compatible at `j(z_a)` and its faces for every
index `a ∉ A` (`h`), then for every `a ∉ A` the value `d̂'(j(z_a))` is defined and is the component of
`j^* d'` at `a`. The cell `z_a` lies outside `Z_A` (`lem:closed-iff-support`, through
`cellOf_mem_submodelOn_iff`), so `j(z_a)` lies outside `Z'_{A'}`, and compatibility there includes
that the value is defined (`def:family-compatible-at`). -/
theorem value_pullAlong_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P P' : ComplexPair E.ext B} (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j) {Y : Mod E.ext} (d' : PairCylDatum P' Y)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2))
    (a : P.cx.pres.Idx) (ha : ¬ P.sub a) :
    value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2)
      = some ((pullAlong hΘ Φ j hj d').comp a ha) := by
  have hz : ¬ P.Mem (P.cx.pres.cellOf a).2 :=
    fun hm => ha ((P.cx.pres.cellOf_mem_submodelOn_iff (E.isCellular hΘ) P.closed a).mp hm)
  have hz' : ¬ P'.Mem (j.app _ (P.cx.pres.cellOf a).2) := fun hm => hz ((hj.2 _).mpr hm)
  refine Exists.elim ((h a ha).1 hz') (fun v hv => ?_)
  have hv₁ : value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2) = some v := hv.1
  have hget : (value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2)).getD
      (O.identity Y (d'.bot.app _ (j.app _ (P.cx.pres.cellOf a).2))) = v := by
    rw [hv₁]
    rfl
  exact Eq.trans hv₁ (congrArg some hget.symm)

/-- **The datum pulled back along a morphism of pairs**, values (blueprint `lem:pair-datum-along`
(a)). Under the hypotheses of `pullAlong`, suppose that `d'` is compatible at `j(z_a)` and its faces
relative to `Φ` for every index `a ∉ A` (`h`). Then for every `k`-cell `z` of `Z`, the value of
`j^* d'` at `z` is defined if and only if `d̂'(j(z))` is, and then the two are equal; in Lean this is
one equation between optional cells. It is `lem:values-pair-morphism` (a) for `j^* d'` and `d'`. -/
theorem value_pullAlong (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P P' : ComplexPair E.ext B} (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j) {Y : Mod E.ext} (d' : PairCylDatum P' Y)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2))
    {k : Nat} (z : P.cx.model.val.Cell k) :
    value hΘ Φ (pullAlong hΘ Φ j hj d') z = value hΘ Φ d' (j.app _ z) :=
  value_pairMorphism hΘ Φ j hj.2 (pullAlong hΘ Φ j hj d') d' rfl rfl
    (value_pullAlong_cellOf hΘ Φ j hj d' h) z

/-- **The datum pulled back along a morphism of pairs**, compatibility (blueprint
`lem:pair-datum-along` (b)). Under the hypotheses of `pullAlong`, suppose that `d'` is compatible at
`j(z_a)` and its faces relative to `Φ` for every index `a ∉ A` (`h`). Then `j^* d'` is compatible
relative to `Φ`. At each `z_a`, `a ∉ A`, this is `lem:values-pair-morphism` (b). -/
theorem isCompatible_pullAlong (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P P' : ComplexPair E.ext B} (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j) {Y : Mod E.ext} (d' : PairCylDatum P' Y)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2)) :
    IsCompatible hΘ Φ (pullAlong hΘ Φ j hj d') :=
  fun a ha => (isCompatibleAtFaces_pairMorphism_iff hΘ Φ j hj.2 (pullAlong hΘ Φ j hj d') d'
    rfl rfl (value_pullAlong_cellOf hΘ Φ j hj d' h) _).mpr (h a ha)

/-! ### The map of cylinders along a morphism of pairs -/

variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {B : Mod E.ext}

/-- **The map of cylinders along a morphism of pairs** (blueprint `def:pair-cylinder-map`). Let `Θ`
be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a filler set on `E`, `B` a model of `E`, `(Z, A)` and `(Z', A')` pairs over
`E` relative to `B`, and `j : Z → Z'` a morphism of pairs under `B` (`hj`). Let `C` be a cylinder of
`(Z, A)` and `C'` a cylinder of `(Z', A')` relative to `Φ`, with data `d_C` and `d_{C'}`, such that
`d_{C'}` is compatible at `j(z_a)` and its faces for every index `a ∉ A` (`h`). The map along `j` is
the lift `j_♯ : C → C'` of the datum `j^* d_{C'}` pulled back along `j` (`def:pair-cylinder-lift`),
which is compatible by `lem:pair-datum-along` (b). -/
noncomputable def PairCylinder.mapAlong {P P' : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P)
    (C' : PairCylinder hΘ Φ P') (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2)) :
    (modelCat E.ext).Hom C.cx.model C'.cx.model :=
  C.lift (pullAlong hΘ Φ j hj C'.datum) (isCompatible_pullAlong hΘ Φ j hj C'.datum h)

/-- **The map along a morphism of pairs**, part (a) (blueprint `lem:pair-cylinder-map` (a)). Under
the hypotheses of `PairCylinder.mapAlong`, the map `j_♯ : C → C'` carries the datum `d_C` to
`j^* d_{C'}`: with `d_C = (β, θ, ν)` and `d_{C'} = (β', θ', ν')`, `j_♯ ∘ β = β' ∘ j`,
`j_♯ ∘ θ = θ' ∘ j`, and `j_♯(ν_a)` is the canonical cell of `C'` at `j(z_a)` for every `a ∉ A`. -/
theorem PairCylinder.mapAlong_carries {P P' : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P)
    (C' : PairCylinder hΘ Φ P') (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2)) :
    C.datum.Carries (pullAlong hΘ Φ j hj C'.datum) (C.mapAlong C' j hj h) :=
  C.lift_carries _ _

/-- **The map along a morphism of pairs**, part (b) (blueprint `lem:pair-cylinder-map` (b)). Under
the hypotheses of `PairCylinder.mapAlong`, let `z` be a cell of `Z` at which the canonical cell of
`C` is defined, `d̂_C(z) = y`. Then the canonical cell of `C'` at `j(z)` is defined and equals
`j_♯(y)`. By `lem:values-natural` (a) the value of `(j_♯)_* d_C` at `z` is `j_♯(y)`; by part (a) and
`lem:pair-cylinder-datum` (c) that datum is `j^* d_{C'}`, whose value at `z` is `d̂_{C'}(j(z))`
(`lem:pair-datum-along` (a)). -/
theorem PairCylinder.value_mapAlong {P P' : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P)
    (C' : PairCylinder hΘ Φ P') (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2))
    {k : Nat} {z : P.cx.model.val.Cell k} {c : C.cx.model.val.Cell (k + 1)}
    (hc : value hΘ Φ C.datum z = some c) :
    value hΘ Φ C'.datum (j.app _ z) = some ((C.mapAlong C' j hj h).app _ c) := by
  have hpush := value_map hΘ Φ C.datum (C.mapAlong C' j hj h) hc
  have hd : C.datum.map (C.mapAlong C' j hj h) = pullAlong hΘ Φ j hj C'.datum :=
    (C.datum.carries_iff_eq_map _ _).mp (C.mapAlong_carries C' j hj h)
  rw [hd, value_pullAlong hΘ Φ j hj C'.datum h z] at hpush
  exact hpush

/-- **Lifts composed with maps along morphisms of pairs**, part (a) (blueprint
`lem:pair-cylinder-map-lift` (a)). Let `j : Z → Z'` be a morphism of models and `C'` a cylinder of
`(Z', A')` relative to `Φ` whose datum is compatible at `j(z_a)` and its faces for every index `a ∉ A`
(`h`). Then every compatible cylinder datum `d'` for `(Z', A')` in a model `Y` is compatible at
`j(z_a)` and its faces for every `a ∉ A`: the lift `L` of `d'` carries `d_{C'}` to `d'`, so
`d' = L_* d_{C'}` (`lem:pair-cylinder-values` (a), `lem:pair-cylinder-datum` (c)), which is compatible
wherever `d_{C'}` is (`lem:values-natural` (b)). -/
theorem PairCylinder.isCompatibleAtFaces_of_lift {P P' : ComplexPair E.ext B}
    (C' : PairCylinder hΘ Φ P') (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2))
    {Y : Mod E.ext} (d' : PairCylDatum P' Y) (hd' : IsCompatible hΘ Φ d') :
    ∀ (a : P.cx.pres.Idx), ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2) :=
  fun a ha => Eq.subst (motive := fun d => IsCompatibleAtFaces hΘ Φ d (j.app _ (P.cx.pres.cellOf a).2))
    ((C'.datum.carries_iff_eq_map _ _).mp (C'.lift_carries d' hd'))
    (isCompatibleAtFaces_map hΘ Φ C'.datum (C'.lift d' hd') (h a ha))

/-- **Lifts composed with maps along morphisms of pairs**, part (b) (blueprint
`lem:pair-cylinder-map-lift` (b)). Under the hypotheses of `PairCylinder.mapAlong`, let `d'` be a
compatible cylinder datum for `(Z', A')` in a model `Y`. Then `lift_{C'}(d') ∘ j_♯ = lift_C(j^* d')`,
the datum `j^* d'` being compatible by part (a) and `lem:pair-datum-along` (b). With
`L = lift_{C'}(d')`, the composite `L ∘ j_♯` carries `d_C` to `j^* d'`: on the bottom
`L ∘ j_♯ ∘ β = L ∘ β' ∘ j = f'₀ ∘ j` and likewise on the top (`lem:pair-cylinder-map` (a) and
`lem:pair-cylinder-values` (a)); at a component, `j_♯(ν_a)` is the canonical cell of `C'` at `j(z_a)`
(part (a) of `lem:pair-cylinder-map`, with `lem:pair-datum-along` (c)), which `L` sends to the value
of `L_* d_{C'} = d'` there (`lem:values-natural` (a)), the component of `j^* d'` at `a`. The lift is
unique (`lem:pair-cylinder-values` (b)). -/
theorem PairCylinder.lift_comp_mapAlong {P P' : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P)
    (C' : PairCylinder hΘ Φ P') (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hj : P.IsMorphismUnder P' j)
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2))
    {Y : Mod E.ext} (d' : PairCylDatum P' Y) (hd' : IsCompatible hΘ Φ d') :
    (modelCat E.ext).comp (C'.lift d' hd') (C.mapAlong C' j hj h)
      = C.lift (pullAlong hΘ Φ j hj d')
          (isCompatible_pullAlong hΘ Φ j hj d' (C'.isCompatibleAtFaces_of_lift j h d' hd')) := by
  have hc := C.mapAlong_carries C' j hj h
  have hL := C'.lift_carries d' hd'
  have hd : C'.datum.map (C'.lift d' hd') = d' := (C'.datum.carries_iff_eq_map _ _).mp hL
  refine C.lift_unique _ _ _ ⟨?_, ?_, fun a ha => ?_⟩
  · -- The bottom: `L ∘ j_♯ ∘ β = L ∘ β' ∘ j = f'₀ ∘ j`.
    refine Eq.trans ((modelCat E.ext).assoc _ _ _) ?_
    refine Eq.trans (congrArg ((modelCat E.ext).comp (C'.lift d' hd')) hc.1) ?_
    exact Eq.trans ((modelCat E.ext).assoc _ _ _).symm
      (congrArg (fun t => (modelCat E.ext).comp t j) hL.1)
  · -- The top, likewise.
    refine Eq.trans ((modelCat E.ext).assoc _ _ _) ?_
    refine Eq.trans (congrArg ((modelCat E.ext).comp (C'.lift d' hd')) hc.2.1) ?_
    exact Eq.trans ((modelCat E.ext).assoc _ _ _).symm
      (congrArg (fun t => (modelCat E.ext).comp t j) hL.2.1)
  · -- The components: `j_♯(ν_a)` is the canonical cell `y` of `C'` at `j(z_a)`, and `L(y)` is the
    -- value of `L_* d_{C'} = d'` there.
    have hv := value_pullAlong_cellOf hΘ Φ j hj C'.datum h a ha
    have hval := Eq.subst (motive := fun d => value hΘ Φ d (j.app _ (P.cx.pres.cellOf a).2)
        = some ((C'.lift d' hd').app _ ((pullAlong hΘ Φ j hj C'.datum).comp a ha))) hd
      (value_map hΘ Φ C'.datum (C'.lift d' hd') hv)
    show (C'.lift d' hd').app _ ((C.mapAlong C' j hj h).app _ (C.datum.comp a ha))
      = (value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2)).getD _
    rw [hc.2.2 a ha, hval]
    rfl

/-- **Functoriality of the map along morphisms of pairs**, part (1) (blueprint
`lem:pair-cylinder-map-functor` (1)). Let `C` be a cylinder of a pair `(Z, A)` relative to `Φ`. The
identity of `Z` is a morphism of pairs under `B` from `(Z, A)` to itself
(`ComplexPair.IsMorphismUnder.id`), `d_C` is compatible at every `z_a`, `a ∉ A`, and the map along it
is the identity of `C`: the identity carries `d_C` to `id^* d_C`, whose components are the values
`d̂_C(z_a) = ν_a` (`lem:pair-values-unfold` (b)), and the lift is unique
(`lem:pair-cylinder-values` (b)). -/
theorem PairCylinder.mapAlong_id {P : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P) :
    C.mapAlong C ((modelCat E.ext).id P.cx.model) (ComplexPair.IsMorphismUnder.id P)
      (fun a ha => C.compatible a ha) = (modelCat E.ext).id C.cx.model := by
  refine (C.lift_unique _ _ _ ⟨?_, ?_, fun a ha => ?_⟩).symm
  · exact Eq.trans ((modelCat E.ext).id_comp _) ((modelCat E.ext).comp_id _).symm
  · exact Eq.trans ((modelCat E.ext).id_comp _) ((modelCat E.ext).comp_id _).symm
  · show C.datum.comp a ha = (value hΘ Φ C.datum (P.cx.pres.cellOf a).2).getD _
    rw [value_cellOf hΘ Φ C.datum a ha]
    rfl

/-- The hypothesis of `PairCylinder.mapAlong` for a composite: let `j : Z → Z'` and `j' : Z' → Z''`
be morphisms of models, `j'` a morphism of pairs under `B` (`hj'`), `C'` a cylinder of `(Z', A')` and
`C''` a cylinder of `(Z'', A'')` such that `d_{C''}` is compatible at `j'(z'_{a'})` and its faces for
every `a' ∉ A'` (`h'`). If `d_{C'}` is compatible at `j(z_a)` and its faces for every `a ∉ A` (`h`),
then `d_{C''}` is compatible at `j'(j(z_a))` and its faces for every `a ∉ A`. The image of `d_{C'}`
under `j'_♯` is compatible at `j(z_a)` and its faces (`lem:values-natural` (b)); it is
`j'^* d_{C''}` (`lem:pair-cylinder-map` (a)), and `lem:values-pair-morphism` (b) moves the
compatibility along `j'`. It is the hypothesis of the composite in
`lem:pair-cylinder-map-functor` (2), and has no blueprint node of its own. -/
theorem PairCylinder.isCompatibleAtFaces_comp {P P' P'' : ComplexPair E.ext B}
    (C' : PairCylinder hΘ Φ P') (C'' : PairCylinder hΘ Φ P'')
    (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (j' : (modelCat E.ext).Hom P'.cx.model P''.cx.model) (hj' : P'.IsMorphismUnder P'' j')
    (h' : ∀ (a : P'.cx.pres.Idx), ¬ P'.sub a →
      IsCompatibleAtFaces hΘ Φ C''.datum (j'.app _ (P'.cx.pres.cellOf a).2))
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2)) :
    ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C''.datum (((modelCat E.ext).comp j' j).app _ (P.cx.pres.cellOf a).2) := by
  intro a ha
  have hc := isCompatibleAtFaces_map hΘ Φ C'.datum (C'.mapAlong C'' j' hj' h') (h a ha)
  have hd : C'.datum.map (C'.mapAlong C'' j' hj' h') = pullAlong hΘ Φ j' hj' C''.datum :=
    (C'.datum.carries_iff_eq_map _ _).mp (C'.mapAlong_carries C'' j' hj' h')
  rw [hd] at hc
  exact (isCompatibleAtFaces_pairMorphism_iff hΘ Φ j' hj'.2 (pullAlong hΘ Φ j' hj' C''.datum)
    C''.datum rfl rfl (value_pullAlong_cellOf hΘ Φ j' hj' C''.datum h') _).mp hc

/-- **Functoriality of the map along morphisms of pairs**, part (2) (blueprint
`lem:pair-cylinder-map-functor` (2)). Let `j : (Z, A) → (Z', A')` and `j' : (Z', A') → (Z'', A'')`
be morphisms of pairs under `B`, and `C`, `C'`, `C''` cylinders of the three pairs relative to `Φ`
such that `d_{C'}` is compatible at the cells `j(z_a)` (`h`) and `d_{C''}` at the cells `j'(z'_{a'})`
(`h'`), with their faces. Then `j' ∘ j` is a morphism of pairs under `B`
(`ComplexPair.IsMorphismUnder.comp`), `d_{C''}` is compatible at the cells `j'(j(z_a))`
(`PairCylinder.isCompatibleAtFaces_comp`), and `(j' ∘ j)_♯ = j'_♯ ∘ j_♯`. By
`lem:pair-cylinder-map-lift` (b) for the lift `j'_♯` of `j'^* d_{C''}`, `j'_♯ ∘ j_♯` is the lift of
`j^*(j'^* d_{C''})`, which is `(j' ∘ j)^* d_{C''}`: the bottoms and the tops by associativity, the
components by `lem:pair-datum-along` (a) for `j'`. -/
theorem PairCylinder.mapAlong_comp {P P' P'' : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P)
    (C' : PairCylinder hΘ Φ P') (C'' : PairCylinder hΘ Φ P'')
    (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (j' : (modelCat E.ext).Hom P'.cx.model P''.cx.model)
    (hj : P.IsMorphismUnder P' j) (hj' : P'.IsMorphismUnder P'' j')
    (h : ∀ (a : P.cx.pres.Idx), ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ C'.datum (j.app _ (P.cx.pres.cellOf a).2))
    (h' : ∀ (a : P'.cx.pres.Idx), ¬ P'.sub a →
      IsCompatibleAtFaces hΘ Φ C''.datum (j'.app _ (P'.cx.pres.cellOf a).2)) :
    C.mapAlong C'' ((modelCat E.ext).comp j' j) (hj.comp hj')
        (PairCylinder.isCompatibleAtFaces_comp C' C'' j j' hj' h' h)
      = (modelCat E.ext).comp (C'.mapAlong C'' j' hj' h') (C.mapAlong C' j hj h) := by
  refine Eq.trans ?_ (C.lift_comp_mapAlong C' j hj h (pullAlong hΘ Φ j' hj' C''.datum)
    (isCompatible_pullAlong hΘ Φ j' hj' C''.datum h')).symm
  -- The two pulled-back data are equal.
  have hdat : pullAlong hΘ Φ ((modelCat E.ext).comp j' j) (hj.comp hj') C''.datum
      = pullAlong hΘ Φ j hj (pullAlong hΘ Φ j' hj' C''.datum) := by
    refine PairCylDatum.ext ((modelCat E.ext).assoc _ _ _).symm ((modelCat E.ext).assoc _ _ _).symm
      (fun a ha => ?_)
    show (value hΘ Φ C''.datum (j'.app _ (j.app _ (P.cx.pres.cellOf a).2))).getD _
      = (value hΘ Φ (pullAlong hΘ Φ j' hj' C''.datum) (j.app _ (P.cx.pres.cellOf a).2)).getD _
    rw [value_pullAlong hΘ Φ j' hj' C''.datum h' (j.app _ (P.cx.pres.cellOf a).2)]
    rfl
  -- Lifts of equal data are equal.
  have key : ∀ (d₁ d₂ : PairCylDatum P C''.cx.model) (h₁ : IsCompatible hΘ Φ d₁)
      (h₂ : IsCompatible hΘ Φ d₂), d₁ = d₂ → C.lift d₁ h₁ = C.lift d₂ h₂ := by
    intro d₁ d₂ h₁ h₂ e
    subst e
    rfl
  exact key _ _ _ _ hdat

end HomotopyHypothesis.Globular.FillerSet
