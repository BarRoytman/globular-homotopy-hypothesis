import HomotopyHypothesis.RelativeCylinder.PairStageCells

/-!
# Cylinder stages of a pair

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B`. For `i ≥ 0` let `G_i = A ∪ {a : step(a) < i}`, `j_{G_i} : Z_{G_i} → Z` the inclusion of the
sub-pair on `G_i`, and `N_i` the set of the indices `a ∉ A` of step `i`. This file, in the
subsection "Existence" of `sec:relcylinders-paircylinders`, defines the objects the construction of
the cylinder of `(Z, A)` passes through.

A *cylinder stage at `i`* (`PairCylStage`, blueprint `def:cylinder-stage`) is a model `C` with a
morphism of models `ι : Z → C` and a cylinder datum `d` for the sub-pair on `G_i` in `C`, with bottom
`ι ∘ j_{G_i}` and compatible relative to `Φ`, such that for every model `Y`, every morphism of models
`f₀ : Z → Y` and every compatible datum `e` for the sub-pair on `G_i` in `Y` with bottom
`f₀ ∘ j_{G_i}`, exactly one morphism of models `g : C → Y` satisfies `g ∘ ι = f₀` and carries `d` to
`e`. The bottom of a cylinder stage is all of `Z`; its top and its components are those of the
sub-pair on `G_i`. The first cylinder stage is `Z` itself, with `ι = id` and the datum
`(j_{G_0}, j_{G_0}, ∅)` (`PairCylStage.zero`, blueprint `def:cylinder-stage-zero`). The cells that a
step from a cylinder stage at `i` to one at `i + 1` attaches are indexed by two copies of `N_i`
(`PairStageCell`, blueprint `def:cylinder-stage-cells` (1)); in a datum
`d' = (ι' ∘ j_{G_{i+1}}, θ', x')` for the sub-pair on `G_{i+1}` they are the cells `θ'(z_a)` and
`x'_{t_a}` (`PairStageCell.cellIn`, `def:cylinder-stage-cells` (2)). The steps themselves and the
chains of cylinder stages are defined in PairCylStageStepDef.lean, after the sources of step `i`
(PairCylStageSources.lean) along which a step attaches.

The section "Images and carrying" proves two facts about cylinder data of pairs used by the
construction: images compose (`PairCylDatum.map_map`), and restriction to a sub-pair commutes with
images (`PairCylDatum.restrict_map`); that carrying composes (`PairCylDatum.Carries.comp`) is in
PairCylinder.lean. They, `PairCylStage.lift`, `lift_spec`, `lift_unique` and
`PairStageCell.toPairCell` with its injectivity have no blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. A cylinder datum
`d : PairCylDatum P Y` (`def:pair-cylinder-datum`) has bottom `d.bot`, top `d.top` and components
`d.comp a ha`; `d.map g` is its image `g_* d`, and `d.Carries d' g` says that `g` carries `d` to
`d'`. The type `PairCell P` indexes the cells `f₀(z_a)` (`bot a`), `f₁(z_a)` and `x_a` (`top a ha`
and `comp a ha`, for `a ∉ A`) of a datum, and `d.cellOf` gives them with their dimensions
(`def:pair-datum-cells`). `IsCompatible hΘ Φ d` says that `d` is compatible relative to `Φ`
(`def:pair-compatible`). `RelCellComplex m` is a presentation of `m` (`def:rel-cell-complex`) and
`R.AttachesExactly c (fun _ _ => True)` says that `R` attaches exactly the cells of the family `c`
(`def:attaches-exactly`). From PairCylinderStages.lean, PairStageIncl.lean and PairStageCells.lean:
`stageSet P i` is `G_i`, `stagePair hΘ P i` the sub-pair on `G_i`, `P.subPairIncl _ (stageSet P i) _`
its inclusion `j_{G_i}`, `stagePairIdxOf hΘ P a h` an index `a ∈ G_i` read in `Z_{G_i}`,
`d.stageRestrict hΘ` the restriction `d|_{G_i}` of a datum for the sub-pair on `G_{i+1}`, and
`PairStepIdx P i` the set `N_i`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-! ### Images and carrying -/

/-- Images compose: for a cylinder datum `d` for a pair `(Z, A)` over a globular extension `D`
relative to a model `B` of `D` in a model `Y` and morphisms of models `g : Y → Y'` and
`g' : Y' → Y''`, `g'_*(g_* d) = (g' ∘ g)_* d`. It holds by definition. -/
theorem _root_.HomotopyHypothesis.Model.PairCylDatum.map_map {D : GlobularExtension}
    {B : Mod D} {P : ComplexPair D B} {Y Y' Y'' : Mod D} (d : PairCylDatum P Y)
    (g : (modelCat D).Hom Y Y') (g' : (modelCat D).Hom Y' Y'') :
    (d.map g).map g' = d.map ((modelCat D).comp g' g) :=
  rfl

/-- Restriction to a sub-pair commutes with images: for a cellular globular extension `D`, a pair
`(Z, A)` over `D` relative to a model `B` of `D`, a closed set `G` of indices of `Z`, a cylinder
datum `d` for `(Z, A)` in a model `Y` and a morphism of models `g : Y → Y'`,
`g_*(d|_G) = (g_* d)|_G`. It holds by definition. -/
theorem _root_.HomotopyHypothesis.Model.PairCylDatum.restrict_map {D : GlobularExtension}
    (hD : IsCellular D) {B : Mod D} {P : ComplexPair D B} {Y Y' : Mod D} (d : PairCylDatum P Y)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) (g : (modelCat D).Hom Y Y') :
    (d.restrict hD G hG).map g = (d.map g).restrict hD G hG :=
  rfl

/-! ### Stages -/

/-- **Cylinder stages** (blueprint `def:cylinder-stage`). Let `Θ` be a globular completion, `E` a
presented extension over `Θ` with composition operations `O` on its globular extension, `Φ` a filler
set on `E` for `O`, `(Z, A)` a pair over `E` relative to a model `B`, and `i ≥ 0`. A cylinder stage
at `i` of the cylinder of `(Z, A)` relative to `Φ` is a model
`C` (the field `model`), a morphism of models `ι : Z → C` (the field `incl`) and a cylinder datum `d`
for the sub-pair on `G_i` in `C` (the field `datum`) with bottom `ι ∘ j_{G_i}` (the field `bot_eq`),
compatible relative to `Φ` (the field `compatible`), such that for every model `Y`, every morphism
of models `f₀ : Z → Y` and every cylinder datum `e` for the sub-pair on `G_i` in `Y` with bottom
`f₀ ∘ j_{G_i}` that is compatible relative to `Φ`, exactly one morphism of models `g : C → Y`
satisfies `g ∘ ι = f₀` and carries `d` to `e` (the field `universal`). -/
structure PairCylStage (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (P : ComplexPair E.ext B)
    (i : Nat) : Type 1 where
  model : Mod E.ext
  incl : (modelCat E.ext).Hom P.cx.model model
  datum : PairCylDatum (stagePair hΘ P i) model
  bot_eq : datum.bot = (modelCat E.ext).comp incl
    (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))
  compatible : IsCompatible hΘ Φ datum
  universal : ∀ (Y : Mod E.ext) (f₀ : (modelCat E.ext).Hom P.cx.model Y)
      (e : PairCylDatum (stagePair hΘ P i) Y),
      e.bot = (modelCat E.ext).comp f₀
        (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) →
      IsCompatible hΘ Φ e →
    ∃ g : (modelCat E.ext).Hom model Y, ((modelCat E.ext).comp g incl = f₀ ∧ datum.Carries e g) ∧
      ∀ g' : (modelCat E.ext).Hom model Y,
        ((modelCat E.ext).comp g' incl = f₀ ∧ datum.Carries e g') → g' = g

variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-- The lift out of a cylinder stage: for a cylinder stage `(C, ι, d)` at `i`, a morphism of models `f₀ : Z → Y` and a
compatible datum `e` for the sub-pair on `G_i` in `Y` with bottom `f₀ ∘ j_{G_i}`, the morphism of
models `g : C → Y` with `g ∘ ι = f₀` that carries `d` to `e`, picked by the axiom of choice from the
field `universal`. -/
noncomputable def PairCylStage.lift (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext}
    (f₀ : (modelCat E.ext).Hom P.cx.model Y) (e : PairCylDatum (stagePair hΘ P i) Y)
    (he : e.bot = (modelCat E.ext).comp f₀
      (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)))
    (hc : IsCompatible hΘ Φ e) : (modelCat E.ext).Hom U.model Y :=
  Classical.choose (U.universal Y f₀ e he hc)

/-- The lift out of a cylinder stage satisfies `g ∘ ι = f₀` and carries the datum of the stage to `e`. -/
theorem PairCylStage.lift_spec (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext}
    (f₀ : (modelCat E.ext).Hom P.cx.model Y) (e : PairCylDatum (stagePair hΘ P i) Y)
    (he : e.bot = (modelCat E.ext).comp f₀
      (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)))
    (hc : IsCompatible hΘ Φ e) :
    (modelCat E.ext).comp (U.lift f₀ e he hc) U.incl = f₀ ∧ U.datum.Carries e (U.lift f₀ e he hc) :=
  (Classical.choose_spec (U.universal Y f₀ e he hc)).1

/-- The lift out of a cylinder stage is the only morphism with these two properties. -/
theorem PairCylStage.lift_unique (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext}
    (f₀ : (modelCat E.ext).Hom P.cx.model Y) (e : PairCylDatum (stagePair hΘ P i) Y)
    (he : e.bot = (modelCat E.ext).comp f₀
      (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)))
    (hc : IsCompatible hΘ Φ e) (g : (modelCat E.ext).Hom U.model Y)
    (hg : (modelCat E.ext).comp g U.incl = f₀ ∧ U.datum.Carries e g) :
    g = U.lift f₀ e he hc :=
  (Classical.choose_spec (U.universal Y f₀ e he hc)).2 g hg

/-! ### The first stage -/

variable (hΘ) (P) in
/-- The datum `(j_{G_0}, j_{G_0}, ∅)` for the sub-pair on `G_0` in `Z`. It has no components because
every index lies in `A|_{G_0}` (`stagePair_zero_sub`); the component function is defined by that
contradiction. -/
noncomputable def stageZeroDatumIn : PairCylDatum (stagePair hΘ P 0) P.cx.model where
  bot := P.subPairIncl (E.isCellular hΘ) (stageSet P 0) (isClosedSet_stageSet P 0)
  top := P.subPairIncl (E.isCellular hΘ) (stageSet P 0) (isClosedSet_stageSet P 0)
  comp a ha := absurd (stagePair_zero_sub hΘ P a) ha
  agree_base := rfl
  agree _ _ := rfl

variable (hΘ) (Φ) (P) in
/-- **The first cylinder stage** (blueprint `def:cylinder-stage-zero`). Let `Θ` be a globular completion, `E`
a presented extension over `Θ` with composition operations `O`, `Φ` a filler set on `E` for `O`, and
`(Z, A)` a pair over `E` relative to a model `B`. Then `Z` with `ι = id` and the datum
`(j_{G_0}, j_{G_0}, ∅)` is a cylinder stage at `0`. Compatibility holds vacuously, since no index lies
outside `A|_{G_0}`. For `f₀` and `e = (f₀ ∘ j_{G_0}, f₁, ∅)`, the bottom and the top of `e` are equal
(`stagePair_zero_bot_eq_top`), so `f₀` carries the datum to `e`, and it is the only morphism `g`
with `g ∘ id = f₀`. -/
noncomputable def PairCylStage.zero : PairCylStage hΘ Φ P 0 where
  model := P.cx.model
  incl := (modelCat E.ext).id P.cx.model
  datum := stageZeroDatumIn hΘ P
  bot_eq := ((modelCat E.ext).id_comp _).symm
  compatible := fun a ha => absurd (stagePair_zero_sub hΘ P a) ha
  universal := by
    intro Y f₀ e he _
    have hbt : e.bot = e.top := stagePair_zero_bot_eq_top hΘ P e
    refine ⟨f₀, ⟨(modelCat E.ext).comp_id f₀, he.symm, Eq.trans he.symm hbt,
      fun a ha => absurd (stagePair_zero_sub hΘ P a) ha⟩, fun g' hg' => ?_⟩
    exact Eq.trans ((modelCat E.ext).comp_id g').symm hg'.1

/-! ### The cells of a step -/

/-- **The cylinder indices of step `i`** (blueprint `def:cylinder-stage-cells` (1)): the cells
attached by a step from a cylinder stage at `i` to one at `i + 1` are indexed by two copies of
`N_i`, one member `top a` and one member `comp a` for each new index `a ∈ N_i`, standing for `θ'(z_a)` and `x'_a`. -/
inductive PairStageCell (P : ComplexPair E.ext B) (i : Nat) : Type where
  | top (a : PairStepIdx P i) : PairStageCell P i
  | comp (a : PairStepIdx P i) : PairStageCell P i

/-- The member of `PairCell P` that a cell of step `i` names: `top a` and `comp a` go to the members
of the same kind at the index `a` of `Z`, which lies outside `A`. -/
def PairStageCell.toPairCell {P : ComplexPair E.ext B} {i : Nat} : PairStageCell P i → PairCell P
  | .top a => PairCell.top a.val a.property.right
  | .comp a => PairCell.comp a.val a.property.right

/-- Distinct cells of step `i` name distinct members of `PairCell P`. -/
theorem PairStageCell.toPairCell_injective {P : ComplexPair E.ext B} {i : Nat} :
    Function.Injective (PairStageCell.toPairCell (P := P) (i := i)) := by
  intro c c' h
  cases c with
  | top a =>
    cases c' with
    | top a' => exact congrArg PairStageCell.top (Subtype.ext (PairCell.top.inj h))
    | comp a' => cases h
  | comp a =>
    cases c' with
    | top a' => cases h
    | comp a' => exact congrArg PairStageCell.comp (Subtype.ext (PairCell.comp.inj h))

/-- **The cells of step `i`** (blueprint `def:cylinder-stage-cells` (2)): for a cylinder datum
`d' = (f'₀, f'₁, x')` for the sub-pair on `G_{i+1}` in a model `Y`, the cells `f'₁(z_a)` and
`x'_{t_a}` with their dimensions, for `a ∈ N_i`, `z_a` and the index `t_a` read in the stage at
`i + 1`; they are members of the family of cells of `d'` (`PairCylDatum.cellOf`). -/
noncomputable def PairStageCell.cellIn (hΘ : IsCompletion Θ) {P : ComplexPair E.ext B} {i : Nat}
    {Y : Mod E.ext} (d : PairCylDatum (stagePair hΘ P (i + 1)) Y) :
    PairStageCell P i → Σ k : Nat, Y.val.Cell k
  | .top a => d.cellOf
      (PairCell.top (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
  | .comp a => d.cellOf
      (PairCell.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)

end HomotopyHypothesis.Globular.FillerSet
