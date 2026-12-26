import HomotopyHypothesis.RelativeCylinder.PairCylStage

/-!
# Consecutive cylinder stages: indices and values

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B` with attached cells `z_a`. For `i ≥ 0` let `G_i = A ∪ {a : step(a) < i}`, let `N_i` be the
set of the indices `a ∉ A` of step `i`, and let `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` be the inclusion
of consecutive stages. Let `(C, ι, d_C)`, with `d_C = (β, θ, ν)` and `β = ι ∘ j_{G_i}`, be a cylinder
stage at `i` (`def:cylinder-stage`). This file, with PairCylStageStepFaces.lean, compares a cylinder
datum for the sub-pair on `G_{i+1}` with `d_C`; the proof of `lem:cylinder-stage-step` and the
sources of step `i` (`def:cylinder-stage-sources`) use it.

An index of the presentation of `Z_{G_{i+1}}` outside `A|_{G_{i+1}}` either has step less than `i`,
and then it is an index of `Z_{G_i}` read in `Z_{G_{i+1}}`, or it is a new index `a ∈ N_i`
(`PairCylStage.step_lt_of_not_sub`, `PairCylStage.not_stageSet_of_not_lt`). The comparison is one
general lemma. Let `D` be a cylinder datum for the sub-pair on `G_{i+1}` in a model `Y`, and
`g : C → Y` a morphism of models that carries `d_C` to the restriction `D|_{G_i}`. Then the value of
`D` at `j_{i,i+1}(z)` is the value of `g_* d_C` at `z` (`value_stagePairIncl_of_carries`), and `D`
is compatible at `j_{i,i+1}(z)` and its faces when `d_C` is compatible at `z` and its faces
(`isCompatibleAtFaces_stagePairIncl_of_carries`). Both are `cor:stage-restriction` combined with
`lem:values-natural`. No declaration of this file has a blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. From PairStageIncl.lean,
PairStageCells.lean and PairCylStage.lean: `stagePair hΘ P i` is the sub-pair on `G_i`,
`stagePairIncl hΘ P i` is `j_{i,i+1}`, `stageSet P i` is `G_i`, `d.stageRestrict hΘ` is `d|_{G_i}`,
and `PairCylStage` is a cylinder stage (`def:cylinder-stage`). An index `t` of the presentation of
`Z_{G_i}` is a step `t.1` and an index `t.2.val` at that step with the proof `t.2.property` that it
lies in `G_i`. `value hΘ Φ d` is the family of the values of `d` (`def:pair-values`) and
`IsCompatibleAtFaces` the compatibility of `def:pair-compatible`.-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-! ### Indices of consecutive stages -/

/-- An index `t` of the presentation of `Z_{G_i}` outside `A|_{G_i}` has step less than `i`: it lies
in `G_i` and not in `A`. -/
theorem PairCylStage.step_lt_of_not_sub (t : (stagePair hΘ P i).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P i).sub t) : t.1 < i := by
  have hs : stageSet P i ⟨t.1, t.2.val⟩ := t.2.property
  cases hs with
  | intro b hb =>
    cases b with
    | true => exact absurd hb ht
    | false => exact hb

/-- An index `t` of the presentation of `Z_{G_{i+1}}` outside `A|_{G_{i+1}}` whose step is not less
than `i` is not in `G_i`, as an index of `Z`. -/
theorem PairCylStage.not_stageSet_of_not_lt (t : (stagePair hΘ P (i + 1)).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P (i + 1)).sub t) (hlt : ¬ t.1 < i) :
    ¬ stageSet P i ⟨t.1, t.2.val⟩ := by
  intro hs
  cases hs with
  | intro b hb =>
    cases b with
    | true => exact ht hb
    | false => exact hlt hb

/-! ### Values along the inclusion of the previous stage -/

/-- Let `(C, ι, d_C)` be a cylinder stage at `i`, `D` a cylinder datum
for the sub-pair on `G_{i+1}` in a model `Y`, and `g : C → Y` a morphism of models that carries
`d_C` to `D|_{G_i}`. Then for every cell `z` of `Z_{G_i}`, the value of `D` at `j_{i,i+1}(z)`
relative to `Φ` is the value of `g_* d_C` at `z` (defined if and only if the other is). It is
`cor:stage-restriction` (a), since `D|_{G_i} = g_* d_C` (`lem:pair-cylinder-datum` (c)). -/
theorem PairCylStage.value_stagePairIncl_of_carries (U : PairCylStage hΘ Φ P i)
    {Y : Mod E.ext} (D : PairCylDatum (stagePair hΘ P (i + 1)) Y)
    (g : (modelCat E.ext).Hom U.model Y) (hg : U.datum.Carries (D.stageRestrict hΘ) g) {k : Nat}
    (z : (stagePair hΘ P i).cx.model.val.Cell k) :
    value hΘ Φ D ((stagePairIncl hΘ P i).app _ z) = value hΘ Φ (U.datum.map g) z :=
  Eq.trans (value_stageRestrict hΘ Φ D z).symm
    (congrArg (fun d => value hΘ Φ d z) ((PairCylDatum.carries_iff_eq_map _ _ _).mp hg).symm)

/-- Let `(C, ι, d_C)` be a cylinder stage at `i`, `D` a cylinder datum
for the sub-pair on `G_{i+1}` in a model `Y`, and `g : C → Y` a morphism of models that carries
`d_C` to `D|_{G_i}`. If `d_C` is compatible relative to `Φ` at a cell `z` of `Z_{G_i}` and its
faces, then `D` is compatible at `j_{i,i+1}(z)` and its faces. It is `lem:values-natural` (b) for
`g`, followed by `cor:stage-restriction` (b). -/
theorem PairCylStage.isCompatibleAtFaces_stagePairIncl_of_carries
    (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext}
    (D : PairCylDatum (stagePair hΘ P (i + 1)) Y) (g : (modelCat E.ext).Hom U.model Y)
    (hg : U.datum.Carries (D.stageRestrict hΘ) g) {k : Nat}
    (z : (stagePair hΘ P i).cx.model.val.Cell k) (hz : IsCompatibleAtFaces hΘ Φ U.datum z) :
    IsCompatibleAtFaces hΘ Φ D ((stagePairIncl hΘ P i).app _ z) := by
  have h₁ : IsCompatibleAtFaces hΘ Φ (U.datum.map g) z := isCompatibleAtFaces_map hΘ Φ U.datum g hz
  have h₂ : IsCompatibleAtFaces hΘ Φ (D.stageRestrict hΘ) z :=
    Eq.subst (motive := fun d => IsCompatibleAtFaces hΘ Φ d z)
      ((PairCylDatum.carries_iff_eq_map _ _ _).mp hg) h₁
  exact (isCompatibleAtFaces_stageRestrict_iff hΘ Φ D z).mp h₂

end HomotopyHypothesis.Globular.FillerSet
