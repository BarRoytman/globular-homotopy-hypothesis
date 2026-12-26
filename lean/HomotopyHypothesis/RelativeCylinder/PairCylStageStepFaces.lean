import HomotopyHypothesis.RelativeCylinder.PairCylStageStepCells

/-!
# Consecutive cylinder stages: compatibility at the faces of the new cells

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a consistent filler set on `E` for `O`, and `(Z, A)` a pair over `E`
relative to a model `B` such that `Φ` is defined at the faces of `(Z, A)`. For `i ≥ 0` let `G_i`,
`N_i` and `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` be as in PairCylStageStepCells.lean, and let
`(C, ι, d_C)` be a cylinder stage at `i` (`def:cylinder-stage`).

Let `a ∈ N_i`. Every proper face of `z_a` is `j_{i,i+1}(y)` for a cell `y` of `Z_{G_i}`, and `d_C`
is compatible at `y` and its faces (`PairCylStage.isCompatibleAtFaces_face_new`): when `y` lies
outside the subcomplex, the value of `d_C` at `y` is defined by `thm:values-defined` (a), through
`isSome_value_subPair_of_definedAtFaces`, and then `thm:values-defined` (b) gives the compatibility.
So every datum `D` on the sub-pair on `G_{i+1}` that restricts to an image `g_* d_C` is compatible
at the proper faces of `z_a` (`isCompatibleAt_face_new_of_carries`). The sources of step `i`
(`PairCylStageSources.lean`) and the compatibility of the datum of the next cylinder stage
(`PairCylStageStep.lean`) use these two lemmas. No declaration of this file has a blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. For a cylinder datum `d` for a
pair `(Z', A')`, `d.IsCompatibleAt O V y hy` (`def:family-compatible-at`) says that the partial
family `V` is defined at the cell `y` outside `Z'_{A'}` and that `V(y)` runs from the conjugate of
`f₀(y)` by the extension of `V` by identity cells to `f₁(y)`; `value hΘ Φ d` is the family of the
values (`def:pair-values` (1)). `IsCompatibleAtFaces hΘ Φ d z` says that `d` is compatible at `z`
and its faces (`def:pair-compatible`). The cell `cellFace _ hm ε z` is the face of `z` in dimension
`m` with label `ε`. `IsConsistent hΘ Φ` (`def:consistent-filler-set`) and `DefinedAtFaces hΘ Φ P`
(`def:defined-at-faces`) are the hypotheses on `Φ`.-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-! ### Compatibility at the faces of the new cells -/

/-- Let `Φ` be consistent and defined at the faces of `(Z, A)`, `(C, ι, d_C)` a cylinder stage at `i`,
`a ∈ N_i`, `m` less than the dimension of `z_a` and
`ε` a face label. Then the face of `z_a` (read in `Z_{G_{i+1}}`) in dimension `m` with label `ε` is
`j_{i,i+1}(y)` for a cell `y` of `Z_{G_i}` at which, with its faces, `d_C` is compatible relative to
`Φ`. -/
theorem PairCylStage.isCompatibleAtFaces_face_new (hΦ : IsConsistent hΘ Φ)
    (h : DefinedAtFaces hΘ Φ P) (U : PairCylStage hΘ Φ P i) (a : PairStepIdx P i)
    {m : Nat} (hm : m < (P.cx.pres.cellOf a.val).1) (ε : Globe.Face) :
    ∃ y : (stagePair hΘ P i).cx.model.val.Cell m,
      (stagePairIncl hΘ P i).app _ y = cellFace _ hm ε (newStageCell hΘ P a) ∧
        IsCompatibleAtFaces hΘ Φ U.datum y := by
  -- Step 1: the face of `z_a` lies in `Z_{G_i}` (`mem_stageSet_cellFace_pairStepIdx`).
  refine ⟨P.cx.pres.submodelOnCellMk (stageSet P i)
    (cellFace P.cx.model.val hm ε (P.cx.pres.cellOf a.val).2)
    (mem_stageSet_cellFace_pairStepIdx P a hm ε), rfl, ?_⟩
  cases Classical.em ((stagePair hΘ P i).Mem (P.cx.pres.submodelOnCellMk (stageSet P i)
      (cellFace P.cx.model.val hm ε (P.cx.pres.cellOf a.val).2)
      (mem_stageSet_cellFace_pairStepIdx P a hm ε))) with
  | inl hmem =>
    -- Step 2: in the subcomplex, with all its faces, there is nothing to prove.
    exact ⟨fun hz => absurd hmem hz, fun _ _ _ hy =>
      absurd (((stagePair hΘ P i).cx.pres.submodelOn (stagePair hΘ P i).sub).restrict_mem _ hmem)
        hy⟩
  | inr hout =>
    -- Step 3: outside it, the value of `d_C` is defined (`thm:values-defined` (a), with the
    -- hypothesis that `Φ` is defined at the faces of `(Z, A)`), so `d_C` is compatible there and at
    -- its faces (`thm:values-defined` (b)).
    exact isCompatibleAtFaces_of_isSome hΘ Φ hΦ U.datum U.compatible _
      (isSome_value_subPair_of_definedAtFaces hΘ Φ hΦ h (sub_stageSet P i) U.datum U.compatible
        a.val a.property.right hm ε _ rfl hout)

/-- Let `Φ` be consistent and defined at the faces of `(Z, A)`, `(C, ι, d_C)` a cylinder stage at `i`,
`D` a cylinder datum for the sub-pair on `G_{i+1}`
in a model `Y`, and `g : C → Y` a morphism of models that carries `d_C` to `D|_{G_i}`. Then the
values of `D` relative to `Φ` are compatible with `D` at every proper face of `z_a`, `a ∈ N_i`, that
lies outside the subcomplex. -/
theorem PairCylStage.isCompatibleAt_face_new_of_carries (hΦ : IsConsistent hΘ Φ)
    (h : DefinedAtFaces hΘ Φ P) (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext}
    (D : PairCylDatum (stagePair hΘ P (i + 1)) Y) (g : (modelCat E.ext).Hom U.model Y)
    (hg : U.datum.Carries (D.stageRestrict hΘ) g) (a : PairStepIdx P i) {m : Nat}
    (hm : m < (P.cx.pres.cellOf a.val).1) (ε : Globe.Face)
    (hy : ¬ (stagePair hΘ P (i + 1)).Mem (cellFace _ hm ε (newStageCell hΘ P a))) :
    D.IsCompatibleAt O (value hΘ Φ D) (cellFace _ hm ε (newStageCell hΘ P a)) hy := by
  refine Exists.elim (U.isCompatibleAtFaces_face_new hΦ h a hm ε) (fun y hy' => ?_)
  have hc : IsCompatibleAtFaces hΘ Φ D ((stagePairIncl hΘ P i).app _ y) :=
    U.isCompatibleAtFaces_stagePairIncl_of_carries D g hg y hy'.2
  have hn : ¬ (stagePair hΘ P (i + 1)).Mem ((stagePairIncl hΘ P i).app _ y) := fun hm' =>
    hy (Eq.subst (motive := fun z => (stagePair hΘ P (i + 1)).Mem z) hy'.1 hm')
  exact PairCylDatum.isCompatibleAt_of_eq O D (value hΘ Φ D) hy'.1.symm hy hn (hc.1 hn)

end HomotopyHypothesis.Globular.FillerSet
