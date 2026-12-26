import HomotopyHypothesis.GlobeCylinders.Fillers
import HomotopyHypothesis.GlobeCylinders.BottomComplex
import HomotopyHypothesis.GlobeCylinders.CollapseEquations
import HomotopyHypothesis.GlobeCylinders.BoundaryPushoutUniv
import HomotopyHypothesis.GlobeCylinders.ReversalExists
import HomotopyHypothesis.GlobeCylinders.CancellationTop
import HomotopyHypothesis.GlobeCylinders.PrescribedEnd

/-!
# Cylinders of globes and boundaries

This is the front file of the chapter "Cylinders of globes and boundaries" (blueprint chapter
`ch:globecylinders`). Through `Fillers.lean`, `BottomComplex.lean`, `CollapseEquations.lean`,
`BoundaryPushoutUniv.lean`, `ReversalExists.lean`, `CancellationTop.lean` and `PrescribedEnd.lean` it
imports the whole chapter: fillers relative to a weak equivalence (`lem:weq-relative-fillers`,
`Model.cell_of_isWeakEquivalence_of_hasCellFillers` in `Fillers.lean`), the bottom of a cylinder of a
pair as a relative `J_σ`-cell complex and a weak equivalence (`lem:cylinder-bottom-source-complex`),
the cylinders of globes and boundaries with the maps between them, the constant homotopies and the
collapse (`def:boundary-complex` to `lem:globe-collapse`), conjugation by a boundary homotopy, the
morphisms out of the cylinder of a globe, homotopy extension and the gluing of two cylinders of a
globe into the cylinder of a boundary (`lem:globe-face-labels` to `lem:sphere-cylinder-pushout`),
the reversal of boundary homotopies with the cancellation of conjugations (`def:reversal-cells` to
`lem:reversal-cancel-cell-top`), and the cylinders of models with their prescribed-end lifting
(`def:model-ball-cylinders` to `thm:coherator-prescribed-end-lifting`). The file restates
`lem:cylinder-bottom-source-complex`, `lem:weq-target-fillers` and
`thm:coherator-prescribed-end-lifting`, in the namespace `HomotopyHypothesis.GlobeCylinders`, with
the same hypotheses and conclusions as the declarations that prove them
(`Globular.FillerSet.PairCylinder.isSourceComplex_bot`,
`Globular.FillerSet.PairCylinder.isWeakEquivalence_bot`, `Model.hasCellFillers_of_isWeakEquivalence`,
`Model.hasPrescribedEndLifting_modelBallCylinders`); the blueprint `\lean{}` tags of these results
name the restatements. The cylinders of models themselves are the definition
`Model.modelBallCylinders` of `BallCylinders.lean`. No declaration of the chapter depends on `sorry`.

The sections of the chapter are formalized in the following files. "Fillers relative to a weak
equivalence" (`sec:globecylinders-fillers`) is Fillers.lean; "The bottom of a cylinder"
(`sec:globecylinders-bottom`) is BottomComplex.lean; "The cylinders of the globe and boundary complexes"
(`sec:globecylinders-cylinders`) is Complexes.lean, Cylinders.lean, GlobularCells.lean, Constant.lean,
ConstantExists.lean, Collapse.lean and CollapseEquations.lean; "Homotopy extension and gluing"
(`sec:globecylinders-extension`) is ExtensionLabels.lean, BoundaryConjugate.lean,
BoundaryConjugateFaces.lean, Extension.lean, ExtensionCompatible.lean, ExtensionMorphisms.lean,
ExtensionEquations.lean, BoundaryPushout.lean and BoundaryPushoutUniv.lean; "Reversal and
cancellation" (`sec:globecylinders-reversal`) is Reversal.lean, ReversalExists.lean,
SphereReversal.lean, Cancellation.lean and CancellationTop.lean; "The ball cylinders of models"
(`sec:globecylinders-ballcylinders`) is BallCylinders.lean, TargetFillers.lean, PrescribedEndCells.lean
and PrescribedEnd.lean.

## Background

A cylinder `C : PairCylinder hΘ Φ P` of a pair `(Z, A)` relative to a filler set `Φ`
(`RelativeCylinder/PairCylinder.lean`, `def:pair-cylinder`) has the datum `C.datum = (β', θ', ν)`;
`C.datum.bot` is `β' : Z → C`. `IsSourceComplex f` (`def:source-complex`) says that `f` is a
relative `J_σ`-cell complex, and `IsWeakEquivalence f` (`def:weak-equivalence`) that `f` satisfies the
lifting criterion. `IsConsistent hΘ Φ` (`def:consistent-filler-set`), `Φ.IsTotal`
(`def:filler-set-defined-everywhere`) and `O.HasLeftInverseCells` (`def:left-inverse-cells`) are the
hypotheses of `thm:source-complex-weq-presented`. `HasCellFillers Y` (`def:model-fillers`) says that
every parallel pair of cells of `Y` has a filler, and `HasFillers E.ext` (`def:has-fillers`) that the
globular extension has fillers. `Model.modelBallCylinders hΘ Φ hΦ htot χ hχ`
(`def:model-ball-cylinders`) are the cylinders on the ball shapes of models built from the cylinders of
globes and boundaries, for a family `χ` of constant cells (`IsConstantCells O χ`,
`def:constant-cells`), and `BallCylinders.HasPrescribedEndLifting` is `def:prescribed-end-lifting`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-- **The bottom of a cylinder is a relative `J_σ`-cell complex** (blueprint
`lem:cylinder-bottom-source-complex` (1)). Let `Θ` be a globular completion (`hΘ`), `E` a presented
extension over `Θ` with composition operations `O` on its globular extension, `Φ` a consistent filler
set on `E` for `O` (`hΦ`), `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`, and `C` a
cylinder of `(Z, A)` relative to `Φ` with datum `(β', θ', ν)`. Then `β' : Z → C` is a relative
`J_σ`-cell complex. -/
theorem isSourceComplex_pairCylinder_bot {Θ : GlobularExtension} {E : PresentedExt Θ}
    {O : CompositionOps E.ext} {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {B : Mod E.ext}
    {P : ComplexPair E.ext B} (hΦ : IsConsistent hΘ Φ) (C : PairCylinder hΘ Φ P) :
    IsSourceComplex C.datum.bot :=
  C.isSourceComplex_bot hΦ

/-- **The bottom of a cylinder is a weak equivalence** (blueprint
`lem:cylinder-bottom-source-complex` (2)). Under the hypotheses of `isSourceComplex_pairCylinder_bot`,
if moreover `O` has left-inverse cells (`hO`) and `Φ` is defined at every marked generator (`htot`),
then `β' : Z → C` is a weak equivalence. -/
theorem isWeakEquivalence_pairCylinder_bot {Θ : GlobularExtension} {E : PresentedExt Θ}
    {O : CompositionOps E.ext} {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {B : Mod E.ext}
    {P : ComplexPair E.ext B} (hO : O.HasLeftInverseCells) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (C : PairCylinder hΘ Φ P) : IsWeakEquivalence C.datum.bot :=
  C.isWeakEquivalence_bot hO hΦ htot

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Fillers in the target of a weak equivalence** (blueprint `lem:weq-target-fillers`). Let `Θ` be
a globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, such that the globular extension has fillers (`hfill`) and `O` has left-inverse
cells (`hO`), and `Φ` a consistent filler set on `E` defined at every marked generator. Let
`i : A → Y` be a weak equivalence of models of `E` such that `A` has fillers. Then `Y` has fillers. -/
theorem hasCellFillers_of_isWeakEquivalence (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) (hfill : HasFillers E.ext)
    (hO : O.HasLeftInverseCells) {A Y : Mod E.ext} {i : (modelCat E.ext).Hom A Y}
    (hi : IsWeakEquivalence i) (hA : HasCellFillers A) : HasCellFillers Y :=
  Model.hasCellFillers_of_isWeakEquivalence hΘ Φ hΦ htot hfill hO hi hA

/-- **Prescribed-end lifting for the cylinders of models** (blueprint
`thm:coherator-prescribed-end-lifting`). Let `Θ` be a globular completion, `E` a presented extension
over `Θ` with composition operations `O` on its globular extension, such that the globular
extension has fillers (`hfill`) and `O` has left-inverse cells (`hO`), `Φ` a consistent filler set
on `E` defined at every marked generator, and `χ` a family of constant cells. Then the cylinders of
models have prescribed-end lifting: for every `J_σ`-injective morphism of models `q : X → Y`, every
`n ≥ 0` and all `G : Cyl(D^n, ∅) → Y`, `K : Cyl(∂D^n, ∅) → X` and `a : D^n → X` with
`q ∘ K = G ∘ (b_n)_♯`, `q ∘ a = G ∘ θ` and `K ∘ θ_∂ = a ∘ b_n`, there is `G' : Cyl(D^n, ∅) → X` with
`q ∘ G' = G`, `G' ∘ (b_n)_♯ = K` and `G' ∘ θ = a`. -/
theorem hasPrescribedEndLifting_modelBallCylinders (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells) :
    (modelBallCylinders hΘ Φ hΦ htot χ hχ).HasPrescribedEndLifting :=
  Model.hasPrescribedEndLifting_modelBallCylinders hΘ Φ hΦ htot χ hχ hfill hO

end HomotopyHypothesis.GlobeCylinders
