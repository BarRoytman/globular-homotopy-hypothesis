import HomotopyHypothesis.RelativeCylinder.PairCylStageStepUniv

/-!
# The chain of cylinder stages of a pair

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a consistent filler set on `E` for `O`, and `(Z, A)` a pair over `E`
relative to a model `B` such that `Φ` is defined at the faces of `(Z, A)`. For `i ≥ 0` let
`G_i = A ∪ {a | step(a) < i}`, the closed set of indices of the presentation of `Z` of
`lem:pair-stage-closed`. This file builds, by recursion on `i`, a chain of cylinder stages for
`(Z, A)` relative to `Φ` (`nonempty_pairCylStageChain`, `def:cylinder-stage-chain`): a cylinder stage
`(C_i, ι_i, d_i)` at every `i`, a presentation of `ι_0 ∘ i_Z : B → C_0` attaching exactly the cells
`ι_0(z_a)`, and a step from each cylinder stage to the next. This is the induction in the proof of the "if" half of
`thm:pair-cylinder-exists` (in the subsection "Existence" of the section
`sec:relcylinders-paircylinders`); the colimit of the chain, `lem:cylinder-of-stages`, is
`PairCylStageChain.nonempty_pairCylinder` in `PairCylStageColimitPres.lean`, and the theorem itself is
in `PairCylinderExists.lean`.

The first cylinder stage is `Z` with `ι_0 = id` (`PairCylStage.zero`, `def:cylinder-stage-zero`);
the presentation of `Z` relative to `B` presents `ι_0 ∘ i_Z = i_Z` and attaches exactly the cells
`z_a`. Each further cylinder stage, with the step leading to it, is given by
`lem:cylinder-stage-step` (`PairCylStage.exists_next`). The axiom of choice picks one next cylinder
stage for each cylinder stage, and recursion on `i` assembles the chain.

The main declarations are `stageChainOf`, the chain itself, and `nonempty_pairCylStageChain`; they
have no blueprint node of their own. The chain is a definition so that its first cylinder stage is
`Z` by definition, which the bottom of a cylinder as a relative `J_σ`-cell complex uses
(`GlobeCylinders/BottomComplex.lean`).

## Background

`hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A pair over `E`
relative to `B`, `P : ComplexPair E.ext B` (`def:complex-pair`), is a complex `Z` relative to `B`
(`P.cx`, with base map `P.cx.base : B → Z` and presentation `P.cx.pres` of it) together with a
closed set `A` of indices of that presentation (the predicate `P.sub`). A filler set `Φ` on `E` for
`O` (`FillerSet E O`, `def:filler-set`) is consistent (`IsConsistent hΘ Φ`,
`def:consistent-filler-set`), and it is defined at the faces of `(Z, A)` (`DefinedAtFaces hΘ Φ P`,
`def:defined-at-faces`). In `PairCylStage.lean` and `PairCylStageStepDef.lean`: a cylinder stage
`PairCylStage hΘ Φ P i` (`def:cylinder-stage`), a step `U.Step U'` (`def:cylinder-stage-step`) and a
chain of cylinder stages `PairCylStageChain hΘ Φ P` with the fields `stage`, `base`, `base_attaches`
and `step`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-- The next cylinder stage and a step to it, for a cylinder stage `U` at `i`, picked by the axiom of choice among
those that `lem:cylinder-stage-step` provides. -/
noncomputable def PairCylStage.next {hΘ : IsCompletion Θ} {Φ : FillerSet E O}
    (hΦ : IsConsistent hΘ Φ) {P : ComplexPair E.ext B} (h : DefinedAtFaces hΘ Φ P) {i : Nat}
    (U : PairCylStage hΘ Φ P i) : Σ U' : PairCylStage hΘ Φ P (i + 1), U.Step U' :=
  ⟨Classical.choose (PairCylStage.exists_next (i := i) hΦ h U),
    Classical.choice (Classical.choose_spec (PairCylStage.exists_next (i := i) hΦ h U))⟩

/-- The cylinder stages of the chosen chain, by recursion on `i`: `Z` (`def:cylinder-stage-zero`),
then the next cylinder stage of each (`PairCylStage.next`). The cylinder stage at `0` is
`PairCylStage.zero` by definition. -/
noncomputable def stageOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (P : ComplexPair E.ext B) (h : DefinedAtFaces hΘ Φ P) : (i : Nat) → PairCylStage hΘ Φ P i :=
  fun i => Nat.rec (motive := fun i => PairCylStage hΘ Φ P i) (PairCylStage.zero hΘ Φ P)
    (fun _ U => (U.next hΦ h).1) i

/-- **The chain of cylinder stages of a pair.** Let `Θ` be a globular completion, `E` a presented extension
over `Θ` with composition operations `O` on its globular extension, `Φ` a consistent filler set on
`E` for `O`, and `(Z, A)` a pair over `E` relative to a model `B` such that `Φ` is defined at the
faces of `(Z, A)`. The chain of cylinder stages for `(Z, A)` relative to `Φ` with the cylinder
stages `stageOf`:
`C_0 = Z` with `ι_0 = id`, the presentation of `Z` relative to `B` as the presentation of
`ι_0 ∘ i_Z = i_Z`, which attaches exactly the cells `z_a = ι_0(z_a)`, and the chosen steps. -/
noncomputable def stageChainOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (P : ComplexPair E.ext B) (h : DefinedAtFaces hΘ Φ P) : PairCylStageChain hΘ Φ P where
  stage := stageOf hΘ Φ hΦ P h
  base := P.cx.pres
  base_attaches := ⟨fun a => a, fun _ _ h' => h', fun a => ⟨a, rfl⟩, fun _ => ⟨rfl, trivial⟩⟩
  step i := (stageOf hΘ Φ hΦ P h i).next hΦ h |>.2

/-- **A chain of cylinder stages exists.** Under the hypotheses of `stageChainOf`, there is a chain
of cylinder stages for `(Z, A)` relative to `Φ`: cylinder stages `(C_i, ι_i, d_i)`, `i ≥ 0`, with
`C_0 = Z` and `ι_0 = id`, a presentation of `ι_0 ∘ i_Z : B → C_0` attaching exactly the cells
`ι_0(z_a)`, and a step from each cylinder stage to the next. -/
theorem nonempty_pairCylStageChain (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (P : ComplexPair E.ext B) (h : DefinedAtFaces hΘ Φ P) :
    Nonempty (PairCylStageChain hΘ Φ P) :=
  ⟨stageChainOf hΘ Φ hΦ P h⟩

end HomotopyHypothesis.Globular.FillerSet
