import HomotopyHypothesis.RelativeCylinder.PairCylStageColimitPres
import HomotopyHypothesis.RelativeCylinder.PairCylinderExists
import HomotopyHypothesis.SourceAttachments.Complexes
import HomotopyHypothesis.SourceAttachments.Existence
import HomotopyHypothesis.JSigma.Main

/-!
# The bottom of a cylinder is a relative `J_σ`-cell complex

This file formalizes the section "The bottom of a cylinder" (`sec:globecylinders-bottom`) of the
blueprint chapter "Cylinders of globes and boundaries" (`ch:globecylinders`):
`lem:cylinder-bottom-source-complex` (`PairCylinder.isSourceComplex_bot`,
`PairCylinder.isWeakEquivalence_bot`). Let `Θ` be a globular completion, `E` a presented extension
over `Θ`, `O` composition operations on its globular extension, `Φ` a consistent filler set on `E`
for `O`, and `(Z, A)` a pair over `E` relative to a model `B`. For every cylinder `C` of `(Z, A)`
relative to `Φ`, with datum `(β', θ', ν)`, the bottom `β' : Z → C` is a relative `J_σ`-cell complex;
if moreover `O` has left-inverse cells and `Φ` is defined at every marked generator, `β'` is a weak
equivalence (`thm:source-complex-weq-presented`).

The proof follows the blueprint. Step 1: `Φ` is defined at the faces of `(Z, A)`
(`thm:pair-cylinder-exists`), so the chain of cylinder stages `stageChainOf` exists, with `C_0 = Z`
and `ι_0 = id` by definition. Step 2: the step `m_i = α₂ ∘ α₁ : C_i → C_{i+1}` attaches the
components of `d_{i+1}` at the new indices along the source data of the sources `w_a` of step `i`
(`PairCylStage.sourceData`, `PairCylStage.Step.attachesAlongSources`): `α₁` attaches along the
boundaries of the sources and `α₂` along the pairs `(α₁(w_a), q_a)`, so
`lem:source-attachment-two-steps` applies. Step 3: a colimit cocone `λ_B, λ_0, λ_1, …` of the chain
`B → C_0 → C_1 → ⋯` with vertex `C_ω` and the datum `D` of `def:cylinder-stage-colimit-datum` form a
cylinder (`lem:cylinder-of-stages`, `PairCylStageChain.colimCylinder`), and the lift of the datum of
`C` out of it is an isomorphism `φ : C_ω → C` (`lem:pair-cylinder-compare`) with
`φ ∘ λ_0 = β'`. Step 4: the legs `λ_i` from stage `0` on are a colimit cocone of the chain
`C_0 → C_1 → ⋯` (`lem:chain-colimit-tail`), and so are the `φ ∘ λ_i`
(`lem:chain-colimit-unbundled-push`). The chain of the cylinder stages, the source data and these
legs form a presentation of `β'` as a relative `J_σ`-cell complex (`def:source-complex`).

`PairCylStage.sourceData` and `PairCylStage.Step.attachesAlongSources` have no blueprint node of
their own: the first is the family of the sources of step `i` (`def:cylinder-stage-sources`) read as
source data, the second is Step 2 of the proof.

## Background

`SourceData X` (`SourceAttachments/Attach.lean`, `def:source-data`) consists of a set `Index`,
dimensions `dim a` and sources `source a`, cells of `X`; `K.bdryData` and `K.pairData i₀ t ht` are
the cell data of `def:source-data-boundaries` and `def:source-data-pairs`, and
`attachesAlongSources_comp` is `lem:source-attachment-two-steps`. `IsSourceComplex f`
(`SourceAttachments/Complexes.lean`, `def:source-complex`) says that `f` has a presentation as a
relative `J_σ`-cell complex: a chain starting at the source of `f`, source data at each step along
which the step attaches cells, and a colimit cocone with leg `f` at `0`. `IsWeakEquivalence f`
(`def:weak-equivalence`) is the lifting criterion, and `IsSourceComplex.isWeakEquivalence` is
`thm:source-complex-weq-presented`. A cylinder `C : PairCylinder hΘ Φ P` (`def:pair-cylinder`) has
the datum `C.datum`, whose bottom `C.datum.bot` is `β'`. From `RelativeCylinder/PairCylStage*.lean`:
a cylinder stage `U` has the sources `U.source a`, a step `S : U.Step U'` has the attachments
`S.first_attaches` and `S.second_attaches` and the morphism `S.mor`, `stageChainOf` is the chain of
cylinder stages, `Ch.chain` its chain starting at `B`, and `Ch.colimCylinder hcol` the cylinder on
the vertex of a colimit cocone of `Ch.chain`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-- **The source data of a cylinder stage**: for a cylinder stage `(C, ι, d)` at `i`, the source
data on `C` with set `N_i`, the dimension of `z_a` and the source `w_a` (`PairCylStage.source`,
`def:cylinder-stage-sources`) at `a ∈ N_i`. -/
noncomputable def PairCylStage.sourceData (U : PairCylStage hΘ Φ P i) : SourceData U.model.val where
  Index := PairStepIdx P i
  dim a := (P.cx.pres.cellOf a.val).1
  source a := U.source a

/-- **A step attaches the middle cells along their sources** (Step 2 of the proof of
`lem:cylinder-bottom-source-complex`). Let `(C, ι, d)` be a cylinder stage at `i`, `(C', ι', d')`
one at `i + 1`, and `S = (α₁, α₂)` a step from the first to the second. Then `m = α₂ ∘ α₁` attaches
the components `x'_{t_a}`, `a ∈ N_i`, of `d'` to `C` along the source data
`PairCylStage.sourceData`: `α₁` attaches along the boundaries of the sources and `α₂` along the
pairs `(α₁(w_a), q_a)` (`def:cylinder-stage-step`), which are the cell data of
`def:source-data-boundaries` and `def:source-data-pairs` for these source data, so
`lem:source-attachment-two-steps` applies. -/
theorem PairCylStage.Step.attachesAlongSources {U : PairCylStage hΘ Φ P i}
    {U' : PairCylStage hΘ Φ P (i + 1)} (S : U.Step U') :
    AttachesAlongSources S.mor U.sourceData (fun a => U'.datum.comp
      (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right) :=
  attachesAlongSources_comp (K := U.sourceData) S.first_attaches S.second_attaches

/-- **The bottom of a cylinder is a relative `J_σ`-cell complex** (blueprint
`lem:cylinder-bottom-source-complex` (1)). Let `Θ` be a globular completion, `E` a presented
extension over `Θ` with composition operations `O` on its globular extension, `Φ` a consistent filler
set on `E` for `O` (`hΦ`), `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`, and `C` a
cylinder of `(Z, A)` relative to `Φ` with datum `(β', θ', ν)`. Then `β' : Z → C` is a relative
`J_σ`-cell complex. -/
theorem PairCylinder.isSourceComplex_bot (hΦ : IsConsistent hΘ Φ) (C : PairCylinder hΘ Φ P) :
    IsSourceComplex C.datum.bot := by
  -- Step 1: the chain of cylinder stages, with `C_0 = Z` and `ι_0 = id`.
  have h : DefinedAtFaces hΘ Φ P := definedAtFaces_of_pairCylinder hΘ Φ hΦ C
  -- Step 3: a colimit cocone of the chain starting at `B`, the cylinder on its vertex, and the
  -- comparison with `C`.
  refine Exists.elim (exists_chain_colimit (stageChainOf hΘ Φ hΦ P h).chain).1
    (fun Cω hB => Exists.elim hB (fun γ hγ => ?_))
  have hcol : IsChainColimit (C := modelCat E.ext) (stageChainOf hΘ Φ hΦ P h).chain.obj
      (stageChainOf hΘ Φ hΦ P h).chain.step γ.leg := (isChainColimit_iff γ).mp hγ
  let φ : Iso (C := modelCat E.ext) Cω C.cx.model :=
    ⟨((stageChainOf hΘ Φ hΦ P h).colimCylinder hcol).lift C.datum C.compatible,
      C.lift ((stageChainOf hΘ Φ hΦ P h).colimCylinder hcol).datum
        ((stageChainOf hΘ Φ hΦ P h).colimCylinder hcol).compatible,
      PairCylinder.lift_comp_lift _ C, PairCylinder.lift_comp_lift C _⟩
  have hφ := ((stageChainOf hΘ Φ hΦ P h).colimCylinder hcol).lift_carries C.datum C.compatible
  -- Step 4: the legs from stage `0` on, pushed along `φ`, are a colimit cocone of the stages.
  have hcolZ : IsChainColimit (C := modelCat E.ext)
      (fun i => ((stageChainOf hΘ Φ hΦ P h).stage i).model)
      (fun i => ((stageChainOf hΘ Φ hΦ P h).step i).mor)
      (fun i => (modelCat E.ext).comp φ.hom (γ.leg (i + 1))) :=
    hcol.tail.push φ
  -- The presentation, with the chain of the cylinder stages starting at `C_0 = Z`, the source data
  -- of Step 2 and the legs `φ ∘ λ_i`.
  refine ⟨{ chain := ChainFrom.ofSteps (fun i => ((stageChainOf hΘ Φ hΦ P h).stage i).model)
              (fun i => ((stageChainOf hΘ Φ hΦ P h).step i).mor)
            sources := fun n => match n with
              | 0 => ((stageChainOf hΘ Φ hΦ P h).stage 0).sourceData
              | k + 1 => ((stageChainOf hΘ Φ hΦ P h).stage (k + 1)).sourceData
            newCell := fun n => match n with
              | 0 => fun a => ((stageChainOf hΘ Φ hΦ P h).stage 1).datum.comp
                  (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right
              | k + 1 => fun a => ((stageChainOf hΘ Φ hΦ P h).stage (k + 1 + 1)).datum.comp
                  (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right
            attach := fun n => match n with
              | 0 => ((stageChainOf hΘ Φ hΦ P h).step 0).attachesAlongSources
              | k + 1 => ((stageChainOf hΘ Φ hΦ P h).step (k + 1)).attachesAlongSources
            cocone := ChainFrom.ofStepsCocone _ hcolZ.leg_step
            leg_zero := ?_
            isColimit := ChainFrom.ofStepsCocone_isColimit hcolZ }⟩
  -- The leg at `0` is `φ ∘ λ_0 = φ ∘ λ_0 ∘ ι_0 = φ ∘ D.bot = β'`.
  exact Eq.trans (congrArg ((modelCat E.ext).comp φ.hom) ((modelCat E.ext).comp_id (γ.leg 1)).symm)
    hφ.1

/-- **The bottom of a cylinder is a weak equivalence** (blueprint
`lem:cylinder-bottom-source-complex` (2)). Let `Θ` be a globular completion, `E` a presented
extension over `Θ`, `O` composition operations on its globular extension with left-inverse cells
(`hO`), `Φ` a consistent filler set on `E` for `O` (`hΦ`) that is defined at every marked generator
(`htot`), `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`, and `C` a cylinder of `(Z, A)`
relative to `Φ` with datum `(β', θ', ν)`. Then `β' : Z → C` is a weak equivalence: it is a relative
`J_σ`-cell complex (part (1)), and `thm:source-complex-weq-presented` applies. -/
theorem PairCylinder.isWeakEquivalence_bot (hO : O.HasLeftInverseCells) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (C : PairCylinder hΘ Φ P) : IsWeakEquivalence C.datum.bot :=
  (C.isSourceComplex_bot hΦ).isWeakEquivalence hΘ hO Φ hΦ htot

end HomotopyHypothesis.Globular.FillerSet
