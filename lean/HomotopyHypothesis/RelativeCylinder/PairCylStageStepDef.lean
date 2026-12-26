import HomotopyHypothesis.RelativeCylinder.PairCylStageSources
import HomotopyHypothesis.RelativeCylinder.TwoStepComplex

/-!
# Steps between cylinder stages, and chains of cylinder stages

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B` with attached cells `z_a`. For `i ≥ 0` let `G_i = A ∪ {a : step(a) < i}` and let `N_i` be
the set of the indices `a ∉ A` of step `i`. This file, in the subsection "Existence" of
`sec:relcylinders-paircylinders`, defines the steps between cylinder stages
(`PairCylStage.Step`, blueprint `def:cylinder-stage-step`) with their cell data
(`PairCylStage.topCells`, `PairCylStage.midCells`, `def:cylinder-stage-step-cells`), proves that the morphism of a step has a
presentation as a relative cell complex that attaches exactly the cells of step `i`
(`PairCylStage.Step.exists_pres`, `lem:cylinder-stage-step-presentation`), and defines chains of
cylinder stages (`PairCylStageChain`, `def:cylinder-stage-chain`); the chain of models of a chain of
cylinder stages (`PairCylStageChain.chain`) is in PairCylStageColimit.lean.

Let `(C, ι, d)` be a cylinder stage at `i` and `(C', ι', d')`, with `d' = (f'₀, f'₁, x')`, one at
`i + 1`. A step from the first to the second is a morphism `α₁ : C → C₁` that attaches cells `q_a`,
`a ∈ N_i`, to `C` along the boundaries of the sources `w_a` of step `i` (`PairCylStage.topCells`),
and a morphism `α₂ : C₁ → C'` that attaches the components `x'_{t_a}` of `d'` at the new indices to
`C₁` along the pairs `(α₁(w_a), q_a)` (`PairCylStage.midCells`), such that the composite
`m = α₂ ∘ α₁` (`PairCylStage.Step.mor`) satisfies `m ∘ ι = ι'` and carries `d` to `d'|_{G_i}`. The
two attachments compose: their one-step presentations give a presentation of `m`
(`exists_relCellComplex_twoStep`, a case of `thm:flatten`), whose attached cells are `α₂(q_a)` and
`x'_{t_a}`; and `α₂(q_a)` is the target of `x'_{t_a}`, which is `f'₁(z_a)` because `d'` is
compatible at `z_a` (`PairCylDatum.tgt_comp_new`).

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. Cell data `K` on a model
(`CellData`, `def:cell-data`) give indices `K.Index`, dimensions `K.dim` and boundary data `K.bdry`;
`IsAttachment j K c` (`def:is-attachment`) says that `j` attaches the cells `c` along `K`, and
`h.oneStep` is its one-step presentation (`def:one-step-presentation`). `RelCellComplex m` is a
presentation of `m` (`def:rel-cell-complex`) and `R.AttachesExactly c (fun _ _ => True)` says that
`R` attaches exactly the cells of the family `c` (`def:attaches-exactly`). From
`PairCylStage.lean`: `PairCylStage hΘ Φ P i` is a cylinder stage, `PairStageCell P i` indexes the
cells `f'₁(z_a)` and `x'_{t_a}` of step `i`, and `PairStageCell.cellIn` gives them in a model. From
`PairCylStageSources.lean`: `U.source a` is the source `w_a`. `stagePairIdxOf hΘ P a h` is the index
`t_a` of `a` read in `Z_{G_{i+1}}`, and `newStageCell hΘ P a` is `z_a` read there.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-! ### The new components of a compatible datum -/

/-- Let `D` be a cylinder datum for the sub-pair on `G_{i+1}` in a model `Y`, compatible relative to
`Φ`, and `a ∈ N_i`. Then the component of `D` at `t_a` runs from the conjugate of `D.bot(z_a)` along
`z_a` by the values of `D` to `D.top(z_a)`: its value at `z_a` is this component
(`lem:pair-values-unfold` (b)), and `D` is compatible at `z_a`. -/
theorem PairCylDatum.src_tgt_comp_new {Y : Mod E.ext} (D : PairCylDatum (stagePair hΘ P (i + 1)) Y)
    (hD : IsCompatible hΘ Φ D) (a : PairStepIdx P i) :
    Y.val.src (D.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
        = conjByValues hΘ Φ D (Nat.le_refl _) (newStageCell hΘ P a)
            (D.bot.app _ (newStageCell hΘ P a)) _ (Nat.le_refl _) ∧
      Y.val.tgt (D.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
        = D.top.app _ (newStageCell hΘ P a) := by
  have hval : value hΘ Φ D (newStageCell hΘ P a)
      = some (D.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right) :=
    value_cellOf hΘ Φ _ (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right
  have hz : ¬ (stagePair hΘ P (i + 1)).Mem (newStageCell hΘ P a) := fun hm =>
    Option.some_ne_none _ (Eq.trans hval.symm (value_of_mem hΘ Φ D hm))
  refine Exists.elim ((hD (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a))
    a.property.right).1 hz) (fun v hv => ?_)
  have hv' : v = D.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right :=
    Option.some.inj (Eq.trans hv.1.symm hval)
  have hget : (value hΘ Φ D (newStageCell hΘ P a)).getD
      (O.identity Y (D.bot.app _ (newStageCell hΘ P a))) = v :=
    congrArg (fun t => Option.getD t _) hv.1
  refine ⟨?_, ?_⟩
  · rw [← hv']
    exact Eq.trans (congrArg Y.val.src hget).symm hv.2.1
  · rw [← hv']
    exact Eq.trans (congrArg Y.val.tgt hget).symm hv.2.2

/-! ### Steps between cylinder stages -/

/-- **The boundaries of the sources of step `i`** (blueprint `def:cylinder-stage-step-cells` (1)):
for a cylinder stage `(C, ι, d)` at `i`, the cell data on `C` with the set `N_i`, the dimension of `z_a` and the boundary `∂w_a` of the
source `w_a` (`def:cylinder-stage-sources`) at `a ∈ N_i`. -/
noncomputable def PairCylStage.topCells (U : PairCylStage hΘ Φ P i) : CellData U.model.val where
  Index := PairStepIdx P i
  dim a := (P.cx.pres.cellOf a.val).1
  bdry a := U.model.val.bdryOf _ (U.source a)

/-- For a cylinder stage `(C, ι, d)` at `i`, a morphism of models `α₁ : C → C₁` that attaches cells
`q_a` along `topCells`, and `a ∈ N_i`, the cells `α₁(w_a)` and `q_a` are parallel, since
`∂q_a = α₁(∂w_a)`. -/
theorem PairCylStage.parallel_source_topCell (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext}
    {α₁ : (modelCat E.ext).Hom U.model C₁} {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
    (h₁ : IsAttachment α₁ U.topCells q) (a : PairStepIdx P i) :
    C₁.val.Parallel (P.cx.pres.cellOf a.val).1 (α₁.app _ (U.source a)) (q a) := by
  refine Presheaf.parallel_of_bdryOf_eq _ _ _ ?_
  refine Eq.trans (Presheaf.bdryOf_map α₁ _ (U.source a)).symm ?_
  exact (h₁.bdry_cell a).symm

/-- **The pairs of the sources and the top cells** (blueprint `def:cylinder-stage-step-cells` (2)):
for a cylinder stage `(C, ι, d)` at `i` and a morphism of models `α₁ : C → C₁` that attaches cells `q_a` along `topCells`, the cell data
on `C₁` with the set `N_i`, the dimension of `z_a` plus one, and the parallel pair `(α₁(w_a), q_a)`
at `a ∈ N_i`. -/
noncomputable def PairCylStage.midCells (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext}
    {α₁ : (modelCat E.ext).Hom U.model C₁} {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
    (h₁ : IsAttachment α₁ U.topCells q) : CellData C₁.val where
  Index := PairStepIdx P i
  dim a := (P.cx.pres.cellOf a.val).1 + 1
  bdry a := (⟨α₁.app _ (U.source a), q a, U.parallel_source_topCell h₁ a⟩ :
    C₁.val.PairOf (P.cx.pres.cellOf a.val).1)

/-- **Steps between cylinder stages** (blueprint `def:cylinder-stage-step`). Let `(C, ι, d)` be a
cylinder stage at `i` (`U`) and `(C', ι', d')` one at `i + 1` (`U'`), with `d' = (f'₀, f'₁, x')`. A
step from the first to the second consists of a model `C₁` (the field `mid`), a morphism of models
`α₁ : C → C₁` (the field `first`) that attaches cells `q_a` (the field `topCell`) to `C` along the
boundaries of the sources `w_a` of step `i` (the field `first_attaches`), and a morphism of models
`α₂ : C₁ → C'` (the field `second`) that attaches the components `x'_{t_a}`, `a ∈ N_i`, to `C₁`
along the pairs `(α₁(w_a), q_a)` (the field `second_attaches`), such that `m = α₂ ∘ α₁` satisfies
`m ∘ ι = ι'` (the field `incl_comp`) and carries `d` to `d'|_{G_i}` (the field `carries`). -/
structure PairCylStage.Step (U : PairCylStage hΘ Φ P i) (U' : PairCylStage hΘ Φ P (i + 1)) :
    Type 1 where
  mid : Mod E.ext
  first : (modelCat E.ext).Hom U.model mid
  topCell : (a : U.topCells.Index) → mid.val.Cell (U.topCells.dim a)
  first_attaches : IsAttachment first U.topCells topCell
  second : (modelCat E.ext).Hom mid U'.model
  second_attaches : IsAttachment second (U.midCells first_attaches) (fun a =>
    U'.datum.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
  incl_comp : (modelCat E.ext).comp ((modelCat E.ext).comp second first) U.incl = U'.incl
  carries : U.datum.Carries (U'.datum.stageRestrict hΘ) ((modelCat E.ext).comp second first)

/-- The morphism of a step `(α₁, α₂)` from a cylinder stage at `i` to one at `i + 1`: the composite
`m = α₂ ∘ α₁` (blueprint `def:cylinder-stage-step`). -/
def PairCylStage.Step.mor {U : PairCylStage hΘ Φ P i} {U' : PairCylStage hΘ Φ P (i + 1)}
    (S : U.Step U') : (modelCat E.ext).Hom U.model U'.model :=
  (modelCat E.ext).comp S.second S.first

/-! ### The presentation of a step -/

/-- The labels of the attached cells of the one-step presentations of the two attachments of a step:
the cell attached by `α₁` for `a ∈ N_i` is labelled `top a`, and the cell attached by `α₂` for `a`
is labelled `comp a`; the one-step presentations have no index at later steps. -/
def PairCylStage.Step.presLabel {U : PairCylStage hΘ Φ P i} {U' : PairCylStage hΘ Φ P (i + 1)}
    (S : U.Step U') :
    Sum S.first_attaches.oneStep.Idx S.second_attaches.oneStep.Idx → PairStageCell P i
  | Sum.inl ⟨0, a⟩ => PairStageCell.top a
  | Sum.inl ⟨_ + 1, x⟩ => Empty.elim x
  | Sum.inr ⟨0, a⟩ => PairStageCell.comp a
  | Sum.inr ⟨_ + 1, x⟩ => Empty.elim x

/-- The inverse of `presLabel`: `top a` goes to the index of `a` at step `0` of the one-step
presentation of `α₁`, and `comp a` to the index of `a` at step `0` of that of `α₂`. -/
def PairCylStage.Step.presIdx {U : PairCylStage hΘ Φ P i} {U' : PairCylStage hΘ Φ P (i + 1)}
    (S : U.Step U') :
    PairStageCell P i → Sum S.first_attaches.oneStep.Idx S.second_attaches.oneStep.Idx
  | PairStageCell.top a => Sum.inl ⟨0, a⟩
  | PairStageCell.comp a => Sum.inr ⟨0, a⟩

/-- **The presentation of a step** (blueprint `lem:cylinder-stage-step-presentation`). Let `(C, ι, d)`
be a cylinder stage at `i`, `(C', ι', d')` one at `i + 1`, with `d' = (f'₀, f'₁, x')`, and
`(α₁, α₂)` a step from the first to the second. Then `m = α₂ ∘ α₁` has a presentation as a relative
cell complex that attaches exactly, with every stage clause true, the cells of step `i` of `d'`:
`f'₁(z_a)` and `x'_{t_a}` for `a ∈ N_i` (`def:cylinder-stage-cells`). The one-step presentations of
`α₁` and `α₂` composed (`exists_relCellComplex_twoStep`) attach `α₂(q_a)` and `x'_{t_a}`, and
`α₂(q_a)` is the target of `x'_{t_a}`, which is `f'₁(z_a)` because `d'` is compatible. -/
theorem PairCylStage.Step.exists_pres {U : PairCylStage hΘ Φ P i}
    {U' : PairCylStage hΘ Φ P (i + 1)} (S : U.Step U') :
    ∃ R : RelCellComplex S.mor,
      R.AttachesExactly (PairStageCell.cellIn hΘ U'.datum) (fun _ _ => True) := by
  -- Step 1: the labels are a bijection, `presIdx` being inverse to `presLabel`.
  have hleft : ∀ s, S.presIdx (S.presLabel s) = s := by
    intro s
    cases s with
    | inl q =>
      cases q with
      | mk n x =>
        cases n with
        | zero => rfl
        | succ n => exact Empty.elim x
    | inr q =>
      cases q with
      | mk n x =>
        cases n with
        | zero => rfl
        | succ n => exact Empty.elim x
  have hright : ∀ c, S.presLabel (S.presIdx c) = c := by
    intro c
    cases c with
    | top a => rfl
    | comp a => rfl
  -- Step 2: the cell of a label is the attached cell of the index: `f'₁(z_a) = α₂(q_a)`, the target
  -- of `x'_{t_a}`, and `x'_{t_a}`.
  have hcell : ∀ s, PairStageCell.cellIn hΘ U'.datum (S.presLabel s)
      = twoStepCell S.first_attaches.oneStep S.second_attaches.oneStep s := by
    intro s
    cases s with
    | inl q =>
      cases q with
      | mk n x =>
        cases n with
        | zero =>
          have ht : U'.datum.top.app _ (newStageCell hΘ P x) = S.second.app _ (S.topCell x) :=
            Eq.trans (PairCylDatum.src_tgt_comp_new U'.datum U'.compatible x).2.symm
              (congrArg Presheaf.PairOf.tgt (S.second_attaches.bdry_cell x))
          exact congrArg (fun y => (⟨_, y⟩ : Σ k : Nat, U'.model.val.Cell k)) ht
        | succ n => exact Empty.elim x
    | inr q =>
      cases q with
      | mk n x =>
        cases n with
        | zero => rfl
        | succ n => exact Empty.elim x
  -- Step 3: the composite presentation (`thm:flatten`), relabelled.
  refine Exists.elim (exists_relCellComplex_twoStep S.first_attaches.oneStep
    S.second_attaches.oneStep) (fun R hR => ?_)
  refine Exists.elim hR (fun e he => ⟨R, fun r => S.presLabel (e r), ?_, ?_, ?_⟩)
  · intro r r' hr
    refine he.1 ?_
    exact Eq.trans (hleft (e r)).symm (Eq.trans (congrArg S.presIdx hr) (hleft (e r')))
  · intro c
    refine Exists.elim (he.2.1 (S.presIdx c)) (fun r hr => ⟨r, ?_⟩)
    exact Eq.trans (congrArg S.presLabel hr) (hright c)
  · intro r
    exact ⟨Eq.trans (hcell (e r)) (he.2.2 r).symm, trivial⟩

/-- The presentation of the morphism of a step, picked by the axiom of choice among those of
`lem:cylinder-stage-step-presentation`. -/
noncomputable def PairCylStage.Step.pres {U : PairCylStage hΘ Φ P i}
    {U' : PairCylStage hΘ Φ P (i + 1)} (S : U.Step U') : RelCellComplex S.mor :=
  Classical.choose S.exists_pres

/-- The chosen presentation of the morphism of a step attaches exactly the cells of step `i`. -/
theorem PairCylStage.Step.attaches {U : PairCylStage hΘ Φ P i}
    {U' : PairCylStage hΘ Φ P (i + 1)} (S : U.Step U') :
    S.pres.AttachesExactly (PairStageCell.cellIn hΘ U'.datum) (fun _ _ => True) :=
  Classical.choose_spec S.exists_pres

/-! ### Chains of cylinder stages -/

variable (hΘ) (Φ) (P) in
/-- **A chain of cylinder stages** for a pair `(Z, A)` relative to `Φ` (blueprint
`def:cylinder-stage-chain`): a cylinder stage `(C_i, ι_i, d_i)` at every `i ≥ 0` (the field
`stage`), a presentation of the morphism `ι_0 ∘ i_Z : B → C_0` as a relative cell complex that
attaches exactly the cells `ι_0(z_a)`, one for every index `a` of `Z` (the fields `base` and
`base_attaches`), and a step from each cylinder stage to the next (the field `step`). -/
structure PairCylStageChain : Type 1 where
  stage : (i : Nat) → PairCylStage hΘ Φ P i
  base : RelCellComplex ((modelCat E.ext).comp (stage 0).incl P.cx.base)
  base_attaches : base.AttachesExactly
    (fun a : P.cx.pres.Idx => ⟨(P.cx.pres.cellOf a).1, (stage 0).incl.app _ (P.cx.pres.cellOf a).2⟩)
    (fun _ _ => True)
  step : (i : Nat) → (stage i).Step (stage (i + 1))

end HomotopyHypothesis.Globular.FillerSet
