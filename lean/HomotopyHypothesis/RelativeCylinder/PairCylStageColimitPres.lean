import HomotopyHypothesis.RelativeCylinder.PairCylStageColimitUniv
import HomotopyHypothesis.Models.FlattenCells
import HomotopyHypothesis.Models.Main

/-!
# The presentation of the colimit of a chain of cylinder stages

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, `B` a model of `E` and `(Z, A)` a pair over
`E` relative to `B`, with base map `i_Z : B → Z` and attached cells `z_a`. For `i ≥ 0` let
`G_i = A ∪ {a : step(a) < i}` and let `N_i` be the set of the indices `a ∉ A` of step `i`. Let
`(C_i, ι_i, d_i, m_i)` be a chain of cylinder stages of `(Z, A)` relative to `Φ` (`PairCylStageChain`,
`def:cylinder-stage-chain`): stages `(C_i, ι_i, d_i)`, a presentation `R_B` of `ι_0 ∘ i_Z : B → C_0`
attaching exactly the cells `ι_0(z_a)`, and steps `m_i : C_i → C_{i+1}` with presentations `R_i`
attaching exactly the cells `f'₁(z_a)` and `x'_a`, `a ∈ N_i`, of `d_{i+1} = (f'₀, f'₁, x')`. This
file proves blueprint `lem:cylinder-of-stages` (`PairCylStageChain.nonempty_pairCylinder`): `(Z, A)`
has a cylinder relative to `Φ`.

Part (a) of the lemma (the presentation, `PairCylStageChain.exists_colimPres`). Let `λ_B : B → C_ω`,
`λ_i : C_i → C_ω` be a colimit cocone of the chain `B → C_0 → C_1 → ⋯` (PairCylStageColimit.lean)
and `D` the datum on `C_ω`. The presentations `R_B, R_0, R_1, …` of the steps of the chain
(`PairCylStageChain.pres`) compose to a presentation of `λ_B` (`thm:flatten`), whose cells are
labelled bijectively by the cells of all the `R`. The cells of `R_B` are labelled by the indices of
`Z` (`PairCylStageChain.baseLabel`), those of `R_i` by the two copies of `N_i`
(`PairCylStageChain.extLabel`), and both are read as cells of a cylinder datum for `(Z, A)`
(`PairCell.bot`, `PairStageCell.toPairCell`): this is a bijection (`PairCylStageChain.cellLabel`,
`cellLabel_injective`, `cellLabel_surjective`) onto the cells `β(z_a)`, `θ(z_a)` and `ν_a` of `D`
(`rem:pair-cylinder-cells`). It sends each attached cell to the corresponding cell of `D`
(`PairCylStageChain.cellOf_cellLabel`): the bottom of `D` is `λ_0 ∘ ι_0`, and
`D|_{G_i} = (λ_i)_* d_i` (`PairCylStageChain.cellOf_stageCell`). Then `C_ω`, as a complex relative
to `B` with base map `λ_B = β ∘ i_Z` and this presentation, with the datum `D`, is a cylinder of
`(Z, A)`. The colimit cocone is obtained by `thm:model-chain-objectwise` (1)
(`exists_chain_colimit`).

The declarations other than `PairCylStageChain.nonempty_pairCylinder` have no blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'` and `g.app _ y` is
`g(y)`. A presentation `R : RelCellComplex f` (`def:rel-cell-complex`) has the index set `R.Idx`
(`def:presentation-index`) and the attached cells `R.cellOf r` with their dimensions;
`R.AttachesExactly c (fun _ _ => True)` says that `R` attaches exactly the cells of the family `c`
(`def:attaches-exactly`). A cylinder datum `d` has the family of cells `d.cellOf` indexed by
`PairCell`. `exists_flatten_option` is `thm:flatten`, and a cylinder of a pair is
`PairCylinder hΘ Φ P` (`def:pair-cylinder`). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-! ### Cells of the stages read as cells of the pair -/

/-- The cells of the sub-pair on `G_i` read as cells of the pair: for a pair `(Z, A)` and `i ≥ 0`,
the member of `PairCell P` of the same kind at the index `k_{G_i}(t)` of `Z` for a member at an
index `t` of `Z_{G_i}`, so that `bot t`, `top t`, `comp t` go to `bot a`, `top a`, `comp a` with
`a = k_{G_i}(t)`. An index `t` lies outside `A|_{G_i}` exactly when `k_{G_i}(t) ∉ A`. -/
def PairCylStageChain.stageCell (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) :
    PairCell (stagePair hΘ P i) → PairCell P
  | .bot t => PairCell.bot ⟨t.1, t.2.val⟩
  | .top t ht => PairCell.top ⟨t.1, t.2.val⟩ ht
  | .comp t ht => PairCell.comp ⟨t.1, t.2.val⟩ ht

/-- Cells of different steps are distinct: for a pair `(Z, A)`, `m, m' ≥ 0`, a cell `c` of step `m`
and a cell `c'` of step `m'` naming the same member of `PairCell P`, `m = m'`, both being the step
of the common index. -/
theorem PairCylStageChain.step_eq_of_toPairCell_eq {P : ComplexPair E.ext B} {m m' : Nat}
    (c : PairStageCell P m) (c' : PairStageCell P m') (h : c.toPairCell = c'.toPairCell) :
    m = m' := by
  have hidx : ∀ (a : PairStepIdx P m) (a' : PairStepIdx P m'), a.val = a'.val → m = m' :=
    fun a a' ha => Eq.trans a.property.left.symm
      (Eq.trans (congrArg (fun x : P.cx.pres.Idx => x.1) ha) a'.property.left)
  cases c with
  | top a =>
    cases c' with
    | top a' => exact hidx a a' (PairCell.top.inj h)
    | comp a' => cases h
  | comp a =>
    cases c' with
    | top a' => cases h
    | comp a' => exact hidx a a' (PairCell.comp.inj h)

variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B}

/-! ### The presentation of the colimit -/

/-- The presentations of the steps of the chain: for a chain of cylinder stages `(C_i, ι_i, d_i, m_i)` of
`(Z, A)`, the presentation `R_B` of `ι_0 ∘ i_Z : B → C_0` (the field `base`) at step `0`, and the
presentation `R_n` of the step `m_n : C_n → C_{n+1}` (the field `pres` of `step n`) at step
`n + 1`. -/
noncomputable def PairCylStageChain.pres (Ch : PairCylStageChain hΘ Φ P) : (n : Nat) → RelCellComplex (Ch.chain.step n)
  | 0 => Ch.base
  | n + 1 => (Ch.step n).pres

/-- The labels of the cells of the first stage: for a chain of cylinder stages `(C_i, ι_i, d_i, m_i)` of
`(Z, A)`, the bijection from the indices of the presentation `R_B` of `B → C_0` onto the indices of
`Z` that matches each attached cell with the cell `ι_0(z_a)` it is, picked by the axiom of choice
from the field `base_attaches`. -/
noncomputable def PairCylStageChain.baseLabel (Ch : PairCylStageChain hΘ Φ P) :
    Ch.base.Idx → P.cx.pres.Idx :=
  Classical.choose Ch.base_attaches

/-- The labels of the cells of a step: for a chain of cylinder stages `(C_i, ι_i, d_i, m_i)` of `(Z, A)` and
`n ≥ 0`, the bijection from the indices of the presentation `R_n` of `m_n` onto the cells of step
`n` that matches each attached cell with the cell `f'₁(z_a)` or `x'_a` of `d_{n+1}` it is, picked
by the axiom of choice from the field `attaches` of `step n`. -/
noncomputable def PairCylStageChain.extLabel (Ch : PairCylStageChain hΘ Φ P) (n : Nat) :
    (Ch.step n).pres.Idx → PairStageCell P n :=
  Classical.choose (Ch.step n).attaches

/-- The labels of the cells of the flattened presentation: for a chain of cylinder stages `(C_i, d_i, m_i)`
of `(Z, A)`, the map from the indices `(n, q)` of the presentations of the steps of the chain to
`PairCell P`: the member `bot a` for the label `a` of `q` for `n = 0`, and the label of `q` in step
`n - 1` read in `(Z, A)` for `n ≥ 1`. -/
noncomputable def PairCylStageChain.cellLabel (Ch : PairCylStageChain hΘ Φ P) :
    (Σ n : Nat, (Ch.pres n).Idx) → PairCell P
  | ⟨0, q⟩ => PairCell.bot (Ch.baseLabel q)
  | ⟨n + 1, q⟩ => (Ch.extLabel n q).toPairCell

section Colimit

variable (Ch : PairCylStageChain hΘ Φ P)

/-- The labels of the cells of the flattened presentation are distinct: for a chain of cylinder stages of
`(Z, A)`, the map `PairCylStageChain.cellLabel` is injective. Labels of the first stage are members
`bot a`, those of a step `m` are members `top a` and `comp a` at an index of step `m`, and each
stage labels injectively. -/
theorem PairCylStageChain.cellLabel_injective : Function.Injective Ch.cellLabel := by
  intro x y h
  cases x with
  | mk n q =>
    cases y with
    | mk n' q' =>
      cases n with
      | zero =>
        cases n' with
        | zero =>
          have hl : Ch.baseLabel q = Ch.baseLabel q' := PairCell.bot.inj h
          have hq : q = q' := (Classical.choose_spec Ch.base_attaches).1 hl
          subst hq
          rfl
        | succ m' =>
          have h' : PairCell.bot (Ch.baseLabel q) = (Ch.extLabel m' q').toPairCell := h
          generalize Ch.extLabel m' q' = c at h'
          cases c with
          | top a => cases h'
          | comp a => cases h'
      | succ m =>
        cases n' with
        | zero =>
          have h' : (Ch.extLabel m q).toPairCell = PairCell.bot (Ch.baseLabel q') := h
          generalize Ch.extLabel m q = c at h'
          cases c with
          | top a => cases h'
          | comp a => cases h'
        | succ m' =>
          have hm : m = m' := PairCylStageChain.step_eq_of_toPairCell_eq _ _ h
          subst hm
          have hl : Ch.extLabel m q = Ch.extLabel m q' := PairStageCell.toPairCell_injective h
          have hq : q = q' := (Classical.choose_spec (Ch.step m).attaches).1 hl
          subst hq
          rfl

/-- Every cell of a cylinder datum for `(Z, A)` is a label: for a chain of cylinder stages of `(Z, A)`, the
map `PairCylStageChain.cellLabel` is surjective. A member `bot a` is a label of the first stage;
the members `top a` and `comp a`, at an index `a ∉ A`, are labels of step `step(a)`. -/
theorem PairCylStageChain.cellLabel_surjective : Function.Surjective Ch.cellLabel := by
  intro c
  cases c with
  | bot a =>
    refine Exists.elim ((Classical.choose_spec Ch.base_attaches).2.1 a)
      (fun q hq => ⟨⟨0, q⟩, ?_⟩)
    exact congrArg PairCell.bot hq
  | top a ha =>
    refine Exists.elim ((Classical.choose_spec (Ch.step a.1).attaches).2.1
      (PairStageCell.top ⟨a, rfl, ha⟩)) (fun q hq => ⟨⟨a.1 + 1, q⟩, ?_⟩)
    exact congrArg PairStageCell.toPairCell hq
  | comp a ha =>
    refine Exists.elim ((Classical.choose_spec (Ch.step a.1).attaches).2.1
      (PairStageCell.comp ⟨a, rfl, ha⟩)) (fun q hq => ⟨⟨a.1 + 1, q⟩, ?_⟩)
    exact congrArg PairStageCell.toPairCell hq

variable {Cω : Mod E.ext} {leg : (n : Nat) → (modelCat E.ext).Hom (Ch.chain.obj n) Cω}

/-- The cells of a stage, carried to the colimit, are cells of the datum on the colimit: for a chain
of stages `(C_i, d_i, m_i)` of `(Z, A)`, morphisms `λ_i = leg (i + 1) : C_i → C_ω` satisfying the
cocone equations of the chain, `i ≥ 0` and a member `s` of `PairCell` of the sub-pair on `G_i`, the
cell of the datum `D` on `C_ω` named by `s` read in `(Z, A)` is `λ_i` of the cell of `d_i` named by
`s`, of the same dimension. This is `D|_{G_i} = (λ_i)_* d_i` read at `s`. -/
theorem PairCylStageChain.cellOf_stageCell
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) (i : Nat)
    (s : PairCell (stagePair hΘ P i)) :
    (Ch.colimDatum hleg).cellOf (PairCylStageChain.stageCell hΘ P i s)
      = ⟨((Ch.stage i).datum.cellOf s).1, (leg (i + 1)).app _ ((Ch.stage i).datum.cellOf s).2⟩ := by
  have h : ((Ch.colimDatum hleg).restrict (E.isCellular hΘ) (stageSet P i)
        (isClosedSet_stageSet P i)).cellOf s
      = ((Ch.stage i).datum.map (leg (i + 1))).cellOf s :=
    congrArg (fun d => PairCylDatum.cellOf d s) (Ch.restrict_colimDatum hleg i)
  cases s with
  | bot t =>
    cases t with
    | mk n x => exact h
  | top t ht =>
    cases t with
    | mk n x => exact h
  | comp t ht =>
    cases t with
    | mk n x => exact h

/-- The cells of a step, carried to the colimit, are cells of the datum on the colimit: for a chain
of stages `(C_i, d_i, m_i)` of `(Z, A)`, morphisms `λ_i = leg (i + 1) : C_i → C_ω` satisfying the
cocone equations of the chain, `n ≥ 0` and a cell `c` of step `n`, the cell of the datum `D`
on `C_ω` named by `c` is `λ_{n+1}` of the cell of `d_{n+1}` named by `c`, of the same dimension. -/
theorem PairCylStageChain.cellOf_toPairCell
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) (n : Nat)
    (c : PairStageCell P n) :
    (Ch.colimDatum hleg).cellOf c.toPairCell
      = ⟨(PairStageCell.cellIn hΘ (Ch.stage (n + 1)).datum c).1,
          (leg (n + 1 + 1)).app _ (PairStageCell.cellIn hΘ (Ch.stage (n + 1)).datum c).2⟩ := by
  cases c with
  | top a =>
    exact Ch.cellOf_stageCell hleg (n + 1)
      (PairCell.top (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
  | comp a =>
    exact Ch.cellOf_stageCell hleg (n + 1)
      (PairCell.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)

/-- The flattened presentation attaches the cells of the datum on the colimit: for a chain of cylinder stages
`(C_i, d_i, m_i)` of `(Z, A)`, morphisms `λ_B = leg 0`, `λ_i = leg (i + 1)` satisfying the cocone
equations of the chain, and an index `(n, q)` of the presentation of step `n` of the chain, the
cell of the datum `D` on `C_ω` labelled by `(n, q)` is the attached cell of `q`, carried to `C_ω` by
the leg at `n + 1`, of the same dimension. -/
theorem PairCylStageChain.cellOf_cellLabel
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n)
    (x : Σ n : Nat, (Ch.pres n).Idx) :
    (Ch.colimDatum hleg).cellOf (Ch.cellLabel x)
      = ⟨((Ch.pres x.1).cellOf x.2).1, (leg (x.1 + 1)).app _ ((Ch.pres x.1).cellOf x.2).2⟩ := by
  cases x with
  | mk n q =>
    cases n with
    | zero =>
      -- The bottom of `D` is `λ_0 ∘ ι_0`, and `R_B` attaches `ι_0(z_a)` at the label `a`.
      have hq : (⟨(P.cx.pres.cellOf (Ch.baseLabel q)).1,
            (Ch.stage 0).incl.app _ (P.cx.pres.cellOf (Ch.baseLabel q)).2⟩
            : Σ k : Nat, (Ch.stage 0).model.val.Cell k) = Ch.base.cellOf q :=
        ((Classical.choose_spec Ch.base_attaches).2.2 q).1
      exact congrArg (fun X : Σ k : Nat, (Ch.stage 0).model.val.Cell k =>
          (⟨X.1, (leg 1).app _ X.2⟩ : Σ k : Nat, Cω.val.Cell k)) hq
    | succ m =>
      have hq : PairStageCell.cellIn hΘ (Ch.stage (m + 1)).datum (Ch.extLabel m q)
          = (Ch.step m).pres.cellOf q :=
        ((Classical.choose_spec (Ch.step m).attaches).2.2 q).1
      exact Eq.trans (Ch.cellOf_toPairCell hleg m (Ch.extLabel m q))
        (congrArg (fun X : Σ k : Nat, (Ch.stage (m + 1)).model.val.Cell k =>
          (⟨X.1, (leg (m + 1 + 1)).app _ X.2⟩ : Σ k : Nat, Cω.val.Cell k)) hq)

/-- **The presentation of the colimit** (blueprint `lem:cylinder-of-stages` (a)). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over
`E` relative to `B`, `(C_i, d_i, m_i)` a chain of cylinder stages of `(Z, A)` relative to `Φ`, and
`λ_B : B → C_ω`, `λ_i : C_i → C_ω` a colimit cocone of the chain `B → C_0 → C_1 → ⋯` (`hcol`). Then
the leg `λ_B` has a presentation as a relative cell complex that attaches exactly the cells of the
datum `D` on `C_ω`: `β(z_a)` for the indices `a` of `Z`, and `θ(z_a)` and `ν_a` for the indices
`a ∉ A`. -/
theorem PairCylStageChain.exists_colimPres
    (hcol : IsChainColimit (C := modelCat E.ext) Ch.chain.obj Ch.chain.step leg) :
    ∃ R : RelCellComplex (leg 0),
      R.AttachesExactly (Ch.colimDatum hcol.leg_step).cellOf (fun _ _ => True) := by
  refine Exists.elim (exists_flatten_option Ch.chain.obj Ch.chain.step leg hcol Ch.pres
    (fun _ _ => none)) (fun R hR => Exists.elim hR (fun e he => ?_))
  refine ⟨R, fun r => Ch.cellLabel (e r), fun r r' h => ?_, fun c => ?_, fun r => ⟨?_, trivial⟩⟩
  · exact he.1 (Ch.cellLabel_injective h)
  · refine Exists.elim (Ch.cellLabel_surjective c) (fun x hx => ?_)
    refine Exists.elim (he.2.1 x) (fun r hr => ⟨r, ?_⟩)
    exact Eq.trans (congrArg Ch.cellLabel hr) hx
  · exact Eq.trans (Ch.cellOf_cellLabel hcol.leg_step (e r)) (he.2.2 r).1.symm

end Colimit

/-- **The cylinder of a chain of cylinder stages** (blueprint `lem:cylinder-of-stages` (b)). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over
`E` relative to `B`, `Ch` a chain of cylinder stages of `(Z, A)` relative to `Φ`, and
`λ_B : B → C_ω`, `λ_i : C_i → C_ω` a colimit cocone of the chain `B → C_0 → C_1 → ⋯` (`hcol`). The
cylinder of `(Z, A)` whose model is `C_ω`, with base map `λ_B`, a presentation of `λ_B` that
attaches exactly the cells of the datum `D` (picked by the axiom of choice among those of part (a)),
and the datum `D` of `def:cylinder-stage-colimit-datum`: conditions (o), (i), (ii) and (iii) of
`def:pair-cylinder` are `leg_zero_eq`, parts (b) and (c) of `lem:cylinder-stage-colimit-universal`,
and part (a). -/
noncomputable def PairCylStageChain.colimCylinder (Ch : PairCylStageChain hΘ Φ P) {Cω : Mod E.ext}
    {leg : (n : Nat) → (modelCat E.ext).Hom (Ch.chain.obj n) Cω}
    (hcol : IsChainColimit (C := modelCat E.ext) Ch.chain.obj Ch.chain.step leg) :
    PairCylinder hΘ Φ P :=
  PairCylinder.mk ⟨Cω, leg 0, Classical.choose (Ch.exists_colimPres hcol)⟩
    (Ch.colimDatum hcol.leg_step) (Ch.leg_zero_eq hcol.leg_step)
    (Ch.isCompatible_colimDatum hcol.leg_step) (Ch.universal_colimDatum hcol)
    (Classical.choose_spec (Ch.exists_colimPres hcol))

/-- **The colimit of the cylinder stages** (blueprint `lem:cylinder-of-stages`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, and `(Z, A)` a pair over `E`
relative to `B`. Suppose given a chain of cylinder stages `Ch` for `(Z, A)` relative to `Φ`
(`def:cylinder-stage-chain`). Then `(Z, A)` has a cylinder relative to `Φ`: the colimit `C_ω` of the
chain `B → C_0 → C_1 → ⋯`, obtained by `thm:model-chain-objectwise` (1), with the datum `D`
(`PairCylStageChain.colimCylinder`). -/
theorem PairCylStageChain.nonempty_pairCylinder (Ch : PairCylStageChain hΘ Φ P) :
    Nonempty (PairCylinder hΘ Φ P) :=
  Exists.elim (exists_chain_colimit Ch.chain).1 (fun _ hB => Exists.elim hB (fun γ hγ =>
    ⟨Ch.colimCylinder ((isChainColimit_iff γ).mp hγ)⟩))

end HomotopyHypothesis.Globular.FillerSet
