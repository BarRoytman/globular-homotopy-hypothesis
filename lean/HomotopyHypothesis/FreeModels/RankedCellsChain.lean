import HomotopyHypothesis.FreeModels.RankedCellsStages
import HomotopyHypothesis.Prerequisites.ChainOfSteps

/-!
# The chain of the stages and its colimit

The chain of the stages of a system of ranked generators, its colimit in models, and the solution
in the colimit. Blueprint chapter "Free models on globular sets" (`ch:free-models`), section
"Attaching ranked generators" (`sec:ranked-cells`): Step 3 of the proof of
`thm:ranked-cells-universal`.

The stages `X^{(k)}` and the steps `i_k` form a chain of models starting at `X` (`stageChain`);
its colimit `Z` (`colimModel`, the objectwise colimit `modelChainColim`, `def:model-chain-colimit`)
has legs `λ_k : X^{(k)} → Z` and carries the base `f₀ = λ_0` (`colimBase`) and, for each generator
`h` of rank `r`, the cell `y⁰_h = λ_{r+1}(c_{r,h})` (`colimGen`). Every leg satisfies
`λ_k ∘ b_k = f₀` (`stageLeg_base`) and `λ_k(v^k_h) = y⁰_h` for `r(h) < k` (`stageLeg_val`). For a
natural system, `y⁰` is a solution at `f₀` (`isSol_colim`), by naturality along `λ_{r+1}`.

The objects of a chain starting at `X` (`ChainFrom`, `def:chain`) are given by cases on `k`
(`chainObj`: `X` at `0`, the next object at `k + 1`), so the `k`-th object of the chain is the
model of stage `k` only case by case. The chain, the legs of a cocone read on the stages
(`stageLegOf`) and the cocone built from morphisms out of the stages (`stageCocone`) are therefore
those of the chain of a sequence of objects and steps (`ChainFrom.ofSteps`,
`ChainFrom.ofStepsLeg`, `ChainFrom.ofStepsCocone`, `def:chain-of-steps`,
Prerequisites/ChainOfSteps.lean), which handle these cases.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X : Mod E}

/-- The chain `X = X^{(0)} → X^{(1)} → X^{(2)} → ⋯` of the stages, with the steps `i_k`: the
chain of the stage models and steps (`ChainFrom.ofSteps`, `def:chain-of-steps`). Its step is given
by cases on `k`, so that at `0` and at `k + 1` its source is the stage model. -/
noncomputable def RankedCells.stageChain (S : RankedCells X) : ChainFrom (modelCat E) X :=
  ChainFrom.ofSteps (fun k => (S.stage k).model) (fun k => S.stageStep k)

/-- The leg at `k` of a cocone over the chain of stages, read as a morphism out of the model
`X^{(k)}` of stage `k`, by cases on `k` (`ChainFrom.ofStepsLeg`). -/
noncomputable def RankedCells.stageLegOf (S : RankedCells X) {W : Mod E}
    (d : S.stageChain.CoconeAt W) :
    (k : Nat) → (modelCat E).Hom (S.stage k).model W :=
  ChainFrom.ofStepsLeg (obj := fun k => (S.stage k).model) (step := fun k => S.stageStep k) d

/-- The legs of a cocone, read on the stages, are compatible with the steps: the leg at `k + 1`
composed with `i_k` is the leg at `k` (`ChainFrom.ofStepsLeg_step`). -/
theorem RankedCells.stageLegOf_step (S : RankedCells X) {W : Mod E}
    (d : S.stageChain.CoconeAt W) :
    ∀ k : Nat, (modelCat E).comp (S.stageLegOf d (k + 1)) (S.stageStep k) = S.stageLegOf d k :=
  ChainFrom.ofStepsLeg_step (obj := fun k => (S.stage k).model) (step := fun k => S.stageStep k) d

/-- The cocone over the chain of stages given by morphisms `φ_k` out of the stage models with
`φ_{k+1} ∘ i_k = φ_k` (`ChainFrom.ofStepsCocone`, `def:chain-of-steps`); its legs are given by
cases on the stage. -/
noncomputable def RankedCells.stageCocone (S : RankedCells X) {W : Mod E}
    (φ : (k : Nat) → (modelCat E).Hom (S.stage k).model W)
    (hφ : ∀ k : Nat, (modelCat E).comp (φ (k + 1)) (S.stageStep k) = φ k) :
    S.stageChain.CoconeAt W :=
  ChainFrom.ofStepsCocone (obj := fun k => (S.stage k).model) (step := fun k => S.stageStep k) φ hφ

/-- The legs of `stageCocone φ`, read on the stages, are the `φ_k`. -/
theorem RankedCells.stageLegOf_stageCocone (S : RankedCells X) {W : Mod E}
    (φ : (k : Nat) → (modelCat E).Hom (S.stage k).model W)
    (hφ : ∀ k : Nat, (modelCat E).comp (φ (k + 1)) (S.stageStep k) = φ k) :
    ∀ k : Nat, S.stageLegOf (S.stageCocone φ hφ) k = φ k
  | 0 => rfl
  | _ + 1 => rfl

/-- A morphism `m` from the vertex of a cocone `d` to the vertex of a cocone `e`, compatible with
the legs, is compatible with the legs read on the stages. -/
theorem RankedCells.stageLegOf_comp (S : RankedCells X) {W V : Mod E}
    (d : S.stageChain.CoconeAt W) (e : S.stageChain.CoconeAt V) (m : (modelCat E).Hom W V)
    (hm : ∀ n : Nat, (modelCat E).comp m (d.leg n) = e.leg n) :
    ∀ k : Nat, (modelCat E).comp m (S.stageLegOf d k) = S.stageLegOf e k
  | 0 => hm 0
  | k + 1 => hm (k + 1)

/-- Two morphisms out of the vertex of a cocone over the chain of stages agree after every leg as
soon as they agree after every leg read on the stages. -/
theorem RankedCells.comp_leg_of_stageLegOf (S : RankedCells X) {W V : Mod E}
    (d : S.stageChain.CoconeAt W) (m m' : (modelCat E).Hom W V)
    (h : ∀ k : Nat, (modelCat E).comp m (S.stageLegOf d k)
      = (modelCat E).comp m' (S.stageLegOf d k)) :
    ∀ n : Nat, (modelCat E).comp m (d.leg n) = (modelCat E).comp m' (d.leg n)
  | 0 => h 0
  | n + 1 => h (n + 1)

/-- The colimit `Z` of the chain of stages in models, the objectwise colimit
(`def:model-chain-colimit`). -/
noncomputable def RankedCells.colimModel (S : RankedCells X) : Mod E :=
  modelChainColim S.stageChain

/-- The colimit cocone of the chain of stages, with vertex `Z` and legs `λ_k`. -/
noncomputable def RankedCells.colimCocone (S : RankedCells X) :
    S.stageChain.CoconeAt S.colimModel :=
  modelChainCocone S.stageChain

/-- The cocone `λ` is a colimit cocone in models (`thm:model-chain-colimit`,
`modelChainCocone_isColimit`). -/
theorem RankedCells.colimCocone_isColimit (S : RankedCells X) : S.colimCocone.IsColimit :=
  modelChainCocone_isColimit S.stageChain

/-- The leg `λ_k : X^{(k)} → Z` of the colimit, out of the model of stage `k`. -/
noncomputable def RankedCells.stageLeg (S : RankedCells X) (k : Nat) :
    (modelCat E).Hom (S.stage k).model S.colimModel :=
  S.stageLegOf S.colimCocone k

/-- The base `f₀ = λ_0 : X → Z` of the constructed solution. -/
noncomputable def RankedCells.colimBase (S : RankedCells X) :
    (modelCat E).Hom X S.colimModel :=
  S.colimCocone.leg 0

/-- The cell `y⁰_h = λ_{r+1}(c_{r,h})` of the constructed solution at a generator `h` of rank
`r`: the cell attached for `h` at the step `i_r`, read in the colimit. -/
noncomputable def RankedCells.colimGen (S : RankedCells X) (h : S.Gen) :
    S.colimModel.val.Cell (S.dim h) :=
  (S.stageLeg (S.rank h + 1)).app _
    (attachCell (S.stage (S.rank h)).model (S.stageCells (S.stage (S.rank h))) ⟨h, rfl⟩)

/-- For a generator `h` of rank `k`, `λ_{k+1}(c_{k,h}) = y⁰_h`. -/
theorem RankedCells.stageLeg_attachCell (S : RankedCells X) {k : Nat} {h : S.Gen}
    (he : S.rank h = k) :
    (S.stageLeg (k + 1)).app _ (attachCell (S.stage k).model (S.stageCells (S.stage k)) ⟨h, he⟩)
      = S.colimGen h := by
  subst he
  rfl

/-- Every leg carries the base of its stage to the base `f₀`: `λ_k ∘ b_k = f₀`, by induction on
`k`, since `λ_{k+1} ∘ i_k = λ_k`. -/
theorem RankedCells.stageLeg_base (S : RankedCells X) :
    ∀ k : Nat, (modelCat E).comp (S.stageLeg k) (S.stage k).base = S.colimBase := by
  intro k
  induction k with
  | zero => exact (modelCat E).comp_id _
  | succ k ih =>
    refine Eq.trans ((modelCat E).assoc (S.stageLeg (k + 1)) (S.stageStep k)
      (S.stage k).base).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (S.stage k).base)
      (S.stageLegOf_step S.colimCocone k)) ?_
    exact ih

/-- Every leg carries the cells of its stage to the cells `y⁰`: `λ_k(v^k_h) = y⁰_h` whenever
`r(h) < k`. By induction on `k`: a cell `v^{k+1}_h = i_k(v^k_h)` at a generator of rank less
than `k` goes to `λ_k(v^k_h)`, and a cell `v^{k+1}_h = c_{k,h}` at a generator of rank `k` goes to
`y⁰_h` by definition. -/
theorem RankedCells.stageLeg_val (S : RankedCells X) :
    ∀ (k : Nat) (h : S.Gen) (hh : S.rank h < k),
      (S.stageLeg k).app _ ((S.stage k).val h hh) = S.colimGen h := by
  intro k
  induction k with
  | zero => exact fun h hh => absurd hh (Nat.not_lt_zero (S.rank h))
  | succ k ih =>
    intro h hh
    by_cases hlt : S.rank h < k
    · refine Eq.trans (congrArg ((S.stageLeg (k + 1)).app _)
        (S.stage_val_succ_of_lt hlt)) ?_
      refine Eq.trans (congrArg (fun t : (modelCat E).Hom (S.stage k).model S.colimModel =>
        t.app _ ((S.stage k).val h hlt)) (S.stageLegOf_step S.colimCocone k)) ?_
      exact ih h hlt
    · have he : S.rank h = k := Nat.le_antisymm (Nat.le_of_lt_succ hh) (Nat.le_of_not_lt hlt)
      refine Eq.trans (congrArg ((S.stageLeg (k + 1)).app _)
        (S.stage_val_succ_of_eq he)) ?_
      exact S.stageLeg_attachCell he

/-- The constructed solution (Step 3 of the proof of `thm:ranked-cells-universal`). For a natural
system `S`, the family `y⁰` is a solution of `S` at `f₀`. At a generator `h` of rank `r`,
`y⁰_h = λ_{r+1}(v^{r+1}_h)`, whose boundary is
`λ_{r+1}(∂v^{r+1}_h) = λ_{r+1}(∂_h(b_{r+1}, v^{r+1}))` (`lem:presheaf-bdry-of-map`,
`isSolBelow_stage`); naturality along `λ_{r+1}`, applied to the restriction of `v^{r+1}` to the
generators of rank less than `r`, turns this into `∂_h(f₀, y⁰)` (`stageLeg_base`,
`stageLeg_val`). -/
theorem RankedCells.isSol_colim {S : RankedCells X} (hS : S.IsNatural) :
    S.IsSol S.colimBase S.colimGen := by
  intro h
  have hr : S.rank h < S.rank h + 1 := Nat.lt_succ_self (S.rank h)
  have hsol := isSolBelow_stage hS (S.rank h + 1)
  have hnat := hS h (S.stageLeg (S.rank h + 1)) (S.stage (S.rank h + 1)).base
    (fun h' hh' => (S.stage (S.rank h + 1)).val h' (Nat.lt_trans hh' hr))
    (hsol.mono (Nat.le_of_lt hr))
  have hvals : (fun (h' : S.Gen) (hh' : S.rank h' < S.rank h) =>
      (S.stageLeg (S.rank h + 1)).app _ ((S.stage (S.rank h + 1)).val h' (Nat.lt_trans hh' hr)))
        = (fun h' _ => S.colimGen h') := by
    funext h' hh'
    exact S.stageLeg_val (S.rank h + 1) h' (Nat.lt_trans hh' hr)
  refine Eq.trans (congrArg (S.colimModel.val.bdryOf (S.dim h))
    (S.stageLeg_val (S.rank h + 1) h hr).symm) ?_
  refine Eq.trans (Presheaf.bdryOf_map (S.stageLeg (S.rank h + 1)) (S.dim h)
    ((S.stage (S.rank h + 1)).val h hr)).symm ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (S.stageLeg (S.rank h + 1)) (S.dim h))
    (hsol h hr)) ?_
  refine Eq.trans hnat.symm ?_
  refine Eq.trans (congrArg (fun t => S.bdry h S.colimModel t
    (fun h' hh' => (S.stageLeg (S.rank h + 1)).app _
      ((S.stage (S.rank h + 1)).val h' (Nat.lt_trans hh' hr))))
    (S.stageLeg_base (S.rank h + 1))) ?_
  exact congrArg (S.bdry h S.colimModel S.colimBase) hvals

end HomotopyHypothesis.Model
