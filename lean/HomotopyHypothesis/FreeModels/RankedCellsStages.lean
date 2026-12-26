import HomotopyHypothesis.FreeModels.RankedCellsBasic

/-!
# The stages of the universal solution

The stages of the construction of the universal solution of a system of ranked generators, by
recursion on the rank. Blueprint chapter "Free models on globular sets" (`ch:free-models`),
section "Attaching ranked generators" (`sec:ranked-cells`): Steps 1 and 2 of the proof of
`thm:ranked-cells-universal`. As in the blueprint, the dimension, the rank and the boundary
formula of a generator `h` are written `|h|`, `r(h)` and `∂_h`; they are the fields `dim h`,
`rank h` and `bdry h` of the system.

A stage `k` (`RankedCells.Stage`) consists of a model `X^{(k)}`, a morphism of models
`b_k : X → X^{(k)}` (the base) and cells `v^k_h` of `X^{(k)}`, one for each generator `h` of rank
less than `k`. Stage `0` is `X` with `b_0 = id` and no cells. Stage `k + 1` attaches to `X^{(k)}`
one cell `c_{k,h}` for each generator `h` of rank `k`, along the formula of `h` at `b_k` and the
cells `v^k` (the cell data `K_k`, `stageCells`, attached by `attachModel`); its base is
`b_{k+1} = i_k ∘ b_k` for the attaching morphism `i_k`, its cell at a generator of rank less than
`k` is the image `i_k(v^k_h)`, and its cell at a generator `h` of rank `k` is `c_{k,h}`
(`nextStage`). For a natural system the cells `v^k` form a solution below `k` at `b_k`
(`isSolBelow_stage`, Step 2 of the blueprint proof).

The stages are defined by an explicit recursion on `k` (`RankedCells.stage`), so that stage `k + 1`
is `nextStage` of stage `k` by definition (`stage_succ`). The cell of stage `k + 1` at a generator
`h` of rank less than `k + 1` is defined by cases on whether `r(h) < k`; the two cases are read
by `stage_val_succ_of_lt` and `stage_val_succ_of_eq`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X : Mod E}

/-- A stage `k` of the construction (Step 1 of the proof of `thm:ranked-cells-universal`): a model
`X^{(k)}` (`model`), a morphism of models `b_k : X → X^{(k)}` (`base`), and a cell `v^k_h` of
`X^{(k)}` of dimension `|h|` for each generator `h` of rank less than `k` (`val`). -/
structure RankedCells.Stage (S : RankedCells X) (k : Nat) : Type 1 where
  model : Mod E
  base : (modelCat E).Hom X model
  val : (h : S.Gen) → S.rank h < k → model.val.Cell (S.dim h)

/-- The cell data `K_k` on stage `k`: its set is the set of the generators `h` of rank `k`, the
dimension of `h` is `|h|`, and its boundary datum is the formula `∂_h(b_k, v^k)`. -/
def RankedCells.stageCells (S : RankedCells X) {k : Nat} (st : S.Stage k) :
    CellData st.model.val where
  Index := {h : S.Gen // S.rank h = k}
  dim a := S.dim a.val
  bdry a := S.bdry a.val st.model st.base
    (fun h hh => st.val h (Nat.lt_of_lt_of_le hh (Nat.le_of_eq a.property)))

/-- Stage `0`: the model `X`, the base `b_0 = id_X`, and no cells. -/
def RankedCells.stageZero (S : RankedCells X) : S.Stage 0 where
  model := X
  base := (modelCat E).id X
  val h hh := absurd hh (Nat.not_lt_zero (S.rank h))

/-- The stage after a stage `k`: the model `X^{(k)} ∪ K_k` obtained by attaching the cells of
`K_k` (`attachModel`, `def:attach-model`), the base `i_k ∘ b_k` for the attaching morphism
`i_k`, the cells `i_k(v^k_h)` at the generators of rank less than `k`, and the attached cells
`c_{k,h}` at the generators `h` of rank `k`. -/
noncomputable def RankedCells.nextStage (S : RankedCells X) {k : Nat} (st : S.Stage k) :
    S.Stage (k + 1) where
  model := attachModel st.model (S.stageCells st)
  base := (modelCat E).comp (attachIncl st.model (S.stageCells st)) st.base
  val h hh :=
    if hlt : S.rank h < k then (attachIncl st.model (S.stageCells st)).app _ (st.val h hlt)
    else attachCell st.model (S.stageCells st)
      ⟨h, Nat.le_antisymm (Nat.le_of_lt_succ hh) (Nat.le_of_not_lt hlt)⟩

/-- The stages, by recursion on `k`: stage `0` is `stageZero`, and stage `k + 1` is the stage after
stage `k`. -/
noncomputable def RankedCells.stage (S : RankedCells X) (k : Nat) : S.Stage k :=
  Nat.rec (motive := fun k => S.Stage k) S.stageZero (fun _ st => S.nextStage st) k

/-- Stage `k + 1` is the stage after stage `k`; this holds by definition. -/
theorem RankedCells.stage_succ (S : RankedCells X) (k : Nat) :
    S.stage (k + 1) = S.nextStage (S.stage k) := rfl

/-- The step `i_k : X^{(k)} → X^{(k+1)}`, the attaching morphism of the cell data `K_k`. -/
noncomputable def RankedCells.stageStep (S : RankedCells X) (k : Nat) :
    (modelCat E).Hom (S.stage k).model (S.stage (k + 1)).model :=
  attachIncl (S.stage k).model (S.stageCells (S.stage k))

/-- The step `i_k` attaches the cells `c_{k,h}`, one for each generator `h` of rank `k`, to stage
`k` along `K_k` (`thm:attachment-exists`, `isAttachment_attachIncl`). -/
theorem RankedCells.isAttachment_stageStep (S : RankedCells X) (k : Nat) :
    IsAttachment (S.stageStep k) (S.stageCells (S.stage k))
      (attachCell (S.stage k).model (S.stageCells (S.stage k))) :=
  isAttachment_attachIncl (S.stage k).model (S.stageCells (S.stage k))

/-- The base of stage `k + 1` is `b_{k+1} = i_k ∘ b_k`; this holds by definition. -/
theorem RankedCells.stage_base_succ (S : RankedCells X) (k : Nat) :
    (S.stage (k + 1)).base = (modelCat E).comp (S.stageStep k) (S.stage k).base := rfl

/-- At a generator `h` of rank less than `k`, the cell of stage `k + 1` is the image under the step:
`v^{k+1}_h = i_k(v^k_h)`. The bound `r(h) < k + 1` is derived from `hlt` in the statement; any
other proof of it gives the same cell. -/
theorem RankedCells.stage_val_succ_of_lt (S : RankedCells X) {k : Nat} {h : S.Gen}
    (hlt : S.rank h < k) :
    (S.stage (k + 1)).val h (Nat.lt_succ_of_lt hlt)
      = (S.stageStep k).app _ ((S.stage k).val h hlt) :=
  dite_eq_left hlt

/-- At a generator `h` of rank `k`, the cell of stage `k + 1` is the attached cell:
`v^{k+1}_h = c_{k,h}`. The bound `r(h) < k + 1` is derived from `he` in the statement, as in
`stage_val_succ_of_lt`. -/
theorem RankedCells.stage_val_succ_of_eq (S : RankedCells X) {k : Nat} {h : S.Gen}
    (he : S.rank h = k) :
    (S.stage (k + 1)).val h (Nat.lt_succ_of_le (Nat.le_of_eq he))
      = attachCell (S.stage k).model (S.stageCells (S.stage k)) ⟨h, he⟩ :=
  dite_eq_right (fun hlt => Nat.ne_of_lt hlt he)

/-- The formula at stage `k + 1` (the first half of Step 2 of the proof of
`thm:ranked-cells-universal`). For a natural system `S`, if the cells `v^k` form a solution below
`k` at `b_k`, then for every generator `g` of rank at most `k`,
`∂_g(b_{k+1}, v^{k+1}) = i_k(∂_g(b_k, v^k))`. The cells of stage `k + 1` below the rank of
`g` are the images `i_k(v^k_h)`, so this is naturality along `i_k`, applied to the restriction of
`v^k` to the generators of rank less than `r(g)`; it is the one use of naturality here. -/
theorem RankedCells.bdry_stage_succ {S : RankedCells X} (hS : S.IsNatural) {k : Nat}
    (hk : S.IsSolBelow (S.stage k).base k (S.stage k).val) (g : S.Gen) (hg : S.rank g < k + 1) :
    S.bdry g (S.stage (k + 1)).model (S.stage (k + 1)).base
        (fun h hh => (S.stage (k + 1)).val h (Nat.lt_trans hh hg))
      = Presheaf.Bdry.map (S.stageStep k) (S.dim g)
          (S.bdry g (S.stage k).model (S.stage k).base
            (fun h hh => (S.stage k).val h (Nat.lt_of_lt_of_le hh (Nat.le_of_lt_succ hg)))) := by
  have hnat := hS g (S.stageStep k) (S.stage k).base
    (fun h hh => (S.stage k).val h (Nat.lt_of_lt_of_le hh (Nat.le_of_lt_succ hg)))
    (hk.mono (Nat.le_of_lt_succ hg))
  have hvals : (fun h hh => (S.stage (k + 1)).val h (Nat.lt_trans hh hg))
      = (fun (h : S.Gen) (hh : S.rank h < S.rank g) => (S.stageStep k).app _
          ((S.stage k).val h (Nat.lt_of_lt_of_le hh (Nat.le_of_lt_succ hg)))) := by
    funext h hh
    exact S.stage_val_succ_of_lt (Nat.lt_of_lt_of_le hh (Nat.le_of_lt_succ hg))
  refine Eq.trans
    (congrArg (S.bdry g (S.stage (k + 1)).model (S.stage (k + 1)).base) hvals) ?_
  exact hnat

/-- The stages are solutions below their rank (Step 2 of the proof of
`thm:ranked-cells-universal`). For a natural system `S` and every `k ≥ 0`, the cells `v^k` of stage
`k` form a solution of `S` below `k` at `b_k`. By induction on `k`. At a generator `h` of rank
less than `k`, `∂v^{k+1}_h = ∂i_k(v^k_h) = i_k(∂v^k_h)` (`lem:presheaf-bdry-of-map`); at a
generator `h` of rank `k`, `∂c_{k,h}` is the image under `i_k` of the boundary datum of `K_k` at
`h` (condition (1) of `def:is-attachment`). In both cases this is
`i_k(∂_h(b_k, v^k)) = ∂_h(b_{k+1}, v^{k+1})` (`bdry_stage_succ`). -/
theorem RankedCells.isSolBelow_stage {S : RankedCells X} (hS : S.IsNatural) :
    ∀ k : Nat, S.IsSolBelow (S.stage k).base k (S.stage k).val := by
  intro k
  induction k with
  | zero => exact fun h hh => absurd hh (Nat.not_lt_zero (S.rank h))
  | succ k ih =>
    intro h hh
    have himg : (S.stage (k + 1)).model.val.bdryOf (S.dim h) ((S.stage (k + 1)).val h hh)
        = Presheaf.Bdry.map (S.stageStep k) (S.dim h)
          (S.bdry h (S.stage k).model (S.stage k).base
            (fun h' hh' => (S.stage k).val h'
              (Nat.lt_of_lt_of_le hh' (Nat.le_of_lt_succ hh)))) := by
      by_cases hlt : S.rank h < k
      · refine Eq.trans (congrArg ((S.stage (k + 1)).model.val.bdryOf (S.dim h))
          (S.stage_val_succ_of_lt hlt)) ?_
        refine Eq.trans (Presheaf.bdryOf_map (S.stageStep k) (S.dim h)
          ((S.stage k).val h hlt)).symm ?_
        exact congrArg (Presheaf.Bdry.map (S.stageStep k) (S.dim h)) (ih h hlt)
      · have he : S.rank h = k := Nat.le_antisymm (Nat.le_of_lt_succ hh) (Nat.le_of_not_lt hlt)
        refine Eq.trans (congrArg ((S.stage (k + 1)).model.val.bdryOf (S.dim h))
          (S.stage_val_succ_of_eq he)) ?_
        exact (S.isAttachment_stageStep k).bdry_cell ⟨h, he⟩
    exact Eq.trans himg (bdry_stage_succ hS ih h hh).symm

end HomotopyHypothesis.Model
