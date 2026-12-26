import HomotopyHypothesis.Tables.MarkingChains
import HomotopyHypothesis.Tables.RunOfCell
import HomotopyHypothesis.Tables.Raise
import HomotopyHypothesis.Tables.InsertDisksFamily

/-!
# The vertical table of a marking

Let `S` be a marking of a table `T` of width `k`, with long labels `a_i` and short labels `b_j`,
and let `d = ℓ(S)` be its least mark dimension. This file defines the vertical table `U_S` of `S`
and bounds its dimension. The table `U_S` is obtained from `T` in two steps. First, the long label
of every main disk `m_j` that is a lowest mark of `S` is raised from `d` to `d + 1`; this gives the
raised table `T^{↑low(S)}`. Second, in front of the first position `p` of every thick `d`-run, `N_S(p)`
pairs of labels `d + 1, d` are inserted, where `N_S(p)` is the number of lowest marks of the chain
of that run.

The file formalizes the first part of the blueprint section "The vertical table"
(`sec:verticaltable-table`): the definitions `def:vertical-table-data`
(`Table.Marking.lowestPositions`, `Table.Marking.raisedTable`, `Table.Marking.IsChainStart` and
`Table.Marking.verticalCount`) and `def:vertical-table` (`Table.Marking.verticalData` and
`Table.Marking.verticalTable`), the check in the proof of the latter that
`ν_S` is insertion data (`Table.Marking.leastDim_lt_raisedTable_long` and
`Table.Marking.raisedTable_short_lt_leastDim`), the lemma `lem:vertical-table-dim`
(`Table.Marking.dim_verticalTable_le`), and, at the end, the definition `def:higher-mark`
(`Table.Marking.IsHigherMark`, `Table.Marking.HasHigherMark`). The vertical disks and the bottom
of the vertical table, the second part of the section, are in `VerticalTable/Disks.lean` and
`VerticalTable/VerticalDiskFaces.lean`.

The formalization departs from the blueprint in two points of encoding (`rem:vertical-table`).
The set `low(S)` is a predicate on all natural numbers, and its membership, which raising a table
requires to be decidable, is decided by classical logic (`Classical.propDecidable`, written out at
each use); so is the case distinction that defines `N_S(p)`. The second condition on insertion
data is stated at `p = j + 1` with `j < k`, as in `Table.InsertDisksData`.

## Background

A marking `S` of `T` (`Table.Marking`, in `Tables/Markings.lean`, `def:table-marking`) is a
sub-presheaf of the globular set `[T]` that is not all of `[T]`; its marks (`S.IsMark x`) are the
cells of `[T]` that do not lie in `S`. In the same file, `S.leastDim` is the least mark dimension
`ℓ(S)`, and `S.IsLowest x` says that `x` is a lowest mark, a mark of dimension `ℓ(S)`
(`def:marking-least-dim`). The main disk `m_i = T.disk i` (`Globular/TableDisks.lean`,
`def:table-main-disk`) is the `a_i`-cell `[L_i, id]` of `[T]`.

An `n`-run `[p, q]` (`Table.IsRun`, in `Tables/Runs.lean`, `def:table-run`) is a maximal interval
of positions on which the long labels and the inner short labels are at least `n`; it is thick
(`Table.IsThickRun`, in `Tables/SubBlocks.lean`, `def:table-thick-run`) if moreover `a_i > n` at
every position `i` of the interval. The end `end_n(p) = T.runEnd n p` (`Tables/RunOfCell.lean`,
`def:table-run-end`) is the least `j` with `p ≤ j < k` and `b_j < n`, or `k` if there is none.
For a thick `n`-run with chain cells `c_0, …, c_r`, `S.chainLowCount R` (`Tables/MarkingChains.lean`,
`def:marking-chain-lowest`) is the number of indices `l ≤ r` such that `c_l` is a lowest mark.

For a set `R` of natural numbers with decidable membership, the raised table `T^{↑R} = T.raise R`
(`Tables/Raise.lean`, `def:table-raise`) has the short labels of `T` and the long labels
`a_i + 1` for `i ∈ R` and `a_i` for `i ∉ R`. Insertion data `D` for `T`
(`Table.InsertDisksData`, in `Tables/InsertDisks.lean`, `def:table-insert-disks`) consist of a
level `d` and numbers `N(p)` such that `d < a_p` and, for `p ≥ 1`, `b_{p-1} < d` at every position
`p ≤ k` with `N(p) > 0`; the table `insert(T; D) = T.insertDisks D` has `N(p)` pairs of labels
`d + 1, d` in front of the long label `a_p`, for every position `p`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Table.Marking

variable {T : Table}

/-- **The positions of the lowest main disks** (blueprint `def:vertical-table-data` (1)). For a marking
`S` of a table `T` of width `k`, the set `low(S)` consists of the positions `j ≤ k` such that the main
disk `m_j` is a lowest mark of `S`. It is a predicate on the natural numbers; the witness
`j < k + 1` is the condition `j ≤ k` under which `m_j` exists. -/
def lowestPositions (S : T.Marking) : Nat → Prop :=
  fun j => ∃ hj : j < T.width + 1, S.IsLowest (T.disk ⟨j, hj⟩)

/-- The defining equation of `low(S)`, for rewriting. -/
theorem lowestPositions_def (S : T.Marking) (j : Nat) :
    S.lowestPositions j ↔ ∃ hj : j < T.width + 1, S.IsLowest (T.disk ⟨j, hj⟩) := Iff.rfl

/-- **The raised table of a marking** (blueprint `def:vertical-table-data` (2)). For a marking `S`
of a table `T`, the raised table `T^{↑low(S)}` is `T` with the long label of every main disk that is a
lowest mark of `S` raised from `ℓ(S)` to `ℓ(S) + 1`. -/
noncomputable def raisedTable (S : T.Marking) : Table :=
  @Table.raise T S.lowestPositions (fun _ => Classical.propDecidable _)

/-- The defining equation of the raised table `T^{↑low(S)}`, for rewriting. -/
theorem raisedTable_def (S : T.Marking) :
    S.raisedTable = @Table.raise T S.lowestPositions (fun _ => Classical.propDecidable _) := rfl

/-- **Starting a thick run** (blueprint `def:vertical-table-data` (3)). For a marking `S` of a
table `T`, with `d = ℓ(S)`, a natural number `p` starts a thick `d`-run if the interval
`[p, end_d(p)]` is a thick `d`-run of `T`. -/
def IsChainStart (S : T.Marking) (p : Nat) : Prop :=
  T.IsThickRun S.leastDim p (T.runEnd S.leastDim p)

/-- The defining equation of the condition that `p` starts a thick `ℓ(S)`-run, for rewriting. -/
theorem isChainStart_def (S : T.Marking) (p : Nat) :
    S.IsChainStart p ↔ T.IsThickRun S.leastDim p (T.runEnd S.leastDim p) := Iff.rfl

/-- **The number of lowest marks inserted at a position** (blueprint `def:vertical-table-data` (4)).
For a marking `S` of a table `T`, with `d = ℓ(S)`, and a natural number `p`, the number `N_S(p)`
is the number of lowest marks of `S` among the chain cells of the thick `d`-run `[p, end_d(p)]` if
`p` starts a thick `d`-run, and `0` otherwise. The case distinction is decided by classical
logic. -/
noncomputable def verticalCount (S : T.Marking) (p : Nat) : Nat :=
  @dite Nat (S.IsChainStart p) (Classical.propDecidable _) (fun h => S.chainLowCount h) (fun _ => 0)

/-- The first case of the definition of `N_S(p)`: if `p` starts a thick `ℓ(S)`-run, then `N_S(p)`
is the number of lowest marks of the chain of that run. -/
theorem verticalCount_of_isChainStart (S : T.Marking) {p : Nat} (h : S.IsChainStart p) :
    S.verticalCount p = S.chainLowCount h :=
  dite_eq_left h

/-- The second case of the definition of `N_S(p)`: if `p` does not start a thick `ℓ(S)`-run, then
`N_S(p) = 0`. -/
theorem verticalCount_of_not_isChainStart (S : T.Marking) {p : Nat} (h : ¬ S.IsChainStart p) :
    S.verticalCount p = 0 :=
  dite_eq_right h

/-- If `N_S(p) > 0`, then `p` starts a thick `ℓ(S)`-run. The proofs of both conditions of insertion
data for `ν_S` apply it. -/
theorem isChainStart_of_verticalCount_pos (S : T.Marking) {p : Nat} (h : 0 < S.verticalCount p) :
    S.IsChainStart p :=
  Classical.byContradiction (fun hn => by
    rw [S.verticalCount_of_not_isChainStart hn] at h
    exact Nat.lt_irrefl 0 h)

/-- The first condition of insertion data for `ν_S`, checked in the proof of `def:vertical-table`
(1).
Let `S` be a marking of a table `T` of width `k`, let `p ≤ k` be a position with `N_S(p) > 0`, and
let `â_p` be the long label of `T^{↑low(S)}` at `p`. Then `ℓ(S) < â_p`. The width of `T^{↑low(S)}` is
that of `T` by definition. -/
theorem leastDim_lt_raisedTable_long (S : T.Marking) (p : Nat) (hp : p < S.raisedTable.width + 1)
    (h : 0 < S.verticalCount p) :
    S.leastDim < S.raisedTable.label (Sum.inl ⟨p, hp⟩) := by
  -- The position `p` starts a thick `d`-run and lies in it, so `d < a_p`; and `a_p ≤ â_p`.
  have hR : S.IsChainStart p := S.isChainStart_of_verticalCount_pos h
  have hlt : S.leastDim < T.label (Sum.inl ⟨p, hp⟩) :=
    hR.long_gt p hp (Nat.le_refl p) hR.run.linked.le
  exact Nat.lt_of_lt_of_le hlt (@Table.label_le_raise T S.lowestPositions (fun _ => Classical.propDecidable _) ⟨p, hp⟩)

/-- The second condition of insertion data for `ν_S`, checked in the proof of
`def:vertical-table` (1). Let `S` be a marking of a table `T` of width `k`, and let `j < k` be a
natural number with `N_S(j + 1) > 0`. Then the short label of `T^{↑low(S)}` at `j`, which is the
short label `b_j` of `T`, satisfies `b_j < ℓ(S)`. The proof applies `lem:table-run-ends` (b) to the
`ℓ(S)`-run that starts at `j + 1`. -/
theorem raisedTable_short_lt_leastDim (S : T.Marking) (j : Nat) (hj : j < S.raisedTable.width)
    (h : 0 < S.verticalCount (j + 1)) :
    S.raisedTable.label (Sum.inr ⟨j, hj⟩) < S.leastDim := by
  have hR : S.IsChainStart (j + 1) := S.isChainStart_of_verticalCount_pos h
  exact hR.run.short_lt_start j hj rfl

/-- **The insertion data of the vertical table** (blueprint `def:vertical-table` (1)). For a
marking `S` of a table `T`, `ν_S` is the insertion data for the raised table `T^{↑low(S)}` with level
`ℓ(S)` and numbers `N_S(p)`, for the natural numbers `p`. -/
noncomputable def verticalData (S : T.Marking) : S.raisedTable.InsertDisksData where
  level := S.leastDim
  count := S.verticalCount
  long_gt := S.leastDim_lt_raisedTable_long
  short_lt := S.raisedTable_short_lt_leastDim

/-- The level of `ν_S` is `ℓ(S)`; an unfolding equation, for rewriting. -/
theorem verticalData_level (S : T.Marking) : S.verticalData.level = S.leastDim := rfl

/-- The numbers of `ν_S` are the numbers `N_S(p)`; an unfolding equation, for rewriting. -/
theorem verticalData_count (S : T.Marking) (p : Nat) :
    S.verticalData.count p = S.verticalCount p := rfl

/-- **The vertical table** (blueprint `def:vertical-table` (2)). For a marking `S` of a table `T`,
the vertical table of `S` is the table `U_S = insert(T^{↑low(S)}; ν_S)`. -/
noncomputable def verticalTable (S : T.Marking) : Table :=
  S.raisedTable.insertDisks S.verticalData

/-- The defining equation of the vertical table `U_S`, for rewriting. -/
theorem verticalTable_def (S : T.Marking) :
    S.verticalTable = S.raisedTable.insertDisks S.verticalData := rfl

/-- **The dimension of the vertical table** (blueprint `lem:vertical-table-dim`). Let `S` be a
marking of a table `T`. Then `dim U_S ≤ dim T + 1`. The front file of the chapter restates it as
`VerticalTableFillers.dim_verticalTable_le`, the declaration that the blueprint names. -/
theorem dim_verticalTable_le (S : T.Marking) : S.verticalTable.dim ≤ T.dim + 1 := by
  -- By lem:table-insert-disks-dim (a), `dim U_S ≤ max(dim T^{↑low(S)}, d + 1)`; by
  -- lem:table-raise-dim, `dim T^{↑low(S)} ≤ dim T + 1`; by lem:marking-least-dim-bound, `d ≤ dim T`.
  have h₁ : S.verticalTable.dim ≤ max S.raisedTable.dim (S.leastDim + 1) :=
    S.verticalData.dim_insertDisks_le
  have h₂ : S.raisedTable.dim ≤ T.dim + 1 :=
    @Table.dim_raise_le T S.lowestPositions (fun _ => Classical.propDecidable _)
  have h₃ : S.leastDim + 1 ≤ T.dim + 1 := Nat.succ_le_succ S.leastDim_le_dim
  exact Nat.le_trans h₁ (Nat.max_le.mpr ⟨h₂, h₃⟩)

/-- **Higher marks** (blueprint `def:higher-mark` (1)). Let `S` be a marking of a table `T` and
`n ≥ 0`. An `n`-cell `x` of `[T]` is a higher mark of `S` if it is a mark of `S` and `n > ℓ(S)`.
By `lem:marking-least-dim` (b) every mark is a lowest mark or a higher mark (`rem:higher-mark`). -/
def IsHigherMark (S : T.Marking) {n : Nat} (x : T.Cells n) : Prop :=
  S.IsMark x ∧ S.leastDim < n

/-- The defining equation of a higher mark, for rewriting. -/
theorem isHigherMark_def (S : T.Marking) {n : Nat} (x : T.Cells n) :
    S.IsHigherMark x ↔ S.IsMark x ∧ S.leastDim < n := Iff.rfl

/-- **Having a higher mark** (blueprint `def:higher-mark` (2)). A marking `S` of a table `T` has a
higher mark if some cell of `[T]` is a higher mark of `S`. The condition unfolds to the hypothesis of
`Table.Marking.enlargedMarking` (`def:marking-enlarged-marking`), under which the enlarged set of `S`
is a marking. -/
def HasHigherMark (S : T.Marking) : Prop :=
  ∃ (n : Nat) (x : T.Cells n), S.IsHigherMark x

/-- The defining equation of the condition that `S` has a higher mark, for rewriting. -/
theorem hasHigherMark_def (S : T.Marking) :
    S.HasHigherMark ↔ ∃ (n : Nat) (x : T.Cells n), S.IsHigherMark x := Iff.rfl

end Table.Marking

end HomotopyHypothesis.Globular
