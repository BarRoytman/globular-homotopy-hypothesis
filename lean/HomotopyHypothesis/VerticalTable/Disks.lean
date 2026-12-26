import HomotopyHypothesis.VerticalTable.Table
import HomotopyHypothesis.Tables.InsertFamily
import HomotopyHypothesis.Tables.ChainList
import HomotopyHypothesis.PresentedComplexes.Representables

/-!
# Vertical disks and the bottom of the vertical table

For a marking `S` of a table `T` with `d = ℓ(S)`, this file defines the vertical disk `û` of a
lowest mark `u`, a `(d + 1)`-cell of `[U_S]` (`def:vertical-disk`, `verticalDisk`), and the bottom
`β_U : [T] → [U_S]` with the morphism of models `D^T_E → D^{U_S}_E` it names (`def:vertical-bottom`,
`bottomMap`, `VerticalTable.bottom`; `lem:vertical-bottom-generating`, `bottom_tableGen`). The
faces of the vertical disks (`lem:vertical-disk-source`, `lem:vertical-disk`) are in
`VerticalDiskFaces.lean`; the other declarations of this file are steps of the blueprint proofs.

A lowest mark is passed as a `d`-cell `u : T.Cells S.leastDim` with a proof `hu` that `u` is a
mark. The departures from the blueprint (`rem:vertical-disk`, `rem:vertical-disk-encoding`) are
the classical case distinction of `def:vertical-disk` and the restriction along the identity
`σ^=_{d+1,â_p}` in its case (2).

## Background

The file `VerticalTable/Table.lean` (`def:vertical-table-data`, `def:vertical-table`) defines the set `low(S)`
(`lowestPositions`) of the positions `j` with `m_j` a lowest mark; the raised table `T^{↑low(S)}`
(`raisedTable`), with long labels `â_j = a_j + 1` for `j ∈ low(S)` and `â_j = a_j` otherwise; the
predicate `IsChainStart p`, that `[p, end_d(p)]` is a thick `d`-run; the insertion data `ν_S`
(`verticalData`) of level `d` with the numbers `N_S(p)`; and `U_S = insert(T^{↑low(S)}; ν_S)`, whose
old disks `m̄_j` are `â_j`-cells and inserted disks `m̃_{p,i}` (`i < N_S(p)`) are `(d + 1)`-cells.
The file also uses the first position `start(x)` of the run of a cell (`Table.runStart`,
`def:table-cell-run`); the chain cells `c_l`, chain length and chain index `index(x)` of a thick
run (`def:table-chain-cells`); the number `N` and the indices `l_{i+1}` of the lowest marks of a
chain (`chainLowCount`, `chainLowIndex`, `def:marking-chain-lowest`); the number `countBelow P b`
of the `j < b` with `P j`; the morphism `σ^=_{m,a}` of `def:globe-source-or-id`
(`Globe.sourceOrId`); the face `ε_{a,b}^* w` of a cell (`gsFace`); the lowered family
`x^↓_j = (σ^=_{a_j,â_j})^* x_j` (`Table.lowerFamily`); the morphism of globular sets `⌈x⌉` named
by a family (`Table.familyHom`); and the representable `D^T_E`, free on `[T]` through its generating cells
`c_♯ : [T] → ι^*D^T_E` (`tableRep`, `tableGen`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Table.Marking

variable {T : Table}

/-- The first position `start(x)` of the run of a cell `x` is a position of `T`, since that run
lies in `T` (`lem:table-cell-run` (a)). -/
theorem runStart_lt {n : Nat} (x : T.Cells n) : T.runStart x < T.width + 1 :=
  (T.isRun_runStart x).linked.start_lt

/-- **The lowest index of a lowest mark** (blueprint `def:vertical-disk` (1)). For a marking `S` of
a table `T` with `d = ℓ(S)` and a `d`-cell `u` of `[T]`, if `p = start(u)` starts a thick `d`-run
with chain cells `c_0, c_1, …`, the lowest index of `u` is the number of indices `l < index(u)` such
that `c_l` is a lowest mark of `S`; otherwise its value is `0`, which no statement uses. -/
noncomputable def lowIndex (S : T.Marking) (u : T.Cells S.leastDim) : Nat :=
  @dite Nat (S.IsChainStart (T.runStart u)) (Classical.propDecidable _)
    (fun h => countBelow (fun l => S.IsLowest (h.chainCell l))
      (T.chainIndex S.leastDim (T.runStart u) u))
    (fun _ => 0)

/-- The value of `lowIndex` in case (1) of `def:vertical-disk`, for rewriting. -/
theorem lowIndex_of_isChainStart (S : T.Marking) (u : T.Cells S.leastDim)
    (h : S.IsChainStart (T.runStart u)) :
    S.lowIndex u = countBelow (fun l => S.IsLowest (h.chainCell l))
      (T.chainIndex S.leastDim (T.runStart u) u) :=
  dite_eq_left h

/-- Part (b) of `lem:table-chain-list` for the run of a `d`-cell `u` such that `start(u)` starts a
thick `d`-run: `index(u) ≤ r` and `c_{index(u)} = u`, with `r` the chain length. -/
theorem chainCell_chainIndex_self (S : T.Marking) (u : T.Cells S.leastDim)
    (h : S.IsChainStart (T.runStart u)) :
    T.chainIndex S.leastDim (T.runStart u) u ≤ T.chainLength S.leastDim (T.runStart u)
        (T.runEnd S.leastDim (T.runStart u)) ∧
      h.chainCell (T.chainIndex S.leastDim (T.runStart u) u) = u :=
  h.chainCell_chainIndex (T.inChain_runStart u)

/-- The bound `i < N_S(p)` of case (1) of `def:vertical-disk`, under which `m̃_{p,i}` is defined,
for a lowest mark `u` (`lem:marking-chain-lowest` (c) at `l = index(u)`). -/
theorem lowIndex_lt (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u)
    (h : S.IsChainStart (T.runStart u)) : S.lowIndex u < S.verticalData.count (T.runStart u) := by
  have hc := S.chainCell_chainIndex_self u h
  have hlow : S.IsLowest (h.chainCell (T.chainIndex S.leastDim (T.runStart u) u)) := by
    rw [hc.right]
    exact ⟨hu, rfl⟩
  have hl := S.chainLowIndex_of_isLowest h hc.left hlow
  rw [S.lowIndex_of_isChainStart u h, S.verticalData_count, S.verticalCount_of_isChainStart h]
  exact hl.left

/-- Case (2) of the proof of `def:vertical-disk`: for a lowest mark `u` such that `p = start(u)`
does not start a thick `d`-run, `p ∈ low(S)` (`lem:table-run-thick-or-disk`,
`lem:table-main-disk-restrict`, `lem:marking-main-disk` (a)). -/
theorem lowestPositions_runStart (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u)
    (h : ¬ S.IsChainStart (T.runStart u)) : S.lowestPositions (T.runStart u) := by
  have R := T.isRun_runStart u
  have hC := T.inChain_runStart u
  cases R.isThickRun_or with
  | inl hth => exact absurd hth h
  | inr hpq =>
    refine Exists.elim hC (fun i hi1 => Exists.elim hi1 (fun hi hi2 => ?_))
    have hip : i = T.runStart u :=
      Nat.le_antisymm (Eq.subst (motive := fun t => i ≤ t) hpq.left.symm hi2.right.left) hi2.left
    subst hip
    refine Exists.elim hi2.right.right (fun y hy => ?_)
    have hlab : T.label (Sum.inl ⟨T.runStart u, hi⟩) = S.leastDim :=
      Eq.trans (T.longAt_of_lt hi).symm hpq.right
    have hmark : S.IsMark (T.cellSet.restrict y (T.disk ⟨T.runStart u, hi⟩)) := by
      rw [← T.cell_eq_restrict_disk, ← hy]
      exact hu
    exact ⟨hi, S.isMark_disk_of_restrict _ y hmark, hlab⟩

/-- In case (2) of `def:vertical-disk`, `d + 1 ≤ â_p`, with equality: the hypothesis of the morphism
`σ^=_{d+1,â_p}` along which `verticalDisk` restricts `m̄_p`. -/
theorem succ_leastDim_le_raised (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u)
    (h : ¬ S.IsChainStart (T.runStart u)) :
    S.leastDim + 1 ≤ S.raisedTable.label (Sum.inl ⟨T.runStart u, runStart_lt u⟩) := by
  have hR := S.lowestPositions_runStart u hu h
  refine Exists.elim hR (fun hi hl => ?_)
  show S.leastDim + 1 ≤ T.label (Sum.inl ⟨T.runStart u, runStart_lt u⟩)
    + @ite Nat (S.lowestPositions (T.runStart u)) (Classical.propDecidable _) 1 0
  rw [ite_eq_left hR]
  have hlab : T.label (Sum.inl ⟨T.runStart u, runStart_lt u⟩) = S.leastDim := hl.right
  rw [hlab]
  exact Nat.le_refl _

/-- **Vertical disk** (blueprint `def:vertical-disk`). Let `S` be a marking of a table `T`, let
`d = ℓ(S)`, let `u` be a lowest mark of `S`, and let `p = start(u)`. If `p` starts a thick
`d`-run, with chain cells `c_l`, then `û = m̃_{p,i}`, where `i` is the number of indices
`l < index(u)` such that `c_l` is a lowest mark. Otherwise `p ∈ low(S)` and `û = m̄_p`. In both cases
`û` is a `(d + 1)`-cell of `[U_S]`; in the second, the `â_p`-cell `m̄_p` is restricted along
`σ^=_{d+1,â_p}`, the identity since `â_p = d + 1`. -/
noncomputable def verticalDisk (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    S.verticalTable.Cells (S.leastDim + 1) :=
  @dite _ (S.IsChainStart (T.runStart u)) (Classical.propDecidable _)
    (fun h => S.verticalData.newDisk ⟨T.runStart u, runStart_lt u⟩ (S.lowIndex u)
      (S.lowIndex_lt u hu h))
    (fun h => S.verticalTable.cellSet.restrict
      (Globe.sourceOrId _ _ (S.succ_leastDim_le_raised u hu h))
      (S.verticalData.oldDisk ⟨T.runStart u, runStart_lt u⟩))

/-- Case (1) of `def:vertical-disk`, for rewriting: `û = m̃_{p,i}`. -/
theorem verticalDisk_of_isChainStart (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u)
    (h : S.IsChainStart (T.runStart u)) :
    S.verticalDisk u hu = S.verticalData.newDisk ⟨T.runStart u, runStart_lt u⟩ (S.lowIndex u)
      (S.lowIndex_lt u hu h) :=
  dite_eq_left h

/-- Case (2) of `def:vertical-disk`, for rewriting: `û = (σ^=_{d+1,â_p})^* m̄_p`. -/
theorem verticalDisk_of_not_isChainStart (S : T.Marking) (u : T.Cells S.leastDim)
    (hu : S.IsMark u) (h : ¬ S.IsChainStart (T.runStart u)) :
    S.verticalDisk u hu = S.verticalTable.cellSet.restrict
      (Globe.sourceOrId _ _ (S.succ_leastDim_le_raised u hu h))
      (S.verticalData.oldDisk ⟨T.runStart u, runStart_lt u⟩) :=
  dite_eq_right h

/-- **Bottom of the vertical table**, on globular sets (blueprint `def:vertical-bottom` (1)). For a
marking `S` of a table `T`, the morphism of globular sets `β_U = ⌈m̄^↓⌉ : [T] → [U_S]` named by
the lowered family along `low(S)` of the tuple `m̄` of old disks of `U_S`; its entry at a position `j`
is `m̄_j` if `j ∉ low(S)` and `s(m̄_j)` if `j ∈ low(S)`. The explicit instance decides `low(S)` classically. -/
noncomputable def bottomMap (S : T.Marking) : PresheafHom T.cellSet S.verticalTable.cellSet :=
  T.familyHom S.verticalTable.cellSet
    (@Table.lowerFamily T S.lowestPositions (fun _ => Classical.propDecidable _) S.verticalTable.cellSet
      S.verticalData.oldDisk)
    (@Table.isFamily_lowerFamily T S.lowestPositions (fun _ => Classical.propDecidable _) S.verticalTable.cellSet
      S.verticalData.oldDisk S.verticalData.isFamily_oldDisk)

/-- The bottom on main disks: `β_U(m_j) = m̄^↓_j` (`lem:table-family-hom` (a)). -/
theorem bottomMap_disk (S : T.Marking) (j : Fin (T.width + 1)) :
    S.bottomMap.app _ (T.disk j)
      = @Table.lowerFamily T S.lowestPositions (fun _ => Classical.propDecidable _) S.verticalTable.cellSet
          S.verticalData.oldDisk j :=
  T.familyHom_disk _ _ _ j

end Table.Marking

namespace VerticalTable

open Model

/-- **Bottom of the vertical table**, on representables (blueprint `def:vertical-bottom` (2)). For a
globular extension `E` and a marking `S` of a table `T`, with `c` and `c'` the chosen cocones of `T`
and `U_S`, the morphism of models `β_U : D^T_E → D^{U_S}_E` that the freeness of `D^T_E` on `[T]`
through `c_♯` assigns to `c'_♯ ∘ β_U : [T] → ι^*D^{U_S}_E`. -/
noncomputable def bottom (E : GlobularExtension) {T : Table} (S : T.Marking) :
    (modelCat E).Hom (tableRep E T) (tableRep E S.verticalTable) :=
  (isFreeOn_tableRep E T).lift _ (PresheafHom.comp (tableGen E S.verticalTable) S.bottomMap)

/-- **The bottom on generating cells** (blueprint `lem:vertical-bottom-generating`). Let `E` be a
globular extension, `S` a marking of a table `T`, and `c`, `c'` the chosen cocones of `T` and `U_S`.
For every natural number `k` and every `k`-cell `e` of `[T]`, `β_U(c_♯(e)) = c'_♯(β_U(e))`. -/
theorem bottom_tableGen (E : GlobularExtension) {T : Table} (S : T.Marking) {k : Nat}
    (e : T.Cells k) :
    (bottom E S).app _ ((tableGen E T).app k e)
      = (tableGen E S.verticalTable).app k (S.bottomMap.app k e) :=
  PresheafHom.congr_app ((isFreeOn_tableRep E T).lift_spec _ _) k e

end VerticalTable

end HomotopyHypothesis.Globular
