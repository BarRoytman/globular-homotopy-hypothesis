import HomotopyHypothesis.Tables.ChainList
import HomotopyHypothesis.Tables.Markings

/-!
# The lowest marks of a chain, in chain order

Let `S` be a marking of a table `T`, let `n` be a natural number, and let `[p, q]` be a thick
`n`-run of `T` with chain length `r` and chain cells `c_0, …, c_r`. This file defines the number
`N` of indices `l ≤ r` such that `c_l` is a lowest mark of `S`, and the indices
`l_1 < l_2 < ⋯ < l_N` of these lowest marks, in chain order. It proves that each listed index is
an index `l ≤ r` with `c_l ∈ L_S`, that the indices increase strictly, and that every lowest mark
`c_l` of the chain occurs in the listing, at the place given by the number of lowest marks `c_{l'}`
with `l' < l`.

It formalizes the end of the blueprint section "Markings" (`sec:tablecells-markings`): the
definition `def:marking-chain-lowest` (`Table.Marking.chainLowCount`, which is `N`, and
`Table.Marking.chainLowIndex`) and the three parts of `lem:marking-chain-lowest`
(`Table.Marking.chainLowIndex_spec`, `Table.Marking.chainLowIndex_lt_succ` and
`Table.Marking.chainLowIndex_of_isLowest`). Each is the corresponding general fact about counting
and listing natural numbers, from `Prerequisites/ElementaryNat.lean`, applied to the property
`c_l ∈ L_S` of `l` and the bound `r + 1`; the induction that the blueprint proof writes out is
the proof of those general facts.

The formalization departs from the blueprint in its numbering (`rem:marking-chain-lowest`). The
blueprint numbers the indices from `1`; Lean numbers them from `0`, so `S.chainLowIndex R i` is
`l_{i+1}`, and the parts (a) and (b) of `lem:marking-chain-lowest` are stated for `i < N`. The
listing is defined at every natural number `i`: an index for which the search finds no lowest
mark is `r + 1`.

## Background

A marking `S` of `T` (`Table.Marking`, in `Tables/Markings.lean`, `def:table-marking`) is a
sub-presheaf of the globular set `[T]` that is not all of `[T]`; its marks (`S.IsMark x`) are
the cells of `[T]` that do not lie in `S`. In the same file, `S.leastDim` is the least mark
dimension `ℓ(S)`, the least dimension of a mark, and `S.IsLowest x` says that `x` is a lowest
mark, that is, a mark of dimension `ℓ(S)` (`def:marking-least-dim`); the set of lowest marks is
written `L_S`.

A thick `n`-run `[p, q]` (`Table.IsThickRun n p q`, in `Tables/SubBlocks.lean`,
`def:table-thick-run`) is an `n`-run with long label `a_i > n` at every position `i` with
`p ≤ i ≤ q`, and `T.chainLength n p q` is its chain length `r` (`def:table-sub-blocks`). For a
proof `R` of it, `R.chainCell l` is the chain cell `c_l`, an `n`-cell of `[T]`
(`Tables/ChainList.lean`, `def:table-chain-cells`); it is defined at every natural number `l`,
with the value `c_r` for `l ≥ r`, and only the cells with `l ≤ r` enter this file.

For a property `P` of natural numbers, `countBelow P b` is the number of natural numbers `j < b`
with `P j`, and `nthBelow P b e` is the `e`-th natural number below `b` with `P`, counting from
`0`, or `b` when fewer than `e + 1` natural numbers below `b` have `P` (both in
`Prerequisites/ElementaryNat.lean`, without a blueprint node).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Table.Marking

variable {T : Table}

/-- The number of lowest marks of a chain (`def:marking-chain-lowest`). Let `S` be a marking of a
table `T`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and
chain cells `c_0, …, c_r`. The number `N` of lowest marks of the chain is the number of indices
`l ≤ r` with `c_l ∈ L_S`. -/
noncomputable def chainLowCount (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q) : Nat :=
  countBelow (fun l => S.IsLowest (R.chainCell l)) (T.chainLength n p q + 1)

/-- The indices of the lowest marks of a chain (`def:marking-chain-lowest`). Let `S` be a
marking of a table `T`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain
length `r` and chain cells `c_0, …, c_r`. The index `l_1` is the least `l ≤ r` with
`c_l ∈ L_S`, and `l_{i+1}`, for `i ≥ 1`, is the least `l` with `l_i < l ≤ r` and `c_l ∈ L_S`; in
both cases the value is `r + 1` when there is no such `l`. The indices are numbered from `0` in
Lean: `S.chainLowIndex R i` is `l_{i+1}` (`rem:marking-chain-lowest`). -/
noncomputable def chainLowIndex (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q)
    (i : Nat) : Nat :=
  nthBelow (fun l => S.IsLowest (R.chainCell l)) (T.chainLength n p q + 1) i

/-- The defining equation of the number `N` of lowest marks of a chain, as a count. -/
theorem chainLowCount_def (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q) :
    S.chainLowCount R
      = countBelow (fun l => S.IsLowest (R.chainCell l)) (T.chainLength n p q + 1) :=
  rfl

/-- The defining equation of the indices of the lowest marks of a chain, as a listing. -/
theorem chainLowIndex_def (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q) (i : Nat) :
    S.chainLowIndex R i
      = nthBelow (fun l => S.IsLowest (R.chainCell l)) (T.chainLength n p q + 1) i := rfl

/-- The listed cells are lowest marks (`lem:marking-chain-lowest` (a)). Let `S` be a marking of
a table `T`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and
chain cells `c_0, …, c_r`, and let `N` and `l_1, l_2, …` be the number and the indices of the
lowest marks of the chain. For `1 ≤ i ≤ N`, we have `l_i ≤ r` and `c_{l_i} ∈ L_S`. In Lean the
index `i` runs over `i < N` and denotes `l_{i+1}`. -/
theorem chainLowIndex_spec (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q) {i : Nat}
    (hi : i < S.chainLowCount R) :
    S.chainLowIndex R i ≤ T.chainLength n p q ∧ S.IsLowest (R.chainCell (S.chainLowIndex R i)) :=
  ⟨Nat.le_of_lt_succ (nthBelow_lt_prop _ _ hi).left, (nthBelow_lt_prop _ _ hi).right⟩

/-- The indices of the lowest marks increase (`lem:marking-chain-lowest` (b)). Let `S` be a
marking of a table `T`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain
length `r`, and let `N` and `l_1, l_2, …` be the number and the indices of the lowest marks of
its chain. For `1 ≤ i ≤ N`, we have `l_i < l_{i+1}`; at `i = N` the right side is the value
`r + 1` of a search that finds no lowest mark. In Lean the index `i` runs over `i < N` and the
conclusion is `l_{i+1} < l_{i+2}`. -/
theorem chainLowIndex_lt_succ (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q) {i : Nat}
    (hi : i < S.chainLowCount R) : S.chainLowIndex R i < S.chainLowIndex R (i + 1) :=
  nthBelow_lt_succ _ _ hi

/-- Every lowest mark of the chain is listed (`lem:marking-chain-lowest` (c)). Let `S` be a
marking of a table `T`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain
length `r` and chain cells `c_0, …, c_r`, and let `N` and `l_1, l_2, …` be the number and the
indices of the lowest marks of the chain. Let `l ≤ r` with `c_l ∈ L_S`, and let `i` be the number
of indices `l' < l` with `c_{l'} ∈ L_S`. Then `i < N` and `l_{i+1} = l`; in Lean the second
conclusion reads `S.chainLowIndex R i = l`, by the numbering from `0`. -/
theorem chainLowIndex_of_isLowest (S : T.Marking) {n p q : Nat} (R : T.IsThickRun n p q)
    {l : Nat} (hl : l ≤ T.chainLength n p q) (hlow : S.IsLowest (R.chainCell l)) :
    countBelow (fun l' => S.IsLowest (R.chainCell l')) l < S.chainLowCount R ∧
      S.chainLowIndex R (countBelow (fun l' => S.IsLowest (R.chainCell l')) l) = l :=
  ⟨countBelow_lt_of _ hlow (Nat.lt_succ_of_le hl),
    nthBelow_countBelow_of _ _ (Nat.lt_succ_of_le hl) hlow⟩

end Table.Marking

end HomotopyHypothesis.Globular
