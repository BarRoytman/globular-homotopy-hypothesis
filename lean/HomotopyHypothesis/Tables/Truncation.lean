import HomotopyHypothesis.Globular.TableDisks
import HomotopyHypothesis.Prerequisites.SubPresheaf

/-!
# Kept positions and the source truncation of a table

This file formalizes the first three subsections of the blueprint section "Source truncation"
(`sec:tablecells-truncation`) of the chapter "Tables and their cells": the kept positions of a
table at a natural number (`def:table-kept-positions`, `lem:table-kept-count`,
`lem:table-kept-positions`, `lem:table-kept-blocks`), the source truncation of a table
(`def:table-truncate`) and the bound on its dimension (`lem:table-truncate-dim`), and the
sub-presheaf `[U]_{<q}` of the cells of `[U]` of dimension less than `q` (`Table.cellsBelow`,
`def:table-cells-below`). The truncation map is in `Tables/TruncationMap.lean`.

Let `U` be a table of width `k`, with long labels `a_i` and short labels `b_j`, and let `q` be a
natural number. The number `h` of natural numbers `j < k` with `b_j < q` is `Table.truncWidth`,
and the kept positions `p_0, p_1, …` of `U` at `q` are `Table.keptPos`. The numbers
`p_0 < p_1 < ⋯ < p_{h-1}` are the natural numbers `j < k` with `b_j < q` in increasing order, and
`p_h = k` (`rem:table-kept-positions-list`). The source truncation `U_{≤q}` (`Table.truncate`) is
the table of width `h`
`U_{≤q} = (min(a_{p_0}, q), b_{p_0}, min(a_{p_1}, q), …, b_{p_{h-1}}, min(a_{p_h}, q))`,
and `Table.dim_truncate_le` proves that `dim U_{≤q} ≤ q`.

The formalization follows the blueprint, with three differences of encoding. The kept positions
form a function on all natural numbers: the listing `nthBelow` of the natural numbers below `k`
with `b_j < q`, whose value at every `e > h` is `k`; no statement uses those values
(`rem:table-kept-positions-list`). Part (a) of `lem:table-kept-blocks` assumes `p_{e-1} < j` only
when `e ≥ 1`, and `Table.le_shortAt_of_lt_keptPos` takes this hypothesis as an implication from
each equation `e = e' + 1`. The two inequalities that make the labels of `U_{≤q}` a table are
the lemmas `Table.truncate_short_lt_long` and `Table.truncate_short_lt_long_succ`
(`lem:table-truncate-labels`), which the definition `Table.truncate` uses.

The bounds `Table.keptPos_le_width` (`p_e ≤ k` for every `e`) and `Table.keptPos_lt_width`
(`p_e < k` for `e < h`) are `lem:table-kept-bounds`. The remaining declarations
without a blueprint node are unfolding equations of the definitions of this file, among them
`Table.mem_cellsBelow`.

## Background

For a table `T` of width `k`, the long label at a natural number `i` (`Table.longAt`, in
`Globular/TableLabels.lean`, `def:table-labels-at`) is `a_i` if `i ≤ k` and `0` if `i > k`; the short
label at `j` (`Table.shortAt`) is `b_j` if `j < k` and `0` if `j ≥ k`. The long vertex `L_i` of
the zigzag graph is `Sum.inl i` and the short vertex `S_j` is `Sum.inr j`, so
`T.label (Sum.inl i)` is `a_i` and `T.label (Sum.inr j)` is `b_j`; a hypothesis `i < k + 1` says
that `i ≤ k` is a position. The dimension `dim T` (`Table.dim`, `def:table-dim`) is the largest
long label of `T`. For a property `P` of natural numbers (`Prerequisites/ElementaryNat.lean`),
`countBelow P r` is the number of natural numbers `j < r` with `P j`, and `nthBelow P b e` is the
`e`-th natural number below `b` with `P`, counting from `0`, and `b` when fewer than `e + 1`
natural numbers below `b` have `P`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The number of kept positions before the last (blueprint `def:table-kept-positions`): for a
table `U` of width `k` and a natural number `q`, the number `h` of natural numbers `j < k` with
`b_j < q`. It is the width of the source truncation `U_{≤q}`. -/
noncomputable def Table.truncWidth (U : Table) (q : Nat) : Nat :=
  countBelow (fun j => U.shortAt j < q) U.width

/-- The unfolding equation of `Table.truncWidth`, for rewriting. -/
theorem Table.truncWidth_def (U : Table) (q : Nat) :
    U.truncWidth q = countBelow (fun j => U.shortAt j < q) U.width := rfl

/-- The kept positions `p_0, p_1, …` of a table `U` of width `k` at a natural number `q`
(blueprint `def:table-kept-positions`): `p_0` is the least natural number `j < k` with `b_j < q`,
and `p_{e+1}` is the least natural number `j` with `p_e < j < k` and `b_j < q`; in both cases the
value is `k` if there is no such `j`. As a function on all natural numbers it takes the value `k`
at every `e > h`, where `h` is `Table.truncWidth` (`rem:table-kept-positions-list`). -/
noncomputable def Table.keptPos (U : Table) (q : Nat) : Nat → Nat :=
  nthBelow (fun j => U.shortAt j < q) U.width

/-- The unfolding equation of `Table.keptPos`, for rewriting. -/
theorem Table.keptPos_def (U : Table) (q e : Nat) :
    U.keptPos q e = nthBelow (fun j => U.shortAt j < q) U.width e := rfl

/-- The kept positions, part (a) (blueprint `lem:table-kept-positions`). Let `U` be a table of
width `k`, let `q` be a natural number, and let `h` be the number of natural numbers `j < k` with
`b_j < q`. For every natural number `e < h`, the kept positions satisfy `p_e < p_{e+1}`. -/
theorem Table.keptPos_lt_succ (U : Table) (q : Nat) {e : Nat} (he : e < U.truncWidth q) :
    U.keptPos q e < U.keptPos q (e + 1) :=
  nthBelow_lt_succ _ _ he

/-- The kept positions, part (b) (blueprint `lem:table-kept-positions`). Let `U` be a table of
width `k`, let `q` be a natural number, and let `h` be the number of natural numbers `j < k` with
`b_j < q`. Then the kept position `p_h` is `k`. -/
theorem Table.keptPos_truncWidth (U : Table) (q : Nat) : U.keptPos q (U.truncWidth q) = U.width :=
  nthBelow_countBelow _ _

/-- Let `U` be a table of width `k` and let `q` be a natural number. Every kept position of `U` at
`q` is at most the width: `p_e ≤ k` for every natural number `e` (blueprint
`lem:table-kept-bounds` (a)). -/
theorem Table.keptPos_le_width (U : Table) (q e : Nat) : U.keptPos q e ≤ U.width :=
  nthBelow_le _ _ e

/-- Let `U` be a table of width `k`, let `q` be a natural number, and let `h` be the number of
natural numbers `j < k` with `b_j < q`. For every natural number `e < h`, the kept position `p_e`
is less than `k` (blueprint `lem:table-kept-bounds` (b)). -/
theorem Table.keptPos_lt_width (U : Table) (q : Nat) {e : Nat} (he : e < U.truncWidth q) :
    U.keptPos q e < U.width :=
  (nthBelow_lt_prop _ _ he).left

/-- The kept positions, part (c) (blueprint `lem:table-kept-positions`). Let `U` be a table of
width `k`, let `q` be a natural number, and let `h` be the number of natural numbers `j < k` with
`b_j < q`. For every natural number `e < h`, the short label at the kept position `p_e` satisfies
`b_{p_e} < q`. -/
theorem Table.shortAt_keptPos_lt (U : Table) (q : Nat) {e : Nat} (he : e < U.truncWidth q) :
    U.shortAt (U.keptPos q e) < q :=
  (nthBelow_lt_prop _ _ he).right

/-- Counting below a kept position (blueprint `lem:table-kept-count`). Let `U` be a table of width
`k`, let `q` be a natural number, and let `h` be the number of natural numbers `j < k` with
`b_j < q`. For every natural number `e ≤ h`, exactly `e` natural numbers `j < p_e` satisfy
`b_j < q`. -/
theorem Table.countBelow_keptPos (U : Table) (q : Nat) {e : Nat} (he : e ≤ U.truncWidth q) :
    countBelow (fun j => U.shortAt j < q) (U.keptPos q e) = e :=
  countBelow_nthBelow _ _ e he

/-- Short labels between kept positions, part (a) (blueprint `lem:table-kept-blocks`). Let `U` be
a table, let `q` be a natural number, and let `e` and `j` be natural numbers with `j < p_e`, and
with `p_{e-1} < j` if `e ≥ 1`. Then `q ≤ b_j`. The hypothesis `hj'` is the condition for `e ≥ 1`:
it says that `p_{e'} < j` for every natural number `e'` with `e = e' + 1`. -/
theorem Table.le_shortAt_of_lt_keptPos (U : Table) (q : Nat) {e j : Nat}
    (hj : j < U.keptPos q e) (hj' : ∀ e' : Nat, e = e' + 1 → U.keptPos q e' < j) :
    q ≤ U.shortAt j := by
  -- The kept position `p_e` is the value of a search for a short label less than `q`, from `0` if
  -- `e = 0` and from `p_{e-1} + 1` otherwise; `j` lies between the start and the value.
  cases e with
  | zero =>
    exact Nat.le_of_not_lt (not_of_lt_firstFrom (fun j => U.shortAt j < q) (Nat.zero_le j) hj)
  | succ e' =>
    exact Nat.le_of_not_lt (not_of_lt_firstFrom (fun j => U.shortAt j < q) (hj' e' rfl) hj)

/-- Short labels between kept positions, part (b) (blueprint `lem:table-kept-blocks`). Let `U` be
a table of width `k`, let `q` be a natural number, and let `h` be the number of natural numbers
`j < k` with `b_j < q`. For every position `i ≤ k` there is a natural number `e ≤ h` such that
`i ≤ p_e` and `q ≤ b_j` for every natural number `j` with `i ≤ j < p_e`. -/
theorem Table.exists_keptPos_block (U : Table) (q : Nat) {i : Nat} (hi : i < U.width + 1) :
    ∃ e : Nat, e ≤ U.truncWidth q ∧ i ≤ U.keptPos q e ∧
      ∀ j : Nat, i ≤ j → j < U.keptPos q e → q ≤ U.shortAt j := by
  -- Take for `e` the number of natural numbers `j < i` with `b_j < q`. Then `e ≤ h`, and exactly
  -- `e` natural numbers below `p_e` have this property (`lem:table-kept-count`).
  have hc : countBelow (fun j => U.shortAt j < q) i ≤ U.truncWidth q :=
    countBelow_mono _ i U.width (Nat.le_of_lt_succ hi)
  have hcnt : countBelow (fun j => U.shortAt j < q)
      (U.keptPos q (countBelow (fun j => U.shortAt j < q) i))
        = countBelow (fun j => U.shortAt j < q) i := U.countBelow_keptPos q hc
  refine ⟨countBelow (fun j => U.shortAt j < q) i, hc, ?_, ?_⟩
  -- First, `i ≤ p_e`. Suppose instead that `p_e < i`, and split on `e = h` or `e < h`.
  · refine Nat.le_of_not_lt (fun hlt => ?_)
    cases Nat.eq_or_lt_of_le hc with
    -- Case `e = h`: then `p_e = k`, and `k < i ≤ k` is impossible.
    | inl heq =>
      have hk : U.keptPos q (countBelow (fun j => U.shortAt j < q) i) = U.width := by
        rw [heq]
        exact U.keptPos_truncWidth q
      rw [hk] at hlt
      exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hi)) (Nat.lt_irrefl _)
    -- Case `e < h`: then `b_{p_e} < q`, so more than `e` natural numbers below `i` satisfy
    -- `b_j < q`, against the choice of `e`.
    | inr hlt' =>
      have h := countBelow_lt_of (fun j => U.shortAt j < q) (U.shortAt_keptPos_lt q hlt') hlt
      rw [hcnt] at h
      exact Nat.lt_irrefl _ h
  -- Second, a natural number `j` with `i ≤ j < p_e` and `b_j < q` would make the number of
  -- natural numbers below `j` with this property at least `e` and less than `e`.
  · intro j h1 h2
    refine Nat.le_of_not_lt (fun hP => ?_)
    have hA := countBelow_mono (fun j => U.shortAt j < q) i j h1
    have hB := countBelow_lt_of (fun j => U.shortAt j < q) hP h2
    rw [hcnt] at hB
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hA hB)

/-- The first inequality of `lem:table-truncate-labels`. Let `U` be a table of width `k`, let
`q` be a natural number, and let `h` be the number of natural numbers `j < k` with `b_j < q`. For
every natural number `e < h`, `b_{p_e} < min(a_{p_e}, q)`. -/
theorem Table.truncate_short_lt_long (U : Table) (q : Nat) {e : Nat} (he : e < U.truncWidth q) :
    U.shortAt (U.keptPos q e) < min (U.longAt (U.keptPos q e)) q :=
  Nat.le_min.mpr ⟨U.shortAt_lt_longAt (U.keptPos_lt_width q he), U.shortAt_keptPos_lt q he⟩

/-- The second inequality of `lem:table-truncate-labels`. Let `U` be a table of width `k`,
let `q` be a natural number, and let `h` be the number of natural numbers `j < k` with `b_j < q`.
For every natural number `e < h`, `b_{p_e} < min(a_{p_{e+1}}, q)`. -/
theorem Table.truncate_short_lt_long_succ (U : Table) (q : Nat) {e : Nat}
    (he : e < U.truncWidth q) :
    U.shortAt (U.keptPos q e) < min (U.longAt (U.keptPos q (e + 1))) q := by
  refine Nat.le_min.mpr ⟨?_, U.shortAt_keptPos_lt q he⟩
  -- It remains to show `b_{p_e} < a_{p_{e+1}}`. Write `p_{e+1} = p_e + m + 1` and split on `m`.
  have hw : U.keptPos q (e + 1) ≤ U.width := U.keptPos_le_width q (e + 1)
  refine Exists.elim (Nat.exists_eq_add_of_lt (U.keptPos_lt_succ q he)) (fun m hm => ?_)
  cases m with
  -- Case `p_{e+1} = p_e + 1`: the inequality `b_{p_e} < a_{p_e + 1}` of the table `U`.
  | zero =>
    rw [hm]
    exact U.shortAt_lt_longAt_succ (U.keptPos_lt_width q he)
  -- Case `p_{e+1} > p_e + 1`: the position `j = p_{e+1} - 1` lies strictly between `p_e` and
  -- `p_{e+1}`, so `b_{p_e} < q ≤ b_j < a_{j+1} = a_{p_{e+1}}` by `lem:table-kept-blocks` (a).
  | succ m' =>
    have hj : U.keptPos q e + m' + 1 < U.keptPos q (e + 1) := by
      rw [hm]
      exact Nat.lt_succ_self _
    have hjw : U.keptPos q e + m' + 1 < U.width := Nat.lt_of_lt_of_le hj hw
    have hq : q ≤ U.shortAt (U.keptPos q e + m' + 1) :=
      U.le_shortAt_of_lt_keptPos q hj (fun e' he' => by
        have hee : e = e' := Nat.add_right_cancel he'
        rw [← hee]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ m'))
    have hl : U.shortAt (U.keptPos q e + m' + 1) < U.longAt (U.keptPos q e + m' + 1 + 1) :=
      U.shortAt_lt_longAt_succ hjw
    rw [hm]
    exact Nat.lt_trans (Nat.lt_of_lt_of_le (U.shortAt_keptPos_lt q he) hq) hl

/-- The source truncation (blueprint `def:table-truncate`). Let `U` be a table of width `k`, let
`q` be a natural number, let `h` be the number of natural numbers `j < k` with `b_j < q`, and let
`p_0, p_1, …` be the kept positions of `U` at `q`. The source truncation of `U` at `q` is the
table of width `h`
`U_{≤q} = (min(a_{p_0}, q), b_{p_0}, min(a_{p_1}, q), …, b_{p_{h-1}}, min(a_{p_h}, q))`.
It is built by `Table.ofLabels` from two sequences indexed by all natural numbers, whose terms
past the width do not enter the table. -/
noncomputable def Table.truncate (U : Table) (q : Nat) : Table :=
  Table.ofLabels (U.truncWidth q) (fun e => min (U.longAt (U.keptPos q e)) q)
    (fun e => U.shortAt (U.keptPos q e))
    (fun _ he => U.truncate_short_lt_long q he) (fun _ he => U.truncate_short_lt_long_succ q he)

/-- The source truncation `U_{≤q}` has width `h`, the number of natural numbers `j < k` with
`b_j < q`; an unfolding equation of `Table.truncate`. -/
theorem Table.truncate_width (U : Table) (q : Nat) : (U.truncate q).width = U.truncWidth q := rfl

/-- The long label of `U_{≤q}` at a position `e ≤ h` is `min(a_{p_e}, q)`; an unfolding equation
of `Table.truncate`. -/
theorem Table.truncate_long (U : Table) (q : Nat) (e : Fin ((U.truncate q).width + 1)) :
    (U.truncate q).label (Sum.inl e) = min (U.longAt (U.keptPos q e.val)) q := rfl

/-- The short label of `U_{≤q}` at a natural number `e < h` is `b_{p_e}`; an unfolding equation of
`Table.truncate`. -/
theorem Table.truncate_short (U : Table) (q : Nat) (e : Fin (U.truncate q).width) :
    (U.truncate q).label (Sum.inr e) = U.shortAt (U.keptPos q e.val) := rfl

/-- The dimension of a source truncation (blueprint `lem:table-truncate-dim`). Let `U` be a table
and let `q` be a natural number. Then `dim U_{≤q} ≤ q`. -/
theorem Table.dim_truncate_le (U : Table) (q : Nat) : (U.truncate q).dim ≤ q :=
  -- Every long label `min(a_{p_e}, q)` is at most `q`; apply `lem:table-dim` (b).
  (U.truncate q).dim_le_of (fun _ => Nat.min_le_right _ _)

/-! ### The cells below a dimension -/

/-- **The cells below a dimension** (blueprint `def:table-cells-below`). For a table `U` and a
natural number `q`, the sub-presheaf `[U]_{<q}` of `[U]` with `([U]_{<q})_n = [U]_n` if `n < q`
and `([U]_{<q})_n = ∅` if `n ≥ q`. It is closed under restriction because a morphism of globes
`D_m → D_n` has `m ≤ n` (`lem:globe-hom-descend`). A sub-presheaf of `[U]`
(`SubPresheaf U.cellSet`, `def:sub-presheaf`) is given by a membership predicate on each set
`[U]_n`. -/
def Table.cellsBelow (U : Table) (q : Nat) : SubPresheaf U.cellSet where
  mem n _ := Nat.lt n q
  restrict_mem f _ h := Nat.lt_of_le_of_lt (Globe.le_of_hom f) h

/-- An `n`-cell of `[U]` lies in `[U]_{<q}` if and only if `n < q`; it holds by definition. -/
theorem Table.mem_cellsBelow (U : Table) (q n : Nat) (x : U.Cells n) :
    (U.cellsBelow q).mem n x ↔ n < q := Iff.rfl

end HomotopyHypothesis.Globular
