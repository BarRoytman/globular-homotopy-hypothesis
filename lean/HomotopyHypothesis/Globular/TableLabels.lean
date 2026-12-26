import HomotopyHypothesis.Globular.Table
import HomotopyHypothesis.Prerequisites.ElementaryNat

/-!
# Labels and dimension of a table

This file reads the labels of a table at every natural number, builds a table from two sequences
of labels, and defines the dimension of a table. It formalizes the section "Labels and dimension"
(`sec:tablecells-labels`) of the chapter "Globular extensions": def:table-labels-at,
def:table-of-labels, def:table-dim, lem:table-dim and lem:point-table-dim.

Let `T` be a table of width `k`, with long labels `a_i = T(L_i)` for `i ≤ k` and short labels
`b_j = T(S_j)` for `j < k`. The long label of `T` at a natural number `i` (`Table.longAt`) is
`a_i` for `i ≤ k` and `0` for `i > k`; the short label at `j` (`Table.shortAt`) is `b_j` for
`j < k` and `0` for `j ≥ k`. These two functions take no proof that the position lies below the
width, so the later files on the cells of tables state their results about labels for all
natural numbers (rem:table-labels-at). The table `(α_0, β_0, α_1, …, β_{w-1}, α_w)` with given labels is
`Table.ofLabels`, and the dimension `dim T = max {a_i : i ≤ k}` is `Table.dim`. The three bounds
of lem:table-dim are `Table.label_le_dim` (part (a)), `Table.dim_le_of` (part (b)) and
`Table.longAt_le_dim` (part (c)), and the bound `dim ⟨n⟩ ≤ n` for the point table `⟨n⟩` of
lem:point-table-dim is `Table.dim_point_le`.

The formalization follows the blueprint. The dimension is the recursive maximum of
rem:table-dim, and parts (a) and (b) of lem:table-dim are the two properties of that maximum
proved in `Prerequisites/ElementaryNat.lean`. The other declarations are unfolding equations of
`Table.ofLabels`, the reading of the labels below the width, and the inequalities `b_j < a_j`
and `b_j < a_{j+1}` of def:table restated for labels read at natural numbers
(rem:table-labels-at); no blueprint node names them.

## Background

The vertices of the zigzag graph `Γ_k` (def:zigzag, `Prerequisites/Zigzag.lean`) are the terms of
`Zigzag.Vert k`, the disjoint union `Fin (k + 1) ⊕ Fin k`. The term `Sum.inl ⟨i, h⟩` is the long
vertex `L_i`, where `h : i < k + 1` says that `i ≤ k`, and `Sum.inr ⟨j, h⟩` is the short vertex
`S_j`, where `h : j < k`. So `T.label (Sum.inl ⟨i, h⟩)` is `a_i`, `T.label (Sum.inr ⟨j, h⟩)` is
`b_j`, and `T.width` is `k`.

For natural numbers `g(0), …, g(r - 1)`, the maximum `finMax r g` (`Prerequisites/ElementaryNat.lean`)
is defined by recursion on `r`:
`M_0 = 0` and `M_{r+1} = max (g(r), M_r)`.
The lemma `le_finMax` says that `g(i) ≤ M_r` for every `i < r`, and `finMax_le_of` says that
`M_r ≤ m` whenever `g(i) ≤ m` for every `i < r`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The long label of a table `T` of width `k` at a natural number `i`: the label `a_i = T(L_i)`
if `i ≤ k`, and `0` if `i > k` (blueprint def:table-labels-at). -/
def Table.longAt (T : Table) (i : Nat) : Nat :=
  if h : i < T.width + 1 then T.label (Sum.inl ⟨i, h⟩) else 0

/-- The short label of a table `T` of width `k` at a natural number `j`: the label `b_j = T(S_j)`
if `j < k`, and `0` if `j ≥ k` (blueprint def:table-labels-at). -/
def Table.shortAt (T : Table) (j : Nat) : Nat :=
  if h : j < T.width then T.label (Sum.inr ⟨j, h⟩) else 0

/-- For a table `T` of width `k` and a natural number `i ≤ k`, the long label of `T` at `i` is
`T(L_i)` (blueprint def:table-labels-at). -/
theorem Table.longAt_of_lt (T : Table) {i : Nat} (h : i < T.width + 1) :
    T.longAt i = T.label (Sum.inl ⟨i, h⟩) :=
  dite_eq_left h

/-- For a table `T` of width `k` and a natural number `j < k`, the short label of `T` at `j` is
`T(S_j)`, the first case of def:table-labels-at. -/
theorem Table.shortAt_of_lt (T : Table) {j : Nat} (h : j < T.width) :
    T.shortAt j = T.label (Sum.inr ⟨j, h⟩) :=
  dite_eq_left h

/-- The table with given labels (blueprint def:table-of-labels). Let `w` be a natural number and
let `α_0, α_1, …` and `β_0, β_1, …` be natural numbers such that `β_j < α_j` and
`β_j < α_{j+1}` for every `j < w`. The table `(α_0, β_0, α_1, …, β_{w-1}, α_w)` is the table of
width `w` with `T(L_i) = α_i` for `i ≤ w` and `T(S_j) = β_j` for `j < w`.

The labels are given as two sequences `long = (α_i)` and `short = (β_j)` indexed by all natural
numbers. The terms `α_i` with `i > w` and `β_j` with `j ≥ w` do not enter the table
(rem:table-of-labels). -/
def Table.ofLabels (w : Nat) (long short : Nat → Nat)
    (hl : ∀ j : Nat, j < w → short j < long j)
    (hr : ∀ j : Nat, j < w → short j < long (j + 1)) : Table where
  width := w
  label
    | Sum.inl i => long i.val
    | Sum.inr j => short j.val
  edge_lt e := by
    -- The two kinds of edges of `Γ_w`: the left edge `λ_j : S_j → L_j` needs `β_j < α_j`, and
    -- the right edge `ρ_j : S_j → L_{j+1}` needs `β_j < α_{j+1}`.
    cases e with
    | left j => exact hl j.val j.isLt
    | right j => exact hr j.val j.isLt

/-- The table `(α_0, β_0, …, β_{w-1}, α_w)` has width `w`; an unfolding equation of
`Table.ofLabels`. -/
theorem Table.ofLabels_width (w : Nat) (long short : Nat → Nat)
    (hl : ∀ j : Nat, j < w → short j < long j)
    (hr : ∀ j : Nat, j < w → short j < long (j + 1)) :
    (Table.ofLabels w long short hl hr).width = w := rfl

/-- The table `(α_0, β_0, …, β_{w-1}, α_w)` has the label `α_i` at the long vertex `L_i` for every
`i ≤ w`; an unfolding equation of `Table.ofLabels`. -/
theorem Table.ofLabels_long (w : Nat) (long short : Nat → Nat)
    (hl : ∀ j : Nat, j < w → short j < long j)
    (hr : ∀ j : Nat, j < w → short j < long (j + 1)) (i : Fin (w + 1)) :
    (Table.ofLabels w long short hl hr).label (Sum.inl i) = long i.val := rfl

/-- The table `(α_0, β_0, …, β_{w-1}, α_w)` has the label `β_j` at the short vertex `S_j` for
every `j < w`; an unfolding equation of `Table.ofLabels`. -/
theorem Table.ofLabels_short (w : Nat) (long short : Nat → Nat)
    (hl : ∀ j : Nat, j < w → short j < long j)
    (hr : ∀ j : Nat, j < w → short j < long (j + 1)) (j : Fin w) :
    (Table.ofLabels w long short hl hr).label (Sum.inr j) = short j.val := rfl

/-- For a natural number `i ≤ w`, the long label of the table `(α_0, β_0, …, β_{w-1}, α_w)` at
`i` is `α_i`. -/
theorem Table.ofLabels_longAt (w : Nat) (long short : Nat → Nat)
    (hl : ∀ j : Nat, j < w → short j < long j)
    (hr : ∀ j : Nat, j < w → short j < long (j + 1)) {i : Nat} (hi : i < w + 1) :
    (Table.ofLabels w long short hl hr).longAt i = long i :=
  Table.longAt_of_lt _ hi

/-- For a natural number `j < w`, the short label of the table `(α_0, β_0, …, β_{w-1}, α_w)` at
`j` is `β_j`. -/
theorem Table.ofLabels_shortAt (w : Nat) (long short : Nat → Nat)
    (hl : ∀ j : Nat, j < w → short j < long j)
    (hr : ∀ j : Nat, j < w → short j < long (j + 1)) {j : Nat} (hj : j < w) :
    (Table.ofLabels w long short hl hr).shortAt j = short j :=
  Table.shortAt_of_lt _ hj

/-- The dimension of a table `T` of width `k`, its largest long label (blueprint def:table-dim):
`dim T = max {a_i : i ≤ k}`. It is computed as the recursive maximum `finMax` of the `k + 1`
long labels `a_0, …, a_k` (rem:table-dim). -/
def Table.dim (T : Table) : Nat :=
  finMax (T.width + 1) (fun i => T.label (Sum.inl i))

/-- The unfolding equation of `Table.dim`, for rewriting. -/
theorem Table.dim_def (T : Table) :
    T.dim = finMax (T.width + 1) (fun i => T.label (Sum.inl i)) := rfl

/-- Bounds for the dimension, part (a) (blueprint lem:table-dim). Let `T` be a table of width `k`.
For every position `i ≤ k`, the long label `a_i` satisfies `a_i ≤ dim T`. -/
theorem Table.label_le_dim (T : Table) (i : Fin (T.width + 1)) :
    T.label (Sum.inl i) ≤ T.dim :=
  le_finMax (T.width + 1) (fun i => T.label (Sum.inl i)) i

/-- Bounds for the dimension, part (b) (blueprint lem:table-dim). Let `T` be a table of width `k`
and let `m` be a natural number such that `a_i ≤ m` for every position `i ≤ k`. Then
`dim T ≤ m`. -/
theorem Table.dim_le_of (T : Table) {m : Nat}
    (h : ∀ i : Fin (T.width + 1), T.label (Sum.inl i) ≤ m) : T.dim ≤ m :=
  finMax_le_of (T.width + 1) (fun i => T.label (Sum.inl i)) h

/-- Bounds for the dimension, part (c) (blueprint lem:table-dim). Let `T` be a table. For every
natural number `i`, the long label of `T` at `i` is at most `dim T`. -/
theorem Table.longAt_le_dim (T : Table) (i : Nat) : T.longAt i ≤ T.dim := by
  cases Nat.lt_or_ge i (T.width + 1) with
  -- Case `i ≤ k`: the label at `i` is `a_i`, and part (a) applies.
  | inl h => rw [T.longAt_of_lt h]; exact T.label_le_dim ⟨i, h⟩
  -- Case `i > k`: the label at `i` is `0`.
  | inr h =>
    have h0 : T.longAt i = 0 := dite_eq_right (Nat.not_lt_of_ge h)
    rw [h0]
    exact Nat.zero_le _

/-- **Dimension of a point table** (blueprint `lem:point-table-dim`). For every `n ≥ 0`, the point
table `⟨n⟩` satisfies `dim ⟨n⟩ ≤ n`. Its only long label is `n`. -/
theorem Table.dim_point_le (n : Nat) : (Table.point n).dim ≤ n :=
  Table.dim_le_of (Table.point n) (fun _ => Nat.le_refl n)

/-- For a table `T` of width `k` and a natural number `j < k`, the short label of `T` at `j` is
less than its long label at `j`: the inequality `b_j < a_j` of def:table, for the labels read at
natural numbers (rem:table-labels-at). -/
theorem Table.shortAt_lt_longAt (T : Table) {j : Nat} (h : j < T.width) :
    T.shortAt j < T.longAt j := by
  rw [T.shortAt_of_lt h, T.longAt_of_lt (Nat.lt_succ_of_lt h)]
  exact T.edge_lt (Zigzag.Edge.left ⟨j, h⟩)

/-- For a table `T` of width `k` and a natural number `j < k`, the short label of `T` at `j` is
less than its long label at `j + 1`: the inequality `b_j < a_{j+1}` of def:table, for the labels
read at natural numbers (rem:table-labels-at). -/
theorem Table.shortAt_lt_longAt_succ (T : Table) {j : Nat} (h : j < T.width) :
    T.shortAt j < T.longAt (j + 1) := by
  rw [T.shortAt_of_lt h, T.longAt_of_lt (Nat.succ_lt_succ h)]
  exact T.edge_lt (Zigzag.Edge.right ⟨j, h⟩)

end HomotopyHypothesis.Globular
