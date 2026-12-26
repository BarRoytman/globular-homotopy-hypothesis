import HomotopyHypothesis.Globular.TableDisks

/-!
# Inserting disks in front of positions of a table

Let `T` be a table of width `k`, with long labels `a_0, …, a_k` and short labels
`b_0, …, b_{k-1}`. Insertion data `D` for `T` consist of a natural number `d`, the level, and a
natural number `N(p)` for every natural number `p`, such that every position `p ≤ k` with
`N(p) > 0` satisfies `d < a_p`, and also `b_{p-1} < d` if `p ≥ 1`. The table `insert(T; D)` is
obtained from `T` by inserting `N(p)` pairs of labels `d + 1, d` in front of each long label
`a_p`; around a position `p` of `T` its labels read
`(…, b_{p-1}, d+1, d, …, d+1, d, a_p, b_p, …)`.
This file defines insertion data, their offsets and the table `insert(T; D)`, and proves that the
labels of `insert(T; D)` satisfy the two edge conditions of a table.

The file formalizes the first part of the subsection "Inserting disks" of the blueprint section
"Raising positions and inserting disks" (sec:tablecells-operations): def:table-insert-data
(`Table.InsertDisksData`, `InsertDisksData.offset`, `InsertDisksData.blockOf`),
def:table-insert-labels (`InsertDisksData.insertWidth`, `InsertDisksData.longLabel`,
`InsertDisksData.shortLabel`), lem:table-insert-blocks, lem:table-insert-block-labels and
def:table-insert-disks (`Table.insertDisks`). The old and inserted positions and the old and
inserted disks (def:table-insert-disks-positions and the results that follow it) are in
`Tables/InsertDisksPositions.lean`.

The offsets are the natural numbers `offset(p)` defined by `offset(0) = 0` and
`offset(p + 1) = offset(p) + N(p) + 1`. The positions `0, …, w` of `insert(T; D)`, where
`w = offset(k) + N(k)` is its width, are grouped in blocks: the block of a position `p ≤ k` of
`T` consists of the numbers `offset(p) + o` with `0 ≤ o ≤ N(p)`. The long label at
`offset(p) + o` is `d + 1` if `o < N(p)` and `a_p` if `o = N(p)`; the short label there is `d` if
`o < N(p)` and `b_p` if `o = N(p)`.

As in the blueprint, the block index of a natural number `P`, the number of `p' < k` with
`offset(p' + 1) ≤ P` (`InsertDisksData.blockOf`), decodes `P`: the labels at every natural number
`P` compare `P - offset(p)` with `N(p)` for `p` the block index, and the table is assembled by
def:table-of-labels. The decomposition `P = offset(p) + o` is recovered afterwards: its uniqueness
is `InsertDisksData.blockOf_offset_add` and its existence is `InsertDisksData.exists_offset_add`
(lem:table-insert-blocks), and the labels in a block are `InsertDisksData.longLabel_offset_add`
and `InsertDisksData.shortLabel_offset_add` (lem:table-insert-block-labels). The two edge
conditions checked in the blueprint proof of def:table-insert-disks are
`InsertDisksData.short_lt_long` and `InsertDisksData.short_lt_long_succ`.

## Background

A position `p ≤ k` of `T` is a term `⟨p, hp⟩` of `Fin (T.width + 1)`, where `hp : p < k + 1`;
the long label `a_p` is `T.label (Sum.inl ⟨p, hp⟩)`, and the short label `b_j` for `j < k` is
`T.label (Sum.inr ⟨j, hj⟩)`. The labels at natural numbers, `T.longAt i` and `T.shortAt j`
(`Globular/TableLabels.lean`, def:table-labels-at), are `a_i` for `i ≤ k` and `b_j` for `j < k`, and
`0` past the width. For a natural number `w` and two sequences `α`, `β` of natural numbers with
`β_j < α_j` and `β_j < α_{j+1}` for every `j < w`, `Table.ofLabels w α β _ _`
(`Globular/TableLabels.lean`, def:table-of-labels) is the table of width `w` with long labels
`α_0, …, α_w` and short labels `β_0, …, β_{w-1}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Insertion data for a table (blueprint def:table-insert-data, part (1)). For a table `T` of
width `k`, with long labels `a_p` and short labels `b_j`, insertion data `D` consist of a natural
number `d`, the level (`level`), and a natural number `N(p)` for every natural number `p`
(`count`), such that every position `p ≤ k` with `N(p) > 0` satisfies `d < a_p` (`long_gt`) and,
if `p ≥ 1`, `b_{p-1} < d` (`short_lt`). The second condition is stated at `p = j + 1` for
`j < k`, as `b_j < d` whenever `N(j + 1) > 0`. Only the numbers `N(p)` with `p ≤ k` affect
`insert(T; D)` (rem:table-insert-disks). -/
structure Table.InsertDisksData (T : Table) : Type where
  level : Nat
  count : Nat → Nat
  long_gt : ∀ (p : Nat) (hp : p < T.width + 1), 0 < count p → level < T.label (Sum.inl ⟨p, hp⟩)
  short_lt : ∀ (j : Nat) (hj : j < T.width), 0 < count (j + 1) →
    T.label (Sum.inr ⟨j, hj⟩) < level

namespace Table.InsertDisksData

variable {T : Table}

/-- The offsets of insertion data (blueprint def:table-insert-data, part (2)): the natural
numbers `offset(p)` defined by `offset(0) = 0` and `offset(p + 1) = offset(p) + N(p) + 1`, so that
`offset(p) = p + ∑_{p' < p} N(p')`. For a position `p ≤ k` of `T`, the block of `p` in
`insert(T; D)` consists of the numbers `offset(p) + o` with `0 ≤ o ≤ N(p)`. -/
def offset (D : T.InsertDisksData) : Nat → Nat
  | 0 => 0
  | p + 1 => D.offset p + D.count p + 1

/-- The first defining equation of the offsets, `offset(0) = 0`; an unfolding equation, for
rewriting. -/
theorem offset_zero (D : T.InsertDisksData) : D.offset 0 = 0 := rfl

/-- The second defining equation of the offsets, `offset(p + 1) = offset(p) + N(p) + 1`; an
unfolding equation, for rewriting. -/
theorem offset_succ (D : T.InsertDisksData) (p : Nat) :
    D.offset (p + 1) = D.offset p + D.count p + 1 := rfl

/-- The offsets are monotone: `offset(p) ≤ offset(p')` whenever `p ≤ p'`. It places the blocks
of `insert(T; D)` in the order of the positions of `T`. -/
theorem offset_mono (D : T.InsertDisksData) (p : Nat) :
    ∀ p' : Nat, p ≤ p' → D.offset p ≤ D.offset p'
  | 0, h => by
    have h0 : p = 0 := Nat.le_antisymm h (Nat.zero_le p)
    subst h0
    exact Nat.le_refl _
  | p' + 1, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl he => rw [he]; exact Nat.le_refl _
    | inr hl =>
      exact Nat.le_trans (D.offset_mono p p' (Nat.le_of_lt_succ hl))
        (Nat.le_trans (Nat.le_add_right (D.offset p') (D.count p')) (Nat.le_succ _))

/-- The inserted width `w = offset(k) + N(k)` of `insert(T; D)` (blueprint
def:table-insert-labels), which equals `k + ∑_{p ≤ k} N(p)`; it is the last number of the block
of `k`. -/
def insertWidth (D : T.InsertDisksData) : Nat := D.offset T.width + D.count T.width

/-- The block index of a natural number `P` (blueprint def:table-insert-data, part (3)): the
number of `p < k` with `offset(p + 1) ≤ P`, counted by `countBelow` (def:nat-count). For `P ≤ w`
it is the position `p ≤ k` of `T` whose block contains `P` (`blockOf_offset_add`,
`exists_offset_add`). -/
noncomputable def blockOf (D : T.InsertDisksData) (P : Nat) : Nat :=
  countBelow (fun p => D.offset (p + 1) ≤ P) T.width

/-- The number `blockOf P` is a position of `T`: it is at most `k`. -/
theorem blockOf_le (D : T.InsertDisksData) (P : Nat) : D.blockOf P ≤ T.width :=
  countBelow_le _ _

/-- The long label of `insert(T; D)` at a natural number `P` (blueprint def:table-insert-labels),
where `p = blockOf P`: the number `d + 1` if `P - offset(p) < N(p)`, and `a_p` otherwise. For
`P = offset(p) + o` with `o ≤ N(p)` these are the cases `o < N(p)` and `o = N(p)` of
lem:table-insert-block-labels (`longLabel_offset_add`). The values at numbers `P > w` do not enter the table. -/
noncomputable def longLabel (D : T.InsertDisksData) (P : Nat) : Nat :=
  if P - D.offset (D.blockOf P) < D.count (D.blockOf P) then D.level + 1
  else T.longAt (D.blockOf P)

/-- The short label of `insert(T; D)` at a natural number `P` (blueprint def:table-insert-labels),
where `p = blockOf P`: the level `d` if `P - offset(p) < N(p)`, and `b_p` otherwise. For
`P = offset(p) + o` with `o ≤ N(p)` these are the cases `o < N(p)` and `o = N(p)` of
lem:table-insert-block-labels (`shortLabel_offset_add`). The values at numbers `P ≥ w` do not enter the table. -/
noncomputable def shortLabel (D : T.InsertDisksData) (P : Nat) : Nat :=
  if P - D.offset (D.blockOf P) < D.count (D.blockOf P) then D.level
  else T.shortAt (D.blockOf P)

/-- The first case of the long label: if `P - offset(p) < N(p)` for the block `p` of `P`, the
long label of `insert(T; D)` at `P` is `d + 1`. For rewriting. -/
theorem longLabel_of_lt (D : T.InsertDisksData) {P : Nat}
    (h : P - D.offset (D.blockOf P) < D.count (D.blockOf P)) : D.longLabel P = D.level + 1 :=
  ite_eq_left h

/-- The second case of the long label: if `P - offset(p) ≥ N(p)` for the block `p` of `P`, the
long label of `insert(T; D)` at `P` is `a_p`. For rewriting. -/
theorem longLabel_of_ge (D : T.InsertDisksData) {P : Nat}
    (h : ¬ P - D.offset (D.blockOf P) < D.count (D.blockOf P)) :
    D.longLabel P = T.longAt (D.blockOf P) :=
  ite_eq_right h

/-- Uniqueness of the decomposition of a position of `insert(T; D)` (blueprint
lem:table-insert-blocks (a)): for a position `p ≤ k` of `T` and a natural number `o ≤ N(p)`, the
block of `offset(p) + o` is `p`. -/
theorem blockOf_offset_add (D : T.InsertDisksData) {p o : Nat} (hp : p < T.width + 1)
    (ho : o ≤ D.count p) : D.blockOf (D.offset p + o) = p := by
  -- The blocks of the `j < p` end before `offset(p) + o`, and those of the `j` with
  -- `p ≤ j < k` end after it, so exactly `p` blocks are counted.
  have hlow : ∀ j : Nat, j < p → D.offset (j + 1) ≤ D.offset p + o := fun j hj =>
    Nat.le_trans (D.offset_mono (j + 1) p hj) (Nat.le_add_right _ _)
  have hhigh : ∀ j : Nat, p ≤ j → j < T.width → ¬ D.offset (j + 1) ≤ D.offset p + o :=
    fun j hj _ hle => Nat.not_succ_le_self (D.offset p + D.count p)
      (Nat.le_trans (Nat.le_trans (D.offset_mono (p + 1) (j + 1) (Nat.succ_le_succ hj)) hle)
        (Nat.add_le_add_left ho _))
  show countBelow (fun j => D.offset (j + 1) ≤ D.offset p + o) T.width = p
  rw [countBelow_eq_of_not _ T.width (Nat.le_of_lt_succ hp) hhigh, countBelow_of_forall _ p hlow]

/-- The long labels of `insert(T; D)` in a block (blueprint lem:table-insert-block-labels):
for a position `p ≤ k` of `T` and a natural number `o ≤ N(p)`, the long label at `offset(p) + o`
is `d + 1` if `o < N(p)` and `a_p` if `o = N(p)`. -/
theorem longLabel_offset_add (D : T.InsertDisksData) {p o : Nat} (hp : p < T.width + 1)
    (ho : o ≤ D.count p) :
    D.longLabel (D.offset p + o) = if o < D.count p then D.level + 1 else T.longAt p := by
  show (if D.offset p + o - D.offset (D.blockOf (D.offset p + o))
      < D.count (D.blockOf (D.offset p + o)) then D.level + 1
    else T.longAt (D.blockOf (D.offset p + o))) = _
  rw [D.blockOf_offset_add hp ho, Nat.add_sub_cancel_left]

/-- The short labels of `insert(T; D)` in a block (blueprint lem:table-insert-block-labels):
for a position `p ≤ k` of `T` and a natural number `o ≤ N(p)`, the short label at
`offset(p) + o` is `d` if `o < N(p)` and `b_p` if `o = N(p)`. For `p = k` and `o = N(k)` the
number `offset(k) + N(k)` is the width `w`, which carries no short label, and `b_k` is the
value `0` of def:table-labels-at. -/
theorem shortLabel_offset_add (D : T.InsertDisksData) {p o : Nat} (hp : p < T.width + 1)
    (ho : o ≤ D.count p) :
    D.shortLabel (D.offset p + o) = if o < D.count p then D.level else T.shortAt p := by
  show (if D.offset p + o - D.offset (D.blockOf (D.offset p + o))
      < D.count (D.blockOf (D.offset p + o)) then D.level
    else T.shortAt (D.blockOf (D.offset p + o))) = _
  rw [D.blockOf_offset_add hp ho, Nat.add_sub_cancel_left]

/-- Existence of the decomposition of a position of `insert(T; D)` (blueprint
lem:table-insert-blocks (b)): every natural number `P ≤ w` is `offset(p) + o` for a position `p ≤ k`
of `T` and a natural number `o ≤ N(p)`. -/
theorem exists_offset_add (D : T.InsertDisksData) {P : Nat} (hP : P ≤ D.insertWidth) :
    ∃ p : Nat, p < T.width + 1 ∧ ∃ o : Nat, o ≤ D.count p ∧ P = D.offset p + o := by
  -- Induction on `p`, for `P` at most the last number `offset(p) + N(p)` of the block of `p`:
  -- either `P` lies in the block of `p + 1`, or it is at most the last number of the block of
  -- `p`.
  have key : ∀ p : Nat, p < T.width + 1 → P ≤ D.offset p + D.count p →
      ∃ p' : Nat, p' < T.width + 1 ∧ ∃ o : Nat, o ≤ D.count p' ∧ P = D.offset p' + o := by
    intro p
    induction p with
    | zero =>
      intro h0 hle
      exact ⟨0, h0, P, Nat.le_trans hle (Nat.le_of_eq (Nat.zero_add _)), (Nat.zero_add P).symm⟩
    | succ p ih =>
      intro hp hle
      cases Nat.lt_or_ge (D.offset p + D.count p) P with
      | inl hlt =>
        have hle' : D.offset (p + 1) ≤ P := Nat.succ_le_of_lt hlt
        exact ⟨p + 1, hp, P - D.offset (p + 1), Nat.sub_le_of_le_add (Eq.subst
          (motive := fun t => P ≤ t) (Nat.add_comm _ _) hle), (Nat.add_sub_cancel' hle').symm⟩
      | inr hge => exact ih (Nat.lt_of_succ_lt hp) hge
  exact key T.width (Nat.lt_succ_self _) hP

/-- For a position `p ≤ k` of `T`, if the last number `offset(p) + N(p)` of the block of `p` is
less than the width `w` of `insert(T; D)`, then `p < k`. It shows that the short label `b_p`
used at that number is a short label of `T`. -/
theorem lt_width_of_lt_insertWidth (D : T.InsertDisksData) {p : Nat} (hp : p < T.width + 1)
    (h : D.offset p + D.count p < D.insertWidth) : p < T.width := by
  refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hp) (fun he => ?_)
  rw [he] at h
  exact Nat.lt_irrefl _ h

/-- The edge condition on the left for `insert(T; D)` (proof of def:table-insert-disks): for
every natural number `P < w`, the short label of `insert(T; D)` at `P` is less than its long
label at `P`. -/
theorem short_lt_long (D : T.InsertDisksData) (P : Nat) (hP : P < D.insertWidth) :
    D.shortLabel P < D.longLabel P := by
  refine Exists.elim (D.exists_offset_add (Nat.le_of_lt hP)) (fun p hp =>
    Exists.elim hp.right (fun o ho => ?_))
  rw [ho.right] at hP
  rw [ho.right, D.longLabel_offset_add hp.left ho.left, D.shortLabel_offset_add hp.left ho.left]
  -- Case split on `P = offset(p) + o`: inside the inserted pairs (`o < N(p)`) the labels are
  -- `d < d + 1`; at the last number of the block (`o = N(p)`) they are `b_p < a_p`, with `p < k`.
  by_cases h : o < D.count p
  · rw [ite_eq_left h, ite_eq_left h]
    exact Nat.lt_succ_self _
  · rw [ite_eq_right h, ite_eq_right h]
    have hoe : o = D.count p := Nat.le_antisymm ho.left (Nat.le_of_not_lt h)
    rw [hoe] at hP
    exact T.shortAt_lt_longAt (D.lt_width_of_lt_insertWidth hp.left hP)

/-- The edge condition on the right for `insert(T; D)` (proof of def:table-insert-disks): for
every natural number `P < w`, the short label of `insert(T; D)` at `P` is less than its long
label at `P + 1`. -/
theorem short_lt_long_succ (D : T.InsertDisksData) (P : Nat) (hP : P < D.insertWidth) :
    D.shortLabel P < D.longLabel (P + 1) := by
  refine Exists.elim (D.exists_offset_add (Nat.le_of_lt hP)) (fun p hp =>
    Exists.elim hp.right (fun o ho => ?_))
  rw [ho.right] at hP
  rw [ho.right, D.shortLabel_offset_add hp.left ho.left]
  -- Case split on `P = offset(p) + o`. If `o < N(p)`, the short label at `P` is `d`, and the
  -- long label at `P + 1` is `d + 1` if `o + 1 < N(p)`, and `a_p > d` if `o + 1 = N(p)`, by the
  -- first condition on `D`.
  by_cases h : o < D.count p
  · rw [ite_eq_left h, Nat.add_assoc, D.longLabel_offset_add hp.left (Nat.succ_le_of_lt h)]
    by_cases h' : o + 1 < D.count p
    · rw [ite_eq_left h']
      exact Nat.lt_succ_self _
    · rw [ite_eq_right h', T.longAt_of_lt hp.left]
      exact D.long_gt p hp.left (Nat.lt_of_le_of_lt (Nat.zero_le o) h)
  -- If `o = N(p)`, then `p < k`, the short label at `P` is `b_p`, and `P + 1 = offset(p + 1)`.
  -- The long label there is `d + 1 > d > b_p` if `N(p + 1) > 0`, by the second condition on `D`
  -- at `p + 1`, and `a_{p+1} > b_p` if `N(p + 1) = 0`.
  · rw [ite_eq_right h]
    have hoe : o = D.count p := Nat.le_antisymm ho.left (Nat.le_of_not_lt h)
    rw [hoe] at hP
    have hpw : p < T.width := D.lt_width_of_lt_insertWidth hp.left hP
    have hnext : D.offset p + o + 1 = D.offset (p + 1) + 0 := by
      rw [hoe]
      rfl
    rw [hnext, D.longLabel_offset_add (Nat.succ_lt_succ hpw) (Nat.zero_le _)]
    by_cases h' : 0 < D.count (p + 1)
    · rw [ite_eq_left h', T.shortAt_of_lt hpw]
      exact Nat.lt_succ_of_lt (D.short_lt p hpw h')
    · rw [ite_eq_right h']
      exact T.shortAt_lt_longAt_succ hpw

end Table.InsertDisksData

/-- Inserting disks in front of positions (blueprint def:table-insert-disks). Let `T`
be a table of width `k`, with long labels `a_p` and short labels `b_j`, and let `D` be insertion
data for `T`, with level `d` and numbers `N(p)`. The table `insert(T; D)` has width
`w = offset(k) + N(k) = k + ∑_{p ≤ k} N(p)`. For a position `p ≤ k` of `T` and `o ≤ N(p)`, its
long label at `offset(p) + o` is `d + 1` if `o < N(p)` and `a_p` if `o = N(p)`, and its short
label there, when `offset(p) + o < w`, is `d` if `o < N(p)` and `b_p` if `o = N(p)`. Around a
position `p` of `T` its labels read `(…, b_{p-1}, d+1, d, …, d+1, d, a_p, b_p, …)`, with `N(p)`
pairs `d + 1, d` in front of `a_p`.

It is the table with the labels `longLabel` and `shortLabel` (def:table-of-labels); the edge
conditions are `short_lt_long` and `short_lt_long_succ`. -/
noncomputable def Table.insertDisks (T : Table) (D : T.InsertDisksData) : Table :=
  Table.ofLabels D.insertWidth D.longLabel D.shortLabel D.short_lt_long D.short_lt_long_succ

namespace Table.InsertDisksData

variable {T : Table}

/-- The width of `insert(T; D)` is `w = offset(k) + N(k)`; an unfolding equation, for
rewriting. -/
theorem insertDisks_width (D : T.InsertDisksData) : (T.insertDisks D).width = D.insertWidth := rfl

/-- The long label of `insert(T; D)` at a position `P ≤ w` is `longLabel P`; an unfolding
equation, for rewriting. -/
theorem insertDisks_long (D : T.InsertDisksData) (P : Fin ((T.insertDisks D).width + 1)) :
    (T.insertDisks D).label (Sum.inl P) = D.longLabel P.val := rfl

/-- The short label of `insert(T; D)` at a natural number `P < w` is `shortLabel P`; an
unfolding equation, for rewriting. -/
theorem insertDisks_short (D : T.InsertDisksData) (P : Fin (T.insertDisks D).width) :
    (T.insertDisks D).label (Sum.inr P) = D.shortLabel P.val := rfl

end Table.InsertDisksData

end HomotopyHypothesis.Globular
