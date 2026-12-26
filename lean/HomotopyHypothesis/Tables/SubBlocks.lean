import HomotopyHypothesis.Tables.Chains

/-!
# Thick runs and their sub-blocks

Let `T` be a table of width `k`, with long labels `a_i` and short labels `b_j`, and let `n` be a
natural number. This file formalizes the subsection "Thick runs and their sub-blocks" of the
blueprint section "The chain of a thick run" (`sec:tablecells-chains`).

An `n`-run `[p, q]` is thick if `a_i > n` for every `i` with `p ≤ i ≤ q` (`Table.IsThickRun`,
`def:table-thick-run`). Every `n`-run is thick, or consists of a single position `p` with
`a_p = n` (`Table.IsRun.isThickRun_or`, `lem:table-run-thick-or-disk`).

A cut of `[p, q]` at level `n` is a natural number `j` with `p ≤ j < q` and `b_j = n`. The cuts
divide `[p, q]` into sub-blocks (`def:table-sub-blocks`), which the file describes by three
numbers: the number `cuts(l)` of the natural numbers `j` with `p ≤ j < l` and `b_j = n`
(`Table.cutCount`), the chain length `r = cuts(q) + 1` (`Table.chainLength`), and the first positions
`first(i)` of the sub-blocks (`Table.blockStart`). For `p ≤ q`, the first positions satisfy
`p ≤ first(i) ≤ q` and `cuts(first(i)) = i - 1` for `1 ≤ i ≤ r` (`Table.le_blockStart`,
`Table.blockStart_le`, `Table.cutCount_blockStart`; `lem:table-sub-blocks`). Along an `n`-linked
interval `[p, q]`, the slot of a position `l` with `p ≤ l ≤ q` is
`slot_n(l) = slot_n(p) + cuts(l)`, and every cell `x` of the `n`-chain `chain_n[p, q]` satisfies
`slot_n(p) ≤ slot(x) ≤ slot_n(q) + 1` (`Table.IsLinked.longSlot_eq_add_cutCount`,
`Table.longSlot_le_cellSlot_of_inChain`, `Table.cellSlot_le_of_inChain`;
`lem:table-chain-slots`).

The formalization departs from the blueprint in matters of form only (`rem:table-sub-blocks`).
The numbers `cuts(l)`, `r` and `first(i)` are defined for all natural numbers `n`, `p`, `q`, `l` and
`i`, with no hypothesis on `[p, q]`, and the sub-blocks themselves are not defined as sets. The
first positions are numbered from `0`, so that `T.blockStart n p q i` is `first(i + 1)`. The
least cut in the recursive step of `first` is found by the search `firstFrom` from `first(i)` up
to `q`, an explicit recursion. The search decides the property `b_j = n` by classical logic but
selects no witness by the axiom of choice. The two equations of `lem:table-sub-blocks`
(b) are proved together, by one induction, in `Table.blockStart_le_and_cutCount`.

## Background

As in `Tables/Runs.lean`, `T.label (Sum.inl ⟨i, hi⟩)` is the long label `a_i`, where
`hi : i < k + 1` says that `i ≤ k`. The long and short labels of `T` at a natural number,
`T.longAt i` and `T.shortAt j` (`def:table-labels-at`, in `Globular/TableLabels.lean`), are `a_i` for
`i ≤ k` and `b_j` for `j < k`, and `0` outside these ranges.

An interval `[p, q]` is `n`-linked (`Table.IsLinked`, `def:table-run`, in `Tables/Runs.lean`) if
`p ≤ q ≤ k`, if `a_i ≥ n` for `p ≤ i ≤ q`, and if `b_i ≥ n` for `p ≤ i < q`. It is an `n`-run
(`Table.IsRun`) if it is maximal under inclusion among the `n`-linked intervals.

The weight of a natural number `b` at level `n` is `0` if `n < b`, `1` if `n = b` and `2` if
`n > b`. The slot of a position `i` at level `n` (`Table.longSlot`, `def:table-cell-slot`, in
`Globular/TableSlots.lean`) is the sum `slot_n(i)` of the weights at level `n` of the short labels `b_j`
with `j < i`. The slot of an `n`-cell of `[T]` (`Table.cellSlot`) is
`slot([L_i, y]) = slot_n(i) + bit(y)`, where the source bit `bit(y)` of a morphism of globes `y`
is `1` if `y` is a source face and `0` otherwise.

The `n`-chain `chain_n[p, q]` of an interval (`Table.InChain`, `def:table-run-chain`, in
`Tables/Chains.lean`) is the set of the `n`-cells `[L_i, y]` of `[T]` with `p ≤ i ≤ q` and
`y : D_n → D_{a_i}`.

For a property `P` of natural numbers, `countBelow P l` (in `Prerequisites/ElementaryNat.lean`) is the
number of natural numbers `j < l` with `P j`, and `firstFrom P b l` is the least `j` with
`l ≤ j < b` and `P j`, or `b` if there is none.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Thick runs (def:table-thick-run). For a table `T` and natural numbers `n`, `p` and `q`, the
interval `[p, q]` is a thick `n`-run if it is an `n`-run and `a_i > n` for every `i` with
`p ≤ i ≤ q`. Since `a_i ≥ n` on an `n`-run, a run is thick exactly when it contains no main disk
of dimension `n`. -/
structure Table.IsThickRun (T : Table) (n p q : Nat) : Prop where
  run : T.IsRun n p q
  long_gt : ∀ (i : Nat) (hi : i < T.width + 1), p ≤ i → i ≤ q → n < T.label (Sum.inl ⟨i, hi⟩)

/-- Every run is thick or consists of one position (lem:table-run-thick-or-disk). Let `T` be a
table, `n` a natural number and `[p, q]` an `n`-run of `T`. Then `[p, q]` is thick, or `p = q` and
`a_p = n`. The label `a_p` is written `T.longAt p`, the long label at the natural number `p`,
which is `a_p` because `p ≤ k`. -/
theorem Table.IsRun.isThickRun_or {T : Table} {n p q : Nat} (R : T.IsRun n p q) :
    T.IsThickRun n p q ∨ (p = q ∧ T.longAt p = n) := by
  cases R.linked.eq_or_lt_long with
  | inl h =>
    refine Or.inr ⟨h.left, ?_⟩
    rw [T.longAt_of_lt R.linked.start_lt]
    exact h.right
  | inr h => exact Or.inl ⟨R, h⟩

/-- The number `cuts(l)` (def:table-sub-blocks (2)). For a table `T` and natural numbers `n`, `p` and
`l`, it is the number of natural numbers `j` with `p ≤ j < l` and `b_j = n`. For `l ≤ q` it is the
number of cuts of `[p, q]` at level `n` that are less than `l`. -/
noncomputable def Table.cutCount (T : Table) (n p l : Nat) : Nat :=
  countBelow (fun j => p ≤ j ∧ T.shortAt j = n) l

/-- The defining equation of `cuts(l)`, used to rewrite it as a count in the proofs. -/
theorem Table.cutCount_def (T : Table) (n p l : Nat) :
    T.cutCount n p l = countBelow (fun j => p ≤ j ∧ T.shortAt j = n) l := rfl

/-- The chain length (def:table-sub-blocks (3)). For a table `T` and natural numbers `n`, `p` and
`q`, the chain length of `[p, q]` at level `n` is `r = cuts(q) + 1`, the number of sub-blocks. -/
noncomputable def Table.chainLength (T : Table) (n p q : Nat) : Nat :=
  T.cutCount n p q + 1

/-- The defining equation of the chain length. -/
theorem Table.chainLength_def (T : Table) (n p q : Nat) :
    T.chainLength n p q = T.cutCount n p q + 1 := rfl

/-- The first positions of the sub-blocks (def:table-sub-blocks (5)). For a table `T` and natural
numbers `n`, `p` and `q`, the first position `first(1)` is `p`. For `i ≥ 1`, let `h` be the least
`j` with `first(i) ≤ j < q` and `b_j = n`, and `h = q` if there is none; then
`first(i + 1) = h + 1`, where `h` is the search `firstFrom` (def:nat-search). The first positions
are numbered from `0` in Lean: `T.blockStart n p q i` is `first(i + 1)`. The recursion on `i` is
written with the recursor `Nat.rec`. -/
noncomputable def Table.blockStart (T : Table) (n p q : Nat) (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) p (fun _ s => firstFrom (fun j => T.shortAt j = n) q s + 1) i

/-- The first equation of the recursion of the first positions: `first(1) = p`. -/
theorem Table.blockStart_zero (T : Table) (n p q : Nat) : T.blockStart n p q 0 = p := rfl

/-- The second equation of the recursion of the first positions: `first(i + 2)` is one more than
the value of the search for a short label equal to `n` from `first(i + 1)` up to `q`. -/
theorem Table.blockStart_succ (T : Table) (n p q i : Nat) :
    T.blockStart n p q (i + 1)
      = firstFrom (fun j => T.shortAt j = n) q (T.blockStart n p q i) + 1 := rfl

/-- First positions of the sub-blocks, part (a) (lem:table-sub-blocks (a)). Let `T` be a table and
`n`, `p`, `q` natural numbers with `p ≤ q`. Then `p ≤ first(i)` for every `i ≥ 1`. The Lean index
`i` stands for the blueprint index `i + 1`. -/
theorem Table.le_blockStart (T : Table) {n p q : Nat} (hpq : p ≤ q) :
    ∀ i : Nat, p ≤ T.blockStart n p q i
  | 0 => Nat.le_refl p
  | i + 1 => by
    -- The cases are whether the search starts at or before `q`, or past `q`, where it
    -- returns `q`.
    rw [T.blockStart_succ]
    cases Nat.le_total (T.blockStart n p q i) q with
    | inl h =>
      exact Nat.le_succ_of_le (Nat.le_trans (T.le_blockStart hpq i) (le_firstFrom _ h))
    | inr h =>
      rw [firstFrom_of_le _ h]
      exact Nat.le_succ_of_le hpq

/-- The two equations of lem:table-sub-blocks (b), proved together by induction on the index:
for `p ≤ q` and `1 ≤ i ≤ r`, `first(i) ≤ q` and `cuts(first(i)) = i - 1`. The lemmas
`Table.blockStart_le` and `Table.cutCount_blockStart` are its two halves. -/
theorem Table.blockStart_le_and_cutCount (T : Table) {n p q : Nat} (hpq : p ≤ q) :
    ∀ i : Nat, i < T.chainLength n p q →
      T.blockStart n p q i ≤ q ∧ T.cutCount n p (T.blockStart n p q i) = i
  | 0, _ => by
    -- The case `first(1) = p`: here `cuts(p) = 0`, because no `j < p` satisfies `p ≤ j`.
    refine ⟨hpq, ?_⟩
    show countBelow (fun j => p ≤ j ∧ T.shortAt j = n) p = 0
    exact countBelow_eq_of_not _ p (Nat.zero_le p)
      (fun j _ h2 hP => Nat.not_le_of_gt h2 hP.left)
  | i + 1, hi => by
    -- The step to `first(i + 2)`, where `i + 2 ≤ r`. Let `h` be the value of the search for a
    -- short label equal to `n` from `first(i + 1)` up to `q`. No `j` with `first(i + 1) ≤ j < h`
    -- has `b_j = n`, so `cuts(h) = cuts(first(i + 1)) = i`. If `h` were `q`, this would give
    -- `cuts(q) = i`, against `i + 2 ≤ r = cuts(q) + 1`. Hence `h < q`, so `b_h = n`, and `h` is
    -- counted in `cuts(h + 1) = i + 1`.
    have ih := T.blockStart_le_and_cutCount hpq i (Nat.lt_of_succ_lt hi)
    have hiq : i < T.cutCount n p q := Nat.lt_of_succ_lt_succ hi
    have hsp := firstFrom_spec (fun j => T.shortAt j = n) ih.left
    have hnone : ∀ j : Nat, T.blockStart n p q i ≤ j →
        j < firstFrom (fun j => T.shortAt j = n) q (T.blockStart n p q i) →
          ¬ (p ≤ j ∧ T.shortAt j = n) :=
      fun j h1 h2 hP => hsp.right.right.left j h1 h2 hP.right
    have hcount : T.cutCount n p (firstFrom (fun j => T.shortAt j = n) q (T.blockStart n p q i))
        = i := Eq.trans (countBelow_eq_of_not _ _ hsp.left hnone) ih.right
    have hcq : firstFrom (fun j => T.shortAt j = n) q (T.blockStart n p q i) < q := by
      refine Nat.lt_of_le_of_ne hsp.right.left (fun heq => ?_)
      rw [heq] at hcount
      rw [hcount] at hiq
      exact Nat.lt_irrefl i hiq
    have hpc : p ≤ firstFrom (fun j => T.shortAt j = n) q (T.blockStart n p q i) :=
      Nat.le_trans (T.le_blockStart hpq i) hsp.left
    refine ⟨Nat.succ_le_of_lt hcq, ?_⟩
    rw [T.blockStart_succ, T.cutCount_def,
      countBelow_succ_of _ ⟨hpc, hsp.right.right.right hcq⟩]
    exact congrArg (fun t => t + 1) hcount

/-- First positions of the sub-blocks, part (b), first equation (lem:table-sub-blocks (b)). Let `T`
be a table and `n`, `p`, `q` natural numbers with `p ≤ q`, and let `r = cuts(q) + 1` be the chain
length of `[p, q]` at level `n`. Then `first(i) ≤ q` for every `i` with `1 ≤ i ≤ r`. The Lean index
`i` stands for the blueprint index `i + 1`, so the hypothesis `i < r` reads `i + 1 ≤ r`. -/
theorem Table.blockStart_le (T : Table) {n p q : Nat} (hpq : p ≤ q) {i : Nat}
    (hi : i < T.chainLength n p q) : T.blockStart n p q i ≤ q :=
  (T.blockStart_le_and_cutCount hpq i hi).left

/-- First positions of the sub-blocks, part (b), second equation (lem:table-sub-blocks (b)). Let
`T` be a table and `n`, `p`, `q` natural numbers with `p ≤ q`, and let `r = cuts(q) + 1` be the chain
length of `[p, q]` at level `n`. Then `cuts(first(i)) = i - 1` for every `i` with `1 ≤ i ≤ r`. The
Lean index `i` stands for the blueprint index `i + 1`, so the conclusion reads
`cuts(first(i + 1)) = i` for `i + 1 ≤ r`. -/
theorem Table.cutCount_blockStart (T : Table) {n p q : Nat} (hpq : p ≤ q) {i : Nat}
    (hi : i < T.chainLength n p q) : T.cutCount n p (T.blockStart n p q i) = i :=
  (T.blockStart_le_and_cutCount hpq i hi).right

/-- Slots along a linked interval, part (a) (lem:table-chain-slots (a)). Let `T` be a table and
`n`, `p`, `q` natural numbers such that `[p, q]` is `n`-linked. Then
`slot_n(l) = slot_n(p) + cuts(l)` for every `l` with `p ≤ l ≤ q`. -/
theorem Table.IsLinked.longSlot_eq_add_cutCount {T : Table} {n p q : Nat}
    (L : T.IsLinked n p q) : ∀ {l : Nat}, p ≤ l → l ≤ q →
      T.longSlot n l = T.longSlot n p + T.cutCount n p l := by
  -- First, `cuts(l) = 0` for every `l ≤ p`, because no `j < l` satisfies `p ≤ j`.
  have hzero : ∀ r : Nat, r ≤ p → T.cutCount n p r = 0 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [T.cutCount_def, countBelow_succ_of_not _
        (fun h => Nat.not_succ_le_self r (Nat.le_trans hr h.left))]
      exact ih (Nat.le_of_succ_le hr)
  -- Induction on `l`. The case `l = p` is the equation `cuts(p) = 0`.
  intro l
  induction l with
  | zero =>
    intro hp _
    have hp0 : p = 0 := Nat.le_antisymm hp (Nat.zero_le p)
    subst hp0
    rfl
  | succ l ih =>
    intro hp hq
    cases Nat.eq_or_lt_of_le hp with
    | inl hpe =>
      rw [hzero (l + 1) (Nat.le_of_eq hpe.symm), hpe]
      rfl
    | inr hpl =>
      -- The step from `l` to `l + 1`, where `p ≤ l < q`: `slot_n(l + 1) = slot_n(l) + w`, with
      -- `w` the weight of `b_l` at level `n`, and `b_l ≥ n` because `[p, q]` is `n`-linked. If
      -- `b_l = n`, then `w = 1` and `l` is counted in `cuts(l + 1)`; if `b_l > n`, then `w = 0`
      -- and `cuts(l + 1) = cuts(l)`.
      have hpl' : p ≤ l := Nat.le_of_lt_succ hpl
      have hlw : l < T.width :=
        Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hq) (Nat.le_of_lt_succ L.lt_width)
      rw [T.longSlot_succ, ih hpl' (Nat.le_of_succ_le hq), T.shortWeight_of_lt n hlw,
        T.cutCount_def n p l, T.cutCount_def n p (l + 1)]
      cases Nat.eq_or_lt_of_le (L.short l hlw hpl' (Nat.lt_of_succ_le hq)) with
      | inl hnb =>
        have hP : p ≤ l ∧ T.shortAt l = n := ⟨hpl', Eq.trans (T.shortAt_of_lt hlw) hnb.symm⟩
        rw [countBelow_succ_of _ hP, ← hnb, levelWeight_self, Nat.add_assoc]
      | inr hnb =>
        have hnP : ¬ (p ≤ l ∧ T.shortAt l = n) := fun h => by
          rw [T.shortAt_of_lt hlw] at h
          exact Nat.lt_irrefl n (Eq.subst (motive := fun t => n < t) h.right hnb)
        rw [countBelow_succ_of_not _ hnP, levelWeight_of_lt hnb]
        rfl

/-- Slots along a linked interval, part (b), lower bound (lem:table-chain-slots (b)). Let `T` be a
table and `n`, `p`, `q` natural numbers. Every cell `x` of the `n`-chain `chain_n[p, q]` satisfies
`slot_n(p) ≤ slot(x)`. -/
theorem Table.longSlot_le_cellSlot_of_inChain (T : Table) {n p q : Nat} {x : T.Cells n}
    (hx : T.InChain n p q x) : T.longSlot n p ≤ T.cellSlot x := by
  -- Write `x = [L_i, y]` with `p ≤ i ≤ q`. Then `slot(x) = slot_n(i) + bit(y)`, and
  -- `slot_n(p) ≤ slot_n(i)` because the slot of a position is nondecreasing.
  refine Exists.elim hx (fun i hx1 => Exists.elim hx1 (fun hi hx2 => ?_))
  refine Exists.elim hx2.right.right (fun y hy => ?_)
  rw [hy, T.cellSlot_long]
  exact Nat.le_trans (T.longSlot_mono n p i hx2.left) (Nat.le_add_right _ _)

/-- Slots along a linked interval, part (b), upper bound (lem:table-chain-slots (b)). Let `T` be a
table and `n`, `p`, `q` natural numbers. Every cell `x` of the `n`-chain `chain_n[p, q]` satisfies
`slot(x) ≤ slot_n(q) + 1`. -/
theorem Table.cellSlot_le_of_inChain (T : Table) {n p q : Nat} {x : T.Cells n}
    (hx : T.InChain n p q x) : T.cellSlot x ≤ T.longSlot n q + 1 := by
  -- Write `x = [L_i, y]` with `p ≤ i ≤ q`. Then `slot(x) = slot_n(i) + bit(y)`, with
  -- `slot_n(i) ≤ slot_n(q)` because the slot of a position is nondecreasing, and `bit(y) ≤ 1`.
  refine Exists.elim hx (fun i hx1 => Exists.elim hx1 (fun hi hx2 => ?_))
  refine Exists.elim hx2.right.right (fun y hy => ?_)
  rw [hy, T.cellSlot_long]
  exact Nat.add_le_add (T.longSlot_mono n i q hx2.right.left) (Globe.sourceBit_le_one y)

end HomotopyHypothesis.Globular
