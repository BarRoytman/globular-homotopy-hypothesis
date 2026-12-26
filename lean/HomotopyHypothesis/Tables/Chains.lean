import HomotopyHypothesis.Tables.Runs
import HomotopyHypothesis.Globular.TableSlotsEqual

/-!
# Chains of an interval

Let `T` be a table of width `k`, with long labels `a_i` for `i ≤ k` and short labels `b_j` for
`j < k`, and let `n`, `p` and `q` be natural numbers. The `n`-chain `chain_n[p, q]` of the
interval `[p, q]` is the set of the `n`-cells `[L_i, y]` of `[T]` with `p ≤ i ≤ q` and
`y : D_n → D_{a_i}` a morphism of globes. This file formalizes the subsection "Chains" of the
blueprint section "Runs and chains" (`sec:tablecells-runs`): the definition def:table-run-chain
(`Table.InChain`) and four lemmas.

The lemma lem:table-run-faces says that along an `n`-linked interval the main disks, and the
cells of the `n`-chain, all have the same faces below `n` (`Table.IsLinked.gsFace_disk_eq`,
`Table.IsLinked.gsFace_inChain_eq_disk`, `Table.IsLinked.gsFace_inChain_eq`). The lemma
lem:table-run-cells says that every `n`-cell of `[T]` lies in the `n`-chain of exactly one
`n`-run (`Table.exists_run_of_cell`, `Table.IsRun.eq_of_inChain`,
`Table.existsUnique_run_of_cell`). The lemma lem:table-disk-chain says that the main disk `m_p`
lies in `chain_{a_p}[p, p]` (`Table.disk_inChain`). The lemma lem:table-run-kinds says that an
`n`-linked interval is either a single position `p` with `a_p = n` or has all its long labels
greater than `n`, and that `chain_n[p, p]` has at most one element when `a_p = n`
(`Table.IsLinked.lt_long`, `Table.IsLinked.eq_or_lt_long`, `Table.inChain_eq_of_dim_eq`). Later
files use `Table.exists_run_of_cell` and `Table.IsRun.eq_of_inChain` to define the run of a cell
(`Tables/RunOfCell.lean`), and `Table.IsLinked.eq_or_lt_long` to sort runs into their two kinds
(`Tables/SubBlocks.lean`).

The proofs are those of the blueprint. Two steps of them are separate lemmas: the walk along the
interval, the second step of the proof of lem:table-run-faces, is
`Table.IsLinked.cell_face_eq_start`, and the claim in the proof of lem:table-run-cells (b), which
compares slots, is `Table.short_ge_of_cell_eq`. The first step of the proof of
lem:table-run-faces is `Table.cell_walk` of `Globular/TableSlotsEqual.lean`, and its third step is
`Table.gsFace_cell` and `Table.gsFace_disk` of `Globular/TableDisks.lean`. One proof departs from the
blueprint: part (c) of lem:table-run-faces is proved from the walk directly, not from part (b).
As rem:table-disk-chain explains, the equation `chain_{a_p}[p, p] = {m_p}` is not stated, because
the `a_p`-cells and the `n`-cells of `[T]` are different types even when `a_p = n`; the lemmas
`Table.disk_inChain` and `Table.inChain_eq_of_dim_eq` replace it.

## Background

The long vertex `L_i` of the zigzag of width `k` is `Sum.inl ⟨i, hi⟩` with `hi : i < k + 1`, and
the short vertex `S_j` is `Sum.inr ⟨j, hj⟩` with `hj : j < k` (`Prerequisites/Zigzag.lean`).
Hence `T.label (Sum.inl ⟨i, hi⟩)` is the long label `a_i` and `T.label (Sum.inr ⟨j, hj⟩)` is the
short label `b_j`. A natural number `i` that lies in an interval `[p, q]` with `q ≤ k` is passed
together with such a bound `hi`.

Recall from `Tables/Runs.lean` (def:table-run) that the interval `[p, q]` is `n`-linked
(`Table.IsLinked`) if `p ≤ q ≤ k`, if `a_i ≥ n` for every `i` with `p ≤ i ≤ q`, and if `b_i ≥ n`
for every `i` with `p ≤ i < q`. For a proof `L` of this, `L.long i hi h1 h2` is the inequality
`n ≤ a_i` and `L.start_lt` is the bound `p < k + 1`. An `n`-run (`Table.IsRun`) is an `n`-linked
interval that is maximal under inclusion among the `n`-linked intervals.

The main disk `T.disk ⟨i, hi⟩` of `T` at a position `i ≤ k` is the `a_i`-cell
`m_i = [L_i, id_{a_i}]` of `[T]` (`Globular/TableDisks.lean`, def:table-main-disk). For natural numbers
`j < a` and a label `ε` in `Globe.Face`, `Globe.face j a h ε` is the face `ε_{j,a} : D_j → D_a`,
and `gsFace W h ε w` is the face `ε_{j,a}^* w` of an `a`-cell `w` of a globular set `W`
(`Globular/GlobeFace.lean`). The argument `h` is a proof of `j < a`; in this file it is usually
obtained from `j < n` and `n ≤ a_i`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The `n`-chain of an interval (def:table-run-chain). For a table `T` of width `k` and natural
numbers `n`, `p` and `q`, the `n`-chain of `[p, q]` is the set of `n`-cells
`chain_n[p, q] = {[L_i, y] : i ≤ k, p ≤ i ≤ q and y : D_n → D_{a_i}}` of `[T]`, and
`T.InChain n p q x` says that `x ∈ chain_n[p, q]`. Its elements are the main disks `m_i` with
`a_i = n` and the faces `s_n(m_i)` and `t_n(m_i)` with `a_i > n`, for the positions `i` in
`[p, q]` (rem:table-run-chain-disks). -/
def Table.InChain (T : Table) (n p q : Nat) (x : T.Cells n) : Prop :=
  ∃ (i : Nat) (hi : i < T.width + 1), p ≤ i ∧ i ≤ q ∧
    ∃ y : Globe.Hom n (T.label (Sum.inl ⟨i, hi⟩)), x = T.cell (Sum.inl ⟨i, hi⟩) y

/-- The walk along an `n`-linked interval, the second step of the proof of lem:table-run-faces.
Let `[p, q]` be an `n`-linked interval of a table `T`, let `j < n`, and let `ε` be a label. Then
`[L_i, ε_{j,a_i}] = [L_p, ε_{j,a_p}]` for every `i` with `p ≤ i ≤ q`. -/
theorem Table.IsLinked.cell_face_eq_start {T : Table} {n p q : Nat} (L : T.IsLinked n p q)
    {j : Nat} (hj : j < n) (e : Globe.Face) : ∀ (i : Nat) (h1 : p ≤ i) (h2 : i ≤ q),
      T.cell (Sum.inl ⟨i, Nat.lt_of_le_of_lt h2 L.lt_width⟩) (Globe.face j _
        (Nat.lt_of_lt_of_le hj (L.long i (Nat.lt_of_le_of_lt h2 L.lt_width) h1 h2)) e)
        = T.cell (Sum.inl ⟨p, L.start_lt⟩) (Globe.face j _
          (Nat.lt_of_lt_of_le hj (L.long p L.start_lt (Nat.le_refl p) L.le)) e) := by
  -- Induction on `i`. For `i = 0` the hypothesis `p ≤ i` forces `p = 0`, and both sides agree.
  intro i
  induction i with
  | zero =>
    intro h1 h2
    have hp : p = 0 := Nat.le_antisymm h1 (Nat.zero_le p)
    subst hp
    rfl
  | succ i ih =>
    intro h1 h2
    cases Nat.eq_or_lt_of_le h1 with
    | inl hp =>
      subst hp
      rfl
    -- If `p ≤ i < q`, then `b_i ≥ n > j` because `[p, q]` is `n`-linked, and the gluing across
    -- `S_i` (`Table.cell_walk`, the first step of the blueprint proof) carries the equation from
    -- `i` to `i + 1`.
    | inr hlt =>
      have hpi : p ≤ i := Nat.le_of_lt_succ hlt
      have hiw : i < T.width :=
        Nat.lt_of_lt_of_le (Nat.lt_of_succ_le h2) (Nat.le_of_lt_succ L.lt_width)
      have hb : j < T.label (Sum.inr ⟨i, hiw⟩) :=
        Nat.lt_of_lt_of_le hj (L.short i hiw hpi (Nat.lt_of_succ_le h2))
      exact Eq.trans (T.cell_walk hiw hb e).symm
        (ih hpi (Nat.le_of_succ_le h2))

/-- The faces of the main disks of a linked interval (lem:table-run-faces (a)). Let `T` be a table,
let `n`, `p` and `q` be natural numbers such that `[p, q]` is `n`-linked, let `j < n`, and let `ε`
be a label. Then `ε_{j,a_i}^* m_i = ε_{j,a_{i'}}^* m_{i'}` for all `i` and `i'` that lie in
`[p, q]`. -/
theorem Table.IsLinked.gsFace_disk_eq {T : Table} {n p q : Nat} (L : T.IsLinked n p q)
    {j : Nat} (hj : j < n) (e : Globe.Face) {i i' : Nat} (h1 : p ≤ i) (h2 : i ≤ q)
    (h1' : p ≤ i') (h2' : i' ≤ q) :
    gsFace T.cellSet (Nat.lt_of_lt_of_le hj (L.long i (Nat.lt_of_le_of_lt h2 L.lt_width) h1 h2)) e
        (T.disk ⟨i, Nat.lt_of_le_of_lt h2 L.lt_width⟩)
      = gsFace T.cellSet
        (Nat.lt_of_lt_of_le hj (L.long i' (Nat.lt_of_le_of_lt h2' L.lt_width) h1' h2')) e
        (T.disk ⟨i', Nat.lt_of_le_of_lt h2' L.lt_width⟩) := by
  -- The third step of the blueprint proof at `i` and at `i'`, then the walk from `p`.
  rw [T.gsFace_disk, T.gsFace_disk]
  exact Eq.trans (L.cell_face_eq_start hj e i h1 h2)
    (L.cell_face_eq_start hj e i' h1' h2').symm

/-- The cells of the chain of an `n`-linked interval have the same faces below dimension `n`
(lem:table-run-faces (c)). Let `T` be a table, let `n`, `p` and `q` be natural numbers such that
`[p, q]` is `n`-linked, let `x, x' ∈ chain_n[p, q]`, let `m < n`, and let `ε` be a label. Then
`ε_{m,n}^* x = ε_{m,n}^* x'`. -/
theorem Table.IsLinked.gsFace_inChain_eq {T : Table} {n p q : Nat} (L : T.IsLinked n p q)
    {x x' : T.Cells n} (hx : T.InChain n p q x) (hx' : T.InChain n p q x') {m : Nat}
    (hm : m < n) (e : Globe.Face) : gsFace T.cellSet hm e x = gsFace T.cellSet hm e x' := by
  -- Write `x = [L_i, y]` and `x' = [L_{i'}, y']` with `i` and `i'` in `[p, q]`. By the third
  -- step of the blueprint proof the two faces are `[L_i, ε_{m,a_i}]` and `[L_{i'}, ε_{m,a_{i'}}]`,
  -- and the walk identifies both with `[L_p, ε_{m,a_p}]`.
  refine Exists.elim hx (fun i hx1 => Exists.elim hx1 (fun hi hx2 => ?_))
  refine Exists.elim hx' (fun i' hx1' => Exists.elim hx1' (fun hi' hx2' => ?_))
  refine Exists.elim hx2.right.right (fun y hy => Exists.elim hx2'.right.right (fun y' hy' => ?_))
  rw [hy, hy', T.gsFace_cell, T.gsFace_cell]
  exact Eq.trans (L.cell_face_eq_start hm e i hx2.left hx2.right.left)
    (L.cell_face_eq_start hm e i' hx2'.left hx2'.right.left).symm

/-- The cells of the chain of a linked interval have the faces of its first main disk
(lem:table-run-faces (b)). Let `T` be a table, let `n`, `p` and `q` be natural numbers such that
`[p, q]` is `n`-linked, let `x ∈ chain_n[p, q]`, let `m < n`, and let `ε` be a label. Then
`ε_{m,n}^* x = ε_{m,a_p}^* m_p`. -/
theorem Table.IsLinked.gsFace_inChain_eq_disk {T : Table} {n p q : Nat} (L : T.IsLinked n p q)
    {x : T.Cells n} (hx : T.InChain n p q x) {m : Nat} (hm : m < n) (e : Globe.Face) :
    gsFace T.cellSet hm e x = gsFace T.cellSet
      (Nat.lt_of_lt_of_le hm (L.long p L.start_lt (Nat.le_refl p) L.le)) e
      (T.disk ⟨p, L.start_lt⟩) := by
  -- Write `x = [L_i, y]` with `i` in `[p, q]`. The third step of the blueprint proof computes
  -- both faces, and the walk from `p` to `i` identifies them.
  refine Exists.elim hx (fun i hx1 => Exists.elim hx1 (fun hi hx2 => ?_))
  refine Exists.elim hx2.right.right (fun y hy => ?_)
  rw [hy, T.gsFace_cell, T.gsFace_disk]
  exact L.cell_face_eq_start hm e i hx2.left hx2.right.left

/-- The claim in the proof of lem:table-run-cells (b). Let `T` be a table of width `k`, let `n` be
a natural number, let `i, i' ≤ k` be positions, and let `y : D_n → D_{a_i}` and
`y' : D_n → D_{a_{i'}}` be morphisms of globes with `[L_i, y] = [L_{i'}, y']`. Then `b_l ≥ n` for
every `l < k` with `i ≤ l < i'`. -/
theorem Table.short_ge_of_cell_eq (T : Table) {n i i' : Nat} (hi : i < T.width + 1)
    (hi' : i' < T.width + 1) (y : Globe.Hom n (T.label (Sum.inl ⟨i, hi⟩)))
    (y' : Globe.Hom n (T.label (Sum.inl ⟨i', hi'⟩)))
    (h : T.cell (Sum.inl ⟨i, hi⟩) y = T.cell (Sum.inl ⟨i', hi'⟩) y') (l : Nat) (hl : l < T.width)
    (h1 : i ≤ l) (h2 : l < i') : n ≤ T.label (Sum.inr ⟨l, hl⟩) := by
  -- Suppose that `b_l < n`. The two representatives define the same cell, so they have the same
  -- slot (def:table-cell-slot): `slot_n(i) + bit(y) = slot_n(i') + bit(y')`.
  refine Nat.le_of_not_lt (fun hlt => ?_)
  have hs : T.longSlot n i + Globe.sourceBit y = T.longSlot n i' + Globe.sourceBit y' :=
    Eq.trans (T.cellSlot_long ⟨i, hi⟩ y).symm
      (Eq.trans (congrArg T.cellSlot h) (T.cellSlot_long ⟨i', hi'⟩ y'))
  -- The weight of `b_l` at the level `n` is `2`, and slots of positions increase weakly, so
  -- `slot_n(i') ≥ slot_n(l + 1) = slot_n(l) + 2 ≥ slot_n(i) + 2`.
  have hw : T.longSlot n (l + 1) = T.longSlot n l + 2 := by
    rw [T.longSlot_succ, T.shortWeight_of_lt n hl, levelWeight_of_gt hlt]
  have h3 : T.longSlot n i + 2 ≤ T.longSlot n i' := by
    have hm2 : T.longSlot n (l + 1) ≤ T.longSlot n i' := T.longSlot_mono n (l + 1) i' h2
    rw [hw] at hm2
    exact Nat.le_trans (Nat.add_le_add_right (T.longSlot_mono n i l h1) 2) hm2
  -- Source bits are `0` or `1`, so the slot of `[L_i, y]` is smaller than that of
  -- `[L_{i'}, y']`, which contradicts the equation of slots.
  have h4 : T.longSlot n i + Globe.sourceBit y < T.longSlot n i' + Globe.sourceBit y' :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Globe.sourceBit_le_one y) _)
      (Nat.lt_succ_self _)) (Nat.le_trans h3 (Nat.le_add_right _ _))
  exact Nat.lt_irrefl _ (Eq.subst (motive := fun t => t < T.longSlot n i' + Globe.sourceBit y')
    hs h4)

/-- Two runs whose chains share a cell are equal (lem:table-run-cells (b)). Let `T` be a table,
let `n` be a natural number, let `[p, q]` and `[p', q']` be `n`-runs, and let `x ∈ [T]_n` satisfy
`x ∈ chain_n[p, q]` and `x ∈ chain_n[p', q']`. Then `p = p'` and `q = q'`. -/
theorem Table.IsRun.eq_of_inChain {T : Table} {n p q p' q' : Nat} (R : T.IsRun n p q)
    (R' : T.IsRun n p' q') {x : T.Cells n} (hx : T.InChain n p q x)
    (hx' : T.InChain n p' q' x) : p = p' ∧ q = q' := by
  refine Exists.elim hx (fun i hx1 => Exists.elim hx1 (fun hi hx2 => ?_))
  refine Exists.elim hx' (fun i' hx1' => Exists.elim hx1' (fun hi' hx2' => ?_))
  refine Exists.elim hx2.right.right (fun y hy => Exists.elim hx2'.right.right (fun y' hy' => ?_))
  -- Write `x = [L_i, y] = [L_{i'}, y']` with `i` in `[p, q]` and `i'` in `[p', q']`, and split
  -- on the order of `i` and `i'`.
  have heq : T.cell (Sum.inl ⟨i, hi⟩) y = T.cell (Sum.inl ⟨i', hi'⟩) y' := Eq.trans hy.symm hy'
  cases Nat.le_total i i' with
  -- Case `i ≤ i'`. If `q < i'`, then `b_q < n` because `[p, q]` is a run
  -- (lem:table-run-ends (b)), whereas the claim `Table.short_ge_of_cell_eq` at `l = q` gives
  -- `b_q ≥ n`. Hence `i'` lies in both runs, and lem:table-run-position (b) applies.
  | inl hle =>
    have hi'q : i' ≤ q := Nat.le_of_not_lt (fun hlt => by
      have hqw : q < T.width := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hi')
      exact absurd (T.short_ge_of_cell_eq hi hi' y y' heq q hqw hx2.right.left hlt)
        (Nat.not_le_of_gt (R.short_lt_end hqw)))
    exact R.eq_of_mem R' (Nat.le_trans hx2.left hle) hi'q hx2'.left hx2'.right.left
  -- Case `i' ≤ i`: the same, with the two runs exchanged.
  | inr hle =>
    have hiq' : i ≤ q' := Nat.le_of_not_lt (fun hlt => by
      have hqw : q' < T.width := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hi)
      exact absurd (T.short_ge_of_cell_eq hi' hi y' y heq.symm q' hqw hx2'.right.left hlt)
        (Nat.not_le_of_gt (R'.short_lt_end hqw)))
    exact R.eq_of_mem R' hx2.left hx2.right.left (Nat.le_trans hx2'.left hle) hiq'

/-- Every cell lies in the chain of a run (lem:table-run-cells (a)). Let `T` be a table, let `n` be
a natural number, and let `x ∈ [T]_n`. Then there is an `n`-run `[p, q]` with
`x ∈ chain_n[p, q]`. -/
theorem Table.exists_run_of_cell (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ p q : Nat, T.IsRun n p q ∧ T.InChain n p q x := by
  -- Write `x = [L_i, y]` (lem:table-cell-main-disk (a)). Then `n ≤ a_i`
  -- (lem:globe-hom-descend), and the `n`-run through `i` (lem:table-run-position (a)) has `x` in
  -- its chain.
  refine Exists.elim (T.exists_long x) (fun i hi => Exists.elim hi (fun y hy => ?_))
  refine Exists.elim (T.exists_run i.isLt (Globe.le_of_hom y))
    (fun p hp => Exists.elim hp (fun q hq => ?_))
  exact ⟨p, q, hq.left, i.val, i.isLt, hq.right.left, hq.right.right, y, hy⟩

/-- Every cell lies in the chain of exactly one run (lem:table-run-cells (c)). Let `T` be a table,
let `n` be a natural number, and let `x ∈ [T]_n`. Then there is exactly one `n`-run `[p, q]` with
`x ∈ chain_n[p, q]`. Uniqueness is stated for the two ends: every `n`-run `[p', q']` with
`x ∈ chain_n[p', q']` has `p' = p` and `q' = q`. -/
theorem Table.existsUnique_run_of_cell (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ p q : Nat, (T.IsRun n p q ∧ T.InChain n p q x) ∧
      ∀ p' q' : Nat, T.IsRun n p' q' → T.InChain n p' q' x → p' = p ∧ q' = q := by
  refine Exists.elim (T.exists_run_of_cell x) (fun p hp => Exists.elim hp (fun q hq => ?_))
  refine ⟨p, q, hq, fun p' q' R' hx' => ?_⟩
  have h := hq.left.eq_of_inChain R' hq.right hx'
  exact ⟨h.left.symm, h.right.symm⟩

/-- The long labels of a linked interval of more than one position (lem:table-run-kinds (a)). Let
`T` be a table, let `n` be a natural number, and let `[p, q]` be an `n`-linked interval with
`p < q`. Then `a_i > n` for every `i` that lies in `[p, q]`. -/
theorem Table.IsLinked.lt_long {T : Table} {n p q : Nat} (L : T.IsLinked n p q) (hpq : p < q)
    (i : Nat) (h1 : p ≤ i) (h2 : i ≤ q) :
    n < T.label (Sum.inl ⟨i, Nat.lt_of_le_of_lt h2 L.lt_width⟩) := by
  have hi : i < T.width + 1 := Nat.lt_of_le_of_lt h2 L.lt_width
  -- Split on whether `i = q` or `i < q`. If `i = q`, write `q = p + m + 1`. Then
  -- `b_{q-1} ≥ n` because `[p, q]` is `n`-linked, and `a_q > b_{q-1}` (def:table).
  cases Nat.eq_or_lt_of_le h2 with
  | inl heq =>
    subst heq
    refine Exists.elim (Nat.exists_eq_add_of_lt hpq) (fun m hm => ?_)
    subst hm
    have hmw : p + m < T.width := Nat.lt_of_succ_lt_succ hi
    exact Nat.lt_of_le_of_lt (L.short (p + m) hmw (Nat.le_add_right p m) (Nat.lt_succ_self _))
      (T.edge_lt (Zigzag.Edge.right ⟨p + m, hmw⟩))
  -- If `i < q`, then `b_i ≥ n` because `[p, q]` is `n`-linked, and `a_i > b_i` (def:table).
  | inr hlt =>
    have hiw : i < T.width := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ L.lt_width)
    exact Nat.lt_of_le_of_lt (L.short i hiw h1 hlt) (T.edge_lt (Zigzag.Edge.left ⟨i, hiw⟩))

/-- The two kinds of linked intervals (lem:table-run-kinds (b)). Let `T` be a table, let `n` be a
natural number, and let `[p, q]` be an `n`-linked interval. Then either `p = q` and `a_p = n`, or
`a_i > n` for every `i` that lies in `[p, q]`. -/
theorem Table.IsLinked.eq_or_lt_long {T : Table} {n p q : Nat} (L : T.IsLinked n p q) :
    (p = q ∧ T.label (Sum.inl ⟨p, L.start_lt⟩) = n) ∨
      ∀ (i : Nat) (hi : i < T.width + 1), p ≤ i → i ≤ q → n < T.label (Sum.inl ⟨i, hi⟩) := by
  -- If `p < q`, the second alternative holds by part (a). If `p = q`, then `a_p ≥ n`, and the
  -- case split on `a_p = n` or `a_p > n` gives the two alternatives.
  cases Nat.eq_or_lt_of_le L.le with
  | inr hpq => exact Or.inr (fun i _ h1 h2 => L.lt_long hpq i h1 h2)
  | inl hpq =>
    cases Nat.eq_or_lt_of_le (L.long p L.start_lt (Nat.le_refl p) L.le) with
    | inl hk => exact Or.inl ⟨hpq, hk.symm⟩
    | inr hk =>
      refine Or.inr (fun i hi h1 h2 => ?_)
      have hip : i = p := Nat.le_antisymm (Eq.subst (motive := fun t => i ≤ t) hpq.symm h2) h1
      subst hip
      exact hk

/-- The chain of a main disk of its own dimension (lem:table-run-kinds (c)). Let `T` be a table of
width `k`, let `n` be a natural number, and let `p ≤ k` be a position with `a_p = n`. Then the set
`chain_n[p, p]` has at most one element: two elements `x` and `x'` of it are equal. -/
theorem Table.inChain_eq_of_dim_eq (T : Table) {n p : Nat} (hp : p < T.width + 1)
    (hk : T.label (Sum.inl ⟨p, hp⟩) = n) {x x' : T.Cells n} (hx : T.InChain n p p x)
    (hx' : T.InChain n p p x') : x = x' := by
  -- The only number in `[p, p]` is `p`, so `x = [L_p, y]` and `x' = [L_p, y']` with
  -- `y, y' : D_n → D_{a_p}`. Since `a_p = n`, the morphisms agree (lem:globe-hom (1)).
  refine Exists.elim hx (fun i hx1 => Exists.elim hx1 (fun hi hx2 => ?_))
  refine Exists.elim hx' (fun i' hx1' => Exists.elim hx1' (fun hi' hx2' => ?_))
  refine Exists.elim hx2.right.right (fun y hy => Exists.elim hx2'.right.right (fun y' hy' => ?_))
  have hip : i = p := Nat.le_antisymm hx2.right.left hx2.left
  have hip' : i' = p := Nat.le_antisymm hx2'.right.left hx2'.left
  subst hip
  subst hip'
  rw [hy, hy']
  exact congrArg _ (Globe.hom_eq_of_dim_eq hk.symm y y')

/-- A main disk lies in its own chain (lem:table-disk-chain). Let `T` be a table of width `k`, and
let `p ≤ k` be a position. Then `m_p ∈ chain_{a_p}[p, p]`. Together with
`Table.inChain_eq_of_dim_eq` at `n = a_p`, this gives `chain_{a_p}[p, p] = {m_p}`
(rem:table-disk-chain). -/
theorem Table.disk_inChain (T : Table) {p : Nat} (hp : p < T.width + 1) :
    T.InChain (T.label (Sum.inl ⟨p, hp⟩)) p p (T.disk ⟨p, hp⟩) :=
  ⟨p, hp, Nat.le_refl p, Nat.le_refl p, Globe.id _, rfl⟩

end HomotopyHypothesis.Globular
