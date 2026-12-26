import HomotopyHypothesis.Tables.SubBlocks

/-!
# The chain of a thick run, listed

Let `T` be a table of width `k`, with long labels `a_i` and short labels `b_j`, let `n` be a
natural number, and let `[p, q]` be a thick `n`-run of `T` with chain length `r` and first
positions `first(i)` of its sub-blocks at level `n`. This file lists the `n`-chain
`chain_n[p, q]` as the sequence of the chain cells
`c_i = t_n(m_{first(i+1)})` for `0 ≤ i < r` and `c_r = s_n(m_q)`, joins consecutive chain cells
by the links `e_i = (σ^=_{n+1,a})^* m_{first(i)}`, with `a = a_{first(i)}`, for `1 ≤ i ≤ r`, and
defines the chain index `index(x) = slot(x) - slot_n(p)` of an `n`-cell `x` of `[T]`.

It formalizes the subsection "The listed chain and its links" of the blueprint section "The chain
of a thick run" (`sec:tablecells-chains`): the definitions `def:table-chain-cells`
(`Table.IsThickRun.chainCell`, `Table.IsThickRun.chainLink`, `Table.chainIndex`), and the lemmas
`lem:table-chain-cell-slot` (`Table.IsThickRun.cellSlot_chainCell`), `lem:table-sub-block-faces`
(`Table.IsThickRun.target_disk_eq`, `Table.IsThickRun.source_disk_eq`), `lem:table-chain-ends`
(`Table.IsThickRun.chainCell_zero`, `Table.IsThickRun.chainCell_length`), `lem:table-chain-list`
(`Table.IsThickRun.chainCell_inChain`, `Table.IsThickRun.chainCell_chainIndex`,
`Table.IsThickRun.chainIndex_chainCell`) and `lem:table-chain-links`
(`Table.IsThickRun.chainLink_source`, `Table.IsThickRun.chainLink_target`). The proofs are those
of the blueprint: every equation between cells is proved by computing the slots of its two sides
and applying `Table.cellSlot_injective` (`thm:table-cells-equal`).

The definitions depart from the blueprint as recorded in `rem:table-chain-cells-total`. The chain
cells and the links are defined at every natural number `i`, and no lemma about sub-blocks enters
their definitions. They read the main disk `m_l` at a natural number `l` when `l` is a position
with `p ≤ l ≤ q`, and the main disk `m_q` otherwise. The functions `Table.IsThickRun.faceAt` and
`Table.IsThickRun.linkAt` give these two readings a name inside the proofs; by definition the
chain cells and the links are their values (`chainCell` unfolds to `faceAt`, `chainLink` to
`linkAt`), and no statement of the file mentions them. Hence
`c_i = s_n(m_q)` for every `i ≥ r`, and the link at `0` equals `e_1`. The first positions are
numbered from `0` in Lean (`rem:table-sub-blocks`): `c_i` reads `T.blockStart n p q i`, which is
`first(i + 1)`, and `e_i` reads `T.blockStart n p q (i - 1)`, which is `first(i)`. Part (a) of
`lem:table-chain-list` is proved for every natural number `i`, not only for `i ≤ r`. The chain
index is a difference of natural numbers truncated at `0`; on the cells of `chain_n[p, q]` no
truncation occurs.

## Background

A thick `n`-run `[p, q]` (`Table.IsThickRun n p q`, in `Tables/SubBlocks.lean`,
`def:table-thick-run`) is an `n`-run (the field `run`) with `a_i > n` for every position `i` with
`p ≤ i ≤ q` (the field `long_gt`). The statements of this file take a proof `R` of it, and
`R.long_gt l hl h1 h2` is the inequality `n < a_l` that the faces of `m_l` in dimension `n` need.
In the same file, `T.cutCount n p l` is the number `cuts(l)` of the natural numbers `j` with
`p ≤ j < l` and `b_j = n`, `T.chainLength n p q` is the chain length `r = cuts(q) + 1`, and
`T.blockStart n p q i` is the first position `first(i + 1)` of the `(i + 1)`-th sub-block
(`def:table-sub-blocks`). The predicate `T.InChain n p q x` (`Tables/Chains.lean`,
`def:table-run-chain`) says that the `n`-cell `x` lies in the `n`-chain `chain_n[p, q]`, that is,
`x = [L_i, y]` for a position `i` with `p ≤ i ≤ q` and a morphism `y : D_n → D_{a_i}` of globes.

The slot `T.longSlot n i` of a natural number `i` at level `n`, written `slot_n(i)`, and the slot
`T.cellSlot x` of an `n`-cell `x`, written `slot(x)`, are defined in `Globular/TableSlots.lean`
(`def:table-cell-slot`); they satisfy `slot([L_i, y]) = slot_n(i) + bit(y)`, where the source
bit `bit(y)` is `1` if `y` is a source face and `0` otherwise. For a globular set `W`, natural
numbers `m < a`, a label `ε` and `w ∈ W_a`, `gsFace W h ε w` (`Globular/GlobeFace.lean`,
`def:gs-faces`) is the face `ε_{m,a}^* w`, written `s_m(w)` for `ε = σ` and `t_m(w)` for `ε = τ`;
the argument `h` is a proof of `m < a`. The main disk `m_l = [L_l, id_{a_l}]` at a position
`l ≤ k` is `T.disk ⟨l, hl⟩` with `hl : l < k + 1` (`Globular/TableDisks.lean`, `def:table-main-disk`).
For `m ≤ a`, `Globe.sourceOrId m a h` (`Globular/GlobeCases.lean`, `def:globe-source-or-id`) is
the morphism `σ^=_{m,a} : D_m → D_a`, equal to `σ_{m,a}` if `m < a` and to `id_a` if `m = a`, and
`T.cellSet.restrict f x` is the restriction `f^* x` in `[T]`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The end `q` of a thick `n`-run `[p, q]` is a position of the table, `q ≤ k`, in the form
`q < k + 1` that indexes the main disk `m_q`. -/
theorem Table.IsThickRun.end_lt {T : Table} {n p q : Nat} (R : T.IsThickRun n p q) :
    q < T.width + 1 :=
  R.run.linked.lt_width

/-- The face `ε_{n,a_l}^* m_l` in dimension `n` of the main disk at a natural number `l`, when `l`
is a position with `p ≤ l ≤ q`, and the face `ε_{n,a_q}^* m_q` otherwise. It keeps lemmas about
sub-blocks out of the definition of the chain cells (`rem:table-chain-cells-total`). -/
def Table.IsThickRun.faceAt {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    (e : Globe.Face) (l : Nat) : T.Cells n :=
  if h : l < T.width + 1 ∧ p ≤ l ∧ l ≤ q then
    gsFace T.cellSet (R.long_gt l h.left h.right.left h.right.right) e (T.disk ⟨l, h.left⟩)
  else
    gsFace T.cellSet (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q)) e (T.disk ⟨q, R.end_lt⟩)

/-- At a position `l` with `p ≤ l ≤ q`, `faceAt ε l` is the face `ε_{n,a_l}^* m_l` of the main
disk. -/
theorem Table.IsThickRun.faceAt_of_mem {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    (e : Globe.Face) {l : Nat} (h1 : p ≤ l) (h2 : l ≤ q) :
    R.faceAt e l = gsFace T.cellSet (R.long_gt l (Nat.lt_of_le_of_lt h2 R.end_lt) h1 h2) e
      (T.disk ⟨l, Nat.lt_of_le_of_lt h2 R.end_lt⟩) :=
  dite_eq_left ⟨Nat.lt_of_le_of_lt h2 R.end_lt, h1, h2⟩

/-- **Chain cells** (`def:table-chain-cells` (1)). Let `T` be a table, `n` a natural number and
`[p, q]` a thick `n`-run of `T` with chain length `r`. The chain cells of `[p, q]` are the
`n`-cells `c_i = t_n(m_{first(i+1)})` for `0 ≤ i < r` and `c_r = s_n(m_q)` of `[T]`. The function
is defined at every natural number `i` and takes the value `s_n(m_q)` at every `i ≥ r`
(`rem:table-chain-cells-total`); `T.blockStart n p q i` is `first(i + 1)`. -/
noncomputable def Table.IsThickRun.chainCell {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    (i : Nat) : T.Cells n :=
  if i < T.chainLength n p q then
    (if h : T.blockStart n p q i < T.width + 1 ∧ p ≤ T.blockStart n p q i ∧
        T.blockStart n p q i ≤ q then
      gsFace T.cellSet (R.long_gt _ h.left h.right.left h.right.right) Globe.Face.tau
        (T.disk ⟨T.blockStart n p q i, h.left⟩)
    else
      gsFace T.cellSet (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q)) Globe.Face.tau
        (T.disk ⟨q, R.end_lt⟩))
  else
    (if h : q < T.width + 1 ∧ p ≤ q ∧ q ≤ q then
      gsFace T.cellSet (R.long_gt q h.left h.right.left h.right.right) Globe.Face.sigma
        (T.disk ⟨q, h.left⟩)
    else
      gsFace T.cellSet (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q)) Globe.Face.sigma
        (T.disk ⟨q, R.end_lt⟩))

/-- The `(n+1)`-cell `(σ^=_{n+1,a_l})^* m_l` at a natural number `l` that is a position with
`p ≤ l ≤ q`, and the same cell at `q` otherwise: the main disk `m_l` if `a_l = n + 1`, and its
source `s_{n+1}(m_l)` if `a_l > n + 1`. It keeps lemmas about sub-blocks out of the definition of
the links (`rem:table-chain-cells-total`). -/
def Table.IsThickRun.linkAt {T : Table} {n p q : Nat} (R : T.IsThickRun n p q) (l : Nat) :
    T.Cells (n + 1) :=
  if h : l < T.width + 1 ∧ p ≤ l ∧ l ≤ q then
    T.cellSet.restrict (Globe.sourceOrId (n + 1) _ (R.long_gt l h.left h.right.left h.right.right))
      (T.disk ⟨l, h.left⟩)
  else
    T.cellSet.restrict (Globe.sourceOrId (n + 1) _
      (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q))) (T.disk ⟨q, R.end_lt⟩)

/-- **Links** (`def:table-chain-cells` (2)). Let `T` be a table, `n` a natural number and
`[p, q]` a thick `n`-run of `T` with chain length `r`. For `1 ≤ i ≤ r`, the link `e_i` is the
`(n+1)`-cell `(σ^=_{n+1,a})^* m_{first(i)}` of `[T]`, with `a = a_{first(i)}`: the main disk at
the first position of the `i`-th sub-block if `a = n + 1`, and its source in dimension `n + 1` if
`a > n + 1`. The first position `first(i)` is `T.blockStart n p q (i - 1)`; at `i = 0` the
truncated subtraction `0 - 1 = 0` gives the value `e_1` (`rem:table-chain-cells-total`). -/
noncomputable def Table.IsThickRun.chainLink {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    (i : Nat) : T.Cells (n + 1) :=
  if h : T.blockStart n p q (i - 1) < T.width + 1 ∧ p ≤ T.blockStart n p q (i - 1) ∧
      T.blockStart n p q (i - 1) ≤ q then
    T.cellSet.restrict (Globe.sourceOrId (n + 1) _ (R.long_gt _ h.left h.right.left h.right.right))
      (T.disk ⟨T.blockStart n p q (i - 1), h.left⟩)
  else
    T.cellSet.restrict (Globe.sourceOrId (n + 1) _
      (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q))) (T.disk ⟨q, R.end_lt⟩)

/-- **Chain index** (`def:table-chain-cells` (3)). For a table `T` and natural numbers `n` and
`p`, the chain index of an `n`-cell `x` of `[T]` is `index(x) = slot(x) - slot_n(p)` if
`slot(x) ≥ slot_n(p)`, and `0` otherwise; the second case is the truncated subtraction of natural
numbers. -/
noncomputable def Table.chainIndex (T : Table) (n p : Nat) (x : T.Cells n) : Nat :=
  T.cellSlot x - T.longSlot n p

/-- The defining equation of the chain index, for rewriting. -/
theorem Table.chainIndex_def (T : Table) (n p : Nat) (x : T.Cells n) :
    T.chainIndex n p x = T.cellSlot x - T.longSlot n p := rfl

/-- Every value of `faceAt` lies in the `n`-chain `chain_n[p, q]`, being a face of the main disk at
a position of `[p, q]`. It gives part (a) of `lem:table-chain-list` at every natural number. -/
theorem Table.IsThickRun.faceAt_inChain {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    (e : Globe.Face) (l : Nat) : T.InChain n p q (R.faceAt e l) := by
  by_cases h : l < T.width + 1 ∧ p ≤ l ∧ l ≤ q
  · rw [R.faceAt_of_mem e h.right.left h.right.right, T.gsFace_disk]
    exact ⟨l, h.left, h.right.left, h.right.right, _, rfl⟩
  · have he : R.faceAt e l = gsFace T.cellSet
        (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q)) e (T.disk ⟨q, R.end_lt⟩) :=
      dite_eq_right h
    rw [he, T.gsFace_disk]
    exact ⟨q, R.end_lt, R.run.linked.le, Nat.le_refl q, _, rfl⟩

/-- **The chain cells lie in the chain** (`lem:table-chain-list` (a)). Let `T` be a table, `n` a
natural number and `[p, q]` a thick `n`-run of `T` with chain cells `c_0, …, c_r`. For every
natural number `i`, the chain cell `c_i` lies in `chain_n[p, q]`. The blueprint states this for
`i ≤ r`; at `i > r` the value of the Lean function is `c_r`. -/
theorem Table.IsThickRun.chainCell_inChain {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    (i : Nat) : T.InChain n p q (R.chainCell i) := by
  by_cases h : i < T.chainLength n p q
  · have he : R.chainCell i = R.faceAt Globe.Face.tau (T.blockStart n p q i) := ite_eq_left h
    rw [he]
    exact R.faceAt_inChain _ _
  · have he : R.chainCell i = R.faceAt Globe.Face.sigma q := ite_eq_right h
    rw [he]
    exact R.faceAt_inChain _ _

/-- **The first end of the chain** (`lem:table-chain-ends`, first equation). Let `T` be a table,
`n` a natural number and `[p, q]` a thick `n`-run of `T` with chain cells `c_0, …, c_r`. Then
`c_0 = t_n(m_p)`. -/
theorem Table.IsThickRun.chainCell_zero {T : Table} {n p q : Nat} (R : T.IsThickRun n p q) :
    R.chainCell 0 = gsFace T.cellSet
      (R.long_gt p R.run.linked.start_lt (Nat.le_refl p) R.run.linked.le) Globe.Face.tau
      (T.disk ⟨p, R.run.linked.start_lt⟩) := by
  have he : R.chainCell 0 = R.faceAt Globe.Face.tau (T.blockStart n p q 0) :=
    ite_eq_left (Nat.zero_lt_succ _)
  rw [he, T.blockStart_zero]
  exact R.faceAt_of_mem _ (Nat.le_refl p) R.run.linked.le

/-- **The last end of the chain** (`lem:table-chain-ends`, second equation). Let `T` be a table,
`n` a natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and chain cells
`c_0, …, c_r`. Then `c_r = s_n(m_q)`. -/
theorem Table.IsThickRun.chainCell_length {T : Table} {n p q : Nat} (R : T.IsThickRun n p q) :
    R.chainCell (T.chainLength n p q) = gsFace T.cellSet
      (R.long_gt q R.end_lt R.run.linked.le (Nat.le_refl q)) Globe.Face.sigma
      (T.disk ⟨q, R.end_lt⟩) := by
  have he : R.chainCell (T.chainLength n p q) = R.faceAt Globe.Face.sigma q :=
    ite_eq_right (Nat.lt_irrefl _)
  rw [he]
  exact R.faceAt_of_mem _ R.run.linked.le (Nat.le_refl q)

/-- **Slots of the chain cells** (`lem:table-chain-cell-slot`). Let `T` be a table, `n` a natural
number and `[p, q]` a thick `n`-run of `T` with chain length `r` and chain cells `c_0, …, c_r`.
For every natural number `i ≤ r`, `slot(c_i) = slot_n(p) + i`. -/
theorem Table.IsThickRun.cellSlot_chainCell {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {i : Nat} (hi : i ≤ T.chainLength n p q) :
    T.cellSlot (R.chainCell i) = T.longSlot n p + i := by
  have hpq : p ≤ q := R.run.linked.le
  by_cases h : i < T.chainLength n p q
  -- Case `i < r`: `c_i = t_n(m_l)` with `l = first(i + 1)`, where `p ≤ l ≤ q` and `cuts(l) = i`
  -- (`lem:table-sub-blocks`), so `slot(c_i) = slot_n(l) = slot_n(p) + cuts(l)`.
  · have he : R.chainCell i = R.faceAt Globe.Face.tau (T.blockStart n p q i) := ite_eq_left h
    have h1 : p ≤ T.blockStart n p q i := T.le_blockStart hpq i
    have h2 : T.blockStart n p q i ≤ q := T.blockStart_le hpq h
    have hl : T.blockStart n p q i < T.width + 1 := Nat.lt_of_le_of_lt h2 R.end_lt
    rw [he, R.faceAt_of_mem _ h1 h2, T.gsFace_disk, T.cellSlot_cell_face,
      R.run.linked.longSlot_eq_add_cutCount h1 h2, T.cutCount_blockStart hpq h]
    rfl
  -- Case `i = r`: `c_r = s_n(m_q)`, so `slot(c_r) = slot_n(q) + 1 = slot_n(p) + cuts(q) + 1`.
  · have hir : i = T.chainLength n p q := Nat.le_antisymm hi (Nat.le_of_not_lt h)
    have he : R.chainCell i = R.faceAt Globe.Face.sigma q := ite_eq_right h
    rw [he, R.faceAt_of_mem _ hpq (Nat.le_refl q), T.gsFace_disk, T.cellSlot_cell_face,
      R.run.linked.longSlot_eq_add_cutCount hpq (Nat.le_refl q), hir]
    rfl

/-- **The chain index of a chain cell** (`lem:table-chain-list` (c)). Let `T` be a table, `n` a
natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and chain cells
`c_0, …, c_r`. For every natural number `i ≤ r`, `index(c_i) = i`. -/
theorem Table.IsThickRun.chainIndex_chainCell {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {i : Nat} (hi : i ≤ T.chainLength n p q) : T.chainIndex n p (R.chainCell i) = i := by
  rw [T.chainIndex_def, R.cellSlot_chainCell hi]
  exact Nat.add_sub_cancel_left _ _

/-- **Every cell of the chain is a chain cell** (`lem:table-chain-list` (b)). Let `T` be a table,
`n` a natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and chain cells
`c_0, …, c_r`, and let `x` be an `n`-cell of `[T]` in `chain_n[p, q]`. Then `index(x) ≤ r` and
`c_{index(x)} = x`. -/
theorem Table.IsThickRun.chainCell_chainIndex {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {x : T.Cells n} (hx : T.InChain n p q x) :
    T.chainIndex n p x ≤ T.chainLength n p q ∧ R.chainCell (T.chainIndex n p x) = x := by
  -- First: `slot(x) = slot_n(p) + d` with `d = index(x)`, and `d ≤ r` because
  -- `slot(x) ≤ slot_n(q) + 1 = slot_n(p) + r` (`lem:table-chain-slots`).
  refine Exists.elim (Nat.exists_eq_add_of_le (T.longSlot_le_cellSlot_of_inChain hx))
    (fun d hd => ?_)
  have hidx : T.chainIndex n p x = d := by
    rw [T.chainIndex_def, hd]
    exact Nat.add_sub_cancel_left _ _
  have hup : T.cellSlot x ≤ T.longSlot n p + T.chainLength n p q := by
    have h := T.cellSlot_le_of_inChain hx
    rw [R.run.linked.longSlot_eq_add_cutCount R.run.linked.le (Nat.le_refl q)] at h
    exact h
  have hdr : d ≤ T.chainLength n p q := by
    rw [hd] at hup
    exact Nat.le_of_add_le_add_left hup
  rw [hidx]
  -- Then `c_d` has the slot of `x` (`lem:table-chain-cell-slot`), so `c_d = x`
  -- (`thm:table-cells-equal`).
  refine ⟨hdr, T.cellSlot_injective n ?_⟩
  rw [R.cellSlot_chainCell hdr, hd]

/-- **Targets of the main disks of a thick run** (`lem:table-sub-block-faces`, first equation).
Let `T` be a table of width `k`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with
chain cells `c_0, …, c_r`, and let `l` be a natural number with `p ≤ l ≤ q`. Then
`t_n(m_l) = c_{cuts(l)}`. The position `l` indexes the main disk `m_l` through the bound
`l ≤ q ≤ k`. -/
theorem Table.IsThickRun.target_disk_eq {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {l : Nat} (h1 : p ≤ l) (h2 : l ≤ q) :
    gsFace T.cellSet (R.long_gt l (Nat.lt_of_le_of_lt h2 R.end_lt) h1 h2) Globe.Face.tau
        (T.disk ⟨l, Nat.lt_of_le_of_lt h2 R.end_lt⟩)
      = R.chainCell (T.cutCount n p l) := by
  have hc : T.cutCount n p l ≤ T.cutCount n p q := countBelow_mono _ l q h2
  refine T.cellSlot_injective n ?_
  rw [T.gsFace_disk, T.cellSlot_cell_face, R.cellSlot_chainCell (Nat.le_succ_of_le hc),
    R.run.linked.longSlot_eq_add_cutCount h1 h2]
  rfl

/-- **Sources of the main disks of a thick run** (`lem:table-sub-block-faces`, second equation).
Let `T` be a table of width `k`, `n` a natural number and `[p, q]` a thick `n`-run of `T` with
chain cells `c_0, …, c_r`, and let `l` be a natural number with `p ≤ l ≤ q`. Then
`s_n(m_l) = c_{cuts(l)+1}`. The position `l` indexes the main disk `m_l` through the bound
`l ≤ q ≤ k`. -/
theorem Table.IsThickRun.source_disk_eq {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {l : Nat} (h1 : p ≤ l) (h2 : l ≤ q) :
    gsFace T.cellSet (R.long_gt l (Nat.lt_of_le_of_lt h2 R.end_lt) h1 h2) Globe.Face.sigma
        (T.disk ⟨l, Nat.lt_of_le_of_lt h2 R.end_lt⟩)
      = R.chainCell (T.cutCount n p l + 1) := by
  have hc : T.cutCount n p l ≤ T.cutCount n p q := countBelow_mono _ l q h2
  refine T.cellSlot_injective n ?_
  rw [T.gsFace_disk, T.cellSlot_cell_face, R.cellSlot_chainCell (Nat.succ_le_succ hc),
    R.run.linked.longSlot_eq_add_cutCount h1 h2]
  rfl

/-- At a position `l` with `p ≤ l ≤ q`, `linkAt l` is the restriction `(σ^=_{n+1,a_l})^* m_l` of
the main disk. -/
theorem Table.IsThickRun.linkAt_of_mem {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {l : Nat} (h1 : p ≤ l) (h2 : l ≤ q) :
    R.linkAt l = T.cellSet.restrict
      (Globe.sourceOrId (n + 1) _ (R.long_gt l (Nat.lt_of_le_of_lt h2 R.end_lt) h1 h2))
      (T.disk ⟨l, Nat.lt_of_le_of_lt h2 R.end_lt⟩) :=
  dite_eq_left ⟨Nat.lt_of_le_of_lt h2 R.end_lt, h1, h2⟩

/-- **Sources of the links** (`lem:table-chain-links`, first equation). Let `T` be a table, `n` a
natural number and `[p, q]` a thick `n`-run of `T` with chain length `r`, chain cells
`c_0, …, c_r` and links `e_1, …, e_r`. For every natural number `i` with `1 ≤ i ≤ r`,
`s_n(e_i) = c_i`. -/
theorem Table.IsThickRun.chainLink_source {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ T.chainLength n p q) :
    gsFace T.cellSet (Nat.lt_succ_self n) Globe.Face.sigma (R.chainLink i) = R.chainCell i := by
  -- Put `l = first(i)`; then `p ≤ l ≤ q` (`lem:table-sub-blocks`).
  have hpq : p ≤ q := R.run.linked.le
  have hi1 : i - 1 < T.chainLength n p q := Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.one_pos) h2
  have hs1 : p ≤ T.blockStart n p q (i - 1) := T.le_blockStart hpq (i - 1)
  have hs2 : T.blockStart n p q (i - 1) ≤ q := T.blockStart_le hpq hi1
  have hl : T.blockStart n p q (i - 1) < T.width + 1 := Nat.lt_of_le_of_lt hs2 R.end_lt
  show gsFace T.cellSet (Nat.lt_succ_self n) Globe.Face.sigma
    (R.linkAt (T.blockStart n p q (i - 1))) = R.chainCell i
  -- First: the `n`-faces of `e_i = (σ^=_{n+1,a_l})^* m_l` are those of `m_l`
  -- (`lem:globe-comp-face`).
  rw [R.linkAt_of_mem hs1 hs2]
  refine Eq.trans (gsFace_restrict_sourceOrId T.cellSet (R.long_gt _ hl hs1 hs2)
    (Nat.lt_succ_self n) Globe.Face.sigma (T.disk ⟨_, hl⟩)) ?_
  -- Second: `s_n(m_l) = c_{cuts(l)+1}` (`lem:table-sub-block-faces`) and `cuts(l) = i - 1`
  -- (`lem:table-sub-blocks`).
  rw [R.source_disk_eq hs1 hs2, T.cutCount_blockStart hpq hi1, Nat.sub_add_cancel h1]

/-- **Targets of the links** (`lem:table-chain-links`, second equation). Let `T` be a table, `n` a
natural number and `[p, q]` a thick `n`-run of `T` with chain length `r`, chain cells
`c_0, …, c_r` and links `e_1, …, e_r`. For every natural number `i` with `1 ≤ i ≤ r`,
`t_n(e_i) = c_{i-1}`. -/
theorem Table.IsThickRun.chainLink_target {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ T.chainLength n p q) :
    gsFace T.cellSet (Nat.lt_succ_self n) Globe.Face.tau (R.chainLink i) = R.chainCell (i - 1) := by
  -- Put `l = first(i)`; then `p ≤ l ≤ q` (`lem:table-sub-blocks`).
  have hpq : p ≤ q := R.run.linked.le
  have hi1 : i - 1 < T.chainLength n p q := Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.one_pos) h2
  have hs1 : p ≤ T.blockStart n p q (i - 1) := T.le_blockStart hpq (i - 1)
  have hs2 : T.blockStart n p q (i - 1) ≤ q := T.blockStart_le hpq hi1
  have hl : T.blockStart n p q (i - 1) < T.width + 1 := Nat.lt_of_le_of_lt hs2 R.end_lt
  show gsFace T.cellSet (Nat.lt_succ_self n) Globe.Face.tau
    (R.linkAt (T.blockStart n p q (i - 1))) = R.chainCell (i - 1)
  -- First: the `n`-faces of `e_i = (σ^=_{n+1,a_l})^* m_l` are those of `m_l`
  -- (`lem:globe-comp-face`).
  rw [R.linkAt_of_mem hs1 hs2]
  refine Eq.trans (gsFace_restrict_sourceOrId T.cellSet (R.long_gt _ hl hs1 hs2)
    (Nat.lt_succ_self n) Globe.Face.tau (T.disk ⟨_, hl⟩)) ?_
  -- Second: `t_n(m_l) = c_{cuts(l)}` (`lem:table-sub-block-faces`) and `cuts(l) = i - 1`
  -- (`lem:table-sub-blocks`).
  rw [R.target_disk_eq hs1 hs2, T.cutCount_blockStart hpq hi1]

end HomotopyHypothesis.Globular
