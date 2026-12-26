import HomotopyHypothesis.Tables.InsertDisks

/-!
# Old and inserted positions of a table with inserted disks

Let `T` be a table of width `k`, with long labels `a_0, …, a_k` and short labels
`b_0, …, b_{k-1}`, and let `D` be insertion data for `T`, with level `d` and numbers `N(p)`. The
positions of the table `insert(T; D)` fall into blocks, one for each position `p ≤ k` of `T`: the
block of `p` consists of the numbers `offset(p) + o` with `0 ≤ o ≤ N(p)`. This file names these
positions. The old position of a position `j ≤ k` of `T` is `offset(j) + N(j)`, the last number of
the block of `j`; for a position `p ≤ k` and a natural number `i < N(p)`, the inserted position
`(p, i)` is `offset(p) + N(p) - 1 - i`. The file computes the labels of `insert(T; D)` at these
positions, shows that every position is old or inserted in exactly one way, determines the
position that follows a given one, and defines the old disks `m̄_j` and the inserted disks
`m̃_{p,i}`, the main disks of `insert(T; D)` at the old and at the inserted positions.

The file formalizes the following nodes of the blueprint section "Raising positions and
inserting disks" (`sec:tablecells-operations`): `def:table-insert-disks-positions` (`oldPos`,
`newPos`), `lem:table-insert-disks-long` (`long_oldPos`, `long_newPos`),
`def:table-old-new-disks` (`oldDisk`, `newDisk`), `lem:table-insert-disks-short`
(`short_oldPos`, `short_newPos`, with the bounds `oldPos_lt_width` and `newPos_lt_width`),
`lem:table-insert-disks-cases` (`pos_cases`), `lem:table-insert-disks-distinct`
(`oldPos_injective`, `newPos_injective`, `oldPos_ne_newPos`), `lem:table-insert-disks-after-old`
(`oldPos_succ_val`, `newPos_last_val`, `oldPos_val_of_count_eq_zero`) and
`lem:table-insert-disks-after-new` (`newPos_succ_val`, `newPos_zero_succ_val`). The gluings of the
old and inserted disks are in `Tables/InsertDisksFamily.lean`.

The proofs follow the blueprint. They rest on three facts of `Tables/InsertDisks.lean`: the
number `offset(p) + o` with `o ≤ N(p)` lies in the block of `p` (`blockOf_offset_add`), the labels
of `insert(T; D)` at that number are those of `lem:table-insert-block-labels`
(`longLabel_offset_add`, `shortLabel_offset_add`), and every position of `insert(T; D)` has this
form (`exists_offset_add`).

The formalization departs from the blueprint in two points of encoding. The lemmas on the
position that follows a given one (`lem:table-insert-disks-after-old`,
`lem:table-insert-disks-after-new`) are equations between the natural numbers underlying the
positions, where `P.val` is the number underlying a position `P`. The old and inserted disks are
not defined through `Table.disk`, but as the cells `[L_P, σ^=_{m,a}]` at their positions `P`,
where `m` is the dimension of the disk and `a` the long label of `insert(T; D)` at `P`; the two
are equal only by `lem:table-insert-disks-long`, and this definition avoids a transport along
that equation (`rem:table-old-new-disks`).

## Background

A position of a table `T` of width `k` is an element `i` of `Fin (k + 1)`; `T.label (Sum.inl i)`
is the long label `a_i`, and `T.label (Sum.inr j)` is the short label `b_j` for `j : Fin k`. For
`j : Fin k`, `j.castSucc` is `j` viewed as a position of `T`.

Recall from `Tables/InsertDisks.lean` that insertion data `D : T.InsertDisksData`
(`def:table-insert-data`) consist of a natural number `d`, the level (`D.level`), and a natural
number `N(p)` (`D.count p`) for every natural number `p`, such that every position `p ≤ k` with
`N(p) > 0` satisfies `d < a_p`, and `b_{p-1} < d` if `p ≥ 1`. The offsets (`D.offset`) are given
by `offset(0) = 0` and `offset(p + 1) = offset(p) + N(p) + 1`. The table `insert(T; D)`
(`T.insertDisks D`) has width `w = offset(k) + N(k)`; at the number `offset(p) + o` with
`o ≤ N(p)`, its long label is `d + 1` if `o < N(p)` and `a_p` if `o = N(p)`, and its short label
is `d` if `o < N(p)` and `b_p` if `o = N(p)`.

The `n`-cells of the globular set `[T]` of a table are the classes `[X, y]` (`T.cell X y`, in
`Globular/TableSet.lean`; `def:table-cells`) of a vertex `X` of the zigzag graph and a morphism
`y : D_n → D_{T(X)}` of globes; `T.Cells n` is the set of these classes, and the long vertex `L_i`
is `Sum.inl i`. The main disk of `T` at a position `i` is `m_i = [L_i, id_{a_i}]` (`Table.disk`,
in `Globular/TableDisks.lean`; `def:table-main-disk`). For `m ≤ a`, `Globe.sourceOrId m a` (in
`Globular/GlobeCases.lean`) is the morphism `σ^=_{m,a} : D_m → D_a` that is the source face
`σ_{m,a}` if `m < a` and the identity `id_a` if `m = a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Table.InsertDisksData

variable {T : Table}

/-- For a position `j ≤ k` of `T`, the number `offset(j) + N(j)` is at most the width of
`insert(T; D)`. This is the bound that makes the old position of `j` a position. -/
theorem oldPos_lt (D : T.InsertDisksData) (j : Fin (T.width + 1)) :
    D.offset j.val + D.count j.val < (T.insertDisks D).width + 1 := by
  refine Nat.lt_succ_of_le ?_
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with
  | inl he => rw [he]; exact Nat.le_refl _
  | inr hl =>
    exact Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (D.offset_mono (j.val + 1) T.width hl) (Nat.le_add_right _ _))

/-- **Old position** (`def:table-insert-disks-positions` (1)). For a table `T` of width `k`,
insertion data `D` for `T` with numbers `N(p)`, and a position `j ≤ k` of `T`, the old position
of `j` is the position `offset(j) + N(j)` of `insert(T; D)`, the last number of the block of
`j`. -/
def oldPos (D : T.InsertDisksData) (j : Fin (T.width + 1)) : Fin ((T.insertDisks D).width + 1) :=
  ⟨D.offset j.val + D.count j.val, D.oldPos_lt j⟩

/-- For a position `p ≤ k` of `T` and every natural number `i`, the number
`offset(p) + N(p) - 1 - i` is at most the width of `insert(T; D)`, since it is at most the old
position of `p`. The subtraction is that of natural numbers, cut off at `0`, so the bound holds
without the hypothesis `i < N(p)`. -/
theorem newPos_lt (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat) :
    D.offset p.val + D.count p.val - 1 - i < (T.insertDisks D).width + 1 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) (D.oldPos_lt p)

/-- **Inserted position** (`def:table-insert-disks-positions` (2)). For a table `T` of width
`k`, insertion data `D` for `T` with numbers `N(p)`, a position `p ≤ k` of `T` and a natural
number `i < N(p)`, the inserted position `(p, i)` is the position `offset(p) + N(p) - 1 - i` of
`insert(T; D)`. The inserted positions in front of `p` are numbered from right to left: `(p, 0)`
immediately precedes the old position of `p` (`newPos_zero_succ_val`), and `(p, N(p) - 1)` is
the first number `offset(p)` of the block of `p` (`newPos_last_val`). The proof of `i < N(p)` is
an argument so that `(p, i)` is defined exactly for the pairs of the blueprint; the number itself
is computed without it. -/
def newPos (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat) (_ : i < D.count p.val) :
    Fin ((T.insertDisks D).width + 1) :=
  ⟨D.offset p.val + D.count p.val - 1 - i, D.newPos_lt p i⟩

/-- For a position `p ≤ k` and `i < N(p)`, the inserted position `(p, i)` is the number
`offset(p) + o` of the block of `p` with `o = N(p) - 1 - i`. In this form the labels at `(p, i)`
are read off the definition of `insert(T; D)`. -/
theorem newPos_val (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) :
    (D.newPos p i hi).val = D.offset p.val + (D.count p.val - 1 - i) := by
  show D.offset p.val + D.count p.val - 1 - i = _
  rw [Nat.add_sub_assoc (Nat.lt_of_le_of_lt (Nat.zero_le i) hi),
    Nat.add_sub_assoc (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi))]

/-- For `i < N(p)`, the number `N(p) - 1 - i` is less than `N(p)`: the inserted position
`(p, i)` is not the last number of the block of `p`. -/
theorem newPos_place_lt (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) : D.count p.val - 1 - i < D.count p.val :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) Nat.one_pos)

/-- **Long labels after an insertion**, part (a) (`lem:table-insert-disks-long`). For a table `T`
of width `k`, insertion data `D` for `T` and a position `j ≤ k` of `T`, the long label of
`insert(T; D)` at the old position of `j` is `a_j`. -/
theorem long_oldPos (D : T.InsertDisksData) (j : Fin (T.width + 1)) :
    (T.insertDisks D).label (Sum.inl (D.oldPos j)) = T.label (Sum.inl j) := by
  show D.longLabel (D.offset j.val + D.count j.val) = T.label (Sum.inl j)
  rw [D.longLabel_offset_add j.isLt (Nat.le_refl _), ite_eq_right (Nat.lt_irrefl _),
    T.longAt_of_lt j.isLt]

/-- **Long labels after an insertion**, part (b) (`lem:table-insert-disks-long`). For a table `T`
of width `k`, insertion data `D` for `T` with level `d` and numbers `N(p)`, a position `p ≤ k` of
`T` and a natural number `i < N(p)`, the long label of `insert(T; D)` at the inserted position
`(p, i)` is `d + 1`. -/
theorem long_newPos (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) :
    (T.insertDisks D).label (Sum.inl (D.newPos p i hi)) = D.level + 1 := by
  show D.longLabel (D.newPos p i hi).val = D.level + 1
  rw [D.newPos_val p i hi, D.longLabel_offset_add p.isLt (Nat.le_of_lt (D.newPos_place_lt p i hi)),
    ite_eq_left (D.newPos_place_lt p i hi)]

/-- The bound of `lem:table-insert-disks-short` (a): for `j < k`, the old position of `j` is less
than the width `w` of `insert(T; D)`, so that the short label of `insert(T; D)` there is
defined. -/
theorem oldPos_lt_width (D : T.InsertDisksData) (j : Fin T.width) :
    (D.oldPos j.castSucc).val < (T.insertDisks D).width := by
  show D.offset j.val + D.count j.val < D.offset T.width + D.count T.width
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_trans (D.offset_mono (j.val + 1) T.width j.isLt) (Nat.le_add_right _ _))

/-- The bound of `lem:table-insert-disks-short` (b): for a position `p ≤ k` and `i < N(p)`, the
inserted position `(p, i)` is less than the width `w` of `insert(T; D)`, so that the short label
of `insert(T; D)` there is defined. -/
theorem newPos_lt_width (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) : (D.newPos p i hi).val < (T.insertDisks D).width := by
  rw [D.newPos_val p i hi]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (D.newPos_place_lt p i hi) _)
    (Nat.le_of_lt_succ (D.oldPos_lt p))

/-- **Short labels after an insertion**, part (a) (`lem:table-insert-disks-short`). For a table
`T` of width `k`, insertion data `D` for `T` and a natural number `j < k`, the short label of
`insert(T; D)` at the old position of `j` is `b_j`. The short labels of a table of width `w` are
indexed by `Fin w`, so the old position of `j` enters as a number less than `w`, by
`oldPos_lt_width`. -/
theorem short_oldPos (D : T.InsertDisksData) (j : Fin T.width) :
    (T.insertDisks D).label (Sum.inr ⟨(D.oldPos j.castSucc).val, D.oldPos_lt_width j⟩)
      = T.label (Sum.inr j) := by
  show D.shortLabel (D.offset j.val + D.count j.val) = T.label (Sum.inr j)
  rw [D.shortLabel_offset_add (Nat.lt_succ_of_lt j.isLt) (Nat.le_refl _),
    ite_eq_right (Nat.lt_irrefl _), T.shortAt_of_lt j.isLt]

/-- **Short labels after an insertion**, part (b) (`lem:table-insert-disks-short`). For a table
`T` of width `k`, insertion data `D` for `T` with level `d` and numbers `N(p)`, a position
`p ≤ k` of `T` and a natural number `i < N(p)`, the short label of `insert(T; D)` at the inserted
position `(p, i)` is `d`. The position enters as a number less than the width of `insert(T; D)`,
by `newPos_lt_width`. -/
theorem short_newPos (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) :
    (T.insertDisks D).label (Sum.inr ⟨(D.newPos p i hi).val, D.newPos_lt_width p i hi⟩)
      = D.level := by
  show D.shortLabel (D.newPos p i hi).val = D.level
  rw [D.newPos_val p i hi, D.shortLabel_offset_add p.isLt (Nat.le_of_lt (D.newPos_place_lt p i hi)),
    ite_eq_left (D.newPos_place_lt p i hi)]

/-- **Every position is old or inserted** (`lem:table-insert-disks-cases`). For a table `T` of
width `k` and insertion data `D` for `T` with numbers `N(p)`, every position `P` of
`insert(T; D)` is the old position of a position `j ≤ k` of `T`, or the inserted position
`(p, i)` for a position `p ≤ k` of `T` and a natural number `i < N(p)`. -/
theorem pos_cases (D : T.InsertDisksData) (P : Fin ((T.insertDisks D).width + 1)) :
    (∃ j : Fin (T.width + 1), P = D.oldPos j) ∨
      (∃ (p : Fin (T.width + 1)) (i : Nat) (hi : i < D.count p.val), P = D.newPos p i hi) := by
  -- Write `P = offset(p) + o` with `p ≤ k` and `o ≤ N(p)`.
  refine Exists.elim (D.exists_offset_add (Nat.le_of_lt_succ P.isLt)) (fun p hp =>
    Exists.elim hp.right (fun o ho => ?_))
  by_cases h : o < D.count p
  -- If `o < N(p)`, then `P` is the inserted position `(p, N(p) - 1 - o)`.
  · have hoc : o ≤ D.count p - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt h)
    have hi : D.count p - 1 - o < D.count (⟨p, hp.left⟩ : Fin (T.width + 1)).val :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le o) h)
        Nat.one_pos)
    refine Or.inr ⟨⟨p, hp.left⟩, D.count p - 1 - o, hi, Fin.ext ?_⟩
    rw [D.newPos_val]
    show P.val = D.offset p + (D.count p - 1 - (D.count p - 1 - o))
    rw [Nat.sub_sub_self hoc]
    exact ho.right
  -- If `o = N(p)`, then `P` is the old position of `p`.
  · have hoe : o = D.count p := Nat.le_antisymm ho.left (Nat.le_of_not_lt h)
    refine Or.inl ⟨⟨p, hp.left⟩, Fin.ext ?_⟩
    show P.val = D.offset p + D.count p
    rw [← hoe]
    exact ho.right

/-- **Old and inserted positions are distinct**, part (a) (`lem:table-insert-disks-distinct`).
For a table `T` of width `k` and insertion data `D` for `T`, if positions `j, j' ≤ k` of `T` have
the same old position, then `j = j'`. -/
theorem oldPos_injective (D : T.InsertDisksData) {j j' : Fin (T.width + 1)}
    (h : D.oldPos j = D.oldPos j') : j = j' := by
  have hv : D.offset j.val + D.count j.val = D.offset j'.val + D.count j'.val :=
    congrArg Fin.val h
  refine Fin.ext (Eq.trans (D.blockOf_offset_add j.isLt (Nat.le_refl _)).symm ?_)
  rw [hv]
  exact D.blockOf_offset_add j'.isLt (Nat.le_refl _)

/-- **Old and inserted positions are distinct**, part (b) (`lem:table-insert-disks-distinct`).
For a table `T` of width `k` and insertion data `D` for `T` with numbers `N(p)`, if positions
`p, p' ≤ k` of `T` and natural numbers `i < N(p)` and `i' < N(p')` give the same inserted
position `(p, i) = (p', i')`, then `p = p'` and `i = i'`. -/
theorem newPos_injective (D : T.InsertDisksData) {p p' : Fin (T.width + 1)} {i i' : Nat}
    (hi : i < D.count p.val) (hi' : i' < D.count p'.val)
    (h : D.newPos p i hi = D.newPos p' i' hi') : p = p' ∧ i = i' := by
  have hv : D.offset p.val + (D.count p.val - 1 - i)
      = D.offset p'.val + (D.count p'.val - 1 - i') := by
    rw [← D.newPos_val p i hi, ← D.newPos_val p' i' hi']
    exact congrArg Fin.val h
  -- The common position lies in the blocks of `p` and of `p'`, so `p = p'`.
  have hpp : p.val = p'.val := by
    refine Eq.trans (D.blockOf_offset_add p.isLt (Nat.le_of_lt (D.newPos_place_lt p i hi))).symm ?_
    rw [hv]
    exact D.blockOf_offset_add p'.isLt (Nat.le_of_lt (D.newPos_place_lt p' i' hi'))
  have hpe : p = p' := Fin.ext hpp
  subst hpe
  refine ⟨rfl, ?_⟩
  -- Then `N(p) - 1 - i = N(p) - 1 - i'` with `i, i' < N(p)`, so `i = i'`.
  have hc : D.count p.val - 1 - i = D.count p.val - 1 - i' := Nat.add_left_cancel hv
  have e1 : D.count p.val - 1 - (D.count p.val - 1 - i) = i :=
    Nat.sub_sub_self (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi))
  have e2 : D.count p.val - 1 - (D.count p.val - 1 - i') = i' :=
    Nat.sub_sub_self (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi'))
  exact Eq.trans e1.symm (Eq.trans (congrArg (fun t => D.count p.val - 1 - t) hc) e2)

/-- **Old and inserted positions are distinct**, part (c) (`lem:table-insert-disks-distinct`).
For a table `T` of width `k`, insertion data `D` for `T` with numbers `N(p)`, positions
`j, p ≤ k` of `T` and a natural number `i < N(p)`, the old position of `j` differs from the
inserted position `(p, i)`. -/
theorem oldPos_ne_newPos (D : T.InsertDisksData) (j p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) : D.oldPos j ≠ D.newPos p i hi := by
  intro h
  have hv : D.offset j.val + D.count j.val = D.offset p.val + (D.count p.val - 1 - i) := by
    rw [← D.newPos_val p i hi]
    exact congrArg Fin.val h
  -- The common position lies in the blocks of `j` and of `p`, so `j = p`.
  have hjp : j.val = p.val := by
    refine Eq.trans (D.blockOf_offset_add j.isLt (Nat.le_refl _)).symm ?_
    rw [hv]
    exact D.blockOf_offset_add p.isLt (Nat.le_of_lt (D.newPos_place_lt p i hi))
  -- Then `N(p) = N(p) - 1 - i`, which is less than `N(p)`.
  rw [hjp] at hv
  have hc : D.count p.val = D.count p.val - 1 - i := Nat.add_left_cancel hv
  exact Nat.lt_irrefl _ (Eq.subst (motive := fun t => t < D.count p.val) hc.symm
    (D.newPos_place_lt p i hi))

/-- **The position after an old position**, part (a) (`lem:table-insert-disks-after-old`). For a
table `T` of width `k`, insertion data `D` for `T` and a natural number `j < k`, the old position
of `j`, plus one, is `offset(j + 1)`. With parts (b) and (c) (`newPos_last_val`,
`oldPos_val_of_count_eq_zero`), the position after the old position of `j` is the inserted
position `(j + 1, N(j + 1) - 1)` if `N(j + 1) > 0`, and the old position of `j + 1` if
`N(j + 1) = 0`. -/
theorem oldPos_succ_val (D : T.InsertDisksData) (j : Fin T.width) :
    (D.oldPos j.castSucc).val + 1 = D.offset (j.val + 1) := rfl

/-- **The position after an old position**, part (b) (`lem:table-insert-disks-after-old`). For a
table `T` of width `k`, insertion data `D` for `T` with numbers `N(p)`, and a position `p ≤ k` of
`T` with `N(p) > 0`, the inserted position `(p, N(p) - 1)` is `offset(p)`. -/
theorem newPos_last_val (D : T.InsertDisksData) (p : Fin (T.width + 1)) (h : 0 < D.count p.val) :
    (D.newPos p (D.count p.val - 1) (Nat.sub_lt h Nat.one_pos)).val = D.offset p.val := by
  rw [D.newPos_val, Nat.sub_self]
  rfl

/-- **The position after an old position**, part (c) (`lem:table-insert-disks-after-old`). For a
table `T` of width `k`, insertion data `D` for `T` with numbers `N(p)`, and a position `p ≤ k` of
`T` with `N(p) = 0`, the old position of `p` is `offset(p)`. -/
theorem oldPos_val_of_count_eq_zero (D : T.InsertDisksData) (p : Fin (T.width + 1))
    (h : D.count p.val = 0) : (D.oldPos p).val = D.offset p.val := by
  show D.offset p.val + D.count p.val = D.offset p.val
  rw [h]
  rfl

/-- **The position after an inserted position**, part (a) (`lem:table-insert-disks-after-new`).
For a table `T` of width `k`, insertion data `D` for `T` with numbers `N(p)`, a position `p ≤ k`
of `T` and a natural number `i` with `i + 1 < N(p)`, the inserted position `(p, i + 1)`, plus
one, is the inserted position `(p, i)`. -/
theorem newPos_succ_val (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i + 1 < D.count p.val) :
    (D.newPos p (i + 1) hi).val + 1 = (D.newPos p i (Nat.lt_of_succ_lt hi)).val := by
  rw [D.newPos_val, D.newPos_val, Nat.add_assoc, ← Nat.sub_sub,
    Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_sub_of_add_lt hi))]

/-- **The position after an inserted position**, part (b) (`lem:table-insert-disks-after-new`).
For a table `T` of width `k`, insertion data `D` for `T` with numbers `N(p)`, and a position
`p ≤ k` of `T` with `N(p) > 0`, the inserted position `(p, 0)`, plus one, is the old position of
`p`. -/
theorem newPos_zero_succ_val (D : T.InsertDisksData) (p : Fin (T.width + 1))
    (hp : 0 < D.count p.val) : (D.newPos p 0 hp).val + 1 = (D.oldPos p).val := by
  rw [D.newPos_val, Nat.sub_zero, Nat.add_assoc, Nat.sub_add_cancel hp]
  rfl

/-- **Old disk** (`def:table-old-new-disks` (1)). For a table `T` of width `k`, insertion data `D`
for `T` and a position `j ≤ k` of `T`, the old disk `m̄_j` is the main disk of `insert(T; D)` at
the old position `P` of `j`, an `a_j`-cell of `[insert(T; D)]`. It is defined as the cell
`[L_P, σ^=_{a_j,a}]`, where `a` is the long label of `insert(T; D)` at `P`; since `a = a_j` by
`long_oldPos`, the morphism `σ^=_{a_j,a}` is the identity, and the cell is an `a_j`-cell without
a transport along that equation (`rem:table-old-new-disks`). -/
noncomputable def oldDisk (D : T.InsertDisksData) (j : Fin (T.width + 1)) :
    (T.insertDisks D).Cells (T.label (Sum.inl j)) :=
  (T.insertDisks D).cell (Sum.inl (D.oldPos j))
    (Globe.sourceOrId _ _ (Nat.le_of_eq (D.long_oldPos j).symm))

/-- **Inserted disk** (`def:table-old-new-disks` (2)). For a table `T` of width `k`, insertion
data `D` for `T` with level `d` and numbers `N(p)`, a position `p ≤ k` of `T` and a natural number
`i < N(p)`, the inserted disk `m̃_{p,i}` is the main disk of `insert(T; D)` at the inserted
position `P = (p, i)`, a `(d + 1)`-cell of `[insert(T; D)]`. As for the old disks, it is defined
as the cell `[L_P, σ^=_{d+1,a}]`, where `a` is the long label at `P`, equal to `d + 1` by
`long_newPos`. -/
noncomputable def newDisk (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) : (T.insertDisks D).Cells (D.level + 1) :=
  (T.insertDisks D).cell (Sum.inl (D.newPos p i hi))
    (Globe.sourceOrId _ _ (Nat.le_of_eq (D.long_newPos p i hi).symm))

/-- The defining equation of the old disk, for rewriting. -/
theorem oldDisk_def (D : T.InsertDisksData) (j : Fin (T.width + 1)) :
    D.oldDisk j = (T.insertDisks D).cell (Sum.inl (D.oldPos j))
      (Globe.sourceOrId _ _ (Nat.le_of_eq (D.long_oldPos j).symm)) := rfl

/-- The defining equation of the inserted disk, for rewriting. -/
theorem newDisk_def (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i < D.count p.val) :
    D.newDisk p i hi = (T.insertDisks D).cell (Sum.inl (D.newPos p i hi))
      (Globe.sourceOrId _ _ (Nat.le_of_eq (D.long_newPos p i hi).symm)) := rfl

end Table.InsertDisksData

end HomotopyHypothesis.Globular
