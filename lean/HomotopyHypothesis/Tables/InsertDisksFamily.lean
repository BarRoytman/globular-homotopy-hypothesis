import HomotopyHypothesis.Tables.InsertDisksPositions
import HomotopyHypothesis.Globular.TableFamilies
import HomotopyHypothesis.Globular.TableSlotsEqual

/-!
# Gluings of old and inserted disks, and the dimension after an insertion

Let `T` be a table of width `k`, with long labels `a_0, …, a_k` and short labels
`b_0, …, b_{k-1}`, and let `D` be insertion data for `T`, with level `d` and numbers `N(p)`. This
file proves three facts about the cells of the globular set `[insert(T;D)]`. The old disks
`m̄_0, …, m̄_k` form a family over `T`. For each position `p ≤ k`, the inserted disks
`m̃_{p,0}, …, m̃_{p,N(p)-1}` satisfy `s(m̃_{p,0}) = t_d(m̄_p)` and
`s(m̃_{p,i+1}) = t(m̃_{p,i})`, and they have the same faces as `m̄_p` below dimension `d`. The
file also proves `dim insert(T;D) ≤ max(dim T, d+1)`, and that `insert(T;D) = T` when `N(p) = 0`
for every position `p ≤ k`.

It formalizes the first three results of the subsection "Gluings and families" of the blueprint
section "Raising positions and inserting disks" (`sec:tablecells-operations`):
`lem:table-insert-disks-glue`, `lem:table-insert-disks-lower-faces` and
`lem:table-insert-disks-dim`. The combined family of that subsection and
`thm:table-insert-disks-family` are in `Tables/InsertFamily.lean`.

The proofs follow the blueprint. Each gluing equation is proved by computing the slots of its two
sides and applying `thm:table-cells-equal` (`Table.cellSlot_injective`). The formalization departs
from the blueprint proof of part (a) of `lem:table-insert-disks-glue` in one point: the blueprint
treats `N(j+1) > 0` and `N(j+1) = 0` separately, whereas the formal proof treats both at once,
because `Table.longSlot_eq_of_lt_short` needs the bound `b_j < d` only at the inserted positions in
front of `j + 1`, and there are none when `N(j+1) = 0`. The induction `offset(p) = p` in the
blueprint proof of part (b) of `lem:table-insert-disks-dim` is the separate lemma
`offset_eq_self`.

The main declarations are `isFamily_oldDisk`, `newDisk_source_zero` and `newDisk_source_succ`
(the three parts of `lem:table-insert-disks-glue`), `gsFace_newDisk_lower`,
`dim_insertDisks_le` and `insertDisks_eq_self`.

## Background

A position of `T` is an element `i` of `Fin (T.width + 1)`, and `T.label (Sum.inl i)` and
`T.label (Sum.inr j)` are the labels `a_i` and `b_j`; for `j : Fin T.width`, `j.castSucc` and
`j.succ` are the positions `j` and `j + 1`. For a globular set `W`, natural numbers `m < n`, a
label `ε` and an `n`-cell `w` of `W`, `gsFace W h ε w` is the face `ε_{m,n}^* w`
(`Globular/GlobeFace.lean`; `def:gs-faces`), so `s_m(w)` and `t_m(w)` are the faces with the
labels `σ` and `τ`. A family over `T` in `W` (`Table.IsFamily`, in `Globular/TableFamilies.lean`;
`def:table-family`) is a tuple `(x_0, …, x_k)` of cells `x_i ∈ W_{a_i}` with
`σ_{b_j,a_j}^* x_j = τ_{b_j,a_{j+1}}^* x_{j+1}` for every `j < k`. The dimension `dim T`
(`Table.dim`, in `Globular/TableLabels.lean`; `def:table-dim`) is the largest long label of `T`.

Insertion data `D` for `T` (`Table.InsertDisksData`, in `Tables/InsertDisks.lean`;
`def:table-insert-data`) consist of a level `d` (`D.level`) and a natural number `N(p)`
(`D.count p`) for every natural number `p`, such that every position `p ≤ k` with `N(p) > 0`
satisfies `d < a_p` (`D.long_gt`) and, if `p ≥ 1`, `b_{p-1} < d` (`D.short_lt`). The offsets are
`offset(0) = 0` and `offset(p+1) = offset(p) + N(p) + 1` (`D.offset`). The table
`insert(T;D)` (`T.insertDisks D`) has width `offset(k) + N(k)`. At the number `offset(p) + o`,
with `p ≤ k` and `o ≤ N(p)`, its long label is `d + 1` and its short label is `d` if `o < N(p)`,
and they are `a_p` and `b_p` if `o = N(p)`.

The old position of a position `j ≤ k` is `offset(j) + N(j)` (`D.oldPos j`), and for `p ≤ k` and
`i < N(p)` the inserted position `(p,i)` is `offset(p) + N(p) - 1 - i` (`D.newPos p i hi`); both
are in `Tables/InsertDisksPositions.lean` (`def:table-insert-disks-positions`). The old disk
`m̄_j` (`D.oldDisk j`) is the main disk of `insert(T;D)` at the old position of `j`, an `a_j`-cell,
and the inserted disk `m̃_{p,i}` (`D.newDisk p i hi`) is the main disk at the inserted position
`(p,i)`, a `(d+1)`-cell (`def:table-old-new-disks`). In the formalization each is the cell
`[L_P, σ^=_{e,a}]`, where `P` is the position, `a` is the long label of `insert(T;D)` at `P`, and
`e` is `a_j` or `d + 1`. The morphism `σ^=_{e,a}` is the identity because `e = a`, and the cell
has the dimension `e` without a cast (`rem:table-old-new-disks`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Table.InsertDisksData

variable {T : Table}

/-- **The old disks form a family** (blueprint `lem:table-insert-disks-glue`, part (a)). Let `T`
be a table of width `k` and `D` insertion data for `T`. The tuple `(m̄_0, …, m̄_k)` of old disks
is a family over `T` in `[insert(T;D)]`, that is, `s_{b_j}(m̄_j) = t_{b_j}(m̄_{j+1})` for every
`j < k`. -/
theorem isFamily_oldDisk (D : T.InsertDisksData) :
    T.IsFamily (T.insertDisks D).cellSet D.oldDisk := by
  intro j
  -- Let `P` be the old position of `j` and `b = b_j`. The short label at `P` is `b`, so
  -- `slot_b(P + 1) = slot_b(P) + 1`.
  have hw : (D.oldPos j.castSucc).val < (T.insertDisks D).width := D.oldPos_lt_width j
  have hstep : (T.insertDisks D).longSlot (T.label (Sum.inr j)) ((D.oldPos j.castSucc).val + 1)
      = (T.insertDisks D).longSlot (T.label (Sum.inr j)) (D.oldPos j.castSucc).val + 1 := by
    rw [Table.longSlot_succ, Table.shortWeight_of_lt _ _ hw, D.short_oldPos j, levelWeight_self]
  -- The short labels at the inserted positions in front of `j + 1`, the numbers from
  -- `offset(j+1)` up to the old position of `j + 1`, are `d > b`, of weight `0` at level `b`. So
  -- `slot_b` takes the same value at `offset(j+1)` and at the old position of `j + 1`.
  have hflat : (T.insertDisks D).longSlot (T.label (Sum.inr j))
      (D.offset (j.val + 1) + D.count (j.val + 1))
        = (T.insertDisks D).longSlot (T.label (Sum.inr j)) (D.offset (j.val + 1)) := by
    refine (T.insertDisks D).longSlot_eq_of_lt_short _ _ _ (Nat.le_add_right _ _)
      (fun i h1 h2 => ?_)
    refine Exists.elim (Nat.exists_eq_add_of_le h1) (fun o ho => ?_)
    have ho' : o < D.count (j.val + 1) := by
      rw [ho] at h2
      exact Nat.lt_of_add_lt_add_left h2
    have hiw : i < (T.insertDisks D).width :=
      Nat.lt_of_lt_of_le h2 (Nat.le_of_lt_succ (D.oldPos_lt j.succ))
    rw [(T.insertDisks D).shortAt_of_lt hiw]
    show T.label (Sum.inr j) < D.shortLabel i
    rw [ho, D.shortLabel_offset_add (Nat.succ_lt_succ j.isLt) (Nat.le_of_lt ho'),
      ite_eq_left ho']
    exact D.short_lt j.val j.isLt (Nat.lt_of_le_of_lt (Nat.zero_le o) ho')
  -- By `lem:table-face-slot` (a), the two sides of the gluing equation have the slots
  -- `slot_b(P) + 1` and `slot_b` of the old position of `j + 1`. They agree because
  -- `P + 1 = offset(j+1)` (`lem:table-insert-disks-after-old` (a)).
  refine (T.insertDisks D).cellSlot_injective _ ?_
  refine Eq.trans ((T.insertDisks D).cellSlot_face _ Globe.Face.sigma _ _)
    (Eq.trans ?_ ((T.insertDisks D).cellSlot_face _ Globe.Face.tau _ _).symm)
  exact Eq.trans hstep.symm (Eq.trans (congrArg _ (D.oldPos_succ_val j)) hflat.symm)

/-- **The first inserted disk starts at the old disk** (blueprint `lem:table-insert-disks-glue`,
part (b)). Let `T` be a table of width `k`, `D` insertion data for `T` with level `d` and numbers
`N(p)`, and `p ≤ k` a position with `N(p) > 0`. Then `s_d(m̃_{p,0}) = t_d(m̄_p)`. The face
`t_d(m̄_p)` is defined because `d < a_p`, which `D.long_gt` gives from `N(p) > 0`. -/
theorem newDisk_source_zero (D : T.InsertDisksData) (p : Fin (T.width + 1))
    (hp : 0 < D.count p.val) :
    gsFace (T.insertDisks D).cellSet (Nat.lt_succ_self _) Globe.Face.sigma (D.newDisk p 0 hp)
      = gsFace (T.insertDisks D).cellSet (D.long_gt p.val p.isLt hp) Globe.Face.tau
        (D.oldDisk p) := by
  -- Let `P` be the inserted position `(p, 0)`. The short label at `P` is `d`, so
  -- `slot_d(P + 1) = slot_d(P) + 1`. By `lem:table-face-slot` (a), the two sides have the slots
  -- `slot_d(P) + 1` and `slot_d(P + 1)`, since `P + 1` is the old position of `p`
  -- (`lem:table-insert-disks-after-new` (b)).
  have hw : (D.newPos p 0 hp).val < (T.insertDisks D).width := D.newPos_lt_width p 0 hp
  have hstep : (T.insertDisks D).longSlot D.level ((D.newPos p 0 hp).val + 1)
      = (T.insertDisks D).longSlot D.level (D.newPos p 0 hp).val + 1 := by
    rw [Table.longSlot_succ, Table.shortWeight_of_lt _ _ hw, D.short_newPos p 0 hp,
      levelWeight_self]
  refine (T.insertDisks D).cellSlot_injective _ ?_
  refine Eq.trans ((T.insertDisks D).cellSlot_face _ Globe.Face.sigma _ _)
    (Eq.trans ?_ ((T.insertDisks D).cellSlot_face _ Globe.Face.tau _ _).symm)
  exact Eq.trans hstep.symm (congrArg _ (D.newPos_zero_succ_val p hp))

/-- **Consecutive inserted disks are glued** (blueprint `lem:table-insert-disks-glue`, part (c)).
Let `T` be a table of width `k`, `D` insertion data for `T` with level `d` and numbers `N(p)`,
`p ≤ k` a position and `i` a natural number with `i + 1 < N(p)`. Then
`s_d(m̃_{p,i+1}) = t_d(m̃_{p,i})`. -/
theorem newDisk_source_succ (D : T.InsertDisksData) (p : Fin (T.width + 1)) (i : Nat)
    (hi : i + 1 < D.count p.val) :
    gsFace (T.insertDisks D).cellSet (Nat.lt_succ_self _) Globe.Face.sigma (D.newDisk p (i + 1) hi)
      = gsFace (T.insertDisks D).cellSet (Nat.lt_succ_self _) Globe.Face.tau
        (D.newDisk p i (Nat.lt_of_succ_lt hi)) := by
  -- The argument of part (b), with `P` the inserted position `(p, i + 1)`, whose successor
  -- `P + 1` is the inserted position `(p, i)` (`lem:table-insert-disks-after-new` (a)).
  have hw : (D.newPos p (i + 1) hi).val < (T.insertDisks D).width := D.newPos_lt_width p (i + 1) hi
  have hstep : (T.insertDisks D).longSlot D.level ((D.newPos p (i + 1) hi).val + 1)
      = (T.insertDisks D).longSlot D.level (D.newPos p (i + 1) hi).val + 1 := by
    rw [Table.longSlot_succ, Table.shortWeight_of_lt _ _ hw, D.short_newPos p (i + 1) hi,
      levelWeight_self]
  refine (T.insertDisks D).cellSlot_injective _ ?_
  refine Eq.trans ((T.insertDisks D).cellSlot_face _ Globe.Face.sigma _ _)
    (Eq.trans ?_ ((T.insertDisks D).cellSlot_face _ Globe.Face.tau _ _).symm)
  exact Eq.trans hstep.symm (congrArg _ (D.newPos_succ_val p i hi))

/-- **The inserted disks have the faces of the old disk below dimension `d`** (blueprint
`lem:table-insert-disks-lower-faces`). Let `T` be a table of width `k`, `D` insertion data for `T`
with level `d` and numbers `N(p)`, `p ≤ k` a position, `i` and `c` natural numbers with
`i < N(p)` and `c < d`, and `η` a label. Then `η_{c,d+1}^* m̃_{p,i} = η_{c,a_p}^* m̄_p`. The bound
`c < a_p` on the right-hand side comes from `d < a_p`, which `D.long_gt` gives from `N(p) > 0`.

The proof applies `lem:gs-path-lower-faces` (`gsFace_path_eq`) to the `a_p`-cell `m̄_p` and to the
cells `m̃_{p,0}, …, m̃_{p,N(p)-1}`, which satisfy its hypotheses by parts (b) and (c) of
`lem:table-insert-disks-glue`. -/
theorem gsFace_newDisk_lower (D : T.InsertDisksData) (p : Fin (T.width + 1)) {c : Nat}
    (hc : c < D.level) (i : Nat) (hi : i < D.count p.val) (η : Globe.Face) :
    gsFace (T.insertDisks D).cellSet (Nat.lt_trans hc (Nat.lt_succ_self _)) η (D.newDisk p i hi)
      = gsFace (T.insertDisks D).cellSet
        (Nat.lt_trans hc (D.long_gt p.val p.isLt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi))) η
        (D.oldDisk p) :=
  gsFace_path_eq (T.insertDisks D).cellSet hc
    (D.long_gt p.val p.isLt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) (D.oldDisk p)
    (D.count p.val) (D.newDisk p) (fun hN => D.newDisk_source_zero p hN)
    (fun i' hi' => D.newDisk_source_succ p i' hi') η i hi

/-- **The dimension after an insertion** (blueprint `lem:table-insert-disks-dim`, part (a)). Let
`T` be a table and `D` insertion data for `T` with level `d`. Then
`dim insert(T;D) ≤ max(dim T, d + 1)`. -/
theorem dim_insertDisks_le (D : T.InsertDisksData) :
    (T.insertDisks D).dim ≤ max T.dim (D.level + 1) := by
  -- By `lem:table-dim` (b) it suffices to bound each long label. A position of `insert(T;D)` is
  -- `offset(p) + o` with `p ≤ k` and `o ≤ N(p)`, and the long label there is `d + 1` if
  -- `o < N(p)`, and `a_p ≤ dim T` (`lem:table-dim` (c)) if `o = N(p)`.
  refine (T.insertDisks D).dim_le_of (fun P => ?_)
  refine Exists.elim (D.exists_offset_add (Nat.le_of_lt_succ P.isLt)) (fun p hp =>
    Exists.elim hp.right (fun o ho => ?_))
  show D.longLabel P.val ≤ max T.dim (D.level + 1)
  rw [ho.right, D.longLabel_offset_add hp.left ho.left]
  by_cases h : o < D.count p
  · rw [ite_eq_left h]
    exact Nat.le_max_right _ _
  · rw [ite_eq_right h]
    exact Nat.le_trans (T.longAt_le_dim p) (Nat.le_max_left _ _)

/-- If `N(p) = 0` for every position `p ≤ k`, then `offset(p) = p` for every `p ≤ k`. This is the
induction on `p` in the blueprint proof of `lem:table-insert-disks-dim` (b). -/
theorem offset_eq_self (D : T.InsertDisksData)
    (h : ∀ p : Nat, p < T.width + 1 → D.count p = 0) :
    ∀ p : Nat, p < T.width + 1 → D.offset p = p
  | 0, _ => rfl
  | p + 1, hp => by
    rw [D.offset_succ, D.offset_eq_self h p (Nat.lt_of_succ_lt hp),
      h p (Nat.lt_of_succ_lt hp)]

/-- **Inserting no disks** (blueprint `lem:table-insert-disks-dim`, part (b)). Let `T` be a table
of width `k` and `D` insertion data for `T` with numbers `N(p)`. If `N(p) = 0` for every position
`p ≤ k`, then `insert(T;D) = T`. -/
theorem insertDisks_eq_self (D : T.InsertDisksData)
    (h : ∀ p : Nat, p < T.width + 1 → D.count p = 0) : T.insertDisks D = T := by
  -- Since `offset(p) = p` for `p ≤ k` (`offset_eq_self`), the width of `insert(T;D)` is
  -- `offset(k) + N(k) = k`. Each number `i ≤ k` is `offset(i) + 0` with `0 = N(i)`, so the
  -- labels of `insert(T;D)` at `i` are `a_i` and, for `i < k`, `b_i`. Tables with the same width
  -- and the same labels are equal (`table_eq`).
  have hw : D.insertWidth = T.width := by
    show D.offset T.width + D.count T.width = T.width
    rw [D.offset_eq_self h T.width (Nat.lt_succ_self _), h T.width (Nat.lt_succ_self _)]
    rfl
  refine table_eq (T.insertDisks D) T hw (fun i hi hi' => ?_) (fun i hi hi' => ?_)
  · have he : D.longLabel i = D.longLabel (D.offset i + 0) :=
      congrArg D.longLabel (D.offset_eq_self h i hi').symm
    refine Eq.trans he ?_
    have hn : ¬ 0 < D.count i := fun hc => by
      rw [h i hi'] at hc
      exact Nat.lt_irrefl 0 hc
    rw [D.longLabel_offset_add hi' (Nat.zero_le _), ite_eq_right hn, T.longAt_of_lt hi']
  · have hi'' : i < T.width + 1 := Nat.lt_succ_of_lt hi'
    have he : D.shortLabel i = D.shortLabel (D.offset i + 0) :=
      congrArg D.shortLabel (D.offset_eq_self h i hi'').symm
    refine Eq.trans he ?_
    have hn : ¬ 0 < D.count i := fun hc => by
      rw [h i hi''] at hc
      exact Nat.lt_irrefl 0 hc
    rw [D.shortLabel_offset_add hi'' (Nat.zero_le _), ite_eq_right hn, T.shortAt_of_lt hi']

end Table.InsertDisksData

end HomotopyHypothesis.Globular
