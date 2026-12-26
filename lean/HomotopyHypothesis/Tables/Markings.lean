import HomotopyHypothesis.Globular.TableDisks
import HomotopyHypothesis.Prerequisites.SubPresheaf

/-!
# Markings of a table

This file formalizes the first part of the blueprint section "Markings"
(`sec:tablecells-markings`) of the chapter "Tables and their cells". Let `T` be a table of width
`k` with long labels `a_i`. A marking of `T` is a sub-presheaf `S` of the globular set `[T]` that
is not all of `[T]`, and its marks are the cells of `[T]` outside `S` (`Table.Marking`,
`Table.Marking.IsMark`, `def:table-marking`). The file defines the least mark dimension `ℓ(S)`
and the lowest marks, the marks of dimension `ℓ(S)`, which form the set `L_S`
(`Table.Marking.leastDim`, `Table.Marking.IsLowest`, `def:marking-least-dim`), the enlarged set
`B_S = S ∪ L_S` (`Table.Marking.enlarged`, `def:marking-enlarged`) and, when some mark has
dimension greater than `ℓ(S)`, the enlarged marking (`Table.Marking.enlargedMarking`,
`def:marking-enlarged-marking`).

The results are `lem:marking-main-disk` (some main disk is a mark), `lem:marking-least-dim` and
`lem:marking-least-dim-bound` (the least mark dimension is the least dimension of a mark, and is at
most `dim T`), `lem:marking-enlarged-faces` (the proper faces of a lowest mark lie in `S`), and the
two cases of the passage from `S` to `B_S`: `lem:marking-enlarged-proper`
(`Table.Marking.isMark_enlargedMarking_iff`, `Table.Marking.leastDim_lt_leastDim_enlarged`), in
which `ℓ(B_S) ≥ ℓ(S) + 1`, and `lem:marking-enlarged-full`
(`Table.Marking.mem_enlarged_of_forall_isMark_dim_eq`,
`Table.Marking.eq_disk_of_forall_isMark_dim_eq`), in which `B_S` is all of `[T]` and every mark is
a main disk.

The formalization departs from the blueprint in four places, each recorded there. A marking is a
structure that pairs a sub-presheaf with the statement that some cell lies outside it, and being a
mark is a property of a cell rather than membership in a set of marks (`rem:table-marking-faces`).
The least mark dimension is a search through the numbers `n ≤ dim T`, with the value `dim T + 1`
if no `n`-cell is a mark; that value never occurs (`rem:marking-least-dim`). In
`lem:marking-enlarged-full` (b) the mark `x` is written `y^* m_i` with `a_i = n`, not `x = m_i`
(`rem:marking-enlarged-cases`). The proof of `lem:marking-least-dim` (b) needs no case split on
`n ≤ dim T`, since the search stops at or before every number with the property, whatever its
bound.

The lists of the lowest marks in the chain of a thick run (`def:marking-chain-lowest`,
`lem:marking-chain-lowest`) are in `Tables/MarkingChains.lean`.

## Background

A sub-presheaf `P` of a presheaf `X` (`SubPresheaf`, in `Prerequisites/SubPresheaf.lean`,
`def:sub-presheaf`) is a family of subsets of the sets `X(a)`, closed under restriction along
every morphism; `P.mem a x` says that `x ∈ X(a)` lies in `P`. The main disk of `T` at a position
`i ≤ k` is the `a_i`-cell `m_i = [L_i, id_{a_i}]` of `[T]` (`Table.disk`, in `Globular/TableDisks.lean`,
`def:table-main-disk`); positions are elements of `Fin (T.width + 1)`, and `a_i` is
`T.label (Sum.inl i)`. The dimension `dim T` (`Table.dim`, in `Globular/TableLabels.lean`,
`def:table-dim`) is the largest long label of `T`. The search `firstFrom P b l` (in
`Prerequisites/ElementaryNat.lean`) is the least natural number `j` with `l ≤ j < b` and `P j`, and `b`
if there is none.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Marking** (`def:table-marking`). A marking of a table `T` is a sub-presheaf `S` of the
globular set `[T]` together with the statement that some cell of `[T]` does not lie in `S`. -/
structure Table.Marking (T : Table) : Type where
  cells : SubPresheaf T.cellSet
  exists_mark : ∃ (n : Nat) (x : T.Cells n), ¬ cells.mem n x

namespace Table.Marking

variable {T : Table}

/-- **Mark** (`def:table-marking`). A mark of a marking `S` of a table `T` is a cell `x` of `[T]`
with `x ∉ S`. -/
def IsMark (S : T.Marking) {n : Nat} (x : T.Cells n) : Prop := ¬ S.cells.mem n x

/-- The defining equation of marks, for rewriting. -/
theorem isMark_def (S : T.Marking) {n : Nat} (x : T.Cells n) :
    S.IsMark x ↔ ¬ S.cells.mem n x := Iff.rfl

/-- **A restriction of a main disk that is a mark** (`lem:marking-main-disk` (a)). Let `S` be a
marking of a table `T` of width `k`, let `i ≤ k` and `n` be natural numbers, and let
`y : D_n → D_{a_i}` be a morphism of globes. If `y^* m_i` is a mark of `S`, then the main disk
`m_i` is a mark of `S`. -/
theorem isMark_disk_of_restrict (S : T.Marking) {n : Nat} (i : Fin (T.width + 1))
    (y : Globe.Hom n (T.label (Sum.inl i))) (hx : S.IsMark (T.cellSet.restrict y (T.disk i))) :
    S.IsMark (T.disk i) :=
  fun hd => hx (S.cells.restrict_mem y hd)

/-- **Some main disk is a mark** (`lem:marking-main-disk` (b)). Let `S` be a marking of a table
`T` of width `k`. There is a position `i ≤ k` such that the main disk `m_i` is a mark of `S`. -/
theorem exists_disk_mark (S : T.Marking) : ∃ i : Fin (T.width + 1), S.IsMark (T.disk i) :=
  Exists.elim S.exists_mark (fun _ hn => Exists.elim hn (fun x hx =>
    Exists.elim (T.exists_eq_restrict_disk x) (fun i hi => Exists.elim hi (fun y hy =>
      ⟨i, S.isMark_disk_of_restrict i y
        (fun hm => hx (Eq.subst (motive := fun t => S.cells.mem _ t) hy.symm hm))⟩))))

/-- **Least mark dimension** (`def:marking-least-dim`). For a marking `S` of a table `T`, `ℓ(S)`
is the least natural number `n ≤ dim T` such that some `n`-cell of `[T]` is a mark of `S`, and
`dim T + 1` if there is no such `n`. -/
noncomputable def leastDim (S : T.Marking) : Nat :=
  firstFrom (fun n => ∃ x : T.Cells n, S.IsMark x) (T.dim + 1) 0

/-- The defining equation of the least mark dimension, for rewriting. -/
theorem leastDim_def (S : T.Marking) :
    S.leastDim = firstFrom (fun n => ∃ x : T.Cells n, S.IsMark x) (T.dim + 1) 0 := rfl

/-- **Lowest mark** (`def:marking-least-dim`). A lowest mark of a marking `S` of a table `T` is a
mark of `S` of dimension `ℓ(S)`; the set of lowest marks is `L_S`. The dimension is a parameter of
the cell, so the condition is the equation `n = ℓ(S)`. -/
def IsLowest (S : T.Marking) {n : Nat} (x : T.Cells n) : Prop := S.IsMark x ∧ n = S.leastDim

/-- The defining equation of lowest marks, for rewriting. -/
theorem isLowest_def (S : T.Marking) {n : Nat} (x : T.Cells n) :
    S.IsLowest x ↔ S.IsMark x ∧ n = S.leastDim := Iff.rfl

/-- **Marks have dimension at least the least mark dimension** (`lem:marking-least-dim` (b)). Let
`S` be a marking of a table `T`, let `n` be a natural number, and let `x ∈ [T]_n` be a mark of
`S`. Then `ℓ(S) ≤ n`. -/
theorem leastDim_le_of_isMark (S : T.Marking) {n : Nat} {x : T.Cells n} (hx : S.IsMark x) :
    S.leastDim ≤ n :=
  firstFrom_le_of _ (Nat.zero_le n) ⟨x, hx⟩

/-- **Some mark has the least mark dimension** (`lem:marking-least-dim` (a)). Let `S` be a marking
of a table `T`. Some cell of `[T]_{ℓ(S)}` is a mark of `S`. -/
theorem exists_isMark_leastDim (S : T.Marking) : ∃ x : T.Cells S.leastDim, S.IsMark x :=
  -- A mark `x ∈ [T]_n` gives `ℓ(S) ≤ n ≤ dim T < dim T + 1` (part (b) and `lem:table-cell-dim`),
  -- so the search stopped below its bound, at a dimension with a mark.
  Exists.elim S.exists_mark (fun _ hn => Exists.elim hn (fun x hx =>
    firstFrom_prop (fun n => ∃ x : T.Cells n, S.IsMark x)
      (Nat.lt_of_le_of_lt (Nat.le_trans (S.leastDim_le_of_isMark hx) (T.le_dim_of_cell x))
        (Nat.lt_succ_self _))))

/-- **A lower bound for the least mark dimension** (`lem:marking-least-dim` (c)). Let `S` be a
marking of a table `T` and `m` a natural number. If every cell of `[T]` of dimension less than `m`
lies in `S`, then `m ≤ ℓ(S)`. -/
theorem le_leastDim_of (S : T.Marking) {m : Nat}
    (h : ∀ (n : Nat) (x : T.Cells n), n < m → S.cells.mem n x) : m ≤ S.leastDim :=
  Nat.le_of_not_lt (fun hlt => Exists.elim S.exists_isMark_leastDim (fun x hx =>
    hx (h S.leastDim x hlt)))

/-- **The least mark dimension is at most the dimension of the table**
(`lem:marking-least-dim-bound`). Let `S` be a marking of a table `T`. Then `ℓ(S) ≤ dim T`. -/
theorem leastDim_le_dim (S : T.Marking) : S.leastDim ≤ T.dim :=
  Exists.elim S.exists_isMark_leastDim (fun x _ => T.le_dim_of_cell x)

/-- **The proper faces of a lowest mark** (`lem:marking-enlarged-faces`). Let `S` be a marking of
a table `T`, let `n` be a natural number, and let `u ∈ [T]_n` be a lowest mark of `S`. Let `m < n`
and let `y : D_m → D_n` be a morphism of globes. Then `y^* u` lies in `S`. -/
theorem mem_restrict_of_isLowest (S : T.Marking) {n m : Nat} {u : T.Cells n}
    (hu : S.IsLowest u) (y : Globe.Hom m n) (hm : m < n) :
    S.cells.mem m (T.cellSet.restrict y u) :=
  -- By contradiction: a mark `y^* u` would give `n = ℓ(S) ≤ m` (`lem:marking-least-dim` (b)).
  Classical.byContradiction (fun hnot =>
    Nat.lt_irrefl m (Nat.lt_of_lt_of_le hm
      (Eq.subst (motive := fun t => t ≤ m) hu.right.symm (S.leastDim_le_of_isMark hnot))))

/-- **The enlarged set** (`def:marking-enlarged`). For a marking `S` of a table `T`, the enlarged
set is the sub-presheaf `B_S = S ∪ L_S` of `[T]`, whose `n`-cells are the cells of `[T]_n` that
lie in `S` or are lowest marks of `S`. -/
def enlarged (S : T.Marking) : SubPresheaf T.cellSet where
  mem n x := S.cells.mem n x ∨ S.IsLowest x
  restrict_mem := by
    intro a b f x hx
    -- Closure under restriction along `f : D_a → D_b`. A cell of `S` restricts into `S`. For a
    -- lowest mark, the case split is on `a < b`, where `lem:marking-enlarged-faces` applies, and
    -- `a ≥ b`, where `a = b` (`lem:globe-hom-descend`), `f = id` (`lem:globe-hom` (1)) and the
    -- restriction is the mark itself.
    cases hx with
    | inl h => exact Or.inl (S.cells.restrict_mem f h)
    | inr h =>
      cases Nat.lt_or_ge a b with
      | inl hlt => exact Or.inl (S.mem_restrict_of_isLowest h f hlt)
      | inr hge =>
        have hab : a = b := Nat.le_antisymm (Globe.le_of_hom f) hge
        subst hab
        have hf : f = Globe.id a := Globe.eq_id a f
        subst hf
        exact Eq.subst (motive := fun t => S.cells.mem a t ∨ S.IsLowest t)
          (T.cellSet.restrict_id a x).symm (Or.inr h)

/-- Membership in the enlarged set `B_S`, for rewriting: a cell lies in `B_S` if and only if it
lies in `S` or is a lowest mark of `S`. -/
theorem mem_enlarged_iff (S : T.Marking) {n : Nat} (x : T.Cells n) :
    S.enlarged.mem n x ↔ S.cells.mem n x ∨ S.IsLowest x := Iff.rfl

/-- **The enlarged marking** (`def:marking-enlarged-marking`). Let `S` be a marking of a table `T`
such that some mark of `S` has dimension greater than `ℓ(S)`. The enlarged marking of `S` is the
enlarged set `B_S`, regarded as a marking of `T`: the given mark lies outside `B_S`. -/
def enlargedMarking (S : T.Marking)
    (h : ∃ (n : Nat) (x : T.Cells n), S.IsMark x ∧ S.leastDim < n) : T.Marking where
  cells := S.enlarged
  exists_mark := Exists.elim h (fun n hn => Exists.elim hn (fun x hx =>
    ⟨n, x, fun hm => by
      cases hm with
      | inl hs => exact hx.left hs
      | inr hl =>
        exact Nat.lt_irrefl n (Eq.subst (motive := fun t => t < n) hl.right.symm hx.right)⟩))

/-- **The marks of the enlarged marking** (`lem:marking-enlarged-proper` (a)). Let `S` be a
marking of a table `T` such that some mark of `S` has dimension greater than `ℓ(S)`, let `n` be a
natural number, and let `x ∈ [T]_n`. Then `x` is a mark of the enlarged marking `B_S` if and only
if `x` is a mark of `S` and `n > ℓ(S)`. -/
theorem isMark_enlargedMarking_iff (S : T.Marking)
    (h : ∃ (n : Nat) (x : T.Cells n), S.IsMark x ∧ S.leastDim < n) {n : Nat} (x : T.Cells n) :
    (S.enlargedMarking h).IsMark x ↔ S.IsMark x ∧ S.leastDim < n := by
  constructor
  · -- A mark of `B_S` is a mark of `S`, so `ℓ(S) ≤ n` (`lem:marking-least-dim` (b)); equality
    -- would make it a lowest mark, which lies in `B_S`.
    intro hx
    have hm : S.IsMark x := fun hs => hx (Or.inl hs)
    refine ⟨hm, Nat.lt_of_le_of_ne (S.leastDim_le_of_isMark hm) (fun he => ?_)⟩
    exact hx (Or.inr ⟨hm, he.symm⟩)
  · intro hx hm
    cases hm with
    | inl hs => exact hx.left hs
    | inr hl => exact Nat.lt_irrefl n (Eq.subst (motive := fun t => t < n) hl.right.symm hx.right)

/-- **The enlarged marking has a larger least mark dimension** (`lem:marking-enlarged-proper`
(b)). Let `S` be a marking of a table `T` such that some mark of `S` has dimension greater than
`ℓ(S)`. Then `ℓ(S) + 1 ≤ ℓ(B_S)`, where `B_S` is the enlarged marking of `S`. -/
theorem leastDim_lt_leastDim_enlarged (S : T.Marking)
    (h : ∃ (n : Nat) (x : T.Cells n), S.IsMark x ∧ S.leastDim < n) :
    S.leastDim + 1 ≤ (S.enlargedMarking h).leastDim := by
  -- `lem:marking-least-dim` (c) for `B_S` and `m = ℓ(S) + 1`. A cell of dimension `n ≤ ℓ(S)` not
  -- in `S` is a mark, so `n = ℓ(S)` by `lem:marking-least-dim` (b), and it is a lowest mark.
  refine (S.enlargedMarking h).le_leastDim_of (fun n x hn => ?_)
  show S.cells.mem n x ∨ S.IsLowest x
  by_cases hs : S.cells.mem n x
  · exact Or.inl hs
  · exact Or.inr ⟨hs, Nat.le_antisymm (Nat.le_of_lt_succ hn) (S.leastDim_le_of_isMark hs)⟩

/-- **When all marks have the least mark dimension, the enlarged set is everything**
(`lem:marking-enlarged-full` (a)). Let `S` be a marking of a table `T` such that every mark of `S`
has dimension `ℓ(S)`. Then every cell of `[T]` lies in the enlarged set `B_S`. -/
theorem mem_enlarged_of_forall_isMark_dim_eq (S : T.Marking)
    (h : ∀ (n : Nat) (x : T.Cells n), S.IsMark x → n = S.leastDim) (n : Nat) (x : T.Cells n) :
    S.enlarged.mem n x := by
  by_cases hs : S.cells.mem n x
  · exact Or.inl hs
  · exact Or.inr ⟨hs, h n x hs⟩

/-- **When all marks have the least mark dimension, every mark is a main disk**
(`lem:marking-enlarged-full` (b)). Let `S` be a marking of a table `T` of width `k` such that
every mark of `S` has dimension `ℓ(S)`, let `n` be a natural number, and let `x ∈ [T]_n` be a mark
of `S`. There are a position `i ≤ k` with `a_i = n` and a morphism `y : D_n → D_{a_i}` of globes
such that `x = y^* m_i`. Since `a_i = n`, the morphism `y` is the identity and `x = m_i`; the
statement keeps `y` because `x` and `m_i` lie in `[T]_n` and `[T]_{a_i}`, which are the same set
only through the equation `a_i = n` (`rem:marking-enlarged-cases`). -/
theorem eq_disk_of_forall_isMark_dim_eq (S : T.Marking)
    (h : ∀ (n : Nat) (x : T.Cells n), S.IsMark x → n = S.leastDim) {n : Nat} {x : T.Cells n}
    (hx : S.IsMark x) : ∃ (i : Fin (T.width + 1)) (y : Globe.Hom n (T.label (Sum.inl i))),
      T.label (Sum.inl i) = n ∧ x = T.cellSet.restrict y (T.disk i) := by
  -- The two cases of `lem:table-cell-main-disk` (b). In the first, `x = y^* m_i` with `a_i = n`.
  -- In the second, `x` is a face of `m_i` with `n < a_i`; then `m_i` is a mark
  -- (`lem:marking-main-disk` (a)), so `a_i = ℓ(S) = n` by the hypothesis, a contradiction.
  refine Exists.elim (T.eq_disk_or_face x) (fun i hi => ?_)
  cases hi with
  | inl hd => exact Exists.elim hd.right (fun y hy => ⟨i, y, hd.left, hy⟩)
  | inr hf =>
    refine Exists.elim hf (fun hlt hf' => Exists.elim hf' (fun e he => ?_))
    have hdm : S.IsMark (T.disk i) :=
      S.isMark_disk_of_restrict i (Globe.face n _ hlt e)
        (fun hm => hx (Eq.subst (motive := fun t => S.cells.mem n t) he.symm hm))
    have h1 : T.label (Sum.inl i) = S.leastDim := h _ (T.disk i) hdm
    have h2 : n = S.leastDim := h n x hx
    exact absurd (Eq.trans h1 h2.symm) (Nat.ne_of_gt hlt)

end Table.Marking

end HomotopyHypothesis.Globular
