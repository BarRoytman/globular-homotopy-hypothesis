import HomotopyHypothesis.Globular.TableSlots

/-!
# When two cells of a table are equal

This file proves that two `n`-cells of the globular set `[T]` of a table `T` are equal if and
only if their slots are equal (blueprint `thm:table-cells-equal`), and computes the slots of the
faces of cells at long vertices (blueprint `lem:table-face-slot`). It formalizes the second half
of the blueprint section "Slots, and when two cells are equal" (`sec:tablecells-slots`).

The main results are `Table.cellSlot_injective` and `Table.cellSlot_eq_iff`, the two forms of
`thm:table-cells-equal`, and `Table.cellSlot_face`, `Table.face_eq_face_of_slot` and
`Table.cellSlot_cell_face`, the parts (a), (b) and (c) of `lem:table-face-slot`. The later
chapters decide equalities between cells of tables through
`Table.cellSlot_injective` and `Table.cellSlot_face`.

The proof of `thm:table-cells-equal` follows the blueprint. The lemmas `Table.cell_walk` and
`Table.cell_cross` are the fourth fact of the blueprint proof, the identifications made by the
gluing across a short label `b_j` when `n < b_j` and when `n = b_j`, and `Table.long_eq_of_slot`
is its Claim. The formalization departs from the blueprint in two places. The induction of
`Table.long_eq_of_slot` on `i'` has the base case `i' = 0`, where `i = 0` is forced, and treats
`i' = i` as a separate case of the successor step; the blueprint merges the two into the case
`i' = i`. Part (a) of `lem:table-face-slot` is proved directly, from the fact that a composite
`g ∘ ε_{m,n}` has the source bit `bit(ε)` (`Globe.sourceBit_comp_face`), rather than through
part (c).

## Background

The `n`-cells of `[T]` form the type `T.Cells n` (`Globular/TableSet.lean`), the quotient of the
representatives `(X, y)`, with `X` a vertex of the zigzag graph and `y : D_n → D_{T(X)}` a
morphism of globes, by the gluing relation; `T.cell X y` is the cell `[X, y]`, and `T.cellSet` is
`[T]` as a presheaf on the globes. The long vertex `L_i` is `Sum.inl i` and the short vertex `S_j`
is `Sum.inr j`, so `T.label (Sum.inl i)` is the long label `a_i` and `T.label (Sum.inr j)` is the
short label `b_j`. For a globular set `W`, natural numbers `m < n`, a label `ε` and an `n`-cell
`w` of `W`, `gsFace W h ε w` (`Globular/GlobeFace.lean`) is the face `ε_{m,n}^* w`, the
restriction of `w` along `ε_{m,n} : D_m → D_n`.

The slots are defined in `Globular/TableSlots.lean` (blueprint `def:table-cell-slot`). The bit `ε.bit`
of a label is `1` for `σ` and `0` for `τ`, and the source bit `Globe.sourceBit y`, written
`bit(y)`, of a morphism of globes `y` is `1` if `y` is a source face and `0` otherwise. The slot
`T.longSlot n i` of a natural number `i` at the level `n`, written `slot_n(i)`, is the sum of the
weights `weight_n(b_j)` over the short labels `b_j` with `j < i`, where `weight_n(b)` is `0`, `1`
or `2` according as `n < b`, `n = b` or `n > b`; it is constant for `i` beyond the width. The slot
`T.cellSlot x` of an `n`-cell `x`, written `slot(x)`, satisfies
`slot([L_i, y]) = slot_n(i) + bit(y)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- For a table of width `k`, a position `j < k` and a short label `b_j` above the level,
`n < b_j`, the gluing along the two edges at `S_j` identifies `[L_j, ε_{n,a_j}]` with
`[L_{j+1}, ε_{n,a_{j+1}}]` for each label `ε`. This is the first half of the fourth fact in the
proof of `thm:table-cells-equal`. -/
theorem Table.cell_walk (T : Table) {n j : Nat} (hj : j < T.width)
    (hnb : n < T.label (Sum.inr ⟨j, hj⟩)) (e : Globe.Face) :
    T.cell (Sum.inl ⟨j, Nat.lt_succ_of_lt hj⟩)
        (Globe.face n _ (Nat.lt_trans hnb (T.edge_lt (Zigzag.Edge.left ⟨j, hj⟩))) e)
      = T.cell (Sum.inl ⟨j + 1, Nat.succ_lt_succ hj⟩)
        (Globe.face n _ (Nat.lt_trans hnb (T.edge_lt (Zigzag.Edge.right ⟨j, hj⟩))) e) := by
  have hl := T.cell_edge (Zigzag.Edge.left ⟨j, hj⟩) (Globe.face n _ hnb e)
  have hr := T.cell_edge (Zigzag.Edge.right ⟨j, hj⟩) (Globe.face n _ hnb e)
  rw [T.edgeHom_left, Globe.comp_face n _ _ _ hnb
    (Nat.lt_trans hnb (T.edge_lt (Zigzag.Edge.left ⟨j, hj⟩)))] at hl
  rw [T.edgeHom_right, Globe.comp_face n _ _ _ hnb
    (Nat.lt_trans hnb (T.edge_lt (Zigzag.Edge.right ⟨j, hj⟩)))] at hr
  exact Eq.trans hl.symm hr

/-- For a table of width `k`, a position `j < k` and a short label equal to the level,
`n = b_j`, the gluing along the two edges at `S_j` identifies `[L_j, σ_{n,a_j}]` with
`[L_{j+1}, τ_{n,a_{j+1}}]`. This is the second half of the fourth fact in the proof of
`thm:table-cells-equal`. -/
theorem Table.cell_cross (T : Table) {n j : Nat} (hj : j < T.width)
    (hnb : n = T.label (Sum.inr ⟨j, hj⟩)) :
    T.cell (Sum.inl ⟨j, Nat.lt_succ_of_lt hj⟩)
        (Globe.face n _ (Nat.lt_of_le_of_lt (Nat.le_of_eq hnb)
          (T.edge_lt (Zigzag.Edge.left ⟨j, hj⟩))) Globe.Face.sigma)
      = T.cell (Sum.inl ⟨j + 1, Nat.succ_lt_succ hj⟩)
        (Globe.face n _ (Nat.lt_of_le_of_lt (Nat.le_of_eq hnb)
          (T.edge_lt (Zigzag.Edge.right ⟨j, hj⟩))) Globe.Face.tau) := by
  subst hnb
  have hl := T.cell_edge (Zigzag.Edge.left ⟨j, hj⟩) (Globe.id (T.label (Sum.inr ⟨j, hj⟩)))
  have hr := T.cell_edge (Zigzag.Edge.right ⟨j, hj⟩) (Globe.id (T.label (Sum.inr ⟨j, hj⟩)))
  rw [T.edgeHom_left, Globe.comp_id] at hl
  rw [T.edgeHom_right, Globe.comp_id] at hr
  exact Eq.trans hl.symm hr

/-- The Claim in the proof of `thm:table-cells-equal`: for positions `i ≤ i' ≤ k` and morphisms
of globes `y : D_n → D_{a_i}` and `y' : D_n → D_{a_{i'}}` with
`slot_n(i) + bit(y) = slot_n(i') + bit(y')`, the cells `[L_i, y]` and `[L_{i'}, y']` are equal.
The position `i'` is bound inside the statement so that the induction on it ranges over every
`y'`. -/
theorem Table.long_eq_of_slot (T : Table) (n i : Nat) (hi : i < T.width + 1)
    (y : Globe.Hom n (T.label (Sum.inl ⟨i, hi⟩))) :
    ∀ (i' : Nat) (hi' : i' < T.width + 1) (y' : Globe.Hom n (T.label (Sum.inl ⟨i', hi'⟩))),
      i ≤ i' → T.longSlot n i + Globe.sourceBit y = T.longSlot n i' + Globe.sourceBit y' →
        T.cell (Sum.inl ⟨i, hi⟩) y = T.cell (Sum.inl ⟨i', hi'⟩) y' := by
  -- Induction on `i'`. When `i' = i`, the hypothesis gives `bit(y) = bit(y')`, hence `y = y'`.
  intro i'
  induction i' with
  | zero =>
    intro hi' y' hle hslot
    have h0 : i = 0 := Nat.le_antisymm hle (Nat.zero_le i)
    subst h0
    exact congrArg (T.cell _) (Globe.eq_of_sourceBit_eq y y' (Nat.add_left_cancel hslot))
  | succ j ih =>
    intro hi' y' hle hslot
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      subst heq
      exact congrArg (T.cell _) (Globe.eq_of_sourceBit_eq y y' (Nat.add_left_cancel hslot))
    | inr hlt =>
      -- Here `i' = j + 1` with `i ≤ j < k`. The hypothesis reads
      -- `slot_n(i) + bit(y) = slot_n(j) + weight_n(b_j) + bit(y')`, and its left side is at most
      -- `slot_n(j) + 1`. We compare `n` with `b_j`.
      have hij : i ≤ j := Nat.le_of_lt_succ hlt
      have hj : j < T.width := Nat.lt_of_succ_lt_succ hi'
      have hjk : j < T.width + 1 := Nat.lt_succ_of_lt hj
      have hb0 : T.label (Sum.inr ⟨j, hj⟩) < T.label (Sum.inl ⟨j, hjk⟩) :=
        T.edge_lt (Zigzag.Edge.left ⟨j, hj⟩)
      have hb1 : T.label (Sum.inr ⟨j, hj⟩) < T.label (Sum.inl ⟨j + 1, hi'⟩) :=
        T.edge_lt (Zigzag.Edge.right ⟨j, hj⟩)
      have hslot' : T.longSlot n i + Globe.sourceBit y
          = T.longSlot n j + levelWeight n (T.label (Sum.inr ⟨j, hj⟩))
            + Globe.sourceBit y' := by
        rw [hslot, T.longSlot_succ, T.shortWeight_of_lt n hj]
      have hmono : T.longSlot n i + Globe.sourceBit y ≤ T.longSlot n j + 1 :=
        Nat.add_le_add (T.longSlot_mono n i j hij) (Globe.sourceBit_le_one y)
      cases Nat.lt_trichotomy n (T.label (Sum.inr ⟨j, hj⟩)) with
      | inl hnb =>
        -- Case `n < b_j`: the weight is `0`, and `y'` is a face, carried to `L_j` by `cell_walk`.
        have h1 : n < T.label (Sum.inl ⟨j + 1, hi'⟩) := Nat.lt_trans hnb hb1
        have h0 : n < T.label (Sum.inl ⟨j, hjk⟩) := Nat.lt_trans hnb hb0
        refine Exists.elim (Globe.hom_eq_face_of_lt y' h1) (fun e he => ?_)
        subst he
        have hslot'' : T.longSlot n i + Globe.sourceBit y
            = T.longSlot n j + Globe.sourceBit (Globe.face n _ h0 e) := by
          refine Eq.trans hslot' ?_
          rw [levelWeight_of_lt hnb, Globe.sourceBit_face, Globe.sourceBit_face]
          rfl
        rw [← T.cell_walk hj hnb e]
        exact ih hjk _ hij hslot''
      | inr hge =>
        cases hge with
        | inl hnb =>
          -- Case `n = b_j`: the weight is `1`. A source face `y'` would make the right side
          -- exceed the left; the target face `τ_{n,a_{j+1}}` is carried to `L_j` by `cell_cross`.
          have h1 : n < T.label (Sum.inl ⟨j + 1, hi'⟩) := by rw [hnb]; exact hb1
          have h0 : n < T.label (Sum.inl ⟨j, hjk⟩) := by rw [hnb]; exact hb0
          refine Exists.elim (Globe.hom_eq_face_of_lt y' h1) (fun e he => ?_)
          subst he
          have hw : levelWeight n (T.label (Sum.inr ⟨j, hj⟩)) = 1 := by
            rw [← hnb]; exact levelWeight_self n
          rw [hw, Globe.sourceBit_face] at hslot'
          cases e with
          | sigma =>
            have hbad : T.longSlot n j + 1 + 1 ≤ T.longSlot n j + 1 := Eq.subst (motive :=
              fun t => t ≤ T.longSlot n j + 1) hslot' hmono
            exact absurd hbad (Nat.not_succ_le_self _)
          | tau =>
            have hslot'' : T.longSlot n i + Globe.sourceBit y
                = T.longSlot n j + Globe.sourceBit (Globe.face n _ h0 Globe.Face.sigma) := by
              rw [Globe.sourceBit_face]; exact hslot'
            rw [← T.cell_cross hj hnb]
            exact ih hjk _ hij hslot''
        | inr hbn =>
          -- Case `n > b_j`: the weight is `2`, so the right side exceeds the left.
          rw [levelWeight_of_gt hbn] at hslot'
          have hbad : T.longSlot n j + 2 ≤ T.longSlot n j + 1 :=
            Nat.le_trans (Nat.le_add_right _ _)
              (Eq.subst (motive := fun t => t ≤ T.longSlot n j + 1) hslot' hmono)
          exact absurd hbad (Nat.not_succ_le_self _)

/-- **When two cells of a table are equal**, the direction from slots to cells (blueprint
`thm:table-cells-equal`). Let `T` be a table and let `n` be a natural number. If two `n`-cells
`x` and `x'` of `[T]` satisfy `slot(x) = slot(x')`, then `x = x'`; that is, the slot is an
injective map from `[T]_n` to the natural numbers. -/
theorem Table.cellSlot_injective (T : Table) (n : Nat) :
    Function.Injective (T.cellSlot (n := n)) := by
  -- Represent both cells at long vertices (lem:table-cell-main-disk (a)), order the two positions
  -- and apply the Claim `long_eq_of_slot`.
  intro x x' hxx
  refine Exists.elim (T.exists_long x) (fun i hi => Exists.elim hi (fun y hy => ?_))
  refine Exists.elim (T.exists_long x') (fun i' hi' => Exists.elim hi' (fun y' hy' => ?_))
  rw [hy, hy'] at hxx
  rw [hy, hy']
  cases Nat.le_total i.val i'.val with
  | inl hle => exact T.long_eq_of_slot n i.val i.isLt y i'.val i'.isLt y' hle hxx
  | inr hle => exact (T.long_eq_of_slot n i'.val i'.isLt y' i.val i.isLt y hle hxx.symm).symm

/-- **When two cells of a table are equal** (blueprint `thm:table-cells-equal`). Let `T` be a
table, let `n` be a natural number and let `x` and `x'` be `n`-cells of `[T]`. Then `x = x'` if
and only if `slot(x) = slot(x')`. -/
theorem Table.cellSlot_eq_iff (T : Table) {n : Nat} (x x' : T.Cells n) :
    x = x' ↔ T.cellSlot x = T.cellSlot x' :=
  Iff.intro (fun h => congrArg T.cellSlot h) (fun h => T.cellSlot_injective n h)

/-- **Slots of faces of cells at long vertices**, part (a) (blueprint `lem:table-face-slot`). Let
`T` be a table of width `k` with long labels `a_i`, let `m < n` be natural numbers, let `ε` be a
label, let `i ≤ k` be a position and let `y : D_n → D_{a_i}` be a morphism of globes. Then
`slot(ε_{m,n}^* [L_i, y]) = slot_m(i) + bit(ε)`. The Lean statement names the dimensions `m` and
`n` as `b` and `a`. -/
theorem Table.cellSlot_face (T : Table) {b a : Nat} (hb : b < a) (e : Globe.Face)
    (i : Fin (T.width + 1)) (y : Globe.Hom a (T.label (Sum.inl i))) :
    T.cellSlot (gsFace T.cellSet hb e (T.cell (Sum.inl i) y)) = T.longSlot b i.val + e.bit := by
  show T.cellSlot (T.cell (Sum.inl i) (Globe.comp y (Globe.face b a hb e))) = _
  rw [T.cellSlot_long, Globe.sourceBit_comp_face]

/-- **Slots of faces of cells at long vertices**, part (b) (blueprint `lem:table-face-slot`). Let
`T` be a table of width `k` with long labels `a_i`, let `m`, `n` and `n'` be natural numbers with
`m < n` and `m < n'`, let `i, i' ≤ k` be positions, let `ε` and `ε'` be labels, and let
`y : D_n → D_{a_i}` and `y' : D_{n'} → D_{a_{i'}}` be morphisms of globes. If
`slot_m(i) + bit(ε) = slot_m(i') + bit(ε')`, then
`ε_{m,n}^* [L_i, y] = ε'_{m,n'}^* [L_{i'}, y']`. The Lean statement names the dimensions `m`, `n`
and `n'` as `b`, `a` and `a'`. -/
theorem Table.face_eq_face_of_slot (T : Table) {b a a' : Nat} (hb : b < a) (hb' : b < a')
    (e e' : Globe.Face) (i i' : Fin (T.width + 1)) (y : Globe.Hom a (T.label (Sum.inl i)))
    (y' : Globe.Hom a' (T.label (Sum.inl i')))
    (h : T.longSlot b i.val + e.bit = T.longSlot b i'.val + e'.bit) :
    gsFace T.cellSet hb e (T.cell (Sum.inl i) y)
      = gsFace T.cellSet hb' e' (T.cell (Sum.inl i') y') :=
  T.cellSlot_injective b (Eq.trans (T.cellSlot_face hb e i y)
    (Eq.trans h (T.cellSlot_face hb' e' i' y').symm))

/-- **Slots of faces of cells at long vertices**, part (c) (blueprint `lem:table-face-slot`). Let
`T` be a table of width `k` with long labels `a_i`, let `i ≤ k` be a position, let `m < a_i` be a
natural number and let `ε` be a label. Then `slot([L_i, ε_{m,a_i}]) = slot_m(i) + bit(ε)`. The
Lean statement gives the position as a natural number `i` with the hypothesis `i < k + 1`, and
names the level `m` as `n`. -/
theorem Table.cellSlot_cell_face (T : Table) {i : Nat} (hi : i < T.width + 1) {n : Nat}
    (h : n < T.label (Sum.inl ⟨i, hi⟩)) (e : Globe.Face) :
    T.cellSlot (T.cell (Sum.inl ⟨i, hi⟩) (Globe.face n _ h e)) = T.longSlot n i + e.bit :=
  Eq.trans (T.cellSlot_long ⟨i, hi⟩ _)
    (congrArg (fun t => T.longSlot n i + t) (Globe.sourceBit_face h e))

end HomotopyHypothesis.Globular
