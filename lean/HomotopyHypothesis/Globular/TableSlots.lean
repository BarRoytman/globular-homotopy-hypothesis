import HomotopyHypothesis.Globular.TableDisks

/-!
# Slots of the cells of a table

Let `T` be a table of width `k`, with long labels `a_i` and short labels `b_j`. This file attaches
to every `n`-cell `x` of the globular set `[T]` a natural number `slot(x)`, its slot. It
formalizes the first half of the blueprint section `sec:tablecells-slots`: Definition
`def:table-cell-slot` (`Globe.sourceBit`, `Table.longSlot`, `Table.cellSlot`), Lemma
`lem:table-cell-slot-source` (`Table.cellSlot_source`) and Corollary `cor:table-source-ne-target`
(`Table.source_ne_target`). The theorem that two `n`-cells are equal if and only if their slots
are equal is in `Globular/TableSlotsEqual.lean`, which also uses `Globe.eq_of_sourceBit_eq` and
`Table.longSlot_mono`, the second and third facts of the proof of `thm:table-cells-equal`.

The slot of a representative (`Table.repSlot`) takes equal values on glued representatives
(`Table.repSlot_respects`), checked one edge of the zigzag at a time; along a right edge the
check is the identity `bit(σ_{b,a} ∘ y) = weight_n(b) + bit(τ_{b,a'} ∘ y)` for `y : D_n → D_b`
and `b < a`, `b < a'` (`sourceBit_sigma_comp`). The slot of a cell is then defined by the
universal property of the quotient. The proofs are those of the blueprint. Two encodings,
recorded in Remark `rem:table-slot-encoding`, differ from the wording of the definition:
`slot_n(i)` is defined at every natural number `i`, with `slot_n(i) = slot_n(k)` for `i ≥ k`;
and the source bit of `y` is the bit of the label of the classification of `y`, with the label
`τ` standing in when `y` is an identity.

## Background

A vertex of the zigzag of width `k` is `Sum.inl i` for the long vertex `L_i`, with
`i : Fin (k + 1)` a position `i ≤ k`, or `Sum.inr j` for the short vertex `S_j`, with
`j : Fin k`. The face of an edge is `Table.edgeHom` (in `Globular/Table.lean`): `σ_{b_j,a_j}` for
the left edge `λ_j : S_j → L_j` and `τ_{b_j,a_{j+1}}` for the right edge `ρ_j : S_j → L_{j+1}`;
the gluing relation of `def:table-reps` relates `(X, y)` to `(Y, edgeHom e ∘ y)` for an edge
`e : X → Y`. The classification `κ(y)` of a morphism of globes `y : D_n → D_m`
(`Globe.classify`, in `Globular/Globe.lean`, `def:globe-kind`) is the symbol `id(n)` if `n = m`,
and `face(ε)` if `n < m` and `y = ε_{n,m}`; `Globe.Classify.label c d` is the label `ε` of
`face(ε)`, and the default label `d` for `id(n)`. The short label of `T` at a natural number `j`
(`Table.shortAt`, in `Globular/TableLabels.lean`, `def:table-labels-at`) is `b_j` for `j < k` and `0`
for `j ≥ k`. For a cell `x` of dimension `b` of a globular set `W`, `j < b` and a label `ε`,
`gsFace W h ε x` (in `Globular/GlobeFace.lean`, `def:gs-faces`) is the face `ε_{j,b}^* x`: the
source `s_j(x)` for `ε = σ` and the target `t_j(x)` for `ε = τ`. The globular set `[T]` is
`T.cellSet`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Globe

/-- The bit of a label (Definition `def:table-cell-slot` (3)): `bit(σ) = 1` and `bit(τ) = 0`. -/
def Face.bit : Face → Nat
  | Face.sigma => 1
  | Face.tau => 0

/-- The bit of a label is at most `1`. -/
theorem Face.bit_le_one : ∀ e : Face, e.bit ≤ 1
  | Face.sigma => Nat.le_refl 1
  | Face.tau => Nat.zero_le 1

/-- Two labels with the same bit are equal. -/
theorem Face.eq_of_bit_eq : ∀ {e e' : Face}, e.bit = e'.bit → e = e'
  | Face.sigma, Face.sigma, _ => rfl
  | Face.sigma, Face.tau, h => absurd h (Nat.succ_ne_zero 0)
  | Face.tau, Face.sigma, h => absurd h.symm (Nat.succ_ne_zero 0)
  | Face.tau, Face.tau, _ => rfl

/-- The source bit of a morphism of globes (Definition `def:table-cell-slot` (3)): for
`y : D_n → D_m`, `bit(y) = bit(ε)` if the classification of `y` is `κ(y) = face(ε)` for a label
`ε`, and `bit(y) = 0` if `κ(y) = id(n)`. So `bit(y) = 1` if `y` is a source face `σ_{n,m}`, and
`bit(y) = 0` otherwise. The code takes the bit of the label of `κ(y)` with the default label `τ`,
whose bit is `0`, standing in for the identity. -/
def sourceBit {n m : Nat} (y : Hom n m) : Nat :=
  (Classify.label (classify n m y) Face.tau).bit

/-- For natural numbers `n < m` and a label `ε`, `bit(ε_{n,m}) = bit(ε)`, since
`κ(ε_{n,m}) = face(ε)` (Lemma `lem:globe-face-kind`). This is the first displayed fact of the
proof of Definition `def:table-cell-slot`. -/
theorem sourceBit_face {n m : Nat} (h : n < m) (e : Face) : sourceBit (face n m h e) = e.bit := by
  show (Classify.label (classify n m (face n m h e)) Face.tau).bit = e.bit
  rw [classify_face]
  rfl

/-- The source bit of a morphism of globes is at most `1`. -/
theorem sourceBit_le_one {n m : Nat} (y : Hom n m) : sourceBit y ≤ 1 :=
  Face.bit_le_one _

/-- Two morphisms of globes `D_n → D_m` with the same source bit are equal. This is the second
fact of the proof of Theorem `thm:table-cells-equal`. -/
theorem eq_of_sourceBit_eq {n m : Nat} (y y' : Hom n m) (h : sourceBit y = sourceBit y') :
    y = y' := by
  revert y' h
  induction y using hom_cases with
  | of_face k n hkn e =>
    -- Case of a face: the other morphism is a face too, and the labels have the same bit.
    intro y' h
    refine Exists.elim (hom_eq_face_of_lt y' hkn) (fun e' he' => ?_)
    rw [he', sourceBit_face, sourceBit_face] at h
    rw [he', Face.eq_of_bit_eq h]
  | of_id n =>
    -- Case of equal dimensions: both morphisms are the identity (Lemma `lem:globe-hom` (1)).
    intro y' _
    exact (eq_id n y').symm

/-- For natural numbers `j < m`, a morphism of globes `g : D_m → D_k` and a label `ε`,
`bit(g ∘ ε_{j,m}) = bit(ε)`: the composite is the face `ε_{j,k}` by Lemma `lem:globe-comp-face`. -/
theorem sourceBit_comp_face {j m k : Nat} (g : Hom m k) (h : j < m) (e : Face) :
    sourceBit (comp g (face j m h e)) = e.bit := by
  rw [comp_face j m k g h (Nat.lt_of_lt_of_le h (le_of_hom g)) e, sourceBit_face]

/-- Moving a classification symbol one dimension up (`Classify.succ`, sending `id(n)` to
`id(n + 1)` and `face(ε)` to `face(ε)`) keeps its label, for every default label `d`. It is used
for the source bit of an identity. -/
theorem Classify.label_succ : ∀ {n m : Nat} (c : Classify n m) (d : Face),
    (Classify.succ c).label d = c.label d
  | _, _, Classify.id _, _ => rfl
  | _, _, Classify.face _ _, _ => rfl

/-- The identity of `D_n` has source bit `0`. The proof is an induction on `n`, along the
recursion that defines the classification. -/
theorem sourceBit_id : ∀ n : Nat, sourceBit (Globe.id n) = 0
  | 0 => rfl
  | n + 1 => by
    show (Classify.label (Classify.succ (classify n n (Globe.id n))) Face.tau).bit = 0
    rw [Classify.label_succ]
    exact sourceBit_id n

/-- A morphism of globes `D_n → D_m` with `n = m` has source bit `0`; the equality is a
hypothesis, so that the lemma applies when `n` and `m` are different expressions. -/
theorem sourceBit_of_eq {n m : Nat} (h : n = m) (y : Hom n m) : sourceBit y = 0 := by
  subst h
  rw [eq_id n y]
  exact sourceBit_id n

end Globe

/-- The weight `weight_n(b)` of a natural number `b` at the level `n`
(Definition `def:table-cell-slot` (1)): `0` if `n < b`, `1` if `n = b`, and `2` if `n > b`. -/
def levelWeight (n b : Nat) : Nat :=
  if n < b then 0 else if n = b then 1 else 2

/-- The weight `weight_n(b)` is `0` for `n < b`. -/
theorem levelWeight_of_lt {n b : Nat} (h : n < b) : levelWeight n b = 0 :=
  ite_eq_left h

/-- The weight `weight_n(n)` is `1`. -/
theorem levelWeight_self (n : Nat) : levelWeight n n = 1 := by
  show (if n < n then 0 else if n = n then 1 else 2) = 1
  rw [ite_eq_right (Nat.lt_irrefl n)]
  exact ite_eq_left rfl

/-- The weight `weight_n(b)` is `2` for `b < n`. -/
theorem levelWeight_of_gt {n b : Nat} (h : b < n) : levelWeight n b = 2 := by
  show (if n < b then 0 else if n = b then 1 else 2) = 2
  rw [ite_eq_right (Nat.lt_asymm h)]
  exact ite_eq_right (fun he => Nat.lt_irrefl n (Eq.subst (motive := fun t => t < n) he.symm h))

/-- The summand of the recursion that defines `slot_n` (`Table.longSlot`): for a table of width
`k` and a natural number `i`, the weight `weight_n(b_i)` if `i < k`, and `0` if `i ≥ k`. Past the
width it is `0`, not the weight of the short label `0` that `Table.shortAt` reads there. -/
def Table.shortWeight (T : Table) (n i : Nat) : Nat :=
  if h : i < T.width then levelWeight n (T.label (Sum.inr ⟨i, h⟩)) else 0

/-- For `i < k`, the summand at `i` is `weight_n(b_i)`. -/
theorem Table.shortWeight_of_lt (T : Table) (n : Nat) {i : Nat} (h : i < T.width) :
    T.shortWeight n i = levelWeight n (T.label (Sum.inr ⟨i, h⟩)) :=
  dite_eq_left h

/-- The slot `slot_n(i)` of a natural number `i` at the level `n`
(Definition `def:table-cell-slot` (2)). For a table `T` of width `k` with short labels `b_j`, it
is defined by recursion on `i`: `slot_n(0) = 0`, and `slot_n(i + 1) = slot_n(i) + weight_n(b_i)`
if `i < k`, `slot_n(i + 1) = slot_n(i)` if `i ≥ k`. For a position `i ≤ k`, `slot_n(i)` is the
sum of the weights `weight_n(b_j)` for `j < i`. The summand is `Table.shortWeight n i`. -/
def Table.longSlot (T : Table) (n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    T.longSlot n i + if h : i < T.width then levelWeight n (T.label (Sum.inr ⟨i, h⟩)) else 0

/-- The slot `slot_n(0)` is `0`, the first defining equation of `Table.longSlot`. -/
theorem Table.longSlot_zero (T : Table) (n : Nat) : T.longSlot n 0 = 0 := rfl

/-- The second defining equation of `Table.longSlot`, with the summand `Table.shortWeight n i`. -/
theorem Table.longSlot_succ (T : Table) (n i : Nat) :
    T.longSlot n (i + 1) = T.longSlot n i + T.shortWeight n i := rfl

/-- The slots of natural numbers at a level are monotone: `slot_n(i) ≤ slot_n(i')` for
`i ≤ i'`. This is the third fact of the proof of Theorem `thm:table-cells-equal`. -/
theorem Table.longSlot_mono (T : Table) (n i : Nat) :
    ∀ i' : Nat, i ≤ i' → T.longSlot n i ≤ T.longSlot n i'
  | 0, h => by
    have h0 : i = 0 := Nat.le_antisymm h (Nat.zero_le i)
    subst h0
    exact Nat.le_refl _
  | i' + 1, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl he => rw [he]; exact Nat.le_refl _
    | inr hl =>
      exact Nat.le_trans (T.longSlot_mono n i i' (Nat.le_of_lt_succ hl)) (Nat.le_add_right _ _)

/-- The slot does not grow across short labels above the level: for natural numbers `a ≤ c`
with `n < b_j` for every `j` with `a ≤ j < c`, where `b_j` is the short label of `T` at `j`
(`Table.shortAt`), `slot_n(c) = slot_n(a)`. The proof is an induction on `c`. -/
theorem Table.longSlot_eq_of_lt_short (T : Table) (n a : Nat) :
    ∀ c : Nat, a ≤ c → (∀ j : Nat, a ≤ j → j < c → n < T.shortAt j) →
      T.longSlot n c = T.longSlot n a
  | 0, h, _ => by
    have h0 : a = 0 := Nat.le_antisymm h (Nat.zero_le a)
    rw [h0]
  | c + 1, h, hs => by
    cases Nat.eq_or_lt_of_le h with
    | inl he => rw [he]
    | inr hl =>
      have hac : a ≤ c := Nat.le_of_lt_succ hl
      -- The summand at `c` is `0`: for `c < k` since `n < b_c`, and by definition for `c ≥ k`.
      have hw : T.shortWeight n c = 0 := by
        cases Nat.lt_or_ge c T.width with
        | inl hcw =>
          have hlt : n < T.shortAt c := hs c hac (Nat.lt_succ_self c)
          rw [T.shortAt_of_lt hcw] at hlt
          rw [T.shortWeight_of_lt n hcw]
          exact levelWeight_of_lt hlt
        | inr hcw => exact dite_eq_right (Nat.not_lt_of_ge hcw)
      rw [T.longSlot_succ, hw,
        T.longSlot_eq_of_lt_short n a c hac (fun j h1 h2 => hs j h1 (Nat.lt_succ_of_lt h2))]
      rfl

/-- The slot of a representative of an `n`-cell of `[T]` (Definition `def:table-cell-slot` (4)):
`slot_n(i) + bit(y)` for `(L_i, y)`, and `slot_n(j) + bit(σ_{b_j,a_j} ∘ y)` for `(S_j, y)`, read
at the left neighbour `L_j` of `S_j`. The face `σ_{b_j,a_j}` is the face of the left edge
`λ_j`, so this is `T.edgeHom (Zigzag.Edge.left j)` by definition (`repSlot_short`). -/
def Table.repSlot (T : Table) {n : Nat} : T.Rep n → Nat
  | ⟨Sum.inl i, y⟩ => T.longSlot n i.val + Globe.sourceBit y
  | ⟨Sum.inr i, y⟩ => T.longSlot n i.val + Globe.sourceBit
      (Globe.comp (Globe.face _ _ (T.edge_lt (Zigzag.Edge.left i)) Globe.Face.sigma) y)

/-- The slot of a representative `(L_i, y)` at a long vertex is `slot_n(i) + bit(y)`. -/
theorem Table.repSlot_long (T : Table) {n : Nat} (i : Fin (T.width + 1))
    (y : Globe.Hom n (T.label (Sum.inl i))) :
    T.repSlot ⟨Sum.inl i, y⟩ = T.longSlot n i.val + Globe.sourceBit y := rfl

/-- The slot of a representative `(S_i, y)` at a short vertex is
`slot_n(i) + bit(σ_{b_i,a_i} ∘ y)`. -/
theorem Table.repSlot_short (T : Table) {n : Nat} (i : Fin T.width)
    (y : Globe.Hom n (T.label (Sum.inr i))) :
    T.repSlot ⟨Sum.inr i, y⟩
      = T.longSlot n i.val + Globe.sourceBit (Globe.comp (T.edgeHom (Zigzag.Edge.left i)) y) :=
  rfl

/-- For natural numbers `b < a` and `b < a'` and a morphism of globes `y : D_n → D_b`,
`bit(σ_{b,a} ∘ y) = weight_n(b) + bit(τ_{b,a'} ∘ y)`. This is the identity to which the proof of
Definition `def:table-cell-slot` reduces the gluing along a right edge. -/
theorem sourceBit_sigma_comp {n b a a' : Nat} (hab : b < a) (hab' : b < a') (y : Globe.Hom n b) :
    Globe.sourceBit (Globe.comp (Globe.face b a hab Globe.Face.sigma) y)
      = levelWeight n b + Globe.sourceBit (Globe.comp (Globe.face b a' hab' Globe.Face.tau) y) := by
  revert hab hab'
  induction y using Globe.hom_cases with
  | of_face n b hnb e =>
    -- Case `n < b`: `y = ε_{n,b}`, both composites have the label `ε`, `weight_n(b) = 0`.
    intro hab hab'
    rw [Globe.sourceBit_comp_face _ hnb, Globe.sourceBit_comp_face _ hnb, levelWeight_of_lt hnb,
      Nat.zero_add]
  | of_id b =>
    -- Case `n = b`: `y = id_b`, the composites are `σ_{b,a}` and `τ_{b,a'}`, `weight_b(b) = 1`.
    intro hab hab'
    rw [Globe.comp_id, Globe.comp_id, Globe.sourceBit_face, Globe.sourceBit_face,
      levelWeight_self]
    rfl

/-- Glued representatives have the same slot: `Table.repSlot` takes the same value on two
representatives related by the gluing relation. This is the well-definedness of the slot of a
cell, checked in the proof of Definition `def:table-cell-slot`. -/
theorem Table.repSlot_respects (T : Table) {n : Nat} :
    ∀ r r' : T.Rep n, T.Glue n r r' → T.repSlot r = T.repSlot r' := by
  intro r r' h
  cases h with
  | edge e y =>
    cases e with
    -- Left edge `λ_i`: both slots are `slot_n(i) + bit(σ_{b_i,a_i} ∘ y)` by definition.
    | left i => rfl
    -- Right edge `ρ_i`: `slot_n(i + 1) = slot_n(i) + weight_n(b_i)` and `sourceBit_sigma_comp`.
    | right i =>
      show T.longSlot n i.val + Globe.sourceBit (Globe.comp (T.edgeHom (Zigzag.Edge.left i)) y)
        = T.longSlot n (i.val + 1)
          + Globe.sourceBit (Globe.comp (T.edgeHom (Zigzag.Edge.right i)) y)
      rw [T.edgeHom_left, T.edgeHom_right,
        sourceBit_sigma_comp (T.edge_lt (Zigzag.Edge.left i)) (T.edge_lt (Zigzag.Edge.right i)) y,
        T.longSlot_succ, T.shortWeight_of_lt n i.isLt, Nat.add_assoc]

/-- The slot `slot(x)` of an `n`-cell `x` of the globular set `[T]` of a table `T` of width `k`
(Definition `def:table-cell-slot` (4)): `slot([L_i, y]) = slot_n(i) + bit(y)` for a position
`i ≤ k` and `y : D_n → D_{a_i}`, and `slot([S_j, y]) = slot_n(j) + bit(σ_{b_j,a_j} ∘ y)` for
`j < k` and `y : D_n → D_{b_j}`. It is defined from `Table.repSlot` by the universal property of
the quotient (`Quot.lift`), which needs `Table.repSlot_respects`. -/
def Table.cellSlot (T : Table) {n : Nat} : T.Cells n → Nat :=
  Quot.lift T.repSlot T.repSlot_respects

/-- Slot at a long vertex: `slot([L_i, y]) = slot_n(i) + bit(y)`, `i ≤ k`, `y : D_n → D_{a_i}`. -/
theorem Table.cellSlot_long (T : Table) {n : Nat} (i : Fin (T.width + 1))
    (y : Globe.Hom n (T.label (Sum.inl i))) :
    T.cellSlot (T.cell (Sum.inl i) y) = T.longSlot n i.val + Globe.sourceBit y :=
  T.repSlot_long i y

/-- Slot at a short vertex: `slot([S_i, y]) = slot_n(i) + bit(σ_{b_i,a_i} ∘ y)` for `i < k`. -/
theorem Table.cellSlot_short (T : Table) {n : Nat} (i : Fin T.width)
    (y : Globe.Hom n (T.label (Sum.inr i))) :
    T.cellSlot (T.cell (Sum.inr i) y)
      = T.longSlot n i.val + Globe.sourceBit (Globe.comp (T.edgeHom (Zigzag.Edge.left i)) y) :=
  T.repSlot_short i y

/-- The source one slot after the target (Lemma `lem:table-cell-slot-source`): let `T` be a
table, let `j < b` be natural numbers and let `w` be a `b`-cell of `[T]`. Then
`slot(s_j(w)) = slot(t_j(w)) + 1`. -/
theorem Table.cellSlot_source (T : Table) {b j : Nat} (h : j < b) (w : T.Cells b) :
    T.cellSlot (gsFace T.cellSet h Globe.Face.sigma w)
      = T.cellSlot (gsFace T.cellSet h Globe.Face.tau w) + 1 := by
  induction w using Quot.ind with
  | mk r =>
    cases r with
    | mk X y =>
      -- For a representative `(X, y)` of `w` and a label `ε`, the face is
      -- `ε_{j,b}^* [X, y] = [X, y ∘ ε_{j,b}] = [X, ε_{j,T(X)}]` (Lemma `lem:globe-comp-face`).
      have hjX : j < T.label X := Nat.lt_of_lt_of_le h (Globe.le_of_hom y)
      show T.cellSlot (T.cell X (Globe.comp y (Globe.face j b h Globe.Face.sigma)))
        = T.cellSlot (T.cell X (Globe.comp y (Globe.face j b h Globe.Face.tau))) + 1
      rw [Globe.comp_face j b (T.label X) y h hjX, Globe.comp_face j b (T.label X) y h hjX]
      -- Case split on the vertex `X`; in both cases the slot of the face is `slot_j(i) + bit(ε)`.
      cases X with
      | inl i =>
        rw [T.cellSlot_long, T.cellSlot_long, Globe.sourceBit_face, Globe.sourceBit_face]
        rfl
      | inr i =>
        -- At `S_i` the composite `σ_{b_i,a_i} ∘ ε_{j,b_i}` is the face `ε_{j,a_i}`.
        rw [T.cellSlot_short, T.cellSlot_short, Globe.sourceBit_comp_face _ hjX,
          Globe.sourceBit_comp_face _ hjX]
        rfl

/-- The source and the target of a cell differ (Corollary `cor:table-source-ne-target`): let `T`
be a table, let `j < b` be natural numbers and let `w` be a `b`-cell of `[T]`. Then
`s_j(w) ≠ t_j(w)`. -/
theorem Table.source_ne_target (T : Table) {b j : Nat} (h : j < b) (w : T.Cells b) :
    gsFace T.cellSet h Globe.Face.sigma w ≠ gsFace T.cellSet h Globe.Face.tau w := by
  intro heq
  have hs : T.cellSlot (gsFace T.cellSet h Globe.Face.sigma w)
      = T.cellSlot (gsFace T.cellSet h Globe.Face.tau w) + 1 := T.cellSlot_source h w
  rw [heq] at hs
  exact Nat.succ_ne_self _ hs.symm

end HomotopyHypothesis.Globular
