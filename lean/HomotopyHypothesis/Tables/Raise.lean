import HomotopyHypothesis.Globular.TableFamilies

/-!
# Raised tables and lowered families

Let `T` be a table of width `k`, with long labels `a_0, …, a_k` and short labels
`b_0, …, b_{k-1}`, and let `R` be a set of natural numbers. The raised table `T^{↑R}` has the width
and the short labels of `T` and the long labels `â_i = a_i + 1` for `i ∈ R` and `â_i = a_i` for
`i ∉ R`. This file defines `T^{↑R}`, bounds its dimension by `dim T + 1`, and turns a family `x`
over `T^{↑R}` in a globular set `W` into a family `x^↓` over `T` in `W`, the lowered family, whose
cell at `i` is the source of `x_i` in dimension `a_i` if `i ∈ R` and `x_i` itself otherwise.

The file formalizes the first part of the blueprint section "Raising positions and inserting
disks" (sec:tablecells-operations): def:table-raise, def:table-lower-family, lem:table-raise-lower
and lem:table-raise-dim. The main declarations are `Table.raise`, `Table.lowerFamily`,
`Table.gsFace_lowerFamily`, `Table.isFamily_lowerFamily` and `Table.dim_raise_le`.

The formalization departs from the blueprint in three points of encoding. The set `R` is a
predicate on the natural numbers with decidable membership (rem:table-raise), and the long label
of `T^{↑R}` at `i` is written `a_i + 1` or `a_i + 0` according to that decision. The lowered family
is defined by the single formula `x^↓_i = (σ^=_{a_i,â_i})^* x_i`, which uses only `a_i ≤ â_i`
(`Table.label_le_raise`), so that no case distinction on `R` occurs (rem:table-raise-lower). Part
(a) of lem:table-raise-lower is `Table.gsFace_lowerFamily` and part (b) is
`Table.isFamily_lowerFamily`.

## Background

A position of `T` is an element `i` of `Fin (T.width + 1)`, and `T.label (Sum.inl i)` is the long
label `a_i`; `T.label (Sum.inr j)` is the short label `b_j` for `j : Fin T.width`. For a globular
set `W`, natural numbers `j < n`, a label `ε ∈ {σ, τ}` and an `n`-cell `w` of `W`,
`gsFace W h ε w` is the face `ε_{j,n}^* w` (def:gs-faces, in `Globular/GlobeFace.lean`), where
`h` is a proof of `j < n`. For `m ≤ a`, `Globe.sourceOrId m a` (in `Globular/GlobeCases.lean`) is
the morphism `σ^=_{m,a} : D_m → D_a` that is the source face `σ_{m,a}` if `m < a` and the identity
`id_a` if `m = a`. A family over `T` in `W` (`Table.IsFamily`, in `Globular/TableFamilies.lean`;
def:table-family) is a tuple `x = (x_0, …, x_k)` of cells `x_i ∈ W_{a_i}` with
`σ_{b_j,a_j}^* x_j = τ_{b_j,a_{j+1}}^* x_{j+1}` for every `j < k`. The dimension `dim T`
(`Table.dim`, in `Globular/TableLabels.lean`; def:table-dim) is the largest long label of `T`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Raised tables (blueprint def:table-raise). For a table `T` of width `k` and a set `R` of
natural numbers, the raised table `T^{↑R}` is the table of width `k` with the short labels `b_j`
of `T` and the long labels `â_i = a_i + 1` for `i ∈ R` and `â_i = a_i` for `i ∉ R`. The set `R` is
a predicate with decidable membership, so that the long labels can be computed. -/
def Table.raise (T : Table) (R : Nat → Prop) [DecidablePred R] : Table where
  width := T.width
  label
    | Sum.inl i => T.label (Sum.inl i) + (if R i.val then 1 else 0)
    | Sum.inr j => T.label (Sum.inr j)
  edge_lt e := by
    -- The edge conditions of `T^{↑R}`: `b_j < a_j ≤ â_j` and `b_j < a_{j+1} ≤ â_{j+1}`.
    cases e with
    | left j =>
      exact Nat.lt_of_lt_of_le (T.edge_lt (Zigzag.Edge.left j)) (Nat.le_add_right _ _)
    | right j =>
      exact Nat.lt_of_lt_of_le (T.edge_lt (Zigzag.Edge.right j)) (Nat.le_add_right _ _)

/-- The raised table `T^{↑R}` has the width of `T`; an unfolding equation, for rewriting. -/
theorem Table.raise_width (T : Table) (R : Nat → Prop) [DecidablePred R] :
    (T.raise R).width = T.width := rfl

/-- The long label `â_i` of `T^{↑R}` at a position `i`; an unfolding equation, for rewriting. -/
theorem Table.raise_long (T : Table) (R : Nat → Prop) [DecidablePred R] (i : Fin (T.width + 1)) :
    (T.raise R).label (Sum.inl i) = T.label (Sum.inl i) + (if R i.val then 1 else 0) := rfl

/-- The short labels of `T^{↑R}` are those of `T`; an unfolding equation, for rewriting. -/
theorem Table.raise_short (T : Table) (R : Nat → Prop) [DecidablePred R] (j : Fin T.width) :
    (T.raise R).label (Sum.inr j) = T.label (Sum.inr j) := rfl

/-- The inequality `a_i ≤ â_i` between the long labels of `T` and of `T^{↑R}` at a position `i`.
It is the inequality that the lowered family needs. -/
theorem Table.label_le_raise (T : Table) (R : Nat → Prop) [DecidablePred R]
    (i : Fin (T.width + 1)) : T.label (Sum.inl i) ≤ (T.raise R).label (Sum.inl i) :=
  Nat.le_add_right _ _

/-- The lowered family (blueprint def:table-lower-family). Let `T` be a table of width `k`, `R` a
set of natural numbers, `W` a globular set and `x = (x_0, …, x_k)` a tuple of cells
`x_i ∈ W_{â_i}`, where `â_i` is the long label of `T^{↑R}` at `i`. The lowered family `x^↓` is the
tuple of cells `x^↓_i = (σ^=_{a_i,â_i})^* x_i ∈ W_{a_i}`; it is the source of `x_i` in dimension
`a_i` if `i ∈ R`, and `x_i` itself if `i ∉ R`. -/
def Table.lowerFamily (T : Table) (R : Nat → Prop) [DecidablePred R] (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj ((T.raise R).label (Sum.inl i))) :
    (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i)) :=
  fun i => W.restrict (Globe.sourceOrId _ _ (T.label_le_raise R i)) (x i)

/-- The unfolding equation of `Table.lowerFamily`, for rewriting. -/
theorem Table.lowerFamily_def (T : Table) (R : Nat → Prop) [DecidablePred R]
    (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj ((T.raise R).label (Sum.inl i))) (i : Fin (T.width + 1)) :
    T.lowerFamily R W x i = W.restrict (Globe.sourceOrId _ _ (T.label_le_raise R i)) (x i) := rfl

/-- Lowering a family over a raised table, part (a) (blueprint lem:table-raise-lower). Let `T` be
a table of width `k`, `R` a set of natural numbers, `W` a globular set and `x = (x_0, …, x_k)` a
tuple of cells `x_i ∈ W_{â_i}`, where `â_i` is the long label of `T^{↑R}` at `i`. For every
position `i ≤ k`, every `j < a_i` and every label `ε ∈ {σ, τ}`,
`ε_{j,a_i}^* x^↓_i = ε_{j,â_i}^* x_i`. -/
theorem Table.gsFace_lowerFamily (T : Table) (R : Nat → Prop) [DecidablePred R]
    (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj ((T.raise R).label (Sum.inl i))) (i : Fin (T.width + 1))
    {j : Nat} (h : j < T.label (Sum.inl i)) (e : Globe.Face) :
    gsFace W h e (T.lowerFamily R W x i)
      = gsFace W (Nat.lt_of_lt_of_le h (T.label_le_raise R i)) e (x i) := by
  -- Restricting along `σ^=_{a_i,â_i}` and then along `ε_{j,a_i}` is restricting along their
  -- composite, which is `ε_{j,â_i}` by lem:globe-comp-face.
  have h₁ : W.restrict (Globe.comp (Globe.sourceOrId _ _ (T.label_le_raise R i))
      (Globe.face j _ h e)) (x i) = gsFace W h e (T.lowerFamily R W x i) :=
    W.restrict_comp (Globe.sourceOrId _ _ (T.label_le_raise R i)) (Globe.face j _ h e) (x i)
  have h₂ : Globe.comp (Globe.sourceOrId _ _ (T.label_le_raise R i)) (Globe.face j _ h e)
      = Globe.face j _ (Nat.lt_of_lt_of_le h (T.label_le_raise R i)) e :=
    Globe.comp_face j _ _ _ h _ e
  rw [h₂] at h₁
  exact h₁.symm

/-- Lowering a family over a raised table, part (b) (blueprint lem:table-raise-lower). Let `T` be
a table of width `k`, `R` a set of natural numbers, `W` a globular set and `x = (x_0, …, x_k)` a
tuple of cells `x_i ∈ W_{â_i}`, where `â_i` is the long label of `T^{↑R}` at `i`. If `x` is a
family over `T^{↑R}` in `W`, then the lowered family `x^↓` is a family over `T` in `W`. -/
theorem Table.isFamily_lowerFamily (T : Table) (R : Nat → Prop) [DecidablePred R]
    (W : Presheaf Globe.category)
    {x : (i : Fin (T.width + 1)) → W.obj ((T.raise R).label (Sum.inl i))}
    (hx : (T.raise R).IsFamily W x) : T.IsFamily W (T.lowerFamily R W x) := by
  intro j
  -- By part (a), the two sides of the gluing equation of `x^↓` at `j` are
  -- `σ_{b_j,â_j}^* x_j` and `τ_{b_j,â_{j+1}}^* x_{j+1}`; since `T^{↑R}` has the short label `b_j`
  -- at `j`, they are equal by the gluing equation of `x` at `j`.
  rw [T.gsFace_lowerFamily R W x, T.gsFace_lowerFamily R W x]
  exact hx j

/-- The dimension of a raised table (blueprint lem:table-raise-dim). Let `T` be a table and `R` a
set of natural numbers. Then `dim T^{↑R} ≤ dim T + 1`. -/
theorem Table.dim_raise_le (T : Table) (R : Nat → Prop) [DecidablePred R] :
    (T.raise R).dim ≤ T.dim + 1 := by
  -- By lem:table-dim (b) it suffices to bound each long label `â_i = a_i + (1 or 0)`; the first
  -- summand is at most `dim T` by lem:table-dim (a), and the second is at most `1`.
  refine (T.raise R).dim_le_of (fun i => ?_)
  rw [T.raise_long R i]
  refine Nat.add_le_add (T.label_le_dim i) ?_
  by_cases hR : R i.val
  · rw [ite_eq_left hR]; exact Nat.le_refl 1
  · rw [ite_eq_right hR]; exact Nat.zero_le 1

end HomotopyHypothesis.Globular
