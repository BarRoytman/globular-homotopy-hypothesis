import HomotopyHypothesis.Prerequisites.Free

/-!
# Zigzags, their sums, and their finiteness

This file formalizes the zigzags of the section "Free categories and zigzags" of the Prerequisites
chapter: the zigzag graphs `Γ_k` and categories `Z_k` (blueprint `def:zigzag`), the sums of families
of natural numbers indexed by `{0, …, k - 1}`, by the vertices or by the edges of a zigzag
(`def:zigzag-bound`), the bound of each term by the sum (`lem:zigzag-bound`), and the finiteness of
the zigzag graphs (`lem:zigzag-finite`).

The `k`-th zigzag graph has the long vertices `L_0, …, L_k`, the short vertices `S_0, …, S_{k-1}`,
and the edges `λ_i : S_i → L_i` and `ρ_i : S_i → L_{i+1}` for `i < k`:

    L_0 ← S_0 → L_1 ← S_1 → L_2 ← ⋯ → L_k

The vertices are encoded as the disjoint union of `Fin (k + 1)`, the long row, and `Fin k`, the
short row (`rem:zigzag`). Labellings of the `k`-th zigzag by natural numbers are the tables of
`Globular/Table.lean`.

The sums serve only as upper bounds (`rem:zigzag-bound`): they show that the zigzag graphs are
finite in the sense of `Prerequisites/Free.lean` (`graph_isFinite`, `def:finite-graph`), so that the
cocones of table diagrams, indexed by zigzag categories, are finite cocone data
(`Prerequisites/CoconeData.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory.Zigzag

/-- **Zigzag**, its vertices (blueprint `def:zigzag`): the long vertices `L_0, …, L_k`, encoded as
`Fin (k + 1)` (left summand), and the short vertices `S_0, …, S_{k-1}`, encoded as `Fin k` (right
summand). -/
abbrev Vert (k : Nat) : Type := Sum (Fin (k + 1)) (Fin k)

/-- **Zigzag**, its edges (blueprint `def:zigzag`): for `i < k`, the edge `λ_i : S_i → L_i` (`left`)
and the edge `ρ_i : S_i → L_{i+1}` (`right`). -/
inductive Edge (k : Nat) : Vert k → Vert k → Type where
  | left (i : Fin k) : Edge k (Sum.inr i) (Sum.inl i.castSucc)
  | right (i : Fin k) : Edge k (Sum.inr i) (Sum.inl i.succ)

/-- **The `k`-th zigzag graph** `Γ_k` (blueprint `def:zigzag`). -/
def graph (k : Nat) : Graph where
  Vert := Vert k
  Edge := Edge k

/-- The vertices of `Γ_k` are the long vertices `L_0, …, L_k` and the short vertices
`S_0, …, S_{k-1}`. It holds by definition and has no blueprint node of its own. -/
theorem graph_Vert (k : Nat) : (graph k).Vert = Vert k := rfl

/-- The edges of `Γ_k` are the edges `λ_i : S_i → L_i` and `ρ_i : S_i → L_{i+1}`, for `i < k`. It
holds by definition and has no blueprint node of its own. -/
theorem graph_Edge (k : Nat) (X Y : Vert k) : (graph k).Edge X Y = Edge k X Y := rfl

/-- **The `k`-th zigzag category** `Z_k`, the free category on `Γ_k` (blueprint `def:zigzag`). -/
def category (k : Nat) : SmallCategory := (graph k).free

/-- The objects of `Z_k` are the vertices of `Γ_k`. It holds by definition and has no blueprint
node of its own. -/
theorem category_Obj (k : Nat) : (category k).Obj = Vert k := rfl

/-- The morphisms `X → Y` of `Z_k` are the paths of `Γ_k` from `X` to `Y`. It holds by definition
and has no blueprint node of its own. -/
theorem category_Hom (k : Nat) (X Y : Vert k) :
    (category k).Hom X Y = Path (graph k) X Y := rfl

/-- **Sum** (blueprint `def:zigzag-bound`): `Σ_k(g) = g_0 + ⋯ + g_{k-1}` for a family of natural
numbers indexed by `{0, …, k - 1}`, by recursion on `k`: `Σ_0(g) = 0` and
`Σ_{k+1}(g_0, …, g_k) = g_k + Σ_k(g_0, …, g_{k-1})`. -/
def finBound : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, g =>
    g ⟨k, Nat.lt_succ_self k⟩ + finBound k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- **Each term is bounded by the sum**, part (i) (blueprint `lem:zigzag-bound`): `g_i ≤ Σ_k(g)`
for every `i < k`. By induction on `k`: the last term is a summand, and the others are bounded by
the sum of the shorter family. -/
theorem le_finBound : ∀ (k : Nat) (g : Fin k → Nat) (i : Fin k), g i ≤ finBound k g
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero i.val)
  | k + 1, g, i => by
      cases Nat.lt_or_ge i.val k with
      | inl hlt =>
          have hrec : g i ≤ finBound k (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
            le_finBound k (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩
          exact Nat.le_trans hrec (Nat.le_add_left _ _)
      | inr hge =>
          have hi : i = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hge)
          have hb : g ⟨k, Nat.lt_succ_self k⟩ ≤ finBound (k + 1) g :=
            Nat.le_add_right _ _
          exact Eq.subst (motive := fun t => g t ≤ finBound (k + 1) g) hi.symm hb

/-- **Vertex sum** (blueprint `def:zigzag-bound`): for a family `g` of natural numbers indexed by
the vertices of `Γ_w`, the sum over the long row plus the sum over the short row. -/
def vertBound (w : Nat) (g : Vert w → Nat) : Nat :=
  finBound (w + 1) (fun i => g (Sum.inl i)) + finBound w (fun i => g (Sum.inr i))

/-- **Each term is bounded by the sum**, part (ii) (blueprint `lem:zigzag-bound`): `g_v` is at most
the vertex sum of `g`, for every vertex `v` of `Γ_w`. -/
theorem le_vertBound (w : Nat) (g : Vert w → Nat) : ∀ v : Vert w, g v ≤ vertBound w g
  | Sum.inl i =>
      Nat.le_trans (le_finBound (w + 1) (fun i => g (Sum.inl i)) i) (Nat.le_add_right _ _)
  | Sum.inr i =>
      Nat.le_trans (le_finBound w (fun i => g (Sum.inr i)) i) (Nat.le_add_left _ _)

/-- **Edge sum** (blueprint `def:zigzag-bound`): for a family `g` of natural numbers indexed by the
edges of `Γ_w`, the sum over the edges `λ_i` plus the sum over the edges `ρ_i`. The family is a
function of a source, a target and an edge between them. -/
def edgeBound (w : Nat) (g : (X Y : Vert w) → Edge w X Y → Nat) : Nat :=
  finBound w (fun i => g _ _ (Edge.left i)) + finBound w (fun i => g _ _ (Edge.right i))

/-- **Each term is bounded by the sum**, part (iii) (blueprint `lem:zigzag-bound`): `g_e` is at
most the edge sum of `g`, for every edge `e` of `Γ_w`. -/
theorem le_edgeBound (w : Nat) (g : (X Y : Vert w) → Edge w X Y → Nat) :
    ∀ {X Y : Vert w} (e : Edge w X Y), g X Y e ≤ edgeBound w g
  | _, _, Edge.left i =>
      Nat.le_trans (le_finBound w (fun i => g _ _ (Edge.left i)) i) (Nat.le_add_right _ _)
  | _, _, Edge.right i =>
      Nat.le_trans (le_finBound w (fun i => g _ _ (Edge.right i)) i) (Nat.le_add_left _ _)

/-- **The zigzag graphs are finite** (blueprint `lem:zigzag-finite`): a family of natural numbers
indexed by the vertices of `Γ_w` is bounded by its vertex sum, and one indexed by its edges by its
edge sum. -/
theorem graph_isFinite (w : Nat) : (graph w).IsFinite :=
  ⟨fun g => ⟨vertBound w g, le_vertBound w g⟩,
    fun g => ⟨edgeBound w (fun a b e => g ⟨a, b, e⟩),
      fun e => le_edgeBound w (fun a b e => g ⟨a, b, e⟩) e.2.2⟩⟩

end HomotopyHypothesis.CategoryTheory.Zigzag
