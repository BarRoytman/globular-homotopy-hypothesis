import HomotopyHypothesis.Globular.TableSet
import HomotopyHypothesis.Globular.TableLabels
import HomotopyHypothesis.Globular.GlobeCases

/-!
# Main disks of a table

This file formalizes the first half of the blueprint section "Main disks and families"
(`sec:tablecells-disks`) of the chapter "Globular extensions": two lemmas on the faces of cells
of a globular set, the main disks of a table, and the description of every cell of the globular
set `[T]` of a table `T` as a main disk or a proper face of one.

The faces of cells of a globular set (`def:gs-faces`) are `gsFace` of `Globular/GlobeFace.lean`.
This file proves that two cells glued along faces in dimension `d` have the same faces in every
dimension `c < d` (`gsFace_eq_of_gsFace_eq`, `lem:gs-glued-lower-faces`), and that the same holds
along a sequence of `(d+1)`-cells each of whose sources is the target of the one before
(`gsFace_path_eq`, `lem:gs-path-lower-faces`). It also proves that the faces of the restriction
of a cell along the source face or the identity `σ^=_{m,a}` (`def:globe-source-or-id`) are faces
of the cell (`gsFace_restrict_sourceOrId`, `lem:gs-face-restrict-source-or-id`).

Let `T` be a table of width `k`, with long labels `a_i` and short labels `b_j`. The main disk of
`T` at a position `i ≤ k` is the `a_i`-cell `m_i = [L_i, id_{a_i}]` of `[T]` (`Table.disk`), and
`ι_n` is the main disk of the point table `⟨n⟩` at its only position (`Table.pointDisk`); both are
`def:table-main-disk`. The results on main disks are `Table.cell_eq_restrict_disk`
(`lem:table-main-disk-restrict`), `Table.disk_glue` (`lem:table-main-disk-glue`),
`Table.exists_long`, `Table.exists_eq_restrict_disk` and `Table.eq_disk_or_face`
(`lem:table-cell-main-disk`), and `Table.le_dim_of_cell` (`lem:table-cell-dim`).

The formalization departs from the blueprint in the statement of `lem:table-cell-main-disk`. Its
part (a) is split into its two equations, `Table.exists_long` and `Table.exists_eq_restrict_disk`.
In the first alternative of its part (b), `Table.eq_disk_or_face` concludes that `a_i = n` and
`x = y^* m_i` for a morphism `y : D_n → D_{a_i}`, not that `x = m_i`: the cells `x` and `m_i` lie
in `[T]_n` and `[T]_{a_i}`, which are the same set only through the equation `a_i = n`
(`rem:table-cell-main-disk`).

The lemmas `gsFace_restrict_sourceOrId`, `Table.gsFace_cell` and `Table.gsFace_disk` have no
blueprint node. They compute faces of restrictions of cells, and are used for the chains of a
table and for the insertion of disks.

## Background

For a globular set `W`, `j < n`, a label `ε` and `x ∈ W_n`, `gsFace W h ε x` is the face
`ε_{j,n}^* x` of `x` (`def:gs-faces`, in `Globular/GlobeFace.lean`); the argument `h` is a proof
of `j < n`. The `n`-cells of the globular set `[T]` of a table are the classes `[X, y]` of pairs
of a vertex `X` of the zigzag graph and a morphism `y : D_n → D_{T(X)}` of globes, under the
gluing relation along the edges of the zigzag graph (`def:table-cells`,
`def:table-globular-set`). In `Globular/TableSet.lean` the set of `n`-cells is `T.Cells n`, the
class is `T.cell X y`, and `T.cellSet` is `[T]` as a presheaf on the globes. The long vertex
`L_i` is `Sum.inl i` and the short vertex `S_j` is `Sum.inr j`, so `T.label (Sum.inl i)` is `a_i`.
For `m ≤ a`, `Globe.sourceOrId m a` (in `Globular/GlobeCases.lean`) is the morphism
`σ^=_{m,a} : D_m → D_a` of `def:globe-source-or-id`: the source face `σ_{m,a}` if `m < a`, and the
identity if `m = a`. The dimension `dim T` of a table (`Table.dim`, in `Globular/TableLabels.lean`,
`def:table-dim`) is its largest long label.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### Faces of cells of a globular set -/

/-- **Cells glued along a face share the faces below it** (`lem:gs-glued-lower-faces`). Let `W`
be a globular set, let `c < d`, `d < a` and `d < a'` be natural numbers, let `x ∈ W_a` and
`x' ∈ W_{a'}`, and let `ε, ε'` be labels with `ε_{d,a}^* x = ε'_{d,a'}^* x'`. Then
`η_{c,a}^* x = η_{c,a'}^* x'` for every label `η`. -/
theorem gsFace_eq_of_gsFace_eq (W : Presheaf Globe.category) {c d a a' : Nat} (hcd : c < d)
    (ha : d < a) (ha' : d < a') {ε ε' : Globe.Face} {x : W.obj a} {x' : W.obj a'}
    (h : gsFace W ha ε x = gsFace W ha' ε' x') (η : Globe.Face) :
    gsFace W (Nat.lt_trans hcd ha) η x = gsFace W (Nat.lt_trans hcd ha') η x' := by
  -- Both sides are `η_{c,d}^*` of the two glued `d`-faces, by `lem:gs-face-face`.
  have h1 : gsFace W hcd η (gsFace W ha ε x) = gsFace W (Nat.lt_trans hcd ha) η x :=
    gsFace_gsFace W hcd ha η ε x
  have h2 : gsFace W hcd η (gsFace W ha' ε' x') = gsFace W (Nat.lt_trans hcd ha') η x' :=
    gsFace_gsFace W hcd ha' η ε' x'
  rw [← h1, ← h2, h]

/-- **Faces below dimension `d` along a sequence of `(d+1)`-cells**
(`lem:gs-path-lower-faces`). Let `W` be a globular set, let `c < d < a` be natural numbers, let
`x ∈ W_a`, let `N` be a natural number and let `z_0, …, z_{N-1} ∈ W_{d+1}` be cells with
`s(z_0) = t_d(x)` if `N > 0`, and `s(z_{i+1}) = t(z_i)` for every `i` with `i + 1 < N`. Then
`η_{c,d+1}^* z_i = η_{c,a}^* x` for every `i < N` and every label `η`. The cells `z_i` are given
as a function of `i` and of a proof of `i < N`. -/
theorem gsFace_path_eq (W : Presheaf Globe.category) {c d a : Nat} (hcd : c < d) (ha : d < a)
    (x : W.obj a) (N : Nat) (z : (i : Nat) → i < N → W.obj (d + 1))
    (h0 : ∀ hN : 0 < N, gsFace W (Nat.lt_succ_self d) Globe.Face.sigma (z 0 hN)
      = gsFace W ha Globe.Face.tau x)
    (h1 : ∀ (i : Nat) (hi : i + 1 < N),
      gsFace W (Nat.lt_succ_self d) Globe.Face.sigma (z (i + 1) hi)
        = gsFace W (Nat.lt_succ_self d) Globe.Face.tau (z i (Nat.lt_of_succ_lt hi)))
    (η : Globe.Face) : ∀ (i : Nat) (hi : i < N),
      gsFace W (Nat.lt_trans hcd (Nat.lt_succ_self d)) η (z i hi)
        = gsFace W (Nat.lt_trans hcd ha) η x
  -- Induction on `i`. At `0`: `lem:gs-glued-lower-faces` for `z_0` and `x`. From `i` to `i + 1`:
  -- the same lemma for `z_{i+1}` and `z_i`, then the induction hypothesis.
  | 0, hi => gsFace_eq_of_gsFace_eq W hcd (Nat.lt_succ_self d) ha (h0 hi) η
  | i + 1, hi => Eq.trans
      (gsFace_eq_of_gsFace_eq W hcd (Nat.lt_succ_self d) (Nat.lt_succ_self d) (h1 i hi) η)
      (gsFace_path_eq W hcd ha x N z h0 h1 η i (Nat.lt_of_succ_lt hi))

/-- For a globular set `W`, natural numbers `j < m ≤ a`, a label `ε` and `w ∈ W_a`,
`ε_{j,m}^* (σ^=_{m,a})^* w = ε_{j,a}^* w` (`lem:gs-face-restrict-source-or-id`). It is
`lem:globe-comp-face` for `σ^=_{m,a}`, read in `W`. The formal proofs of `lem:table-chain-links`
and `thm:table-insert-disks-family` use it. -/
theorem gsFace_restrict_sourceOrId (W : Presheaf Globe.category) {m a : Nat} (h : m ≤ a) {j : Nat}
    (hj : j < m) (e : Globe.Face) (w : W.obj a) :
    gsFace W hj e (W.restrict (Globe.sourceOrId m a h) w)
      = gsFace W (Nat.lt_of_lt_of_le hj h) e w := by
  have h₁ : W.restrict (Globe.comp (Globe.sourceOrId m a h) (Globe.face j m hj e)) w
      = gsFace W hj e (W.restrict (Globe.sourceOrId m a h) w) :=
    W.restrict_comp (Globe.sourceOrId m a h) (Globe.face j m hj e) w
  have h₂ : Globe.comp (Globe.sourceOrId m a h) (Globe.face j m hj e)
      = Globe.face j a (Nat.lt_of_lt_of_le hj h) e :=
    Globe.comp_face j m a _ hj _ e
  rw [h₂] at h₁
  exact h₁.symm

/-! ### Main disks -/

/-- **Main disk** (`def:table-main-disk`). For a table `T` of width `k` and a position `i ≤ k`,
the main disk of `T` at `i` is the `a_i`-cell `m_i = [L_i, id_{a_i}]` of `[T]`. -/
def Table.disk (T : Table) (i : Fin (T.width + 1)) : T.Cells (T.label (Sum.inl i)) :=
  T.cell (Sum.inl i) (Globe.id _)

/-- The defining equation of the main disk, for rewriting. -/
theorem Table.disk_def (T : Table) (i : Fin (T.width + 1)) :
    T.disk i = T.cell (Sum.inl i) (Globe.id _) := rfl

/-- **The `n`-cell `ι_n`** (`def:table-main-disk`). For a natural number `n`, `ι_n = m_0` is the
main disk of the point table `⟨n⟩` at its only position `0`, an `n`-cell of `[⟨n⟩]`. -/
def Table.pointDisk (n : Nat) : (Table.point n).Cells n :=
  (Table.point n).disk ⟨0, Nat.zero_lt_succ 0⟩

/-- The defining equation of `ι_n`, for rewriting. -/
theorem Table.pointDisk_def (n : Nat) :
    Table.pointDisk n = (Table.point n).disk ⟨0, Nat.zero_lt_succ 0⟩ := rfl

/-- **Cells at a long vertex are restrictions of the main disk**
(`lem:table-main-disk-restrict`). Let `T` be a table of width `k`, let `i ≤ k` and `n` be natural
numbers, and let `y : D_n → D_{a_i}` be a morphism of globes. Then `[L_i, y] = y^* m_i`. -/
theorem Table.cell_eq_restrict_disk (T : Table) {n : Nat} (i : Fin (T.width + 1))
    (y : Globe.Hom n (T.label (Sum.inl i))) :
    T.cell (Sum.inl i) y = T.cellSet.restrict y (T.disk i) :=
  congrArg (T.cell (Sum.inl i)) (Globe.id_comp _ _ y).symm

/-- For a table `T`, a vertex `X` of its zigzag graph, natural numbers `m < n`, a morphism
`y : D_n → D_{T(X)}` of globes and a label `ε`, the face `ε_{m,n}^* [X, y]` is
`[X, ε_{m,T(X)}]`. No blueprint node; it is `lem:globe-comp-face` for `y`, read in `[T]`. -/
theorem Table.gsFace_cell (T : Table) (X : Zigzag.Vert T.width) {m n : Nat}
    (y : Globe.Hom n (T.label X)) (h : m < n) (e : Globe.Face) :
    gsFace T.cellSet h e (T.cell X y)
      = T.cell X (Globe.face m (T.label X) (Nat.lt_of_lt_of_le h (Globe.le_of_hom y)) e) := by
  show T.cell X (Globe.comp y (Globe.face m n h e)) = _
  rw [Globe.comp_face m n (T.label X) y h (Nat.lt_of_lt_of_le h (Globe.le_of_hom y)) e]

/-- For a table `T` of width `k`, a position `l ≤ k`, a natural number `j < a_l` and a label `ε`,
the face `ε_{j,a_l}^* m_l` of the main disk is `[L_l, ε_{j,a_l}]`. No blueprint node. -/
theorem Table.gsFace_disk (T : Table) (l : Fin (T.width + 1)) {j : Nat}
    (h : j < T.label (Sum.inl l)) (e : Globe.Face) :
    gsFace T.cellSet h e (T.disk l) = T.cell (Sum.inl l) (Globe.face j _ h e) :=
  congrArg (T.cell (Sum.inl l)) (Globe.id_comp _ _ _)

/-- **Consecutive main disks are glued** (`lem:table-main-disk-glue`). Let `T` be a table of
width `k` and let `j < k`. Then `σ_{b_j,a_j}^* m_j = τ_{b_j,a_{j+1}}^* m_{j+1}`, that is,
`s_{b_j}(m_j) = t_{b_j}(m_{j+1})`. The positions `j` and `j + 1` are `j.castSucc` and `j.succ`,
and `T.edge_lt` supplies the inequalities `b_j < a_j` and `b_j < a_{j+1}`. -/
theorem Table.disk_glue (T : Table) (j : Fin T.width) :
    gsFace T.cellSet (T.edge_lt (Zigzag.Edge.left j)) Globe.Face.sigma (T.disk j.castSucc)
      = gsFace T.cellSet (T.edge_lt (Zigzag.Edge.right j)) Globe.Face.tau (T.disk j.succ) := by
  -- First: the gluing relation along the edges `S_j → L_j` and `S_j → L_{j+1}` identifies
  -- `[S_j, id_{b_j}]` with `[L_j, σ_{b_j,a_j}]` and with `[L_{j+1}, τ_{b_j,a_{j+1}}]`.
  have h0 : T.cell (Sum.inr j) (Globe.id _)
      = T.cell (Sum.inl j.castSucc) (Globe.comp (T.edgeHom (Zigzag.Edge.left j)) (Globe.id _)) :=
    T.cell_edge (Zigzag.Edge.left j) (Globe.id _)
  have h1 : T.cell (Sum.inr j) (Globe.id _)
      = T.cell (Sum.inl j.succ) (Globe.comp (T.edgeHom (Zigzag.Edge.right j)) (Globe.id _)) :=
    T.cell_edge (Zigzag.Edge.right j) (Globe.id _)
  rw [Globe.comp_id] at h0 h1
  -- Second: by the unit law, the two sides of the goal are these two cells.
  show T.cell (Sum.inl j.castSucc)
      (Globe.comp (Globe.id _) (Globe.face _ _ (T.edge_lt (Zigzag.Edge.left j)) Globe.Face.sigma))
    = T.cell (Sum.inl j.succ)
      (Globe.comp (Globe.id _) (Globe.face _ _ (T.edge_lt (Zigzag.Edge.right j)) Globe.Face.tau))
  rw [Globe.id_comp, Globe.id_comp]
  exact Eq.trans h0.symm h1

/-! ### Every cell is a main disk or a face of one -/

/-- **Every cell is represented at a long vertex** (`lem:table-cell-main-disk`, part (a), first
equation). Let `T` be a table of width `k`, let `n` be a natural number and let `x ∈ [T]_n`. Then
there are a position `i ≤ k` and a morphism `y : D_n → D_{a_i}` of globes with `x = [L_i, y]`. -/
theorem Table.exists_long (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ (i : Fin (T.width + 1)) (y : Globe.Hom n (T.label (Sum.inl i))),
      x = T.cell (Sum.inl i) y := by
  induction x using Quot.ind with
  | mk r =>
    cases r with
    | mk X y =>
      cases X with
      -- Case split on the vertex of a representative. A long vertex `L_i` is its own witness; a
      -- short vertex `S_j` is moved to `L_j` along the edge `S_j → L_j`.
      | inl i => exact ⟨i, y, rfl⟩
      | inr j =>
        exact ⟨j.castSucc, Globe.comp (T.edgeHom (Zigzag.Edge.left j)) y,
          T.cell_edge (Zigzag.Edge.left j) y⟩

/-- **Every cell is a restriction of a main disk** (`lem:table-cell-main-disk`, part (a), second
equation). Let `T` be a table of width `k`, let `n` be a natural number and let `x ∈ [T]_n`. Then
there are a position `i ≤ k` and a morphism `y : D_n → D_{a_i}` of globes with `x = y^* m_i`. -/
theorem Table.exists_eq_restrict_disk (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ (i : Fin (T.width + 1)) (y : Globe.Hom n (T.label (Sum.inl i))),
      x = T.cellSet.restrict y (T.disk i) :=
  Exists.elim (T.exists_long x) (fun i hi => Exists.elim hi (fun y hy =>
    ⟨i, y, Eq.trans hy (T.cell_eq_restrict_disk i y)⟩))

/-- **Every cell is a main disk or a proper face of one** (`lem:table-cell-main-disk`, part (b)).
Let `T` be a table of width `k`, let `n` be a natural number and let `x ∈ [T]_n`. Then there is a
position `i ≤ k` such that either `a_i = n` and `x = y^* m_i` for a morphism `y : D_n → D_{a_i}`
of globes, or `n < a_i` and `x = ε_{n,a_i}^* m_i` for a label `ε`. In the first alternative `y`
is the identity, so `x = m_i`; the statement avoids transporting `x` along `a_i = n`
(`rem:table-cell-main-disk`). -/
theorem Table.eq_disk_or_face (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ i : Fin (T.width + 1),
      (T.label (Sum.inl i) = n ∧
        ∃ y : Globe.Hom n (T.label (Sum.inl i)), x = T.cellSet.restrict y (T.disk i)) ∨
      (∃ (h : n < T.label (Sum.inl i)) (e : Globe.Face), x = gsFace T.cellSet h e (T.disk i)) := by
  refine Exists.elim (T.exists_eq_restrict_disk x) (fun i hi => Exists.elim hi (fun y hy => ?_))
  refine ⟨i, ?_⟩
  -- Case split on the order of `n` and `a_i`. If `n < a_i`, then `y` is a face
  -- (`lem:globe-hom`); otherwise `n ≤ a_i` (`lem:globe-hom-descend`) gives `a_i = n`.
  cases Nat.lt_or_ge n (T.label (Sum.inl i)) with
  | inl hlt =>
    refine Or.inr ⟨hlt, ?_⟩
    refine Exists.elim (Globe.hom_eq_face_of_lt y hlt) (fun e he => ⟨e, ?_⟩)
    rw [hy, he]
    rfl
  | inr hge => exact Or.inl ⟨Nat.le_antisymm hge (Globe.le_of_hom y), y, hy⟩

/-- **Cells have dimension at most the dimension of the table** (`lem:table-cell-dim`). Let `T`
be a table and `n` a natural number such that `[T]` has an `n`-cell `x`. Then `n ≤ dim T`. -/
theorem Table.le_dim_of_cell (T : Table) {n : Nat} (x : T.Cells n) : n ≤ T.dim :=
  Exists.elim (T.exists_long x) (fun i hi => Exists.elim hi (fun y _ =>
    Nat.le_trans (Globe.le_of_hom y) (T.label_le_dim i)))

end HomotopyHypothesis.Globular
