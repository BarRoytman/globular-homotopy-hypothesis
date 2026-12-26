import HomotopyHypothesis.Prerequisites.Zigzag
import HomotopyHypothesis.Globular.Globe

/-!
# Tables and their diagrams

This file formalizes the first part of the section "Tables and their diagrams" (`sec:tables`) of the
blueprint chapter on globular extensions: tables (`def:table`), point tables (`def:point-table`),
the morphisms of globes of edges and paths (`def:table-path-map`, `lem:table-diagram-functor`), and
the diagram of a table (`def:table-diagram`). The cocones under these diagrams are in
`Globular/TableCocone.lean`.

A table `T` of width `k` labels the vertices of the zigzag graph of width `k` by natural numbers,
strictly increasing along every edge. The labels `T(L_i)` of the long vertices are the dimensions of
the globes being pasted, and the labels `T(S_j)` of the short vertices are the dimensions along
which consecutive globes are glued.

The gluing convention is that of `rem:table-convention`: the short vertex `S_j` maps to the long
vertex `L_j` by the source face and to `L_{j+1}` by the target face. So in a cocone the source of
the cell at position `j` in dimension `T(S_j)` is the target of the cell at position `j + 1`, and
positions are read in the order of applicative composition `g ∘ f`, the mirror image of the
diagrammatic reading.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Table** (blueprint `def:table`): a width `k` (`width`) and a natural number `T(X)` (`label X`)
for every vertex `X` of the zigzag graph of width `k`, with `T(X) < T(Y)` for every edge `X → Y`
(`edge_lt`). -/
structure Table : Type where
  width : Nat
  label : Zigzag.Vert width → Nat
  edge_lt : ∀ {X Y : Zigzag.Vert width}, Zigzag.Edge width X Y → label X < label Y

/-- Tables with the same width and the same labels are equal. The labels are compared position by
position, as natural numbers, so that the statement makes sense before the widths are identified.
It has no blueprint node of its own. -/
theorem table_eq (T T' : Table) (hw : T.width = T'.width)
    (hlong : ∀ (i : Nat) (h : i < T.width + 1) (h' : i < T'.width + 1),
      T.label (Sum.inl ⟨i, h⟩) = T'.label (Sum.inl ⟨i, h'⟩))
    (hshort : ∀ (i : Nat) (h : i < T.width) (h' : i < T'.width),
      T.label (Sum.inr ⟨i, h⟩) = T'.label (Sum.inr ⟨i, h'⟩)) : T = T' := by
  cases T with
  | mk k l e =>
    cases T' with
    | mk k' l' e' =>
      have hw' : k = k' := hw
      subst hw'
      have hl : l = l' := by
        funext X
        cases X with
        | inl i => exact hlong i.val i.isLt i.isLt
        | inr i => exact hshort i.val i.isLt i.isLt
      subst hl
      rfl

/-- **Point table** (blueprint `def:point-table`): for `n ∈ ℕ`, the table `⟨n⟩` of width `0` with
`⟨n⟩(L_0) = n`, where `L_0` is the only vertex of the zigzag graph of width `0`. -/
def Table.point (n : Nat) : Table where
  width := 0
  label _ := n
  edge_lt e := by
    cases e with
    | left i => exact absurd i.isLt (Nat.not_lt_zero i.val)
    | right i => exact absurd i.isLt (Nat.not_lt_zero i.val)

/-- The point table `⟨n⟩` has width `0`. The equation holds by definition and has no blueprint node
of its own. -/
theorem Table.point_width (n : Nat) : (Table.point n).width = 0 := rfl

/-- The point table `⟨n⟩` labels every vertex of the zigzag graph of width `0`, that is its only
vertex `L_0`, by `n`. The equation holds by definition and has no blueprint node of its own. -/
theorem Table.point_label (n : Nat) (X : Zigzag.Vert 0) : (Table.point n).label X = n := rfl

/-- **The face of an edge** (blueprint `def:table-path-map`): for a table `T` and an edge `e : X →
Y` of its zigzag graph, the face `Δ_T(e) : D_{T(X)} → D_{T(Y)}`. It is the source face
`σ_{T(S_j),T(L_j)}` for the left edge `λ_j : S_j → L_j`, and the target face `τ_{T(S_j),T(L_{j+1})}`
for the right edge `ρ_j : S_j → L_{j+1}`. -/
def Table.edgeHom (T : Table) : {X Y : Zigzag.Vert T.width} →
    Zigzag.Edge T.width X Y → Globe.Hom (T.label X) (T.label Y)
  | _, _, Zigzag.Edge.left i =>
      Globe.face _ _ (T.edge_lt (Zigzag.Edge.left i)) Globe.Face.sigma
  | _, _, Zigzag.Edge.right i =>
      Globe.face _ _ (T.edge_lt (Zigzag.Edge.right i)) Globe.Face.tau

/-- The face `Δ_T(λ_j)` of the left edge `λ_j : S_j → L_j` of a table `T` is the source face
`σ_{T(S_j),T(L_j)}`. The equation holds by definition and has no blueprint node of its own. -/
theorem Table.edgeHom_left (T : Table) (i : Fin T.width) :
    T.edgeHom (Zigzag.Edge.left i)
      = Globe.face _ _ (T.edge_lt (Zigzag.Edge.left i)) Globe.Face.sigma := rfl

/-- The face `Δ_T(ρ_j)` of the right edge `ρ_j : S_j → L_{j+1}` of a table `T` is the target face
`τ_{T(S_j),T(L_{j+1})}`. The equation holds by definition and has no blueprint node of its own. -/
theorem Table.edgeHom_right (T : Table) (i : Fin T.width) :
    T.edgeHom (Zigzag.Edge.right i)
      = Globe.face _ _ (T.edge_lt (Zigzag.Edge.right i)) Globe.Face.tau := rfl

/-- **The morphism of globes of a path** (blueprint `def:table-path-map`): for a table `T` and a
path `p` from `X` to `Y` in its zigzag graph, the morphism of globes `Δ_T(p) : D_{T(X)} → D_{T(Y)}`,
the composite of the faces of its edges. It is defined by recursion on the path: the empty path at
`X` gives `id_{T(X)}`, and an edge `e` followed by a path `p` gives `Δ_T(p) ∘ Δ_T(e)`. -/
def Table.mapPath (T : Table) : {X Y : (Zigzag.graph T.width).Vert} →
    Path (Zigzag.graph T.width) X Y → Globe.Hom (T.label X) (T.label Y)
  | _, _, Path.nil X => Globe.id (T.label X)
  | _, _, Path.cons e p => Globe.comp (T.mapPath p) (T.edgeHom e)

/-- The recursive clause of `def:table-path-map`: for an edge `e : X → Y` of the zigzag graph
followed by a path `p` from `Y` to `Z`, `Δ_T(e p) = Δ_T(p) ∘ Δ_T(e)`. The equation holds by
definition; the blueprint tag of `def:table-path-map` names it, as the clause in which the composite
of morphisms of globes occurs. -/
theorem Table.mapPath_cons (T : Table) {X Y Z : (Zigzag.graph T.width).Vert}
    (e : (Zigzag.graph T.width).Edge X Y) (p : Path (Zigzag.graph T.width) Y Z) :
    T.mapPath (Path.cons e p) = Globe.comp (T.mapPath p) (T.edgeHom e) := rfl

/-- **Compatibility with concatenation** (blueprint `lem:table-diagram-functor`): for paths `p` from
`X` to `Y` and `q` from `Y` to `Z`, `Δ_T(q ∘ p) = Δ_T(q) ∘ Δ_T(p)`, where the concatenation `q ∘ p`
runs along `p` and then along `q`. The proof is an induction on `p`. -/
theorem Table.mapPath_comp (T : Table) : ∀ {X Y Z : (Zigzag.graph T.width).Vert}
    (q : Path (Zigzag.graph T.width) Y Z) (p : Path (Zigzag.graph T.width) X Y),
    T.mapPath (Path.comp q p) = Globe.comp (T.mapPath q) (T.mapPath p) := by
  intro X Y Z q p
  induction p with
  | nil _ => exact (Globe.comp_id _ _ (T.mapPath q)).symm
  | cons e p ih =>
    exact Eq.trans (congrArg (fun t => Globe.comp t (T.edgeHom e)) (ih q))
      (Globe.assoc _ _ _ _ (T.mapPath q) (T.mapPath p) (T.edgeHom e))

/-- The morphism of globes of the path consisting of one edge `e` is the face `Δ_T(e)`, by the left
unit law in the category of globes. It has no blueprint node of its own. -/
theorem Table.mapPath_edge (T : Table) {A B : Zigzag.Vert T.width}
    (e : Zigzag.Edge T.width A B) :
    T.mapPath (Path.cons e (Path.nil (G := Zigzag.graph T.width) B)) = T.edgeHom e :=
  Globe.category.id_comp (T.edgeHom e)

/-- **The diagram of a table** (blueprint `def:table-diagram`): for a table `T` of width `k`, the
functor `Δ_T : Z_k → 𝔾` from the zigzag category of width `k` to the category of globes that sends a
vertex `X` to `D_{T(X)}` and a path `p` to `Δ_T(p)`. It preserves composition by
`lem:table-diagram-functor`. -/
def Table.functor (T : Table) : Functor (Zigzag.category T.width) Globe.category where
  obj X := T.label X
  map p := T.mapPath p
  map_id _ := rfl
  map_comp g f := T.mapPath_comp g f

/-- The diagram `Δ_T` of a table `T` sends a vertex `X` to the globe `D_{T(X)}` of its label. The
equation holds by definition and has no blueprint node of its own. -/
theorem Table.functor_obj (T : Table) (X : Zigzag.Vert T.width) :
    T.functor.obj X = T.label X := rfl

/-- The diagram `Δ_T` of a table `T` sends a path `p` of the zigzag graph to the morphism of globes
`Δ_T(p)` of `def:table-path-map`. The equation holds by definition and has no blueprint node of its
own. -/
theorem Table.functor_map (T : Table) {X Y : Zigzag.Vert T.width}
    (p : Path (Zigzag.graph T.width) X Y) : T.functor.map p = T.mapPath p := rfl

end HomotopyHypothesis.Globular
