import HomotopyHypothesis.Prerequisites.Category

/-!
# Graphs, paths, free categories, finite sets and finite graphs

This file formalizes the first part of the section "Free categories and zigzags" (`sec:free`) of
the Prerequisites chapter: graphs, paths and their concatenation (blueprint `def:graph`), the
laws of concatenation (`lem:path-comp`), the free category on a graph (`def:free-category`),
finite sets (`def:finite-set`) and finite graphs (`def:finite-graph`).

A path is built by prepending edges: `Path.cons e p` runs along `e` first and then along `p`.
Concatenation is written in the order of composition: `Path.comp q p` runs along `p` and then
along `q`, and it recurses on `p`, so the right unit law `q ∘ id = q` holds by definition while
the left unit law needs an induction.

A set is finite (`IsFinite`) in the form in which finiteness is used in this library: every
family of natural numbers indexed by it has an upper bound (`rem:finite-set`). A graph is finite
(`Graph.IsFinite`) when its set of vertices and its set of edges are finite. The zigzag graphs
are finite (`Zigzag.graph_isFinite`, `Prerequisites/Zigzag.lean`). Finiteness is used to find one
stage of a chain past finitely many given stages (`Prerequisites/PresheafChain.lean`), and through
this to show that the colimit of a chain of presheaves sends finite cocone data to limits
(`Prerequisites/ChainAmalgam.lean`). It also bounds the height of a term over a signature whose
nodes have finitely many children (`Term.exists_heightLE`, `lem:term-height-finite`,
`Prerequisites/Terms.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Graph** (blueprint `def:graph`): a set of vertices and, for any two vertices, a set of
edges between them. -/
structure Graph : Type 1 where
  Vert : Type
  Edge : Vert → Vert → Type

/-- **Path** in a graph `G` from `X` to `Z` (blueprint `def:graph`): the empty path `nil X`, or an
edge `e : X → Y` followed by a path from `Y` to `Z` (`cons e p`). -/
inductive Path (G : Graph) : G.Vert → G.Vert → Type where
  | nil (X : G.Vert) : Path G X X
  | cons {X Y Z : G.Vert} (e : G.Edge X Y) (p : Path G Y Z) : Path G X Z

/-- **Concatenation of paths** (blueprint `def:graph`), in the order of composition:
`Path.comp q p` runs along `p` and then along `q`. It is defined by recursion on `p`. -/
def Path.comp {G : Graph} : {X Y Z : G.Vert} → Path G Y Z → Path G X Y → Path G X Z
  | _, _, _, q, Path.nil _ => q
  | _, _, _, q, Path.cons e p => Path.cons e (Path.comp q p)

/-- Concatenation with the empty path: the path that runs along the empty path at `X` and then
along a path `q` from `X` is `q`, by the first case of the definition of concatenation
(`def:graph`; no blueprint node of its own). It is the right unit law `q ∘ id_X = q` of the free
category (`def:free-category`). -/
theorem Path.comp_nil {G : Graph} {X Y : G.Vert} (q : Path G X Y) :
    Path.comp q (Path.nil X) = q := rfl

/-- Concatenation after an edge: the path that runs along the edge `e` followed by the path `p`,
and then along a path `q`, is the edge `e` followed by the concatenation of `p` and `q`, by the
second case of the definition of concatenation (`def:graph`; no blueprint node of its own). -/
theorem Path.comp_cons {G : Graph} {W X Y Z : G.Vert} (q : Path G Y Z) (e : G.Edge W X)
    (p : Path G X Y) : Path.comp q (Path.cons e p) = Path.cons e (Path.comp q p) := rfl

/-- **The empty path is a left unit for concatenation** (blueprint `lem:path-comp`):
`id_Y ∘ p = p` for every path `p` to `Y`. Proof: by induction on `p`. -/
theorem Path.nil_comp {G : Graph} : ∀ {X Y : G.Vert} (p : Path G X Y),
    Path.comp (Path.nil Y) p = p := by
  intro X Y p
  induction p with
  | nil X => rfl
  | cons e p ih => exact congrArg (Path.cons e) ih

/-- **Concatenation of paths is associative** (blueprint `lem:path-comp`):
`(r ∘ q) ∘ p = r ∘ (q ∘ p)`. Proof: by induction on `p`. -/
theorem Path.comp_assoc {G : Graph} : ∀ {W X Y Z : G.Vert} (r : Path G Y Z) (q : Path G X Y)
    (p : Path G W X), Path.comp (Path.comp r q) p = Path.comp r (Path.comp q p) := by
  intro W X Y Z r q p
  induction p with
  | nil X => rfl
  | cons e p ih => exact congrArg (Path.cons e) (ih q)

/-- **Free category** `Fr(G)` on a graph `G` (blueprint `def:free-category`): the vertices as
objects, the paths as morphisms, concatenation as composition, and the empty paths as
identities. -/
def Graph.free (G : Graph) : SmallCategory where
  Obj := G.Vert
  Hom := Path G
  id := Path.nil
  comp := Path.comp
  id_comp f := Path.nil_comp f
  comp_id _ := rfl
  assoc h g f := Path.comp_assoc h g f

/-- The objects of the free category `Fr(G)` on a graph `G` are the vertices of `G`, by definition
(`def:free-category`; no blueprint node of its own). -/
theorem Graph.free_Obj (G : Graph) : G.free.Obj = G.Vert := rfl

/-- The morphisms `X → Y` of the free category `Fr(G)` on a graph `G` are the paths of `G` from
`X` to `Y`, by definition (`def:free-category`; no blueprint node of its own). -/
theorem Graph.free_Hom (G : Graph) (X Y : G.Vert) : G.free.Hom X Y = Path G X Y := rfl

/-- **Finite set** (blueprint `def:finite-set`), in the form in which finiteness is used here:
every family of natural numbers indexed by `V` has an upper bound. A finite set has this
property, the largest of finitely many natural numbers bounding them all. An infinite set does
not: by the axiom of choice it contains a copy of the natural numbers, and the family that
numbers the copy and is zero elsewhere has no bound. So `IsFinite V` holds exactly when `V` is
finite in the usual sense (`rem:finite-set`); the formalization does not prove this equivalence,
since only this form is used. -/
def IsFinite (V : Type) : Prop :=
  ∀ g : V → Nat, ∃ N : Nat, ∀ v : V, g v ≤ N

/-- **Finite graph** (blueprint `def:finite-graph`): the set of vertices of `G` is finite, and so
is its set of edges, all edges `e : a → b` taken together (`IsFinite`). Inside this declaration
the notion for sets is written `CategoryTheory.IsFinite`, since a bare `IsFinite` would name the
structure being declared. -/
structure Graph.IsFinite (G : Graph) : Prop where
  vert : CategoryTheory.IsFinite G.Vert
  edge : CategoryTheory.IsFinite (Σ a b : G.Vert, G.Edge a b)

end HomotopyHypothesis.CategoryTheory
