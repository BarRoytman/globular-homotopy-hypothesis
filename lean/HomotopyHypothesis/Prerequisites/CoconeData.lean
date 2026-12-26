import HomotopyHypothesis.Prerequisites.PresheafLimit

/-!
# Cocone data

This file formalizes the section "Cocone data" (`sec:cocone-data`) of the Prerequisites chapter:
cocone data in a small category (blueprint `def:cocone-data`, `CoconeData`), finite cocone data
(`def:finite-cocone-data`), the presheaves that send cocone data to limits
(`def:sends-cocone-data-to-limits`), families over cocone data and their images
(`def:cocone-data-family`), and the amalgamation of such a family (`def:cocone-data-fill`,
`lem:cocone-data-fill`).

Fix a small category `C`. Cocone data `Φ` in `C` consist of a set `I` and, for every `i ∈ I`, a
graph `G_i`, a diagram `D_i : Fr(G_i) → C`, and a cocone `c_i` under `D_i`, with vertex `|c_i|`
and legs `c_i(v)`. A presheaf `X` on `C` sends `Φ` to limits (`Presheaf.SendsAllToLimits`) when
it sends every `c_i` to a limit of sets (`Presheaf.SendsToLimit`): every compatible family over
`D_i` in `X` is the family of restrictions along the legs of `c_i` of exactly one element of
`X(|c_i|)`. A family over `Φ` in `X` is an index `i` with a compatible family over `D_i` in `X`,
which is what this condition asks to amalgamate. A morphism of presheaves carries it to a family
in its target, entry by entry (`CoconeData.Family.map`). When `X` sends `c_i` to a limit, a
family `(i, s)` has exactly one amalgamation at `c_i`, `CoconeData.Family.fill`; `fill_leg` and
`eq_fill` are the two halves of the condition there.

Two choices depart from the case of models (`rem:cocone-data-cocones`, `rem:cocone-data`). The
cocones need not be colimits: the proofs use that each `c_i` is a cocone (the uniqueness half of
`Presheaf.SendsToLimit` needs the cocone equations), never that it is a colimit. The graphs need
not be finite: finiteness (`CoconeData.IsFinite`) is a hypothesis of exactly the results that
rely on it (`thm:chain-colimit-sends-to-limits`, `thm:refl-sends-to-limits`,
`thm:cocone-data-reflection`), so that the step of the small object argument for orthogonality, the
extension of a morphism over a step and the notion of reflection are stated without it. The diagrams
are indexed by free categories on graphs because over a free category a family compatible along the
edges is compatible (`Presheaf.isCompatible_of_edge`, `lem:compatible-of-edges`).

For finite cocone data `Φ`, every presheaf on `C` has a reflection into the presheaves sending
`Φ` to limits (`CoconeData.exists_reflection`, `Prerequisites/Reflect.lean`). For a globular
extension `E`, the models of `E` are the presheaves sending particular finite cocone data to
limits: the chosen colimit cocones of the table diagrams, indexed by the tables, whose diagrams
are indexed by the free categories on the zigzag graphs (`tableCoconeData`,
`isModel_iff_sendsAllToLimits`, `Models/Model.lean`).

## Background

Recall from `Prerequisites/Free.lean` that a graph `G` has a set of vertices and, between any two
vertices, a set of edges; that its free category `Fr(G)` has the vertices as objects and the
paths as morphisms; and that `G` is finite (`Graph.IsFinite`) when it has finitely many vertices
and finitely many edges. Recall from `Prerequisites/PresheafLimit.lean` that a presheaf `X` sends
a cocone `c` under `D` to a limit (`Presheaf.SendsToLimit`, `def:sends-to-limit`) when every
compatible family over `D` in `X` is the family of restrictions along the legs of `c` of exactly
one element of `X(|c|)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Cocone data** in a small category `C` (blueprint `def:cocone-data`): a set of indices and,
for every index `i`, a graph `G_i`, a diagram `D_i : Fr(G_i) → C` indexed by the free category on
`G_i`, and a cocone `c_i` under `D_i`. The cocones need not be colimits, and the graphs need not
be finite (`CoconeData.IsFinite` says when they are). -/
structure CoconeData (C : SmallCategory) : Type 1 where
  Index : Type
  graph : Index → Graph
  diagram : (i : Index) → Functor (graph i).free C
  cocone : (i : Index) → Cocone (diagram i)

/-- **Finite cocone data** (blueprint `def:finite-cocone-data`): every graph `G_i` of `Φ` is
finite (`Graph.IsFinite`, `Prerequisites/Free.lean`), that is, has finitely many vertices and
finitely many edges. The set of indices may be infinite. -/
def CoconeData.IsFinite {C : SmallCategory} (Φ : CoconeData C) : Prop :=
  ∀ i : Φ.Index, (Φ.graph i).IsFinite

/-- **Sending cocone data to limits** (blueprint `def:sends-cocone-data-to-limits`): the presheaf
`X` sends every cocone `c_i` of `Φ` to a limit of sets (`Presheaf.SendsToLimit`, the same
condition for one cocone), that is, every compatible family over `D_i` in `X` is the family of
restrictions along the legs of `c_i` of exactly one element of `X(|c_i|)`. -/
def Presheaf.SendsAllToLimits {C : SmallCategory} (X : Presheaf C) (Φ : CoconeData C) :
    Prop :=
  ∀ i : Φ.Index, X.SendsToLimit (Φ.cocone i)

/-- The definition of `Presheaf.SendsAllToLimits`, unfolded (`def:sends-cocone-data-to-limits`;
no blueprint node of its own). -/
theorem Presheaf.sendsAllToLimits_def {C : SmallCategory} (X : Presheaf C)
    (Φ : CoconeData C) :
    X.SendsAllToLimits Φ ↔ ∀ i : Φ.Index, X.SendsToLimit (Φ.cocone i) := Iff.rfl

/-- **Family over cocone data** (blueprint `def:cocone-data-family`): a pair `(i, s)` of an index
`i` and a compatible family `s` over the diagram `D_i` in `X`, with entries `s_v ∈ X(D_i(v))`
for the vertices `v` of `G_i`. It is what sending `c_i` to a limit asks to amalgamate. For the
cocone data of a globular extension (`tableCoconeData`, `Models/Model.lean`) it is a table with a
compatible family over the table's diagram. -/
structure CoconeData.Family {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) :
    Type where
  index : Φ.Index
  family : (j : (Φ.graph index).Vert) → X.obj ((Φ.diagram index).obj j)
  compatible : X.IsCompatible (Φ.diagram index) family

variable {C : SmallCategory} {Φ : CoconeData C}

/-- **The image of a family over cocone data** (blueprint `def:cocone-data-family`): a morphism of
presheaves `β : X → Y` carries a family `(i, s)` in `X` over `Φ` to the family `(i, β(s))` in `Y`;
compatibility of `β(s)` is the naturality of `β`. -/
def CoconeData.Family.map {X Y : Presheaf C} (β : PresheafHom X Y) (p : Φ.Family X) :
    Φ.Family Y where
  index := p.index
  family j := β.app _ (p.family j)
  compatible f := Eq.trans (β.naturality _ _).symm (congrArg (β.app _) (p.compatible f))

/-- The image of a family, entry by entry, by definition (`def:cocone-data-family`; no blueprint
node of its own). -/
theorem CoconeData.Family.map_family {X Y : Presheaf C} (β : PresheafHom X Y)
    (p : Φ.Family X) (j : (Φ.graph p.index).Vert) :
    (p.map β).family j = β.app _ (p.family j) := rfl

/-- **Amalgamation of a family over cocone data** (blueprint `def:cocone-data-fill`): for a family
`p = (i, s)` over `Φ` in a presheaf `Y` that sends the cocone `c_i` to a limit, the element of
`Y(|c_i|)` whose restrictions along the legs of `c_i` are `s` (`Presheaf.SendsToLimit.amalgam`).
Only the cocone `c_i` is required to be sent to a limit, since only it is used; a presheaf sending
`Φ` to limits sends every cocone of `Φ` to a limit. -/
noncomputable def CoconeData.Family.fill {Y : Presheaf C} (p : Φ.Family Y)
    (hY : Y.SendsToLimit (Φ.cocone p.index)) : Y.obj (Φ.cocone p.index).pt :=
  hY.amalgam p.family p.compatible

/-- **The amalgamation restricts to the family** (blueprint `lem:cocone-data-fill`, part 1): for
`Y` sending `c_i` to a limit, the amalgamation of `p = (i, s)` restricts along the leg `c_i(v)` to
`s_v`, for every vertex `v` of `G_i`. -/
theorem CoconeData.Family.fill_leg {Y : Presheaf C} (p : Φ.Family Y)
    (hY : Y.SendsToLimit (Φ.cocone p.index)) (j : (Φ.graph p.index).Vert) :
    Y.restrict ((Φ.cocone p.index).leg j) (p.fill hY) = p.family j :=
  hY.amalgam_leg p.family p.compatible j

/-- **The amalgamation is unique** (blueprint `lem:cocone-data-fill`, part 2): for `Y` sending
`c_i` to a limit, every element of `Y(|c_i|)` restricting along the legs of `c_i` to the family is
the amalgamation. It is the uniqueness half of the condition at `c_i`,
`Presheaf.SendsToLimit.ext`. -/
theorem CoconeData.Family.eq_fill {Y : Presheaf C} (p : Φ.Family Y)
    (hY : Y.SendsToLimit (Φ.cocone p.index)) (y : Y.obj (Φ.cocone p.index).pt)
    (h : ∀ j : (Φ.graph p.index).Vert,
      Y.restrict ((Φ.cocone p.index).leg j) y = p.family j) :
    y = p.fill hY :=
  hY.ext y (p.fill hY) (fun j => Eq.trans (h j) (p.fill_leg hY j).symm)

end HomotopyHypothesis.CategoryTheory
