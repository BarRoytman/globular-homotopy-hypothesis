import HomotopyHypothesis.Cellular.Generators
import HomotopyHypothesis.Models.Complex
import HomotopyHypothesis.Restriction.FreeModel

/-!
# Restricting complexes, attachments and free units

This file formalizes the definitions of the blueprint section "Restricting complexes"
(`sec:restricting-complexes`): dependencies of the cells of a presentation
(`def:cell-dependencies`), the generated indices of a morphism of models (`def:generated-indices`),
the three index sets with their cells and stage clauses (`def:restriction-index`,
`def:attachment-index`, `def:free-index`), and the three properties of a morphism with a generator
system (`def:restricts-complexes`, `def:restricts-attachments`, `def:free-units-complexes`).

Let `G : C → D` be a morphism of globular extensions with a generator system `Γ`: generators `g`
with arities `a_g`, objects of `C`, numbers `d_g`, and `(d_g + 1)`-cells `φ_g` of `D` at `G(a_g)`
(`def:generator-system`). For a model `Y` of `D` and `w ∈ Y(G(a_g))`, the generated cell of `g` at
`w` is the `(d_g + 1)`-cell `φ_g^* w` of `Y`, read as a cell of `G^*Y`. The three properties say
that restriction along `G` carries a cell structure on models of `D` to a relative cell complex of
models of `C` whose cells are named.
* `G` restricts relative cell complexes with `Γ` (`RestrictsComplexes`) if for every presentation
  `Q` of a morphism of models `i : X → Y` of `D` and all dependencies for `Q` through `G`
  (`RelCellComplex.Deps`), `G^*i` has a presentation attaching exactly the cells of the restriction
  index set `R_Γ(Q)` (`restrictIdx`, `restrictIdxCell`), with the stage clauses `restrictIdxStage`:
  the attached cells of `Q`, read in `G^*Y`, a cell with a dependency at a step whose source stage
  contains the image of the dependency, and the generated cells `φ_g^* w` for the generated indices
  `(g, w)` of `i`, at a step whose source stage contains `w`.
* `G` restricts attachments with `Γ` (`RestrictsAttachments`) if for every attachment `i : X → X''`
  of cells `c_a` along cell data `L` the same holds with the index set `R_Γ(i, L)` of the indices of
  `L` and the generated indices of `i` (`attachIdx`, `attachIdxCell`), and a stage clause for the
  generated cells only (`attachIdxStage`).
* The units of free models along `G` are relative cell complexes with `Γ` (`FreeUnitsComplexes`) if
  every morphism of models `η : X → G^*Z` exhibiting `Z` as a free model of `D` on a model `X` of
  `C` along `G` has a presentation attaching exactly the generated cells `φ_g^* w`, one for each
  pair `(g, w)` with `w ∈ Z(G(a_g))` (`freeIdx`, `freeIdxCell`), at a step whose source stage
  contains `w` (`freeIdxStage`).

In the code the attachment is written `j` and its cell data `z`, where the blueprint writes `i` and
`L`.

One filling step has all three properties with the generator system of its filler data
(`thm:restriction-filling`, in `StepComplex.lean`); restriction of attachments gives restriction of
relative cell complexes (`lem:restricts-complexes-of-attachments`, same file); restriction of
relative cell complexes composes (`thm:restriction-compose`, in `Compose.lean`) and therefore holds
along finite towers (`thm:restriction-finite-tower`, in `FiniteTower.lean`).

## Background

A cell `y` of a presheaf `Y` on `D` is read as a cell of `G^*Y` (`Y.cellToRestrict G y`,
`def:cell-to-restrict`, in `Globular/RestrictCell.lean`). From `Models/Complex.lean`: the index set
`Q.Idx` of a presentation and the attached cell `Q.cellOf a` of an index, read in the target, with
its dimension (`def:presentation-index`); the proposition `Q.InStage n y` that an element `y` of the
target lies in stage `n`, that is, is the image of an element of stage `n` under the leg `λ_n`
(`def:in-stage`); and `Q.AttachesExactly cell stage` (`def:attaches-exactly`): a bijection from
`Q.Idx` onto the index set of the family `cell` carries each attached cell to the cell of its image
index, the step of attachment satisfying the stage clause `stage`. Free models along `G` are
`IsFreeModel` (`def:free-model`, in `Restriction/FreeModel.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension}

/-- **Dependencies of the cells of a presentation** (blueprint `def:cell-dependencies`). For a
morphism of globular extensions `G : C → D` and a presentation `Q` of a morphism of models
`i : X → Y` of `D`, with stages `Q_n`, dependencies assign to every index `(n, a)` of `Q` either
nothing or a pair `(b, x)` of an object `b` of `C` and an element `x ∈ Q_n(G(b))` of the stage to
which the cell of `(n, a)` is attached. -/
def RelCellComplex.Deps (G : GlobularFunctor C D) {X Y : Mod D} {i : (modelCat D).Hom X Y}
    (Q : RelCellComplex i) : Type :=
  (a : Q.Idx) → Option (Σ b : C.cat.Obj, (Q.chain.obj a.1).val.obj (G.obj b))

section Indexing

variable {G : GlobularFunctor C D} (Γ : GenSystem G) {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- **The generated indices of a morphism of models** `N_Γ(j)` (blueprint `def:generated-indices`):
for a morphism of models `j : X → Y` of `D`, the pairs `(g, w)` of a generator `g` of `Γ` and an
element `w ∈ Y(G(a_g))` that is not `j(x)` for any `x ∈ X(G(a_g))`. It is an abbreviation, so that
its elements can be matched as pairs in the definitions below. -/
abbrev genIdx (j : (modelCat D).Hom X Y) : Type :=
  Σ g : Γ.Gen, {w : Y.val.obj (G.obj (Γ.arity g)) // ¬ ∃ x, j.app _ x = w}

/-- **The restriction index set of a presentation** `R_Γ(Q) = A_Q ⊔ N_Γ(i)` (blueprint
`def:restriction-index` (1)): for a presentation `Q` of `i : X → Y`, the disjoint union of the index
set `A_Q` of `Q` and the set `N_Γ(i)` of generated indices of `i`. -/
def restrictIdx (Q : RelCellComplex i) : Type :=
  Sum Q.Idx (genIdx Γ i)

/-- **The cell of an index of the restriction index set**, a cell of `G^*Y` with its dimension
(blueprint `def:restriction-index` (2)): the attached cell of an index of `Q`, read in `G^*Y`, and
the generated cell `φ_g^* w`, of dimension `d_g + 1`, for a generated index `(g, w)`. -/
def restrictIdxCell (Q : RelCellComplex i) :
    restrictIdx Γ Q → Σ k : Nat, (restrictModel G Y).val.Cell k
  | Sum.inl a => ⟨(Q.cellOf a).1, Y.val.cellToRestrict G (Q.cellOf a).2⟩
  | Sum.inr ⟨g, w⟩ => ⟨Γ.pairDim g + 1, Y.val.cellToRestrict G (Y.val.restrict (Γ.fill g) w.val)⟩

/-- **The stage clauses of the restriction index set** (blueprint `def:restriction-index` (3)), for
dependencies `δ` for `Q` through `G` (`dep`) and a presentation `Q'` of `G^*i`. The clause of an
index `(n, a)` of `Q` at `m` says: if `δ(n, a) = (b, x)`, then `λ^Q_n(x) ∈ (G^*Y)(b)` lies in stage
`m` of `Q'`; it holds for every `m` if `(n, a)` has no dependency. The clause of a generated index
`(g, w)` at `m` says that `w ∈ (G^*Y)(a_g)` lies in stage `m` of `Q'`. -/
def restrictIdxStage (Q : RelCellComplex i) (dep : Q.Deps G)
    (Q' : RelCellComplex (restrictModelHom G i)) : restrictIdx Γ Q → Nat → Prop
  | Sum.inl a, n => ∀ δ, dep a = some δ → Q'.InStage n ((Q.cocone.leg a.1).app _ δ.2)
  | Sum.inr ⟨_, w⟩, n => Q'.InStage n w.val

/-- **The index set of the restriction of an attachment** `R_Γ(j, L)` (blueprint
`def:attachment-index` (1)): for a morphism of models `j : X → X''` and cell data `L` on `X`, the
disjoint union of the index set of `L` and the set of generated indices of `j`. -/
def attachIdx {X'' : Mod D} (j : (modelCat D).Hom X X'') (z : CellData X.val) : Type :=
  Sum z.Index (genIdx Γ j)

/-- **The cell of an index of `R_Γ(j, L)`**, a cell of `G^*X''` with its dimension (blueprint
`def:attachment-index` (2)): the cell `c_a` read in `G^*X''`, of dimension `dim a`, for an index `a`
of `L`, and the generated cell `φ_g^* w`, of dimension `d_g + 1`, for `(g, w)`. -/
def attachIdxCell {X'' : Mod D} (j : (modelCat D).Hom X X'') (z : CellData X.val)
    (c : (a : z.Index) → X''.val.Cell (z.dim a)) :
    attachIdx Γ j z → Σ k : Nat, (restrictModel G X'').val.Cell k
  | Sum.inl a => ⟨z.dim a, X''.val.cellToRestrict G (c a)⟩
  | Sum.inr ⟨g, w⟩ =>
    ⟨Γ.pairDim g + 1, X''.val.cellToRestrict G (X''.val.restrict (Γ.fill g) w.val)⟩

/-- **The stage clauses of `R_Γ(j, L)`** (blueprint `def:attachment-index` (3)), for a presentation
`Q` of `G^*j`: the clause of an index of `L` holds for every `m`, and that of a generated index
`(g, w)` at `m` says that `w ∈ (G^*X'')(a_g)` lies in stage `m` of `Q`. -/
def attachIdxStage {X'' : Mod D} (j : (modelCat D).Hom X X'') (z : CellData X.val)
    (Q : RelCellComplex (restrictModelHom G j)) : attachIdx Γ j z → Nat → Prop
  | Sum.inl _, _ => True
  | Sum.inr ⟨_, w⟩, n => Q.InStage n w.val

/-- **The index set of a free model** `E_Γ(Z)` (blueprint `def:free-index` (1)): for a model `Z` of
`D`, all pairs `(g, w)` of a generator `g` of `Γ` and an element `w ∈ Z(G(a_g))`. -/
def freeIdx (Z : Mod D) : Type := Σ g : Γ.Gen, Z.val.obj (G.obj (Γ.arity g))

/-- **The cell of an index of `E_Γ(Z)`** (blueprint `def:free-index` (2)): the generated cell
`φ_g^* w` of `G^*Z`, of dimension `d_g + 1`, for the pair `(g, w)`. -/
def freeIdxCell (Z : Mod D) (s : freeIdx Γ Z) : Σ k : Nat, (restrictModel G Z).val.Cell k :=
  ⟨Γ.pairDim s.1 + 1, Z.val.cellToRestrict G (Z.val.restrict (Γ.fill s.1) s.2)⟩

/-- **The stage clauses of `E_Γ(Z)`** (blueprint `def:free-index` (3)), for a presentation `Q` of a
morphism of models `η : X₀ → G^*Z` of `C`: the clause of `(g, w)` at `m` says that `w ∈ (G^*Z)(a_g)`
lies in stage `m` of `Q`. -/
def freeIdxStage {X₀ : Mod C} {Z : Mod D} {η : (modelCat C).Hom X₀ (restrictModel G Z)}
    (Q : RelCellComplex η) (s : freeIdx Γ Z) (n : Nat) : Prop :=
  Q.InStage n s.2

end Indexing

/-- **Restriction of relative cell complexes** (blueprint `def:restricts-complexes`). The morphism
`G` restricts relative cell complexes with `Γ` if for all models `X`, `Y` of `D`, every morphism of
models `i : X → Y`, every presentation `Q` of `i` as a relative cell complex and all dependencies
`δ` for `Q` through `G`, the restriction `G^*i` has a presentation `Q'` as a relative cell complex
of models of `C` that attaches exactly the cells of the indices in `R_Γ(Q)`, with the stage clauses
for `δ` and `Q'` (`def:restriction-index`, `def:attaches-exactly`). -/
def RestrictsComplexes {G : GlobularFunctor C D} (Γ : GenSystem G) : Prop :=
  ∀ (X Y : Mod D) (i : (modelCat D).Hom X Y) (Q : RelCellComplex i) (dep : Q.Deps G),
    ∃ Q' : RelCellComplex (restrictModelHom G i),
      Q'.AttachesExactly (restrictIdxCell Γ Q) (restrictIdxStage Γ Q dep Q')

/-- **Restriction of attachments** (blueprint `def:restricts-attachments`). The morphism `G`
restricts attachments with `Γ` if for all models `X`, `X''` of `D`, every morphism of models
`j : X → X''`, all cell data `L` on `X` and all cells `c_a` of `X''` of dimension `dim a` such that
`j` attaches the cells `c_a` to `X` along `L` (`def:is-attachment`), the restriction `G^*j` has a
presentation `Q` as a relative cell complex of models of `C` that attaches exactly the cells of the
indices in `R_Γ(j, L)`, with their stage clauses for `Q` (`def:attachment-index`,
`def:attaches-exactly`). -/
def RestrictsAttachments {G : GlobularFunctor C D} (Γ : GenSystem G) : Prop :=
  ∀ (X X'' : Mod D) (j : (modelCat D).Hom X X'') (z : CellData X.val)
    (c : (a : z.Index) → X''.val.Cell (z.dim a)), IsAttachment j z c →
      ∃ Q : RelCellComplex (restrictModelHom G j),
        Q.AttachesExactly (attachIdxCell Γ j z c) (attachIdxStage Γ j z Q)

/-- **Units of free models that are relative cell complexes** (blueprint
`def:free-units-complexes`). The units of free models along `G` are relative cell complexes with `Γ`
if for every model `X` of `C`, every model `Z` of `D` and every morphism of models `η : X → G^*Z`
that exhibits `Z` as a free model of `D` on `X` along `G` (`def:free-model`), `η` has a presentation
`Q` as a relative cell complex of models of `C` that attaches exactly the cells of the indices in
`E_Γ(Z)`, with their stage clauses for `Q` (`def:free-index`, `def:attaches-exactly`). -/
def FreeUnitsComplexes {G : GlobularFunctor C D} (Γ : GenSystem G) : Prop :=
  ∀ (X : Mod C) (Z : Mod D) (η : (modelCat C).Hom X (restrictModel G Z)), IsFreeModel G η →
    ∃ Q : RelCellComplex η, Q.AttachesExactly (freeIdxCell Γ Z) (freeIdxStage Γ Q)

end HomotopyHypothesis.Model
