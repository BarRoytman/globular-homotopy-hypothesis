import HomotopyHypothesis.Prerequisites.ChainOfSteps
import HomotopyHypothesis.Models.Complex

/-!
# Enlargements of a presentation, and the trivial presentation of an identity

This file formalizes def:presentation-enlargement and def:trivial-presentation of the section
"Composites of relative cell complexes" (`sec:models-flatten`, chapter/models/flatten.tex) of the
blueprint chapter on models.

Let `P` be a presentation of a morphism of models `f : X → Z` (def:rel-cell-complex), with
stages `P_n`, steps `x_n : P_n → P_{n+1}` attaching the cells `c_{n,a}` along the cell data
`K_n`, and legs `λ_n : P_n → Z`. An enlargement of `P` along a morphism of models
`g : Z → Z'` (`P.Enlargement g`) is a presentation of `g ∘ f` whose stages receive those of
`P` and which attaches, at each step, the cells of `P` together with new cells:
* a chain `X = P'_0 → P'_1 → ⋯` with steps `x'_n` and comparison morphisms
  `h_n : P_n → P'_n`, with `h_0 = id_X` and `h_{n+1} ∘ x_n = x'_n ∘ h_n`;
* new cell data `N_n` on `P'_n`, with cells `d_{n,b}` of `P'_{n+1}`, such that `x'_n`
  attaches the sum `h_n(K_n) ⊔ N_n` with the cells `h_{n+1}(c_{n,a})` and `d_{n,b}`;
* a colimit cocone `λ'` at `Z'` with `λ'_0 = g ∘ f` and `λ'_n ∘ h_n = g ∘ λ_n` for every `n`.

Reading the cell data of each step as one family gives the presentation of `g ∘ f`
(`RelCellComplex.Enlargement.toComplex`). The cell data of a step are a sum by construction
(`CellData.sum`, def:cell-data-operations), so the old cells keep the dimensions they have in
`P` by definition, and no cell is ever transported along an equation of dimensions
(rem:presentation-enlargement).

The trivial presentation of `id_X` (`trivialComplex`) is the constant chain at `X`
(`ChainFrom.const`, def:const-chain) attaching no cells; the flattening of a chain of
presentations starts from it (`Models/Flatten.lean`).

The composites of relative cell complexes are built from enlargements in three ways: the
union of a sequence of enlargements (`Models/EnlargementUnion.lean`,
`Models/EnlargementUnionAttach.lean`, `Models/EnlargementUnionColimit.lean`), the insertion of an
attachment made at the target of a presentation (`Models/EnlargementInsert.lean`,
`Models/EnlargementInsertCocone.lean`), and the schedule of the cells of such an attachment on
the stages (`Models/EnlargementSchedule.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- Enlargements of a presentation (blueprint def:presentation-enlargement, parts (1)-(3)). For a
presentation `P` of `f : X → Z`, with stages `P_n`, steps `x_n`, cells `c_{n,a}` attached along
`K_n`, and legs `λ_n`, and a morphism of models `g : Z → Z'`, an enlargement of `P` along `g`
consists of: a chain `X = P'_0 → P'_1 → ⋯` with steps `x'_n` (`chain`); comparison morphisms
`h_n : P_n → P'_n` (`hom`) with `h_0 = id_X` (`hom_zero`) and `h_{n+1} ∘ x_n = x'_n ∘ h_n`
(`hom_step`); new cell data `N_n` on `P'_n` (`new`) with cells `d_{n,b}` of `P'_{n+1}`
(`newCell`), such that `x'_n` attaches the sum `h_n(K_n) ⊔ N_n` with the cells `h_{n+1}(c_{n,a})`
and `d_{n,b}` (`attach`); and a colimit cocone `λ'` with vertex `Z'` (`cocone`, `isColimit`) with
`λ'_0 = g ∘ f` (`leg_zero`) and `λ'_n ∘ h_n = g ∘ λ_n` for every `n` (`leg_hom`). -/
structure RelCellComplex.Enlargement {X Z : Mod E} {f : (modelCat E).Hom X Z}
    (P : RelCellComplex f) {Z' : Mod E} (g : (modelCat E).Hom Z Z') : Type 1 where
  chain : ChainFrom (modelCat E) X
  hom : (n : Nat) → (modelCat E).Hom (P.chain.obj n) (chain.obj n)
  hom_zero : hom 0 = (modelCat E).id X
  hom_step : ∀ n : Nat,
    (modelCat E).comp (hom (n + 1)) (P.chain.step n) = (modelCat E).comp (chain.step n) (hom n)
  new : (n : Nat) → CellData (chain.obj n).val
  newCell : (n : Nat) → (a : (new n).Index) → (chain.next n).val.Cell ((new n).dim a)
  attach : ∀ n : Nat, IsAttachment (chain.step n) (((P.cells n).map (hom n)).sum (new n))
    (CellData.sumCell (fun b => (hom (n + 1)).app _ (P.newCell n b)) (newCell n))
  cocone : chain.CoconeAt Z'
  leg_zero : cocone.leg 0 = (modelCat E).comp g f
  isColimit : cocone.IsColimit
  leg_hom : ∀ n : Nat,
    (modelCat E).comp (cocone.leg n) (hom n) = (modelCat E).comp g (P.cocone.leg n)

/-- The presentation of `g ∘ f` given by an enlargement of `P` along `g` (blueprint
def:presentation-enlargement): the chain and the cocone of the enlargement, its step `n`
attaching the old cells `h_{n+1}(c_{n,a})` and the new cells `d_{n,b}` along the sum
`h_n(K_n) ⊔ N_n`. -/
def RelCellComplex.Enlargement.toComplex {X Z : Mod E} {f : (modelCat E).Hom X Z}
    {P : RelCellComplex f} {Z' : Mod E} {g : (modelCat E).Hom Z Z'} (D : P.Enlargement g) :
    RelCellComplex ((modelCat E).comp g f) where
  chain := D.chain
  cells n := ((P.cells n).map (D.hom n)).sum (D.new n)
  newCell n := CellData.sumCell (fun b => (D.hom (n + 1)).app _ (P.newCell n b)) (D.newCell n)
  attach := D.attach
  cocone := D.cocone
  leg_zero := D.leg_zero
  isColimit := D.isColimit

/-- An enlargement of `P` along `g'` is an enlargement along every `g` with `g' = g` (blueprint
def:presentation-enlargement, last sentence): the same data, with the two equations that involve
`g'` composed with `g' = g`. A transport along an equation between morphisms, invisible on paper
like the transports of rem:transport. -/
def RelCellComplex.Enlargement.ofEq {X Z : Mod E} {f : (modelCat E).Hom X Z}
    {P : RelCellComplex f} {Z' : Mod E} {g g' : (modelCat E).Hom Z Z'} (D : P.Enlargement g')
    (h : g' = g) : P.Enlargement g where
  chain := D.chain
  hom := D.hom
  hom_zero := D.hom_zero
  hom_step := D.hom_step
  new := D.new
  newCell := D.newCell
  attach := D.attach
  cocone := D.cocone
  leg_zero := Eq.trans D.leg_zero (congrArg (fun t => (modelCat E).comp t f) h)
  isColimit := D.isColimit
  leg_hom n := Eq.trans (D.leg_hom n) (congrArg (fun t => (modelCat E).comp t (P.cocone.leg n)) h)

/-- The trivial presentation of the identity of a model `X` (blueprint def:trivial-presentation):
the constant chain `X → X → ⋯` of identities (`ChainFrom.const`, def:const-chain), attaching no
cells at any step (the identity attaches the empty cell data, `isAttachment_id_empty`,
lem:attachment-empty), with the cocone of identities, which is a colimit
(`ChainFrom.constCocone_isColimit`, lem:const-chain-colimit). -/
def trivialComplex (X : Mod E) : RelCellComplex ((modelCat E).id X) where
  chain := ChainFrom.const X
  cells n := CellData.empty ((ChainFrom.const X).obj n).val
  newCell _ a := Empty.elim a
  attach n := by
    cases n with
    | zero => exact isAttachment_id_empty X
    | succ k => exact isAttachment_id_empty X
  cocone := ChainFrom.constCocone X
  leg_zero := rfl
  isColimit := ChainFrom.constCocone_isColimit X

end HomotopyHypothesis.Model
