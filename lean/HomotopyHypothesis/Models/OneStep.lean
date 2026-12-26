import HomotopyHypothesis.Models.Complex

/-!
# The one-step presentation of an attachment

This file formalizes def:one-step-presentation, lem:one-step-presentation-cells and
lem:attachment-complex of the section "Relative cell complexes" (`sec:models-complexes`) of the
blueprint chapter on models.

Let `i : X → X'` be a morphism of models of a globular extension `E` that attaches cells `c_a` to
`X` along cell data `K`. Its one-step presentation (`IsAttachment.oneStep`) is the presentation
of `i` as a relative cell complex whose step `0` is `i`, with the cell data `K` and the cells
`c_a`; whose steps `n ≥ 1` are the identity of `X'`, with the empty cell data
(lem:attachment-empty); and whose cocone has the legs `i` and then `id_{X'}`. Its attached cells
are exactly the cells `c_a` (`IsAttachment.oneStep_cellOf`, `IsAttachment.exists_oneStep_cellOf`).
So an attachment is a relative cell complex (`IsAttachment.isRelCellComplex`,
lem:attachment-complex). The presentation is a definition, not only a step of that proof, so that
results about the cells of a presentation can be applied to an attachment; this is done in the
chapter on supports and in the chapter on relative cylinders.

## Background

Recall from `Models/Complex.lean`: a presentation `Q` of a morphism of models `i : X → X'` as a
relative cell complex (`RelCellComplex i`, def:rel-cell-complex) consists of a chain of models
`X = X^{(0)} → X^{(1)} → ⋯` (`Q.chain`) with steps `i_n`, cell data `K_n` on `X^{(n)}`
(`Q.cells n`) with cells `c_{n,a}` of `X^{(n+1)}` (`Q.newCell n a`) attached by `i_n`
(`Q.attach n`), and a colimit cocone (`Q.cocone`, `Q.isColimit`) with legs `λ_n : X^{(n)} → X'`
and `λ_0 = i` (`Q.leg_zero`). Its index set `Q.Idx` consists of the pairs `(n, a)`, and
`Q.cellOf (n, a)` is the attached cell `λ_{n+1}(c_{n,a})` of `X'` together with its dimension
(def:presentation-index). `i` is a relative cell complex (`IsRelCellComplex i`) when it has a
presentation.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The chain of the one-step presentation (blueprint def:one-step-presentation): for a morphism
of models `i : X → X'` of `E`, the chain `X → X' → X' → ⋯` of models whose step `0` is `i` and
whose steps `n ≥ 1` are the identity of `X'`. -/
def IsAttachment.oneStepChain {X X' : Mod E} (i : (modelCat E).Hom X X') :
    ChainFrom (modelCat E) X where
  next := fun _ => X'
  step := fun n => match n with
    | 0 => i
    | _ + 1 => (modelCat E).id X'

/-- The one-step presentation of an attachment (blueprint def:one-step-presentation): for a
morphism of models `i : X → X'` of `E` that attaches cells `c_a` to `X` along cell data `K`, the
presentation of `i` as a relative cell complex with the chain `oneStepChain i`; with the cell data
`K` and the cells `c_a` at step `0`, attached by `i`, and the empty cell data
(def:cell-data-empty-sum-cells), attached by the identity (lem:attachment-empty), at every step
`n ≥ 1`; and with the cocone whose legs are `i` at stage `0` and `id_{X'}` at every later stage.

The definition includes the proof that the cocone is a colimit (def:chain-colimit): its leg at
stage `1` is the identity, and the steps from stage `1` on are identities, so the legs are a colimit
cocone of the stages and steps by `lem:chain-colimit-eventually-iso` with `N = 1`, and the cocone
is a colimit by `lem:chain-colimit-unbundled`. -/
noncomputable def IsAttachment.oneStep {X X' : Mod E} {i : (modelCat E).Hom X X'}
    {K : CellData X.val} {cell : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K cell) : RelCellComplex i where
  chain := IsAttachment.oneStepChain i
  cells := fun n => match n with
    | 0 => K
    | _ + 1 => CellData.empty X'.val
  newCell := fun n => match n with
    | 0 => cell
    | _ + 1 => fun a => Empty.elim a
  attach := fun n => match n with
    | 0 => h
    | _ + 1 => isAttachment_id_empty X'
  cocone :=
    { leg := fun n => match n with
        | 0 => i
        | _ + 1 => (modelCat E).id X'
      leg_step := fun n => match n with
        | 0 => (modelCat E).id_comp i
        | _ + 1 => (modelCat E).id_comp _ }
  leg_zero := rfl
  isColimit := (isChainColimit_iff _).mpr (IsChainColimit.of_eventually_iso 1
    (fun n => match n with
      | 0 => (modelCat E).id_comp i
      | _ + 1 => (modelCat E).id_comp _)
    ((modelCat E).id X') ((modelCat E).id_comp _) ((modelCat E).id_comp _)
    (fun n hn => match n, hn with
      | 0, h => absurd h (Nat.not_succ_le_zero 0)
      | _ + 1, _ => ⟨(modelCat E).id X', (modelCat E).id_comp _⟩))

/-- The attached cells of the one-step presentation (blueprint lem:one-step-presentation-cells,
part (1)): for a morphism of models `i : X → X'` of `E` that attaches cells `c_a` to `X` along
cell data `K`, and every index `s` of its one-step presentation (def:presentation-index), there is
an index `a` of `K` with `cell(s) = (dim a, c_a)`. An index of step `0` is an index `a` of `K`;
the later steps have no index. -/
theorem IsAttachment.oneStep_cellOf {X X' : Mod E} {i : (modelCat E).Hom X X'}
    {K : CellData X.val} {cell : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K cell) (s : h.oneStep.Idx) :
    ∃ a : K.Index, h.oneStep.cellOf s = ⟨K.dim a, cell a⟩ :=
  match s with
  | ⟨0, a⟩ => ⟨a, rfl⟩
  | ⟨_ + 1, e⟩ => Empty.elim e

/-- The attached cells of the one-step presentation (blueprint lem:one-step-presentation-cells,
part (2)): for a morphism of models `i : X → X'` of `E` that attaches cells `c_a` to `X` along
cell data `K`, and every index `a` of `K`, there is an index `s` of the one-step presentation with
`cell(s) = (dim a, c_a)`, namely `s = (0, a)`. -/
theorem IsAttachment.exists_oneStep_cellOf {X X' : Mod E} {i : (modelCat E).Hom X X'}
    {K : CellData X.val} {cell : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K cell) (a : K.Index) :
    ∃ s : h.oneStep.Idx, h.oneStep.cellOf s = ⟨K.dim a, cell a⟩ :=
  ⟨⟨0, a⟩, rfl⟩

/-- An attachment is a relative cell complex (blueprint lem:attachment-complex): if a morphism of
models `i : X → X'` of `E` attaches cells `c_a` to `X` along cell data `K`, then `i` is a relative
cell complex, presented by its one-step presentation `h.oneStep` (def:one-step-presentation). -/
theorem IsAttachment.isRelCellComplex {X X' : Mod E} {i : (modelCat E).Hom X X'}
    {K : CellData X.val} {cell : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K cell) : IsRelCellComplex i :=
  ⟨h.oneStep⟩

end HomotopyHypothesis.Model
