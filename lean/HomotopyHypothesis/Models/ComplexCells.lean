import HomotopyHypothesis.Models.Complex
import HomotopyHypothesis.Globular.PresheafCell

/-!
# The boundary of an attached cell of a relative cell complex

This file formalizes lem:attached-cell-boundary, at the end of the section "Relative cell
complexes" (`sec:models-complexes`) of the blueprint chapter on models.

Let `Q` be a presentation of a morphism of models `i : X → Y` of a globular extension `E` as a
relative cell complex, with stages `X^{(n)}`, steps `i_n`, cell data `K_n` with boundary data
`β_{n,a}`, cells `c_{n,a}` attached at step `n`, and legs `λ_n : X^{(n)} → Y`. The boundary datum
of the attached cell `z_{(n,a)} = λ_{n+1}(c_{n,a})` is the image `λ_n(β_{n,a})` of the boundary
datum along which `c_{n,a}` was attached (`RelCellComplex.bdryOf_cellAt`). So when `z_{(n,a)}`
has positive dimension, its source and its target lie in stage `n` of `Q`
(`RelCellComplex.inStage_src_tgt`).

## Background

Recall from `Models/Complex.lean`: the index set `Q.Idx` of `Q` consists of the pairs
`s = (n, a)` of a step `n` and an index `a` of `K_n`, and the step of `s` is its first component
`s.1`; `Q.cellAt n a` is the attached cell `λ_{n+1}(c_{n,a})` of `Y`, and `Q.cellOf s` is the pair
`cell_Q(s) = (dim_n a, z_s)` of its dimension and the cell itself (def:presentation-index); and an
element `y` of `Y` lies in stage `n` (`Q.InStage n y`, def:in-stage) when it is `λ_n(x)` for an
element `x` of `X^{(n)}`. The equation `Q.cellOf s = ⟨m + 1, y⟩` says that `z_s` has dimension
`m + 1` and is the cell `y`. From `Globular/PresheafCell.lean`: `Y.val.bdryOf d y` is the boundary
datum `∂y` of a `d`-cell `y` (def:presheaf-bdry-of), and `Presheaf.Bdry.map g d β` is the image of
a boundary datum `β` under a morphism of presheaves `g` (def:presheaf-bdry-map).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X Y : Mod E} {i : (modelCat E).Hom X Y}

/-- The boundary of an attached cell (blueprint lem:attached-cell-boundary, part (1)): for a
presentation `Q` of a morphism of models `i : X → Y` of `E` as a relative cell complex and every
index `(n, a)` of `Q`, the boundary datum of the attached cell `λ_{n+1}(c_{n,a})` is
`λ_n(β_{n,a})`. Step `n` attaches `c_{n,a}` along `β_{n,a}`, so `∂c_{n,a} = i_n(β_{n,a})`; the
leg `λ_{n+1}` carries boundaries to boundaries (lem:presheaf-bdry-of-map), and
`λ_{n+1} ∘ i_n = λ_n` (lem:presheaf-bdry-map-comp). -/
theorem RelCellComplex.bdryOf_cellAt (Q : RelCellComplex i) (n : Nat) (a : (Q.cells n).Index) :
    Y.val.bdryOf _ (Q.cellAt n a)
      = Presheaf.Bdry.map (Q.cocone.leg n) _ ((Q.cells n).bdry a) := by
  refine Eq.trans (Presheaf.bdryOf_map (Q.cocone.leg (n + 1)) _ (Q.newCell n a)).symm ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (Q.cocone.leg (n + 1)) _)
    ((Q.attach n).bdry_cell a)) ?_
  refine Eq.trans (Presheaf.Bdry.map_comp (Q.cocone.leg (n + 1)) (Q.chain.step n) _ _).symm ?_
  exact congrArg (fun t => Presheaf.Bdry.map t _ ((Q.cells n).bdry a)) (Q.cocone.leg_step n)

/-- The source and the target of an attached cell lie in the stage of its step (blueprint
lem:attached-cell-boundary, part (2)): for a presentation `Q` of a morphism of models
`i : X → Y` of `E` as a relative cell complex, every index `s` of `Q`, every `m ≥ 0` and every
`(m + 1)`-cell `y` of `Y` with `cell_Q(s) = (m + 1, y)`, the source and the target of `y` lie in
stage `s.1` of `Q`, the step of `s` (def:in-stage). By part (1) the boundary datum of `y`, the
pair of its source and its target, is the image under `λ_{s.1}` of a boundary datum of
`X^{(s.1)}`. -/
theorem RelCellComplex.inStage_src_tgt (Q : RelCellComplex i) (s : Q.Idx) (m : Nat)
    (y : Y.val.Cell (m + 1)) (h : Q.cellOf s = ⟨m + 1, y⟩) :
    Q.InStage s.1 (Y.val.src y) ∧ Q.InStage s.1 (Y.val.tgt y) :=
  Exists.elim (Presheaf.exists_src_tgt_of_bdryOf_eq (Q.cocone.leg s.1) _ (Q.cellAt s.1 s.2)
    ((Q.cells s.1).bdry s.2) (Q.bdryOf_cellAt s.1 s.2) m y h).left (fun s' hs' =>
  Exists.elim (Presheaf.exists_src_tgt_of_bdryOf_eq (Q.cocone.leg s.1) _ (Q.cellAt s.1 s.2)
    ((Q.cells s.1).bdry s.2) (Q.bdryOf_cellAt s.1 s.2) m y h).right (fun t' ht' =>
    ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩))

end HomotopyHypothesis.Model
