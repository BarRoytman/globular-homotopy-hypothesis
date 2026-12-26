import HomotopyHypothesis.Models.FormalCells
import HomotopyHypothesis.Models.Reflect

/-!
# Attachments exist

For a model `X` and cell data `K` on `X`, the reflection into models of the presheaf `X[K]` of
formal cells attaches the cells of `K` to `X`. This file formalizes def:attach-model and
thm:attachment-exists of the section "Attachments and boundary models exist"
(`sec:models-existence`, chapter/models/existence.tex) of the blueprint chapter on models. The
other files of that section are `Models/FormalCells.lean` and `Models/BoundaryExists.lean`. The
existence form `exists_attachment` of thm:attachment-exists is in `Models/Main.lean`.

Let `X` be a model of `E` and `K` cell data on `X`, with indices `a`, dimensions `dim a` and
boundary data `β_a`. The model `X ∪_K = L(X[K])` is the reflection into models of the presheaf
`X[K]` of formal cells of `Models/FormalCells.lean` (`attachModel`); the morphism of models
`i_K : X → X ∪_K` is the canonical morphism `X → X[K]` followed by the unit of the reflection
(`attachIncl`), and the attached cell of index `a` is the image `c_a` of the formal cell `ξ_a`
under the unit (`attachCell`). The morphism `i_K` attaches the cells `c_a` to `X` along `K`
(`isAttachment_attachIncl`):

* boundaries: `∂c_a` is the image of `β_a`, by `Presheaf.bdryOf_eq_of_restrictsTo`
  (lem:bdry-carries-cell), since the unit is natural and `ξ_a` restricts through the faces of its
  globe to its boundary datum (`formalCell_restrictsTo`, lem:formal-cell-restrict);
* universal property: for a model `Y`, a morphism of models `g : X → Y` and fillers `z_a` of the
  images `g(β_a)`, the factorization is the lift through the reflection (`IsReflection.lift`) of
  the morphism `formalCellDesc` out of `X[K]` (def:formal-cell-desc); a second factorization
  agrees with `formalCellDesc` after the unit, on `X` and on every `ξ_a`, so it is the same, by
  `formalCellPresheaf_hom_ext` and `IsReflection.lift_unique`.

So cells can be attached to every model of every globular extension, along any cell data, with
no hypothesis on `E`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The model obtained by attaching cells (blueprint def:attach-model). For a model `X` and cell
data `K` on `X`, the model `X ∪_K = L(X[K])`, the reflection into models of the presheaf `X[K]` of
formal cells (`formalCellPresheaf`). -/
noncomputable def attachModel (X : Mod E) (K : CellData X.val) : Mod E :=
  reflectModel E (formalCellPresheaf X.val K)

/-- The morphism of models `i_K : X → X ∪_K` (blueprint def:attach-model): the canonical
morphism `X → X[K]` followed by the unit of the reflection, so that `i_K(x)` is the image of the
class `[x]`. It attaches the cells of `K` to `X` (`isAttachment_attachIncl`). -/
noncomputable def attachIncl (X : Mod E) (K : CellData X.val) :
    (modelCat E).Hom X (attachModel X K) :=
  PresheafHom.comp (reflectUnit E (formalCellPresheaf X.val K)) (formalCellBase X.val K)

/-- The attached cell `c_a` of index `a` (blueprint def:attach-model): the image of the formal
cell `ξ_a` under the unit of the reflection, a cell of `X ∪_K` of dimension `dim a`. -/
noncomputable def attachCell (X : Mod E) (K : CellData X.val) (a : K.Index) :
    (attachModel X K).val.Cell (K.dim a) :=
  (reflectUnit E (formalCellPresheaf X.val K)).app _ (formalCell X.val K a)

/-- Cells can be attached to every model (blueprint thm:attachment-exists, first statement). For
a globular extension `E`, a model `X` of `E` and cell data `K` on `X`, the morphism of models
`i_K : X → X ∪_K` attaches the cells `c_a` to `X` along `K`: `∂c_a = i_K(β_a)`, and for every
model `Y`, every morphism of models `g : X → Y` and all cells `z_a` of `Y` of dimension `dim a`
with `∂z_a = g(β_a)` there is exactly one morphism of models `g' : X ∪_K → Y` with
`g' ∘ i_K = g` and `g'(c_a) = z_a` for every `a`. No hypothesis on `E`. -/
theorem isAttachment_attachIncl (X : Mod E) (K : CellData X.val) :
    IsAttachment (attachIncl X K) K (attachCell X K) := by
  have hrefl := isReflection_reflectUnit E (formalCellPresheaf X.val K)
  refine ⟨fun a => ?_, fun Y g z hz => ?_⟩
  · -- Condition (1): the boundary of an attached cell, by lem:bdry-carries-cell: the unit is
    -- natural and `ξ_a` restricts through the faces of its globe to its boundary datum.
    refine Presheaf.bdryOf_eq_of_restrictsTo (attachIncl X K) (K.dim a) (K.bdry a) _
      (fun b f x hx => ?_)
    refine Eq.trans
      ((reflectUnit E (formalCellPresheaf X.val K)).naturality f (formalCell X.val K a)).symm ?_
    exact congrArg ((reflectUnit E (formalCellPresheaf X.val K)).app b)
      (formalCell_restrictsTo X.val K a hx)
  · -- Condition (2): the factorization is the lift through the reflection of the morphism out
    -- of `X[K]` (existence); a second one agrees with that morphism after the unit, hence is the
    -- lift (uniqueness).
    refine ⟨hrefl.lift Y (formalCellDesc X.val K Y.val g z hz), ⟨?_, fun a => ?_⟩,
      fun g'' hg'' => ?_⟩
    · exact congrArg (fun t => PresheafHom.comp t (formalCellBase X.val K))
        (hrefl.lift_unit Y _)
    · exact Eq.trans
        (congrArg
          (fun t : PresheafHom (formalCellPresheaf X.val K) Y.val =>
            t.app _ (formalCell X.val K a))
          (hrefl.lift_unit Y _))
        (formalCellDesc_formalCell X.val K Y.val g z hz a)
    · refine hrefl.lift_unique Y _ g'' ?_
      refine formalCellPresheaf_hom_ext X.val K _ _
        (Eq.trans hg''.left (formalCellDesc_base X.val K Y.val g z hz).symm)
        (fun a => Eq.trans (hg''.right a) (formalCellDesc_formalCell X.val K Y.val g z hz a).symm)

end HomotopyHypothesis.Model
