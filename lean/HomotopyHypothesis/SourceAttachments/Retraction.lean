import HomotopyHypothesis.SourceAttachments.Attach
import HomotopyHypothesis.Coherator.IdentityCells

/-!
# The canonical retraction of an attachment along sources

This file formalizes the section "The canonical retraction" (`sec:sourceattach-retraction`) of the
blueprint chapter "Attaching cells along their sources" (`ch:sourceattach`). For composition
operations `O` on `E`, an attachment `i : X → X'` of cells `c_a` along sources `s_a` has the
canonical retraction `r = ⟨id_X, (1_{s_a})_a⟩ : X' → X` (`AttachesAlongSources.retraction`,
`def:canonical-retraction`), the morphism out of the attachment given by the identity of `X` and the
identity cells of the sources. It satisfies `r ∘ i = id_X`, `r(c_a) = 1_{s_a}` and
`r(tgt c_a) = s_a` (`retraction_comp`, `retraction_cell`, `retraction_tgt`,
`lem:canonical-retraction-target`). The formalization follows the blueprint.

## Background

Composition operations `O : CompositionOps E` (`Coherator/CompositionOps.lean`,
`def:composition-operations`) choose cells of `E` that compute composites, reversals and identity
cells in every model; `O.identity X y` is the identity cell `1_y` of a cell `y` of a model `X`
(`Coherator/IdentityCells.lean`, `def:ops-identity-cells`), an `(n+1)`-cell from `y` to `y`
(`lem:ops-identity-faces`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

section Retraction

variable {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : SourceData X.val}
  {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)}

/-- **The canonical retraction** (blueprint `def:canonical-retraction`). Let `O` be composition
operations on `E`, and let `i : X → X'` attach cells `c_a` to `X` along source data `K` with
sources `s_a`. The canonical retraction of `i` is the morphism of models
`r = ⟨id_X, (1_{s_a})_a⟩ : X' → X` out of the attachment (`AttachesAlongSources.lift`), given by
the identity of `X` and the identity cells `1_{s_a}` computed with `O`. -/
noncomputable def AttachesAlongSources.retraction (O : CompositionOps E)
    (h : AttachesAlongSources i K c) : (modelCat E).Hom X' X :=
  h.lift X ((modelCat E).id X) (fun a => O.identity X (K.source a))
    (fun a => (O.identity_src_tgt X (K.source a)).left)

/-- **The canonical retraction on the base** (blueprint `lem:canonical-retraction-target` (1)).
For composition operations `O` on `E` and `i : X → X'` attaching cells along source data:
`r ∘ i = id_X`. -/
theorem AttachesAlongSources.retraction_comp (O : CompositionOps E)
    (h : AttachesAlongSources i K c) : (modelCat E).comp (h.retraction O) i = (modelCat E).id X :=
  h.lift_comp X _ _ _

/-- **The canonical retraction on the attached cells** (blueprint
`lem:canonical-retraction-target` (2)). For composition operations `O` on `E` and `i : X → X'`
attaching cells `c_a` along source data with sources `s_a`: `r(c_a) = 1_{s_a}` for every `a`. -/
theorem AttachesAlongSources.retraction_cell (O : CompositionOps E)
    (h : AttachesAlongSources i K c) (a : K.Index) :
    (h.retraction O).app _ (c a) = O.identity X (K.source a) :=
  h.lift_cell X _ _ _ a

/-- **The canonical retraction on the targets of the attached cells** (blueprint
`lem:canonical-retraction-target` (3)). For composition operations `O` on `E` and `i : X → X'`
attaching cells `c_a` along source data with sources `s_a`: `r(tgt c_a) = s_a` for every `a`. -/
theorem AttachesAlongSources.retraction_tgt (O : CompositionOps E)
    (h : AttachesAlongSources i K c) (a : K.Index) :
    (h.retraction O).app _ (X'.val.tgt (c a)) = K.source a := by
  -- `r(tgt c_a) = tgt(r(c_a)) = tgt(1_{s_a}) = s_a`.
  refine Eq.trans (Presheaf.map_tgt (h.retraction O) (c a)) ?_
  refine Eq.trans (congrArg X.val.tgt (h.retraction_cell O a)) ?_
  exact (O.identity_src_tgt X (K.source a)).right

end Retraction

end HomotopyHypothesis.Model
