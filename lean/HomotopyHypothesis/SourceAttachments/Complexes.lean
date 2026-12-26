import HomotopyHypothesis.SourceAttachments.Attach
import HomotopyHypothesis.Models.Complex

/-!
# Relative J_σ-cell complexes

This file formalizes the section "Relative J_σ-cell complexes" (`sec:sourceattach-complexes`) of
the blueprint chapter "Attaching cells along their sources" (`ch:sourceattach`): presentations of
a morphism of models as a relative J_σ-cell complex (`SourceComplex`) and relative J_σ-cell
complexes (`IsSourceComplex`), both `def:source-complex`. The definition has the form of
`RelCellComplex` (`Models/Complex.lean`, `def:rel-cell-complex`), with attachments along source
data in place of attachments along boundary data; a presentation is data, and being a relative
J_σ-cell complex is the existence of a presentation. The formalization follows the blueprint.

## Background

A chain `c : ChainFrom (modelCat E) X` of models starting at `X` (`Prerequisites/Chain.lean`,
`def:chain`) has the objects `c.obj n`, with `c.obj 0 = X` and `c.obj (n+1) = c.next n`, and the
steps `c.step n : c.obj n → c.next n`. A cocone `d : c.CoconeAt Y` with vertex `Y`
(`def:chain-cocone`) has legs `d.leg n` with `d.leg (n+1) ∘ c.step n = d.leg n`, and
`d.IsColimit` says that it is a colimit (`def:chain-colimit`). For a type `T`, `Nonempty T` says
that `T` has a member.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Presentation of a morphism as a relative J_σ-cell complex** (blueprint
`def:source-complex`). For a morphism of models `f : X → Y`: a chain `X = X_0 → X_1 → ⋯` in the
category of models starting at `X` (`chain`); for every `k`, source data `K_k` on `X_k`
(`sources k`) with dimensions `n_{k,a}`, and cells `c_{k,a} ∈ X_{k+1}` of dimension `n_{k,a} + 1`
(`newCell k a`) that the step `X_k → X_{k+1}` attaches to `X_k` along `K_k` (`attach k`); and a
cocone `λ` with vertex `Y` under the chain (`cocone`) with `λ_0 = f` (`leg_zero`) that is a colimit
in the category of models (`isColimit`). -/
structure SourceComplex {X Y : Mod E} (f : (modelCat E).Hom X Y) : Type 1 where
  chain : ChainFrom (modelCat E) X
  sources : (n : Nat) → SourceData (chain.obj n).val
  newCell : (n : Nat) → (a : (sources n).Index) →
    (chain.next n).val.Cell ((sources n).dim a + 1)
  attach : ∀ n : Nat, AttachesAlongSources (chain.step n) (sources n) (newCell n)
  cocone : chain.CoconeAt Y
  leg_zero : cocone.leg 0 = f
  isColimit : cocone.IsColimit

/-- **Relative J_σ-cell complex** (blueprint `def:source-complex`). A morphism of models
`f : X → Y` is a relative J_σ-cell complex if it has a presentation as a relative J_σ-cell
complex. -/
def IsSourceComplex {X Y : Mod E} (f : (modelCat E).Hom X Y) : Prop :=
  Nonempty (SourceComplex f)

end HomotopyHypothesis.Model
