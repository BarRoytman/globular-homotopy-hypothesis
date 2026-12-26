import HomotopyHypothesis.SourceAttachments.Free
import HomotopyHypothesis.SourceAttachments.Complexes
import HomotopyHypothesis.PresentedComplexes.FreeStages

/-!
# Free models of relative J_σ-cell complexes

This file formalizes the end of the section "Free models" (`sec:sourceattach-free`) of the
blueprint chapter "Attaching cells along their sources" (`ch:sourceattach`): the morphism between
free models induced by a relative J_σ-cell complex is a relative J_σ-cell complex
(`IsSourceComplex.freeLift`, `cor:free-source-complex`, restated in `Main.lean`). The proof
takes the chosen free models of the stages of a presentation (`FreeStages.ofBase`,
`def:free-complex-chain`, in `PresentedComplexes/FreeStages.lean`): the given free model `F_X` at
stage `0` and the free models `σ_!X_{n+1}` of `def:free-model-construction` at the later stages. The
steps of the chain of free models attach along sources by `lem:free-source-attachment`
(`AttachesAlongSources.freeLift`, `Free.lean`), and the cocone of free models is a colimit by
`lem:free-chain-colimit` (`FreeStages.cocone_isColimit`).

## Background

Free models along `σ` (`IsFreeModel σ η`, `def:free-model`) and the factorization `hX.lift W f`
through a free model (`def:free-model-lift`) are recalled in `Free.lean`. Free models `M` of the
stages of a chain (`FreeStages`, `def:free-stages`), their chain `M.chain` and their cocone
`M.cocone l η` (`def:free-stages-chain`) are recalled in `PresentedComplexes/FreeChain.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- **The free model of a relative J_σ-cell complex** (blueprint `cor:free-source-complex`). Let
`σ : E → E'` be a morphism of globular extensions, `f : X → Y` a morphism of models of `E` that is a
relative J_σ-cell complex, and `η_X : X → σ^*F_X` and `η_Y : Y → σ^*F_Y` morphisms of models that
exhibit `F_X` and `F_Y` as free models of `E'` on `X` and on `Y` along `σ`. Then the factorization
`F(f) = lift(η_Y ∘ f) : F_X → F_Y` of `η_Y ∘ f` through `η_X` is a relative J_σ-cell complex of
models of `E'`. -/
theorem IsSourceComplex.freeLift {σ : GlobularFunctor E E'} {X Y : Mod E}
    {f : (modelCat E).Hom X Y} (hf : IsSourceComplex f) {FX FY : Mod E'}
    {ηX : (modelCat E).Hom X (restrictModel σ FX)} {ηY : (modelCat E).Hom Y (restrictModel σ FY)}
    (hX : IsFreeModel σ ηX) (hY : IsFreeModel σ ηY) :
    IsSourceComplex (hX.lift FY ((modelCat E).comp ηY f)) := by
  refine Nonempty.elim hf (fun P => ?_)
  -- First, the chosen free models of the stages of `P`, with `η_X` at stage `0`
  -- (`def:free-complex-chain`).
  let M : FreeStages σ P.chain := FreeStages.ofBase P.chain σ hX
  -- Next, the presentation of `F(f)`: the chain of free models, the sources and cells read in the
  -- free models (`lem:free-source-attachment`), and the cocone of free models into `F_Y`, a
  -- colimit (`lem:free-chain-colimit`); finally, its leg at `0` is `F(f)` since `λ_0 = f`.
  exact ⟨{ chain := M.chain
           sources := fun n => ((P.sources n).map (M.unit n)).ofRestrict σ (M.chain.obj n).val
           newCell := fun n a =>
             (M.chain.next n).val.cellOfRestrict σ ((M.unit (n + 1)).app _ (P.newCell n a))
           attach := fun n => (P.attach n).freeLift (M.isFree n) (M.isFree (n + 1))
           cocone := M.cocone P.cocone ηY
           leg_zero := congrArg (fun u => hX.lift FY ((modelCat E).comp ηY u)) P.leg_zero
           isColimit := M.cocone_isColimit P.isColimit hY }⟩

end HomotopyHypothesis.Model
