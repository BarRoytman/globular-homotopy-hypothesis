import HomotopyHypothesis.WeakEquivalences.Shapes
import HomotopyHypothesis.WeakEquivalences.Definition
import HomotopyHypothesis.WeakEquivalences.Chains
import HomotopyHypothesis.WeakEquivalences.Retracts
import HomotopyHypothesis.WeakEquivalences.Fibrations

/-!
# Weak equivalences

This is the front file of the chapter "Weak equivalences" (blueprint chapter `ch:weakequiv`). The
chapter gives the category of models of a globular extension `E` its ball shapes
(`Model.modelBallShapes`, `def:model-ball-shapes`, in `Shapes.lean`: spheres the boundary models,
balls the globe models, with the source and target inclusions and the hemispheres), with operations
from composition operations (`Model.modelBallOps`, `def:model-ball-operations`), and the family `J_τ`
of the target inclusions (`Model.targetInclusionFamily`, `def:target-inclusion`); defines weak
equivalences of models by the lifting criterion (`Model.IsWeakEquivalence`, `def:weak-equivalence`,
in `Definition.lean`); proves that they are the morphisms with homotopy lifting for balls
(`Model.isWeakEquivalence_iff_hasBallLifting`, `lem:weq-is-ball-lifting`); and obtains their closure
properties as instances of the lemmas of the chapter "Homotopy lifting for balls". The chapter
"Relative J_σ-cell complexes are weak equivalences" uses either half of the lifting criterion
(`lem:weq-one-side`) and the result on chains (`lem:weq-chain`). Through its imports this file
imports the whole chapter.

The file restates five results, each in the namespace `HomotopyHypothesis.WeakEquivalences` and
each proved by the declaration of its section file with the same last name component in the
namespace `HomotopyHypothesis.Model`, with the same hypotheses and the same conclusion:
- identities are weak equivalences, over composition operations (`lem:weq-identity`);
- composites of weak equivalences are weak equivalences, over composition operations
  (`lem:weq-comp`);
- the leg at the first stage of a colimit cocone of a chain of weak equivalences is a weak
  equivalence, over composition operations (`lem:weq-chain`);
- retracts of weak equivalences are weak equivalences (`lem:weq-retract`);
- restriction along a morphism of globular extensions preserves weak equivalences
  (`lem:weq-restrict`).
The blueprint `\lean{}` tags of these five results name the declarations of this file. The other
results of the chapter are not restated; their tags name the declarations of the section files. The
statements do not depart from the blueprint; no declaration of the chapter depends on `sorry`.

The sections of the chapter are formalized in the following files. "Ball shapes of models"
(`sec:weakequiv-shapes`) is Shapes.lean, "The lifting criterion" (`sec:weakequiv-definition`) is
Definition.lean, "Colimits of chains" (`sec:weakequiv-chains`) is Chains.lean, "Retracts and
restriction" (`sec:weakequiv-retracts`) is Retracts.lean, and "Injective morphisms, terminal models
and pullbacks" (`sec:weakequiv-fibrations`) is Fibrations.lean.

## Background

A morphism of models `f : X → Y` is a member of `(modelCat E).Hom X Y` (`Models/Model.lean`,
`def:model-cat`); `(modelCat E).comp g f` is `g ∘ f` and `(modelCat E).id X` is `id_X`.
Composition operations `O : CompositionOps E` (`Coherator/CompositionOps.lean`,
`def:composition-operations`) compute composites, reversals and identity cells in every model. A
chain of models is given by its stages `obj i` and steps `step i : obj i → obj (i+1)`, and
`IsChainColimit obj step γ` (`Prerequisites/ChainSteps.lean`, `def:chain-colimit-unbundled`) says
that the morphisms `γ i : obj i → B` form a colimit cocone of it. For a morphism of globular
extensions `σ : E → E'` (`def:globular-functor`), `restrictModelHom σ f` is the restriction
`σ^*f` of a morphism of models of `E'` (`Restriction/Restrict.lean`, `def:restrict-model`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.WeakEquivalences

open CategoryTheory Globular Model

/-- **Identities are weak equivalences** (blueprint `lem:weq-identity`). For composition
operations `O` on a globular extension `E` and a model `X` of `E`, the identity of `X` is a weak
equivalence. -/
theorem isWeakEquivalence_id {E : GlobularExtension} (O : CompositionOps E) (X : Mod E) :
    IsWeakEquivalence ((modelCat E).id X) :=
  Model.isWeakEquivalence_id O X

/-- **Composites of weak equivalences** (blueprint `lem:weq-comp`). For composition operations
`O` on a globular extension `E` and weak equivalences `f : X → Y` and `g : Y → Z` of models of `E`,
the composite `g ∘ f` is a weak equivalence. -/
theorem isWeakEquivalence_comp {E : GlobularExtension} (O : CompositionOps E) {X Y Z : Mod E}
    {f : (modelCat E).Hom X Y} {g : (modelCat E).Hom Y Z} (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence ((modelCat E).comp g f) :=
  Model.isWeakEquivalence_comp O hf hg

/-- **Colimits of chains of weak equivalences** (blueprint `lem:weq-chain`). For composition
operations `O` on a globular extension `E`, models `X_i` of `E` with steps `x_i : X_i → X_{i+1}`
that are weak equivalences, and a colimit cocone `γ_i : X_i → B` of this chain in the category of
models, the leg `γ_0` is a weak equivalence. -/
theorem isWeakEquivalence_chain_leg_zero {E : GlobularExtension} (O : CompositionOps E)
    {obj : Nat → Mod E} {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {γ : (i : Nat) → (modelCat E).Hom (obj i) B}
    (hstep : ∀ i : Nat, IsWeakEquivalence (step i)) (h : IsChainColimit obj step γ) :
    IsWeakEquivalence (γ 0) :=
  Model.isWeakEquivalence_chain_leg_zero O hstep h

/-- **Retracts of weak equivalences** (blueprint `lem:weq-retract`). For morphisms of models
`f : X → Y` and `g : X' → Y'` of a globular extension `E` such that `f` is a retract of `g` in the
category of models (`h`, `def:morphism-retract`): if `g` is a weak equivalence, so is `f`. -/
theorem isWeakEquivalence_of_retract {E : GlobularExtension} {X Y X' Y' : Mod E}
    {f : (modelCat E).Hom X Y} {g : (modelCat E).Hom X' Y'} (h : IsRetract (modelCat E) f g)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence f :=
  Model.isWeakEquivalence_of_retract h hg

/-- **Restriction preserves weak equivalences** (blueprint `lem:weq-restrict`). For a
morphism of globular extensions `σ : E → E'` and a weak equivalence `f : X → Y` of models of `E'`,
the restriction `σ^*f : σ^*X → σ^*Y` is a weak equivalence of models of `E`. -/
theorem isWeakEquivalence_restrictModelHom {E E' : GlobularExtension} (σ : GlobularFunctor E E')
    {X Y : Mod E'} {f : (modelCat E').Hom X Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (restrictModelHom σ f) :=
  Model.isWeakEquivalence_restrictModelHom σ hf

end HomotopyHypothesis.WeakEquivalences
