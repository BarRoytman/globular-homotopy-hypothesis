import HomotopyHypothesis.WeakEquivalences.Definition
import HomotopyHypothesis.BallLifting.Proper

/-!
# Weak equivalences and injective morphisms

This file formalizes the section "Injective morphisms, terminal models and pullbacks"
(`sec:weakequiv-fibrations`) of the blueprint chapter "Weak equivalences" (`ch:weakequiv`), the
instances for models of the lemmas of the chapter "Homotopy lifting for balls" on injective
morphisms: an `I`-injective morphism of models is a weak equivalence, over composition operations
(`isWeakEquivalence_of_inj`, `lem:weq-injective`); a `J_σ`-injective weak equivalence is
`I`-injective (`inj_boundaryInclusionFamily_of_isWeakEquivalence`, `lem:weq-trivial-fibration`);
over composition operations, every morphism of models to a terminal model is `J_σ`-injective
(`inj_sourceInclusionFamily_of_isTerminal`, `lem:models-fibrant`), and the pullback of a weak
equivalence along a `J_σ`-injective morphism is a weak equivalence
(`isWeakEquivalence_of_isPullback`, `lem:weq-right-proper`).

The formalization follows the blueprint. The families of the ball shapes of models are the
families `I` and `J_σ` themselves: `(modelBallShapes E).bdryFamily` and
`(modelBallShapes E).srcFamily` unfold to `boundaryInclusionFamily E` and
`sourceInclusionFamily E`, so the general lemmas apply with no translation of the injectivity
conditions.

## Background

`boundaryInclusionFamily E` is the family `I` of the boundary inclusions `b_n : ∂D^n → D^n`
(`Lifting/Models.lean`, `def:boundary-inclusion-family`) and `sourceInclusionFamily E` the family
`J_σ` of the source inclusions `j_n : D^n → D^{n+1}` (`SourceAttachments/Pushout.lean`,
`def:source-inclusion`); `A.Inj p` says that `p` has the right lifting property against every
member of `A` (`Lifting/Lifting.lean`, `def:injective`). `IsTerminal C T` says that every object
has exactly one morphism to `T` (`def:terminal-object`), and `IsPullback p f f' p'` that
`(f', p')` is a pullback of `p` and `f` (`Prerequisites/Squares.lean`, `def:pullback`). Weak
equivalences, the ball shapes of models and their operations are recalled in `Definition.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **`I`-injective morphisms are weak equivalences** (blueprint `lem:weq-injective`). Let `O` be
composition operations on `E`. Every `I`-injective morphism of models `f : X → Y` is a weak
equivalence: it is `lem:ball-lifting-injective` for the ball shapes of models with the operations
of `O`, through `lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_of_inj (O : CompositionOps E) {X Y : Mod E} {f : (modelCat E).Hom X Y}
    (hf : (boundaryInclusionFamily E).Inj f) : IsWeakEquivalence f :=
  (isWeakEquivalence_iff_hasBallLifting f).mpr
    ((modelBallOps O).toBallDegeneracies.hasBallLifting_of_inj hf)

/-- **`J_σ`-injective weak equivalences are `I`-injective** (blueprint
`lem:weq-trivial-fibration`). A morphism of models `f : X → Y` that is `J_σ`-injective and a weak
equivalence is `I`-injective: it is `lem:ball-lifting-trivial-fibration` for the ball shapes of
models, through `lem:weq-is-ball-lifting` and `lem:ball-lifting-halves`. -/
theorem inj_boundaryInclusionFamily_of_isWeakEquivalence {X Y : Mod E} {f : (modelCat E).Hom X Y}
    (hJ : (sourceInclusionFamily E).Inj f) (hW : IsWeakEquivalence f) :
    (boundaryInclusionFamily E).Inj f :=
  BallShapes.inj_bdryFamily_of_hasBallLifting (S := modelBallShapes E) hJ
    ((isWeakEquivalence_iff_hasBallLifting f).mp hW).fromImage

/-- **Morphisms to a terminal model are `J_σ`-injective** (blueprint `lem:models-fibrant`). Let
`O` be composition operations on `E` and `T` a terminal object of `Mod(E)`. Every morphism of
models `p : X → T` is `J_σ`-injective: it is `lem:ball-lifting-fibrant` for the ball shapes of
models with the degeneracies of the operations of `O`, the canonical retractions of the source
inclusions; only the identity operations of `O` enter them. -/
theorem inj_sourceInclusionFamily_of_isTerminal (O : CompositionOps E) {T : Mod E}
    (hT : IsTerminal (modelCat E) T) {X : Mod E} (p : (modelCat E).Hom X T) :
    (sourceInclusionFamily E).Inj p :=
  (modelBallOps O).toBallDegeneracies.inj_srcFamily_of_isTerminal hT p

/-- **Pullbacks of weak equivalences along `J_σ`-injective morphisms** (blueprint
`lem:weq-right-proper`). Let `O` be composition operations on `E`, `p : E' → Y` a `J_σ`-injective
morphism of models, `f : X → Y` a weak equivalence, and `(P, f', p')` a pullback of `p` and `f` in
`Mod(E)`, with `f' : P → E'`, `p' : P → X` and `p ∘ f' = f ∘ p'`. Then `f'` is a weak equivalence:
it is `lem:ball-lifting-right-proper` for the ball shapes of models, through
`lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_of_isPullback (O : CompositionOps E) {E' X Y P : Mod E}
    {p : (modelCat E).Hom E' Y} {f : (modelCat E).Hom X Y} {f' : (modelCat E).Hom P E'}
    {p' : (modelCat E).Hom P X} (hp : (sourceInclusionFamily E).Inj p)
    (hf : IsWeakEquivalence f) (hpb : IsPullback p f f' p') : IsWeakEquivalence f' :=
  (isWeakEquivalence_iff_hasBallLifting f').mpr
    ((modelBallShapes E).hasBallLifting_of_isPullback (modelBallOps O).reverse hp
      ((isWeakEquivalence_iff_hasBallLifting f).mp hf) hpb)

end HomotopyHypothesis.Model
