import HomotopyHypothesis.WeakEquivalences.Definition
import HomotopyHypothesis.BallLifting.Chains
import HomotopyHypothesis.Models.Presentable

/-!
# Weak equivalences and colimits of chains

This file formalizes the section "Colimits of chains" (`sec:weakequiv-chains`) of the blueprint
chapter "Weak equivalences" (`ch:weakequiv`). The globe models and the boundary models are small,
and the boundary models separated, for a colimit cocone of a chain of models
(`isSmallFor_globeModel`, `isSmallFor_bdryModel`, `isSeparatedFor_bdryModel`,
`lem:model-chain-small`); the leg at the first stage of a colimit cocone of a chain of weak
equivalences is a weak equivalence (`isWeakEquivalence_chain_leg_zero`, `lem:weq-chain`, restated
in `Main.lean`, whose declaration the blueprint tag names); and a morphism of chains of weak
equivalences induces a weak equivalence of the colimits (`isWeakEquivalence_of_chain_map`,
`lem:weq-chain-map`). The last two are the lemmas `lem:ball-lifting-chain` and
`lem:ball-lifting-chain-map` of the chapter "Homotopy lifting for balls" for the ball shapes of
models, read through `lem:weq-is-ball-lifting`.

The formalization follows the blueprint. A chain starting at a model with a colimit cocone in the
sense of `def:chain-colimit` is a case of `lem:weq-chain` by `isChainColimit_iff`
(`lem:chain-colimit-unbundled`, `rem:weq-chain-forms`).

## Background

A chain of models is given by its stages `obj i` (the models `X_i`) and its steps
`step i : X_i → X_{i+1}`. The proposition `IsChainColimit obj step γ`
(`Prerequisites/ChainSteps.lean`, `def:chain-colimit-unbundled`) says that the morphisms
`γ i : X_i → B` satisfy `γ_{i+1} ∘ x_i = γ_i` and that every family of morphisms `e_i : X_i → W`
with `e_{i+1} ∘ x_i = e_i` factors as `e_i = m ∘ γ_i` through exactly one `m : B → W`.
`IsSmallFor γ P` says that every morphism from `P` to the vertex is `γ_k ∘ g` for some `k` and `g`,
and `IsSeparatedFor obj step γ P` that two morphisms `P → X_k` identified by `γ_k` are identified
by some composite of steps (`Prerequisites/Presentable.lean`, `def:small-for-cocone`,
`def:separated-for-cocone`). The globe models `D^n` and the constructed boundary models `∂D^n` are
finitely presentable (`Models/Presentable.lean`, `lem:globe-boundary-finitely-presentable`). Weak
equivalences and the ball shapes of models are recalled in `Definition.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Globes and boundaries are small and separated for a colimit of a chain of models**
(blueprint `lem:model-chain-small`, part (1)): for a colimit cocone `γ_i : X_i → B` in the category
of models of a chain of models, every morphism `D^n → B` is `γ_k ∘ g` for some `k` and
`g : D^n → X_k`. The globe model is finitely presentable (`lem:globe-boundary-finitely-presentable`),
hence small for colimit cocones of chains (`lem:finitely-presentable-chain`). -/
theorem isSmallFor_globeModel {obj : Nat → Mod E}
    {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {γ : (i : Nat) → (modelCat E).Hom (obj i) B} (h : IsChainColimit obj step γ) (n : Nat) :
    IsSmallFor γ (globeModel E n) :=
  isSmallFor_of_isFinitelyPresentable (isFinitelyPresentable_globeModel E n) h

/-- **Globes and boundaries are small and separated for a colimit of a chain of models**
(blueprint `lem:model-chain-small`, part (2)): for a colimit cocone `γ_i : X_i → B` in the category
of models of a chain of models, every morphism `∂D^n → B` is `γ_k ∘ g` for some `k` and
`g : ∂D^n → X_k`. The constructed boundary model is a boundary model (`thm:boundary-model-exists`),
hence finitely presentable (`lem:globe-boundary-finitely-presentable`) and small for colimit cocones
of chains (`lem:finitely-presentable-chain`). -/
theorem isSmallFor_bdryModel {obj : Nat → Mod E}
    {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {γ : (i : Nat) → (modelCat E).Hom (obj i) B} (h : IsChainColimit obj step γ) (n : Nat) :
    IsSmallFor γ (bdryModel E n) :=
  isSmallFor_of_isFinitelyPresentable
    (isFinitelyPresentable_of_isBoundaryModel (isBoundaryModel_bdryModel E n)) h

/-- **Globes and boundaries are small and separated for a colimit of a chain of models**
(blueprint `lem:model-chain-small`, part (3)): for a colimit cocone `γ_i : X_i → B` in the category
of models of a chain of models with steps `x_i`, two morphisms `g, g' : ∂D^n → X_k` with
`γ_k ∘ g = γ_k ∘ g'` satisfy `x_{k,M} ∘ g = x_{k,M} ∘ g'` for some `M ≥ k`. The constructed
boundary model is finitely presentable (`lem:globe-boundary-finitely-presentable`), hence separated
for colimit cocones of chains (`lem:finitely-presentable-chain`). -/
theorem isSeparatedFor_bdryModel {obj : Nat → Mod E}
    {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {γ : (i : Nat) → (modelCat E).Hom (obj i) B} (h : IsChainColimit obj step γ) (n : Nat) :
    IsSeparatedFor obj step γ (bdryModel E n) :=
  isSeparatedFor_of_isFinitelyPresentable
    (isFinitelyPresentable_of_isBoundaryModel (isBoundaryModel_bdryModel E n)) h

/-- **Colimits of chains of weak equivalences** (blueprint `lem:weq-chain`). Let `O` be
composition operations on `E`, let `X_i` be models of `E` with steps `x_i : X_i → X_{i+1}` that are
weak equivalences, and let `γ_i : X_i → B` be a colimit cocone of this chain in the category of
models. Then the leg `γ_0 : X_0 → B` is a weak equivalence. It is `lem:ball-lifting-chain` for the
ball shapes of models with the operations of `O`, through `lem:weq-is-ball-lifting`; the globes
are small and the boundaries separated for `γ` by `lem:model-chain-small`. -/
theorem isWeakEquivalence_chain_leg_zero (O : CompositionOps E) {obj : Nat → Mod E}
    {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {γ : (i : Nat) → (modelCat E).Hom (obj i) B}
    (hstep : ∀ i : Nat, IsWeakEquivalence (step i)) (h : IsChainColimit obj step γ) :
    IsWeakEquivalence (γ 0) :=
  (isWeakEquivalence_iff_hasBallLifting _).mpr
    ((modelBallOps O).toBallDegeneracies.hasBallLifting_chain_leg_zero (modelBallOps O).concat
      h.leg_step (fun i => (isWeakEquivalence_iff_hasBallLifting _).mp (hstep i))
      (isSmallFor_globeModel h) (isSeparatedFor_bdryModel h))

/-- **Morphisms of chains of weak equivalences** (blueprint `lem:weq-chain-map`). Let `X_i` and
`Y_i` be models of `E` with steps `x_i : X_i → X_{i+1}` and `y_i : Y_i → Y_{i+1}`, and let
`λ_i : X_i → X'` and `μ_i : Y_i → Y'` be colimit cocones of the two chains in the category of
models. Let `f_i : X_i → Y_i` be weak equivalences with `f_{i+1} ∘ x_i = y_i ∘ f_i`, and let
`g : X' → Y'` satisfy `g ∘ λ_i = μ_i ∘ f_i` for every `i`. Then `g` is a weak equivalence. It is
`lem:ball-lifting-chain-map` for the ball shapes of models, through `lem:weq-is-ball-lifting`, with
the smallness and separation of `lem:model-chain-small`; no composition operations are needed. -/
theorem isWeakEquivalence_of_chain_map {X Y : Nat → Mod E}
    {x : (i : Nat) → (modelCat E).Hom (X i) (X (i + 1))}
    {y : (i : Nat) → (modelCat E).Hom (Y i) (Y (i + 1))} {X' Y' : Mod E}
    {ℓ : (i : Nat) → (modelCat E).Hom (X i) X'} {μ : (i : Nat) → (modelCat E).Hom (Y i) Y'}
    (hℓ : IsChainColimit X x ℓ) (hμ : IsChainColimit Y y μ)
    {f : (i : Nat) → (modelCat E).Hom (X i) (Y i)}
    (hf : ∀ i : Nat, (modelCat E).comp (f (i + 1)) (x i) = (modelCat E).comp (y i) (f i))
    {g : (modelCat E).Hom X' Y'}
    (hg : ∀ i : Nat, (modelCat E).comp g (ℓ i) = (modelCat E).comp (μ i) (f i))
    (hW : ∀ i : Nat, IsWeakEquivalence (f i)) : IsWeakEquivalence g :=
  (isWeakEquivalence_iff_hasBallLifting g).mpr
    ((modelBallShapes E).hasBallLifting_of_chain_map hℓ.leg_step hμ.leg_step hf hg
      (fun i => (isWeakEquivalence_iff_hasBallLifting _).mp (hW i))
      (isSmallFor_bdryModel hℓ) (isSmallFor_globeModel hμ) (isSeparatedFor_bdryModel hμ))

end HomotopyHypothesis.Model
