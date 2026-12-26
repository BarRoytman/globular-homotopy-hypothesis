import HomotopyHypothesis.Prerequisites.ChainSteps
import HomotopyHypothesis.Models.ChainColimit

/-!
# Colimits of chains of models given by their stages and steps

This file formalizes def:model-chain-steps-colimit, lem:model-chain-steps-colimit,
lem:model-chain-steps-elt and lem:model-chain-steps-injective of the subsection "Chains given by
their stages and steps" (`sec:models-chain-steps`, chapter/models/chains.tex) of the blueprint
chapter on models; lem:model-chain-steps-eventually is in `Models/ChainColimitEventually.lean`.

A chain of models given by its stages `X_k` and steps `i_k : X_k → X_{k+1}` has an objectwise
colimit, which is a model (`isModel_chainColim`, `Models/ChainColimit.lean`); with its legs it is
a colimit cocone in the category of models (`chainColimModel`, `chainColimModelLeg`,
`isChainColimit_chainColimModel`). For any colimit cocone `γ_k : X_k → B` of the chain in models
(`IsChainColimit`, `Prerequisites/ChainSteps.lean`), every element of `B` comes from a stage
(`IsChainColimit.exists_leg_elt`), and the leg at `n` is injective at an object as soon as the
steps from `n` on are (`IsChainColimit.leg_injective`). These are lem:model-chain-elt and
lem:model-chain-injective for chains given by their stages and steps. The first is a case of the
facts about colimits of presheaves over a directed set, through
`IsChainColimit.isColimit_presheaf` (`Models/ChainColimit.lean`); the second compares `B` with the
objectwise colimit through the mediating morphism and applies `chainColimLeg_injective`.

The two lemmas about `IsChainColimit` are declared with its full name
`HomotopyHypothesis.CategoryTheory.IsChainColimit`, so that they apply by dot notation to a
hypothesis `h : IsChainColimit obj step γ` although this file is in the namespace
`HomotopyHypothesis.Model`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The objectwise colimit `X_∞` of the chain of models with stages `obj` and steps `step`, as a
model (blueprint def:model-chain-steps-colimit): the colimit of the underlying chain of presheaves
(`chainColim`), a model by `isModel_chainColim`. -/
def chainColimModel (obj : Nat → Mod E)
    (step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))) : Mod E :=
  ⟨chainColim (fun i => (obj i).val) step, isModel_chainColim obj step⟩

/-- The legs `X_k → X_∞` of the objectwise colimit, as morphisms of models (blueprint
def:model-chain-steps-colimit). -/
def chainColimModelLeg (obj : Nat → Mod E)
    (step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))) (i : Nat) :
    (modelCat E).Hom (obj i) (chainColimModel obj step) :=
  chainColimLeg (fun i => (obj i).val) step i

/-- The objectwise colimit is a colimit cocone (blueprint lem:model-chain-steps-colimit): the legs
of the objectwise colimit of a chain of models given by its stages and steps are a colimit cocone
of the chain in the category of models. They are a colimit cocone in presheaves
(`isChainColimit_chainColim`, lem:presheaf-chain-colimit-diagram), and the vertex is a model, so
they are one in the full subcategory of models (`fullSub_isChainColimit`,
lem:fullsub-chain-colimit). -/
theorem isChainColimit_chainColimModel (obj : Nat → Mod E)
    (step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))) :
    IsChainColimit obj step (chainColimModelLeg obj step) :=
  fullSub_isChainColimit (isChainColimit_chainColim (fun i => (obj i).val) step)
    (isModel_chainColim obj step)

/-- Elements of the vertex of a colimit cocone come from a stage (blueprint
lem:model-chain-steps-elt). If the morphisms of models `γ_k : X_k → B` are a colimit cocone of the
chain in models, every `y ∈ B(a)` is `γ_m(x)` for some `m` and some `x ∈ X_m(a)`. The legs are a
colimit cocone in presheaves of the diagram of the chain (`IsChainColimit.isColimit_presheaf`), and
every element of its vertex comes from a stage (`IsColimit.exists_presheaf_leg`,
thm:presheaf-colimits). -/
theorem _root_.HomotopyHypothesis.CategoryTheory.IsChainColimit.exists_leg_elt
    {obj : Nat → Mod E} {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {ℓ : (i : Nat) → (modelCat E).Hom (obj i) B}
    (h : IsChainColimit obj step ℓ) (a : E.cat.Obj) (y : B.val.obj a) :
    ∃ (m : Nat) (x : (obj m).val.obj a), (ℓ m).app a x = y :=
  h.isColimit_presheaf.exists_presheaf_leg a y

/-- Injective steps give injective legs, for a colimit cocone (blueprint
lem:model-chain-steps-injective). If the morphisms of models `γ_k : X_k → B` are a colimit cocone
of the chain in models and the step `i_k` is injective at the object `a` for every `k ≥ n`, then
`γ_n` is injective at `a`. Through the mediating morphism to the objectwise colimit, this is
`chainColimLeg_injective`. Every step from `n` on is assumed injective, since two elements may be
identified arbitrarily far up the chain. -/
theorem _root_.HomotopyHypothesis.CategoryTheory.IsChainColimit.leg_injective
    {obj : Nat → Mod E} {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {ℓ : (i : Nat) → (modelCat E).Hom (obj i) B}
    (h : IsChainColimit obj step ℓ) (a : E.cat.Obj) (n : Nat)
    (hinj : ∀ k : Nat, n ≤ k → Function.Injective ((step k).app a)) :
    Function.Injective ((ℓ n).app a) := by
  have hc := isChainColimit_chainColimModel obj step
  refine Exists.elim (h.desc (chainColimModel obj step) (chainColimModelLeg obj step)
    hc.leg_step) (fun φ hφ => ?_)
  intro x x' hxx
  refine chainColimLeg_injective (fun i => (obj i).val) step a n hinj ?_
  refine Eq.trans (congrArg (fun t : (modelCat E).Hom (obj n) (chainColimModel obj step) =>
    t.app a x) (hφ n)).symm ?_
  refine Eq.trans (congrArg (φ.app a) hxx) ?_
  exact congrArg (fun t : (modelCat E).Hom (obj n) (chainColimModel obj step) => t.app a x')
    (hφ n)

end HomotopyHypothesis.Model
