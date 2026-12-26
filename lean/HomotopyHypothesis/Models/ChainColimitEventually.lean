import HomotopyHypothesis.Models.ChainColimitOfSteps

/-!
# Elements identified in a colimit of a chain of models given by its stages and steps

This file formalizes lem:model-chain-steps-eventually of the subsection "Chains given by their
stages and steps" (`sec:models-chain-steps`, chapter/models/chains.tex) of the blueprint chapter
on models.

Let `X_0 → X_1 → ⋯` be a chain of models of a globular extension `E`, given by its stages `X_i`
and steps `i_k : X_k → X_{k+1}`, and let `μ_k : X_k → B` be a colimit cocone of it in the category
of models. If two elements `x, x' ∈ X_m(a)` of a stage have the same image `μ_m(x) = μ_m(x')`, then
`i_{m,N}(x) = i_{m,N}(x')` for some `N ≥ m`, where `i_{m,N}` is the composite of the steps from `m`
to `N` (`IsChainColimit.eq_eventually`). This is lem:model-chain-eventually for a chain given by
its stages and steps. The legs `μ_k` are a colimit cocone in presheaves of the diagram of the chain
over the directed set ℕ followed by the inclusion of models into presheaves
(`IsChainColimit.isColimit_presheaf`, `Models/ChainColimit.lean`), whose components are the
composites of the steps taken in models; two elements with the same image agree at a later stage
(`IsColimit.presheaf_leg_eq_iff`, lem:presheaf-directed-colimit).

The lemma is declared with the full name
`HomotopyHypothesis.CategoryTheory.IsChainColimit.eq_eventually`, so that it applies by dot
notation to a hypothesis `h : IsChainColimit obj step μ` although this file is in the namespace
`HomotopyHypothesis.Model`, as in `Models/ChainColimitOfSteps.lean`.

## Background

Recall from `Prerequisites/ChainSteps.lean` that morphisms `μ_k : X_k → B` are a colimit cocone of
the chain with stages `X_k` and steps `i_k` (`IsChainColimit obj step μ`,
def:chain-colimit-unbundled) when `μ_{k+1} ∘ i_k = μ_k` for every `k` and every family of
morphisms `e_k : X_k → W` with `e_{k+1} ∘ i_k = e_k` is `e_k = u ∘ μ_k` for exactly one
`u : B → W`. Recall from `Prerequisites/Chain.lean` that `chainUp obj step h`, for `h : m ≤ N`, is
the composite `i_{m,N}` of the steps from `m` to `N` (def:chain-composite): the composite
`climbHom obj step p` along a climb `p` from `m` to `N` (def:climb), of which there is exactly one
(lem:climb-unique). The category of models `modelCat E` is the full subcategory of the category
`presheafCat E.cat` of presheaves on `E` whose objects are the models (def:model-cat); `X.val` is
the underlying presheaf of a model `X`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- Elements identified in a colimit cocone are identified at a later stage (blueprint
lem:model-chain-steps-eventually). Let `E` be a globular extension, `X_k` models of `E` with
morphisms of models `i_k : X_k → X_{k+1}` for every natural number `k`, and `μ_k : X_k → B`
morphisms of models into a model `B` that form a colimit cocone of the chain in the category of
models (def:chain-colimit-unbundled). Let `m` be a natural number, `a` an object of `E`, and
`x, y ∈ X_m(a)` with `μ_m(x) = μ_m(y)`. Then there is a natural number `N ≥ m` with
`i_{m,N}(x) = i_{m,N}(y)`, where `i_{m,N} : X_m → X_N` is the composite of the steps from `m` to
`N` in the category of models (def:chain-composite). It is lem:presheaf-directed-colimit
(`IsColimit.presheaf_leg_eq_iff`) for the colimit cocone of `IsChainColimit.isColimit_presheaf`,
whose diagram sends `m ≤ N` to that composite. -/
theorem _root_.HomotopyHypothesis.CategoryTheory.IsChainColimit.eq_eventually
    {E : GlobularExtension}
    {obj : Nat → Mod E} {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {μ : (i : Nat) → (modelCat E).Hom (obj i) B}
    (h : IsChainColimit obj step μ) {m : Nat} (a : E.cat.Obj) (x y : (obj m).val.obj a)
    (hxy : (μ m).app a x = (μ m).app a y) :
    ∃ (N : Nat) (hN : m ≤ N), (chainUp (C := modelCat E) obj step hN).app a x
      = (chainUp (C := modelCat E) obj step hN).app a y := by
  obtain ⟨N, hN, _, he⟩ := (h.isColimit_presheaf.presheaf_leg_eq_iff a m m x y).mp hxy
  exact ⟨N, hN, he⟩

end HomotopyHypothesis.Model
