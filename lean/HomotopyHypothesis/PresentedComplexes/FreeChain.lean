import HomotopyHypothesis.PresentedComplexes.Complexes
import HomotopyHypothesis.Restriction.FreeFunctor

/-!
# Free models of the stages of a chain

This file formalizes the beginning of the subsection "Free models along a morphism" of the
blueprint section "Complexes and pairs" (`sec:presentedcomplexes-complexes`). For a morphism of
globular extensions `σ : E → E'` and a chain `X = X_0 → X_1 → ⋯` of models of `E`, free models of
the stages are models `M_n` of `E'` with units `u_n : X_n → σ^*M_n` that exhibit free models
(`FreeStages`, `def:free-stages`). The factorizations `x'_n = lift(u_{n+1} ∘ x_n)` form a chain
`M_0 → M_1 → ⋯` (`FreeStages.chain`), and for a cocone `λ` with vertex `Y` and a morphism of models
`η : Y → σ^*Z` the factorizations `ℓ_n = lift(η ∘ λ_n)` form a cocone with vertex `Z`
(`FreeStages.coconeLeg`, `FreeStages.cocone`); both are `def:free-stages-chain`. If `λ` is a
colimit and `η` exhibits a free model, then `ℓ` is a colimit (`FreeStages.cocone_isColimit`,
`lem:free-chain-colimit`). The free model of a complex relative to a model (`FreeComplex.lean`) and
the free model of a relative J_σ-cell complex (chapter "Attaching cells along their sources") are
built from these data.

The formalization follows the blueprint. The models `M_n` of `def:free-stages` are given as `base`
(for `M_0`) and `next n` (for `M_{n+1}`), like the objects of a chain starting at `M_0`, so that the
chain of free models is a chain starting at `M_0`. The lemmas `chain_step_unit`, `coconeLeg_unit`
and `coconeLeg_step` are the defining equations of `def:free-stages-chain` and the cocone property
proved in its proof environment; they have no blueprint nodes of their own.

## Background

A morphism of models `η : X → σ^*Z` exhibits `Z` as a free model of `E'` on `X` along `σ`
(`IsFreeModel σ η`, `Restriction/FreeModel.lean`, `def:free-model`) if every morphism of models
`f : X → σ^*W` is `σ^*u ∘ η` for exactly one morphism of models `u : Z → W`; for
`hX : IsFreeModel σ η`, `hX.lift W f` is that `u` (`def:free-model-lift`), and `restrictModel σ Z`
and `restrictModelHom σ u` are the restrictions `σ^*Z` and `σ^*u` (`def:restrict-model`). A chain
`c : ChainFrom (modelCat E) X` starting at `X` (`Prerequisites/Chain.lean`, `def:chain`) has objects
`c.obj n` and steps `c.step n`; `chainObj M₀ next` is the sequence `M₀, next 0, next 1, …` of the
objects of a chain starting at `M₀`. A cocone `l : c.CoconeAt Y` with vertex `Y`
(`def:chain-cocone`) has legs `l.leg n`, and `l.IsColimit` says that it is a colimit
(`def:chain-colimit`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- **Free models of the stages of a chain** (blueprint `def:free-stages`). For a morphism of
globular extensions `σ : E → E'` and a chain `X = X_0 → X_1 → ⋯` of models of `E` starting at `X`:
models `M_0` (`base`) and `M_{n+1}` (`next n`) of `E'`, and morphisms of models
`u_n : X_n → σ^*M_n` (`unit n`) such that `u_n` exhibits `M_n` as a free model of `E'` on `X_n`
along `σ` for every `n` (`isFree n`). -/
structure FreeStages (σ : GlobularFunctor E E') {X : Mod E} (c : ChainFrom (modelCat E) X) :
    Type 1 where
  base : Mod E'
  next : Nat → Mod E'
  unit : (n : Nat) → (modelCat E).Hom (c.obj n) (restrictModel σ (chainObj base next n))
  isFree : ∀ n : Nat, IsFreeModel σ (unit n)

section FreeStages

variable {σ : GlobularFunctor E E'} {X : Mod E} {c : ChainFrom (modelCat E) X}

/-- **The chain of free models** (blueprint `def:free-stages-chain` (1)). For free models
`(M_n, u_n)` of the stages of a chain with steps `x_n`, the chain `M_0 → M_1 → ⋯` of models of `E'`
whose step `x'_n : M_n → M_{n+1}` is the factorization `lift(u_{n+1} ∘ x_n)` of
`u_{n+1} ∘ x_n : X_n → σ^*M_{n+1}` through `u_n`. -/
noncomputable def FreeStages.chain (M : FreeStages σ c) : ChainFrom (modelCat E') M.base where
  next := M.next
  step n := (M.isFree n).lift (M.next n) ((modelCat E).comp (M.unit (n + 1)) (c.step n))

/-- The steps of the chain of free models satisfy `σ^*x'_n ∘ u_n = u_{n+1} ∘ x_n`
(`lem:free-model-lift` (1)). This is the defining equation displayed in `def:free-stages-chain`
(1) and has no blueprint node of its own. -/
theorem FreeStages.chain_step_unit (M : FreeStages σ c) (n : Nat) :
    (modelCat E).comp (restrictModelHom σ (M.chain.step n)) (M.unit n)
      = (modelCat E).comp (M.unit (n + 1)) (c.step n) :=
  (M.isFree n).lift_unit (M.next n) _

/-- **The legs of the cocone of free models** (blueprint `def:free-stages-chain` (2)). For free
models `(M_n, u_n)` of the stages of a chain, a cocone `λ` under the chain with vertex `Y`, a model
`Z` of `E'` and a morphism of models `η : Y → σ^*Z`, the morphism `ℓ_n = lift(η ∘ λ_n) : M_n → Z`,
the factorization of `η ∘ λ_n` through `u_n`. -/
noncomputable def FreeStages.coconeLeg (M : FreeStages σ c) {Y : Mod E} (l : c.CoconeAt Y)
    {Z : Mod E'} (η : (modelCat E).Hom Y (restrictModel σ Z)) (n : Nat) :
    (modelCat E').Hom (M.chain.obj n) Z :=
  (M.isFree n).lift Z ((modelCat E).comp η (l.leg n))

/-- The legs of the cocone of free models satisfy `σ^*ℓ_n ∘ u_n = η ∘ λ_n`
(`lem:free-model-lift` (1)). This is the defining equation displayed in `def:free-stages-chain`
(2) and has no blueprint node of its own. -/
theorem FreeStages.coconeLeg_unit (M : FreeStages σ c) {Y : Mod E} (l : c.CoconeAt Y)
    {Z : Mod E'} (η : (modelCat E).Hom Y (restrictModel σ Z)) (n : Nat) :
    (modelCat E).comp (restrictModelHom σ (M.coconeLeg l η n)) (M.unit n)
      = (modelCat E).comp η (l.leg n) :=
  (M.isFree n).lift_unit Z _

/-- The legs of the cocone of free models are compatible with the steps:
`ℓ_{n+1} ∘ x'_n = ℓ_n`. This is the proof environment of `def:free-stages-chain` and has no
blueprint node of its own. -/
theorem FreeStages.coconeLeg_step (M : FreeStages σ c) {Y : Mod E} (l : c.CoconeAt Y)
    {Z : Mod E'} (η : (modelCat E).Hom Y (restrictModel σ Z)) (n : Nat) :
    (modelCat E').comp (M.coconeLeg l η (n + 1)) (M.chain.step n) = M.coconeLeg l η n := by
  refine (M.isFree n).hom_ext _ _ ?_
  refine Eq.trans ?_ (M.coconeLeg_unit l η n).symm
  show (modelCat E).comp (restrictModelHom σ (M.coconeLeg l η (n + 1)))
      ((modelCat E).comp (restrictModelHom σ (M.chain.step n)) (M.unit n))
    = (modelCat E).comp η (l.leg n)
  refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ (M.coconeLeg l η (n + 1))))
    (M.chain_step_unit n)) ?_
  refine Eq.trans ((modelCat E).assoc _ (M.unit (n + 1)) (c.step n)).symm ?_
  refine Eq.trans (congrArg (fun u => (modelCat E).comp u (c.step n))
    (M.coconeLeg_unit l η (n + 1))) ?_
  exact Eq.trans ((modelCat E).assoc η (l.leg (n + 1)) (c.step n))
    (congrArg ((modelCat E).comp η) (l.leg_step n))

/-- **The cocone of free models** (blueprint `def:free-stages-chain` (2)). For free models
`(M_n, u_n)` of the stages of a chain, a cocone `λ` under the chain with vertex `Y`, a model `Z` of
`E'` and a morphism of models `η : Y → σ^*Z`, the cocone with vertex `Z` under the chain of free
models whose legs are `ℓ_n = lift(η ∘ λ_n)`. -/
noncomputable def FreeStages.cocone (M : FreeStages σ c) {Y : Mod E} (l : c.CoconeAt Y)
    {Z : Mod E'} (η : (modelCat E).Hom Y (restrictModel σ Z)) : M.chain.CoconeAt Z where
  leg := M.coconeLeg l η
  leg_step := M.coconeLeg_step l η

/-- **Free models preserve colimits of chains** (blueprint `lem:free-chain-colimit`). Let
`X = X_0 → X_1 → ⋯` be a chain of models of `E`, `(M_n, u_n)` free models of its stages along `σ`,
and `λ` a cocone under the chain with vertex `Y` that is a colimit in the category of models of
`E`. Let `Z` be a model of `E'` and `η : Y → σ^*Z` a morphism of models that exhibits `Z` as a free
model of `E'` on `Y` along `σ`. Then the cocone of free models `ℓ` with vertex `Z` is a colimit in
the category of models of `E'`. -/
theorem FreeStages.cocone_isColimit (M : FreeStages σ c) {Y : Mod E} {l : c.CoconeAt Y}
    (hl : l.IsColimit) {Z : Mod E'} {η : (modelCat E).Hom Y (restrictModel σ Z)}
    (hη : IsFreeModel σ η) : (M.cocone l η).IsColimit := by
  intro W e
  -- First, the cocone `δ♭_n = σ^* e_n ∘ u_n` under `c`, with vertex `σ^* W`, and the morphism
  -- `m₀ : Y → σ^* W` that the colimit `λ` gives.
  have hstep : ∀ n : Nat, (modelCat E).comp ((modelCat E).comp (restrictModelHom σ (e.leg (n + 1)))
      (M.unit (n + 1))) (c.step n) = (modelCat E).comp (restrictModelHom σ (e.leg n)) (M.unit n) := by
    intro n
    refine Eq.trans ((modelCat E).assoc _ (M.unit (n + 1)) (c.step n)) ?_
    refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ (e.leg (n + 1))))
      (M.chain_step_unit n).symm) ?_
    exact congrArg (fun u => (modelCat E).comp (restrictModelHom σ u) (M.unit n)) (e.leg_step n)
  refine Exists.elim (hl (restrictModel σ W)
    ⟨fun n => (modelCat E).comp (restrictModelHom σ (e.leg n)) (M.unit n), hstep⟩)
    (fun m₀ hm₀ => ?_)
  -- Next, its factorization `m = lift^σ(m₀) : Z → W` through `η`; the freeness of `η` is used here.
  have hm : (modelCat E).comp (restrictModelHom σ (hη.lift W m₀)) η = m₀ := hη.lift_unit W m₀
  refine ⟨hη.lift W m₀, fun n => ?_, fun m' hm' => ?_⟩
  · -- Existence: `m ∘ ℓ_n = e_n`, compared after restriction and composition with `u_n`.
    refine (M.isFree n).hom_ext _ _ ?_
    show (modelCat E).comp (restrictModelHom σ (hη.lift W m₀))
        ((modelCat E).comp (restrictModelHom σ (M.coconeLeg l η n)) (M.unit n))
      = (modelCat E).comp (restrictModelHom σ (e.leg n)) (M.unit n)
    refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ (hη.lift W m₀)))
      (M.coconeLeg_unit l η n)) ?_
    exact Eq.trans (congrArg (fun u => (modelCat E).comp u (l.leg n)) hm) (hm₀.left n)
  · -- Uniqueness: `σ^* m' ∘ η` has the property of `m₀`, so `m' = lift^σ(m₀)`.
    refine hη.lift_unique W m₀ m' (hm₀.right _ (fun n => ?_))
    show (modelCat E).comp (restrictModelHom σ m') ((modelCat E).comp η (l.leg n))
      = (modelCat E).comp (restrictModelHom σ (e.leg n)) (M.unit n)
    refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ m'))
      (M.coconeLeg_unit l η n).symm) ?_
    exact congrArg (fun u => (modelCat E).comp (restrictModelHom σ u) (M.unit n)) (hm' n)

end FreeStages

end HomotopyHypothesis.Model
