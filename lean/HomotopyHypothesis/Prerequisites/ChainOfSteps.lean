import HomotopyHypothesis.Prerequisites.ChainSteps

/-!
# A chain given by its stages and steps, as a chain starting at its first stage

This file formalizes the last part of the section "Colimits of chains given by their stages and
steps" (`sec:chain-steps`) of the Prerequisites chapter: blueprint `def:chain-of-steps`,
`lem:chain-of-steps`, `rem:chain-of-steps`, and the constant chain (`def:const-chain`,
`lem:const-chain-colimit`), which is the chain of the stages `X` and steps `id_X`. The rest of that section is in
`Prerequisites/ChainSteps.lean`.

Let `C` be a category, `X_n` objects of `C` and `x_n : X_n → X_{n+1}` morphisms of `C`, `n ∈ ℕ`
(`obj`, `step`). There is a chain starting at `X_0` whose `n`-th object is `X_n` and whose `n`-th
step is `x_n` (`ChainFrom.ofSteps`); morphisms `λ_n : X_n → B` with `λ_{n+1} ∘ x_n = λ_n` form a
cocone under it (`ChainFrom.ofStepsCocone`); and if the `λ_n` are a colimit cocone of the stages
and steps (`def:chain-colimit-unbundled`), this cocone is a colimit
(`ChainFrom.ofStepsCocone_isColimit`). The last result is the converse direction of
`isChainColimit_iff` (`lem:chain-colimit-unbundled`) for chains whose objects are not given in the
form `chainObj`.

The objects of a chain starting at `X_0` are given by cases on the index (`chainObj`), so the
`n`-th object of `ChainFrom.ofSteps` is `X_n` only after a case distinction on `n`. Its steps, and
the legs of its cocones, are therefore given by cases on `n` (`0` and `k + 1`), so that in each
case the source is `X_n` by definition (`rem:chain-of-steps`).

The chapter "Towers and complexes of ordinal length" (`ch:transfinite`) uses these results
(`Transfinite/ExtRoundsColimit.lean`, `Transfinite/ModelColimit.lean`, `Transfinite/ExtOmega.lean`,
`Transfinite/ModelOmega.lean`): there the `n`-th round at each level is an object `X_n` defined by
recursion on `n`, whose colimit is first proved in the form of stages and steps and then read as a
colimit of a chain.

## Background

Recall from `Prerequisites/Chain.lean` that a chain `ChainFrom C X` starting at `X` (`def:chain`)
has objects `chainObj X next n`, which is `X` at `0` and `next n` at `n + 1` by definition, and
steps `step n : X_n → X_{n+1}`; that a cocone `ChainFrom.CoconeAt` (`def:chain-cocone`) has legs
`d_n` with `d_{n+1} ∘ x_n = d_n` (`leg_step`); and that it is a colimit (`def:chain-colimit`) when
every cocone factors through it by exactly one morphism. Recall from
`Prerequisites/ChainSteps.lean` that `IsChainColimit obj step ℓ` (`def:chain-colimit-unbundled`)
says that the morphisms `ℓ n : X_n → B` satisfy the cocone equations `ℓ_{n+1} ∘ x_n = ℓ_n`
(`leg_step`), and that every family `e_n : X_n → W` satisfying the same equations factors through
them by exactly one morphism `B → W` (`universal`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- **The chain of the stages and steps** (blueprint `def:chain-of-steps`, part 1): for stages
`X_n` and steps `x_n : X_n → X_{n+1}`, the chain starting at `X_0` whose objects after the first
are the `X_{n+1}`, and whose `n`-th step is `x_n`. The step is given by cases on `n`, so that in
each case its source, the `n`-th object of the chain, is `X_n` by definition. -/
def ChainFrom.ofSteps (obj : Nat → C.Obj) (step : (n : Nat) → C.Hom (obj n) (obj (n + 1))) :
    ChainFrom C (obj 0) where
  next n := obj (n + 1)
  step n := match n with
    | 0 => step 0
    | k + 1 => step (k + 1)

/-- **The cocone of the `λ_n`** (blueprint `def:chain-of-steps`, part 2): for morphisms
`λ_n : X_n → B` with `λ_{n+1} ∘ x_n = λ_n`, the cocone with vertex `B` under
`ChainFrom.ofSteps` whose `n`-th leg is `λ_n`. The legs, and their equations, are given by cases
on `n`. -/
def ChainFrom.ofStepsCocone {obj : Nat → C.Obj} {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))}
    {B : C.Obj} (ℓ : (n : Nat) → C.Hom (obj n) B)
    (hℓ : ∀ n : Nat, C.comp (ℓ (n + 1)) (step n) = ℓ n) :
    (ChainFrom.ofSteps obj step).CoconeAt B where
  leg n := match n with
    | 0 => ℓ 0
    | k + 1 => ℓ (k + 1)
  leg_step n := match n with
    | 0 => hℓ 0
    | k + 1 => hℓ (k + 1)

/-- **The leg of a cocone at a stage** (blueprint `def:chain-of-steps`, part 3): for a cocone `e`
with vertex `V` under `ChainFrom.ofSteps`, its `n`-th leg read as a morphism `e_n : X_n → V`, given
by cases on `n`. -/
def ChainFrom.ofStepsLeg {obj : Nat → C.Obj} {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))}
    {V : C.Obj} (e : (ChainFrom.ofSteps obj step).CoconeAt V) : (n : Nat) → C.Hom (obj n) V
  | 0 => e.leg 0
  | k + 1 => e.leg (k + 1)

/-- The legs of a cocone, read on the stages, are compatible with the steps: for a cocone `e`
under `ChainFrom.ofSteps`, `e_{n+1} ∘ x_n = e_n` for every `n`, the cocone equations of `e` read
case by case. A step of the proof of `lem:chain-of-steps`, with no blueprint node of its own. -/
theorem ChainFrom.ofStepsLeg_step {obj : Nat → C.Obj}
    {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))} {V : C.Obj}
    (e : (ChainFrom.ofSteps obj step).CoconeAt V) :
    ∀ n : Nat, C.comp (ChainFrom.ofStepsLeg e (n + 1)) (step n) = ChainFrom.ofStepsLeg e n
  | 0 => e.leg_step 0
  | k + 1 => e.leg_step (k + 1)

/-- **A colimit cocone of the stages and steps is a colimit of their chain** (blueprint
`lem:chain-of-steps`): if the morphisms `λ_n : X_n → B` are a colimit cocone of the stages `X_n`
and steps `x_n` (`def:chain-colimit-unbundled`), then the cocone of the `λ_n` under
`ChainFrom.ofSteps` is a colimit (`def:chain-colimit`). Proof: a cocone under the chain is read on
the stages (`ChainFrom.ofStepsLeg`) and factored through the `λ_n`; the factorization and its
uniqueness are read back case by case. -/
theorem ChainFrom.ofStepsCocone_isColimit {obj : Nat → C.Obj}
    {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))} {B : C.Obj} {ℓ : (n : Nat) → C.Hom (obj n) B}
    (h : IsChainColimit obj step ℓ) : (ChainFrom.ofStepsCocone ℓ h.leg_step).IsColimit := by
  intro V e
  -- The mediating morphism `m` from the `λ_n` to the legs of `e` read on the stages.
  obtain ⟨m, hm, hmu⟩ := h.universal V (ChainFrom.ofStepsLeg e) (ChainFrom.ofStepsLeg_step e)
  refine ⟨m, fun n => ?_, fun m' hm' => hmu m' (fun n => ?_)⟩
  · cases n with
    | zero => exact hm 0
    | succ k => exact hm (k + 1)
  · cases n with
    | zero => exact hm' 0
    | succ k => exact hm' (k + 1)

/-- **The constant chain** `X → X → ⋯` starting at `X`, with identity steps (blueprint
`def:const-chain`). It is the chain of the stages and steps (`ChainFrom.ofSteps`) whose stages are
all `X` and whose steps are all `id_X`; the steps are given by cases on the index, as the objects of
a chain are (`chainObj`). In the category of models it is the chain of the presentation of an
identity that attaches no cells (`Models/Enlargement.lean`). -/
def ChainFrom.const (X : C.Obj) : ChainFrom C X where
  next _ := X
  step
    | 0 => C.id X
    | _ + 1 => C.id X

/-- **The cocone of identities**, with vertex `X`, under the constant chain at `X` (blueprint
`def:const-chain`). It is the cocone of the legs `id_X` (`ChainFrom.ofStepsCocone`); its legs are
given by cases on the index, as the steps are. -/
def ChainFrom.constCocone (X : C.Obj) : (ChainFrom.const X).CoconeAt X where
  leg
    | 0 => C.id X
    | _ + 1 => C.id X
  leg_step
    | 0 => C.id_comp _
    | _ + 1 => C.id_comp _

/-- **The constant chain has its object as colimit** (blueprint `lem:const-chain-colimit`): the
cocone of identities under the constant chain at `X` is a colimit. The constant chain and its
cocone of identities are, by definition, the chain of the stages `X` and steps `id_X` and the cocone
of the legs `id_X`; these legs are a colimit cocone by `lem:chain-colimit-constant`, so the cocone
is a colimit by `lem:chain-of-steps`. -/
theorem ChainFrom.constCocone_isColimit (X : C.Obj) : (ChainFrom.constCocone X).IsColimit :=
  ChainFrom.ofStepsCocone_isColimit (isChainColimit_const X (fun _ => C.id X) (fun _ => rfl))

end HomotopyHypothesis.CategoryTheory
