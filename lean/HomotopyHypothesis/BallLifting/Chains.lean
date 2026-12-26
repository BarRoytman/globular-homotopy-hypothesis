import HomotopyHypothesis.BallLifting.Operations
import HomotopyHypothesis.Prerequisites.Presentable

/-!
# Homotopy lifting and colimits of chains

This file formalizes the first half of the section "Cocones of chains" (`sec:balllifting-chains`)
of the blueprint chapter "Homotopy lifting for balls" (`ch:balllifting`): the morphism induced on
the vertices by a morphism of chains whose components have homotopy lifting for balls has it too,
under smallness and separation (`BallShapes.hasBallLifting_of_chain_map`,
`lem:ball-lifting-chain-map`); and the first leg of a cocone of a chain whose steps have homotopy
lifting for balls has it too, under degeneracies and concatenation
(`BallDegeneracies.hasBallLifting_chain_leg_zero`, `lem:ball-lifting-chain`). The
relative cell complexes of the source inclusions are in `Complexes.lean`.

The formalization follows the blueprint. The cocones are not assumed to be colimits: the proofs
use the cocone equations, smallness and separation only.

## Background

A chain is given by its stages `X_i` (`obj i`) and steps `x_i : X_i → X_{i+1}` (`step i`). For
`m ≤ M`, `chainUp obj step h` (with `h : m ≤ M`) is the composite `x_{m,M} : X_m → X_M` of the
steps (`Prerequisites/Chain.lean`, `def:chain-composite`), with `x_{m,m} = id`, `x_{m,m+1} = x_m`
and `x_{l,M} ∘ x_{m,l} = x_{m,M}` (`chainUp_refl`, `chainUp_succ`, `chainUp_trans`,
`lem:chain-composite`); legs `λ_i : X_i → B` with `λ_{i+1} ∘ x_i = λ_i` satisfy
`λ_M ∘ x_{m,M} = λ_m` (`leg_comp_chainUp`, `lem:chain-steps-cocone-composite`), and a morphism of
chains `f_i` satisfies `f_M ∘ x_{m,M} = y_{m,M} ∘ f_m` (`chainUp_natural`,
`lem:chain-map-composite`), both in `Prerequisites/ChainSteps.lean`. An object `P` is small for
the legs `λ` (`IsSmallFor λ P`, `def:small-for-cocone`) if every morphism `P → B` factors as
`λ_k ∘ g`, and separated for them (`IsSeparatedFor obj step λ P`, `def:separated-for-cocone`) if two
morphisms `P → X_k` identified by `λ_k` are identified by some `x_{k,M}`
(`Prerequisites/Presentable.lean`). Ball shapes, cells, homotopy lifting for balls
(`HasBallLifting`), degeneracies and concatenation are recalled in `Shapes.lean` and
`Operations.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- **Morphisms of chains** (blueprint `lem:ball-lifting-chain-map`). Let `S` be ball shapes in
`C`. Let `(X_i, x_i)` and `(Y_i, y_i)` be chains with legs `λ_i : X_i → X'` and `μ_i : Y_i → Y'`
satisfying `λ_{i+1} ∘ x_i = λ_i` and `μ_{i+1} ∘ y_i = μ_i`, let `f_i : X_i → Y_i` be morphisms with
`f_{i+1} ∘ x_i = y_i ∘ f_i`, all in `W(S)`, and let `g : X' → Y'` satisfy `g ∘ λ_i = μ_i ∘ f_i`.
Suppose that every sphere `S^n` is small for `λ`, every ball `B^n` is small for `μ`, and every
sphere `S^n` is separated for `μ`. Then `g` lies in `W(S)`.

Proof. Let `(u, b)` be a lifting problem for `g`. Step 1: `u = λ_k ∘ u₀` and `b = μ_l ∘ b₀`
(smallness); at the stage `m = k + l`, `u₁ = x_{k,m} ∘ u₀` and `b₁ = y_{l,m} ∘ b₀` satisfy
`λ_m ∘ u₁ = u` and `μ_m ∘ b₁ = b`. Step 2: `μ_m ∘ b₁ ∘ δ_n = g ∘ u = μ_m ∘ f_m ∘ u₁`, so separation
gives `M ≥ m` with `y_{m,M} ∘ b₁ ∘ δ_n = y_{m,M} ∘ f_m ∘ u₁ = f_M ∘ x_{m,M} ∘ u₁`
(`lem:chain-map-composite`). Step 3: homotopy lifting for `f_M` at `(x_{m,M} ∘ u₁, y_{m,M} ∘ b₁)`
gives `a` and two cells; `λ_M ∘ a` solves the problem for `g`, with the cells pushed along `μ_M`
(`lem:ball-cell-comp`), since `λ_M ∘ x_{m,M} = λ_m`, `μ_M ∘ y_{m,M} = μ_m` and
`g ∘ λ_M = μ_M ∘ f_M`. -/
theorem BallShapes.hasBallLifting_of_chain_map (S : BallShapes C)
    {X Y : Nat → C.Obj} {x : (i : Nat) → C.Hom (X i) (X (i + 1))}
    {y : (i : Nat) → C.Hom (Y i) (Y (i + 1))} {X' Y' : C.Obj}
    {ℓ : (i : Nat) → C.Hom (X i) X'} {μ : (i : Nat) → C.Hom (Y i) Y'}
    (hℓ : ∀ i : Nat, C.comp (ℓ (i + 1)) (x i) = ℓ i)
    (hμ : ∀ i : Nat, C.comp (μ (i + 1)) (y i) = μ i)
    {f : (i : Nat) → C.Hom (X i) (Y i)}
    (hf : ∀ i : Nat, C.comp (f (i + 1)) (x i) = C.comp (y i) (f i))
    {g : C.Hom X' Y'} (hg : ∀ i : Nat, C.comp g (ℓ i) = C.comp (μ i) (f i))
    (hW : ∀ i : Nat, S.HasBallLifting (f i)) (hsS : ∀ n : Nat, IsSmallFor ℓ (S.sphere n))
    (hsB : ∀ n : Nat, IsSmallFor μ (S.ball n))
    (hsep : ∀ n : Nat, IsSeparatedFor Y y μ (S.sphere n)) :
    S.HasBallLifting g := by
  intro n u b hb
  -- Step 1: `u` and `b` come from stages; both are moved to the stage `m = k + l`.
  obtain ⟨k, u₀, hu₀⟩ := hsS n u
  obtain ⟨l, b₀, hb₀⟩ := hsB n b
  have hk : k ≤ k + l := Nat.le_add_right k l
  have hl : l ≤ k + l := Nat.le_add_left l k
  have hu₁ : C.comp (ℓ (k + l)) (C.comp (chainUp X x hk) u₀) = u :=
    Eq.trans (C.assoc _ _ _).symm
      (Eq.trans (congrArg (fun t => C.comp t u₀) (leg_comp_chainUp hℓ hk)) hu₀)
  have hb₁ : C.comp (μ (k + l)) (C.comp (chainUp Y y hl) b₀) = b :=
    Eq.trans (C.assoc _ _ _).symm
      (Eq.trans (congrArg (fun t => C.comp t b₀) (leg_comp_chainUp hμ hl)) hb₀)
  -- Step 2: separation at the stage `k + l`.
  have hsame : C.comp (μ (k + l)) (C.comp (C.comp (chainUp Y y hl) b₀) (S.bdry n))
      = C.comp (μ (k + l)) (C.comp (f (k + l)) (C.comp (chainUp X x hk) u₀)) := by
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) hb₁) ?_
    refine Eq.trans hb ?_
    refine Eq.trans (congrArg (fun t => C.comp g t) hu₁.symm) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t _) (hg (k + l))) ?_
    exact C.assoc _ _ _
  obtain ⟨M, hM, hsep'⟩ := hsep n (k + l) _ _ hsame
  -- Step 3: homotopy lifting for `f_M` at `(x_{m,M} ∘ u₁, y_{m,M} ∘ b₁)`.
  have hprob : C.comp (C.comp (chainUp Y y hM) (C.comp (chainUp Y y hl) b₀)) (S.bdry n)
      = C.comp (f M) (C.comp (chainUp X x hM) (C.comp (chainUp X x hk) u₀)) := by
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans hsep' ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t _) (chainUp_natural hf hM).symm) ?_
    exact C.assoc _ _ _
  obtain ⟨a, ha, ⟨H, hH⟩, ⟨H', hH'⟩⟩ := hW M n _ _ hprob
  -- The solution `λ_M ∘ a`, and the cells pushed along `μ_M`.
  have hla : C.comp (C.comp (ℓ M) a) (S.bdry n) = u := by
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (ℓ M) t) ha) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t _) (leg_comp_chainUp hℓ hM)) hu₁
  have e₁ : C.comp (μ M) (C.comp (chainUp Y y hM) (C.comp (chainUp Y y hl) b₀)) = b :=
    Eq.trans (C.assoc _ _ _).symm
      (Eq.trans (congrArg (fun t => C.comp t _) (leg_comp_chainUp hμ hM)) hb₁)
  have e₂ : C.comp (μ M) (C.comp (f M) a) = C.comp g (C.comp (ℓ M) a) :=
    Eq.trans (C.assoc _ _ _).symm
      (Eq.trans (congrArg (fun t => C.comp t a) (hg M).symm) (C.assoc _ _ _))
  have k₁ := hH.comp (μ M)
  have k₂ := hH'.comp (μ M)
  rw [e₁, e₂] at k₁ k₂
  exact ⟨C.comp (ℓ M) a, hla, ⟨_, k₁⟩, ⟨_, k₂⟩⟩

/-- **The first leg of a cocone of a chain** (blueprint `lem:ball-lifting-chain`). Let `S` be ball
shapes in `C` with degeneracies `ρ` and concatenation of cells, let `(X_i, x_i)` be a chain whose
steps lie in `W(S)`, and let `λ_i : X_i → B` be
legs with `λ_{i+1} ∘ x_i = λ_i`. Suppose that every ball `B^n` is small for `λ` and every sphere
`S^n` is separated for `λ`. Then `λ_0 : X_0 → B` lies in `W(S)`.

Proof. The composites `x_{0,i}` lie in `W(S)`, by induction on `i`: `x_{0,0} = id`
(`lem:ball-lifting-identity`) and `x_{0,i+1} = x_i ∘ x_{0,i}` (`lem:ball-lifting-comp`). They form
a morphism from the chain of identities on `X_0`, with legs `id`, to `(X_i, x_i)`, and `λ_0` is
the induced morphism (`lem:chain-steps-cocone-composite`). Every sphere is small for the legs
`id`, so `lem:ball-lifting-chain-map` applies. -/
theorem BallDegeneracies.hasBallLifting_chain_leg_zero {S : BallShapes C}
    (D : BallDegeneracies S) (hcat : S.HasConcatenation) {X : Nat → C.Obj}
    {x : (i : Nat) → C.Hom (X i) (X (i + 1))} {B : C.Obj}
    {ℓ : (i : Nat) → C.Hom (X i) B} (hℓ : ∀ i : Nat, C.comp (ℓ (i + 1)) (x i) = ℓ i)
    (hW : ∀ i : Nat, S.HasBallLifting (x i)) (hsB : ∀ n : Nat, IsSmallFor ℓ (S.ball n))
    (hsep : ∀ n : Nat, IsSeparatedFor X x ℓ (S.sphere n)) : S.HasBallLifting (ℓ 0) := by
  -- The composites `x_{0,i}` lie in `W(S)`.
  have hup : ∀ i : Nat, S.HasBallLifting (chainUp X x (Nat.zero_le i)) := by
    intro i
    induction i with
    | zero =>
      rw [chainUp_refl X x 0]
      exact D.hasBallLifting_id (X 0)
    | succ i ih =>
      have e : C.comp (x i) (chainUp X x (Nat.zero_le i)) = chainUp X x (Nat.zero_le (i + 1)) :=
        Eq.trans (congrArg (fun t => C.comp t (chainUp X x (Nat.zero_le i)))
          (chainUp_succ X x i).symm) (chainUp_trans X x (Nat.zero_le i) (Nat.le_succ i))
      rw [← e]
      exact S.hasBallLifting_comp hcat ih (hW i)
  -- The morphism of chains from the chain of identities on `X_0`.
  refine S.hasBallLifting_of_chain_map (X := fun _ => X 0) (x := fun _ => C.id (X 0))
    (ℓ := fun _ => C.id (X 0)) (f := fun i => chainUp X x (Nat.zero_le i))
    (fun _ => C.id_comp _) hℓ (fun i => ?_) (fun i => ?_) hup (fun n u => ⟨0, u, C.id_comp u⟩) hsB
    hsep
  · -- `x_{0,i+1} ∘ id = x_i ∘ x_{0,i}`.
    refine Eq.trans (C.comp_id _) ?_
    refine Eq.trans (chainUp_trans X x (Nat.zero_le i) (Nat.le_succ i)).symm ?_
    exact congrArg (fun t => C.comp t (chainUp X x (Nat.zero_le i))) (chainUp_succ X x i)
  · -- `λ_0 ∘ id = λ_i ∘ x_{0,i}`.
    exact Eq.trans (C.comp_id (ℓ 0)) (leg_comp_chainUp hℓ (Nat.zero_le i)).symm

end HomotopyHypothesis.CategoryTheory
