import HomotopyHypothesis.Prerequisites.Category
import HomotopyHypothesis.Prerequisites.Iso

/-!
# Chains

This file formalizes the section "Chains" (`sec:chains`) of the Prerequisites chapter: chains
starting at an object (blueprint `def:chain`, `ChainFrom`), cocones under them and their push
along a morphism (`def:chain-cocone`, `def:chain-cocone-push`), colimits of chains
(`def:chain-colimit`) with their mediating morphisms (`lem:chain-colimit-desc`) and the uniqueness
of morphisms out of a colimit (`lem:chain-colimit-hom-ext`); then climbs (`def:climb`,
`lem:climb-unique`), the composites of the steps of a chain (`def:chain-composite`,
`lem:chain-composite-climb`, `lem:chain-composite`), and the compatibility with these composites
of morphisms compatible with the steps (`lem:chain-steps-cocone-composite`), in particular of the
legs of a cocone (`lem:chain-cocone-composite`, `lem:chain-cocone-step`).

A chain `X = X₀ → X₁ → X₂ → ⋯` is given by its successor maps, and it starts at a named object:
`ChainFrom C X` has `obj 0 = X` by definition, so a construction relative to `X` needs no
identification of its first stage with `X` (`rem:chain`). The vertex of a cocone is a parameter
(`CoconeAt`), and `CoconeAt.IsColimit` is the universal property against every other cocone
with any vertex. Compatibility with the composites of several steps is not part of the data of a
cocone: it follows from the successor equations by induction on the climb (`leg_comp_chainUp`,
`CoconeAt.leg_chainUp`). The uniqueness of colimits of chains and their push along an isomorphism
are read from those of colimits of diagrams through the diagram of the chain over ℕ, in
`Prerequisites/ChainColimitUnique.lean` (`rem:directed-overlaps`).

A climb from `n` to `m` is a string of successor steps; there is exactly one if `n ≤ m` and none
otherwise. `climbHom` composes the steps along a climb, and `chainUp h`, for `h : n ≤ m`, is the
composite `x_{n,m}` along the climb from `n` to `m`. The composites take the objects and the
steps of a chain as two separate functions `obj` and `step`, not as a `ChainFrom`
(`rem:chain-unbundled`): the objects of a `ChainFrom` are given by cases on `n` (`chainObj`), so
a tower defined by recursion on `n`, such as the tower of the reflection (`reflStage`,
`Prerequisites/Reflect.lean`), would be a `ChainFrom` only up to a case split on `n`. A chain
`c : ChainFrom C X` supplies the two functions as `c.obj` and `c.step`, by definition.

Chains are indexed by the natural numbers. Chains of length `I`, for a well-ordered set `I`, are
in `Prerequisites/TransfiniteChain.lean`. For cell complexes nothing is lost: a presentation of
any well-ordered length can be replaced by one indexed by the natural numbers that attaches the
same cells (`thm:omega-suffices-ext`, `exists_relCellular_of_transfinite`, in
`Transfinite/ExtOmega.lean`; `thm:omega-suffices-models`, `exists_relCellComplex_of_transfinite`,
in `Transfinite/ModelOmega.lean`; `cor:transfinite-iff`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- The objects of a chain starting at `X`, given the objects after the first (`def:chain`):
`X_0 = X` and `X_{n+1} = next n`. -/
def chainObj {C : Category.{u}} (X : C.Obj) (next : Nat → C.Obj) : Nat → C.Obj
  | 0 => X
  | n + 1 => next n

/-- The sequence `chainObj X next` of the objects of a chain starting at `X` has `X` at `0`, by
definition (the first case of `def:chain`; no blueprint node of its own). -/
theorem chainObj_zero {C : Category.{u}} (X : C.Obj) (next : Nat → C.Obj) :
    chainObj X next 0 = X := rfl

/-- The sequence `chainObj X next` of the objects of a chain starting at `X`, whose objects after
the first are `next 0, next 1, …`, has `next n` at `n + 1`, by definition (the second case of
`def:chain`; no blueprint node of its own). -/
theorem chainObj_succ {C : Category.{u}} (X : C.Obj) (next : Nat → C.Obj) (n : Nat) :
    chainObj X next (n + 1) = next n := rfl

/-- **Chain** starting at `X` (blueprint `def:chain`): a sequence `X = X₀ → X₁ → X₂ → ⋯`, given by
the objects `next n = X_{n+1}` after the first and the steps `x_n = step n : X_n → X_{n+1}`. -/
structure ChainFrom (C : Category.{u}) (X : C.Obj) where
  next : Nat → C.Obj
  step : (n : Nat) → C.Hom (chainObj X next n) (next n)

/-- The `n`-th object `X_n` of a chain (`def:chain`). -/
def ChainFrom.obj {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X) (n : Nat) : C.Obj :=
  chainObj X c.next n

/-- The object `X_0` of a chain starting at `X` is `X`, by definition (`def:chain`; no blueprint
node of its own). -/
theorem ChainFrom.obj_zero {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X) :
    c.obj 0 = X := rfl

/-- The object `X_{n+1}` of a chain `c` starting at `X` is `c.next n`, by definition: a chain is
given by the objects `c.next 0, c.next 1, …` that follow `X` (`def:chain`; no blueprint node of its
own). -/
theorem ChainFrom.obj_succ {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X) (n : Nat) :
    c.obj (n + 1) = c.next n := rfl

/-- **Cocone under a chain** with vertex `Z` (blueprint `def:chain-cocone`): a leg
`γ_n : X_n → Z` from every object, with `γ_{n+1} ∘ x_n = γ_n` for every `n`. -/
structure ChainFrom.CoconeAt {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X)
    (Z : C.Obj) where
  leg : (n : Nat) → C.Hom (c.obj n) Z
  leg_step : ∀ n : Nat, C.comp (leg (n + 1)) (c.step n) = leg n

/-- **Colimit of a chain** (blueprint `def:chain-colimit`): the cocone `d` with vertex `Z` is a
colimit if every cocone `e` with vertex `W` is reached from it by exactly one morphism
`m : Z → W` compatible with the legs, `m ∘ d_n = e_n` for every `n`. -/
def ChainFrom.CoconeAt.IsColimit {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X} {Z : C.Obj}
    (d : c.CoconeAt Z) : Prop :=
  ∀ (W : C.Obj) (e : c.CoconeAt W), ∃ m : C.Hom Z W,
    (∀ n : Nat, C.comp m (d.leg n) = e.leg n) ∧
      ∀ m' : C.Hom Z W, (∀ n : Nat, C.comp m' (d.leg n) = e.leg n) → m' = m

/-- The definition of a colimit of a chain, unfolded: a cocone `d` with vertex `Z` is a colimit
when for every cocone `e` with vertex `W` there is a morphism `m : Z → W` with `m ∘ d_n = e_n` for
every `n`, and every other such morphism equals it (`def:chain-colimit`; no blueprint node of its
own). -/
theorem ChainFrom.CoconeAt.isColimit_def {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z : C.Obj} (d : c.CoconeAt Z) :
    d.IsColimit ↔ ∀ (W : C.Obj) (e : c.CoconeAt W), ∃ m : C.Hom Z W,
      (∀ n : Nat, C.comp m (d.leg n) = e.leg n) ∧
        ∀ m' : C.Hom Z W, (∀ n : Nat, C.comp m' (d.leg n) = e.leg n) → m' = m :=
  Iff.rfl

/-- **The push of a cocone** along a morphism `m : Z → W` out of its vertex (blueprint
`def:chain-cocone-push`): the cocone with vertex `W` and legs `m ∘ d_n`. -/
def ChainFrom.CoconeAt.push {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X} {Z W : C.Obj}
    (d : c.CoconeAt Z) (m : C.Hom Z W) : c.CoconeAt W where
  leg n := C.comp m (d.leg n)
  leg_step n := Eq.trans (C.assoc m (d.leg (n + 1)) (c.step n))
    (congrArg (fun t => C.comp m t) (d.leg_step n))

/-- **Morphisms out of a colimit of a chain are determined by the legs** (blueprint
`lem:chain-colimit-hom-ext`): if `m ∘ d_n = m' ∘ d_n` for every `n`, then `m = m'`. -/
theorem ChainFrom.CoconeAt.IsColimit.hom_ext {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z : C.Obj} {d : c.CoconeAt Z} (hd : d.IsColimit) {W : C.Obj} (m m' : C.Hom Z W)
    (h : ∀ n : Nat, C.comp m (d.leg n) = C.comp m' (d.leg n)) : m = m' :=
  Exists.elim (hd W (d.push m)) fun _ hu =>
    Eq.trans (hu.right m (fun _ => rfl)) (hu.right m' (fun n => (h n).symm)).symm

/-- **The mediating morphism** `desc(d, e) : Z → W` from a colimit `d` to a cocone `e`
(blueprint `def:chain-colimit`), chosen from the existence clause of the universal property. -/
noncomputable def ChainFrom.CoconeAt.IsColimit.desc {C : Category.{u}} {X : C.Obj}
    {c : ChainFrom C X} {Z : C.Obj} {d : c.CoconeAt Z} (hd : d.IsColimit) {W : C.Obj}
    (e : c.CoconeAt W) : C.Hom Z W :=
  (hd W e).choose

/-- **The mediating morphism is compatible with the legs** (blueprint `lem:chain-colimit-desc`):
`desc(d, e) ∘ d_n = e_n` for every `n`, the first clause of the existence statement from which
`desc` is chosen. -/
theorem ChainFrom.CoconeAt.IsColimit.desc_leg {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z : C.Obj} {d : c.CoconeAt Z} (hd : d.IsColimit) {W : C.Obj} (e : c.CoconeAt W)
    (n : Nat) : C.comp (hd.desc e) (d.leg n) = e.leg n :=
  (hd W e).choose_spec.left n

/-- **Climb** from `n` to `m` (blueprint `def:climb`): a string of successor steps, either the
empty climb from `n` to `n` or a climb from `n` to `m` followed by one step to `m + 1`. -/
inductive Climb (n : Nat) : Nat → Type
  | refl : Climb n n
  | step {m : Nat} : Climb n m → Climb n (m + 1)

/-- **A climb forces `n ≤ m`** (blueprint `lem:climb-unique`): if there is a climb from `n` to
`m`, then `n ≤ m`. -/
theorem Climb.le {n : Nat} : {m : Nat} → Climb n m → n ≤ m
  | _, Climb.refl => Nat.le_refl n
  | _, Climb.step p => Nat.le_succ_of_le (Climb.le p)

/-- **Climbs are unique** (blueprint `lem:climb-unique`): there is at most one climb from `n` to
`m`. Proof: by induction on `p` and case analysis on `q`; in the two mixed cases `Climb.le` would
give `m + 1 ≤ m`. -/
theorem Climb.eq {n : Nat} : ∀ {m : Nat} (p q : Climb n m), p = q := by
  intro m p
  induction p with
  | refl =>
    intro q
    cases q with
    | refl => rfl
    | step q' => exact absurd (Climb.le q') (Nat.not_succ_le_self _)
  | step p ih =>
    intro q
    cases q with
    | refl => exact absurd (Climb.le p) (Nat.not_succ_le_self _)
    | step q' => exact congrArg Climb.step (ih q')

/-- **Climbs exist** (blueprint `lem:climb-unique`): there is a climb from `n` to `m` whenever
`n ≤ m`. Proof: by induction on the proof of `n ≤ m`. -/
theorem Climb.nonempty {n m : Nat} (h : n ≤ m) : Nonempty (Climb n m) := by
  induction h with
  | refl => exact ⟨Climb.refl⟩
  | step _ ih => exact Nonempty.elim ih (fun p => ⟨Climb.step p⟩)

/-- **Concatenation of climbs** (blueprint `def:climb`): first `p`, then `q`. -/
def Climb.trans {n m : Nat} : {k : Nat} → Climb n m → Climb m k → Climb n k
  | _, p, Climb.refl => p
  | _, p, Climb.step q => Climb.step (Climb.trans p q)

section

variable {C : Category.{u}} (obj : Nat → C.Obj) (step : (n : Nat) → C.Hom (obj n) (obj (n + 1)))

/-- **The composite along a climb** (blueprint `def:chain-composite`): for objects `X_n`
(`obj n`) and steps `x_n : X_n → X_{n+1}` (`step n`), the identity along the empty climb, and
`x_m` after the composite along `p` for the climb `p` from `n` to `m` extended to `m + 1`. -/
def climbHom {n : Nat} : {m : Nat} → Climb n m → C.Hom (obj n) (obj m)
  | _, Climb.refl => C.id (obj n)
  | _, Climb.step (m := m) p => C.comp (step m) (climbHom p)

/-- **The composite along a concatenation** (blueprint `lem:chain-composite-climb`): the composite
along `p` followed by `q` is the composite along `q` after the composite along `p`. Proof: by
induction on `q`. -/
theorem climbHom_trans {n m : Nat} (p : Climb n m) : ∀ {k : Nat} (q : Climb m k),
    climbHom obj step (p.trans q) = C.comp (climbHom obj step q) (climbHom obj step p) := by
  intro k q
  induction q with
  | refl => exact (C.id_comp (climbHom obj step p)).symm
  | step q ih =>
    exact Eq.trans (congrArg (fun t => C.comp (step _) t) ih) (C.assoc _ _ _).symm

/-- **The composite of the steps** `x_{n,m} : X_n → X_m`, for `n ≤ m` (blueprint
`def:chain-composite`): the composite along a chosen climb from `n` to `m`. The choice does not
matter, since there is only one climb (`chainUp_eq`). -/
noncomputable def chainUp {n m : Nat} (h : n ≤ m) : C.Hom (obj n) (obj m) :=
  climbHom obj step (Classical.choice (Climb.nonempty h))

/-- **The composite of the steps along any climb** (blueprint `lem:chain-composite-climb`): for
every climb `p` from `n` to `m`, the composite `x_{n,m}` is the composite along `p`. The
inequality `n ≤ m` is not a separate hypothesis: the climb gives it (`Climb.le p`). Since any two
proofs of `n ≤ m` are equal, the equation applies to `chainUp` at every proof of `n ≤ m`. -/
theorem chainUp_eq {n m : Nat} (p : Climb n m) :
    chainUp obj step (Climb.le p) = climbHom obj step p :=
  congrArg (climbHom obj step) (Climb.eq _ p)

/-- **The composite from `n` to `n` is the identity** (blueprint `lem:chain-composite`):
`x_{n,n} = id_{X_n}`. -/
theorem chainUp_refl (n : Nat) : chainUp obj step (Nat.le_refl n) = C.id (obj n) :=
  chainUp_eq obj step Climb.refl

/-- **The composite from `n` to `n + 1` is the step** (blueprint `lem:chain-composite`):
`x_{n,n+1} = x_n`. -/
theorem chainUp_succ (n : Nat) : chainUp obj step (Nat.le_succ n) = step n :=
  Eq.trans (chainUp_eq obj step (Climb.step Climb.refl)) (C.comp_id (step n))

/-- **Composites of steps compose** (blueprint `lem:chain-composite`):
`x_{m,k} ∘ x_{n,m} = x_{n,k}` for `n ≤ m ≤ k`. Proof: with climbs `p` from `n` to `m` and `q` from
`m` to `k`, the three composites are those along `p`, `q` and the concatenation of `p` and `q`
(`climbHom_trans`). -/
theorem chainUp_trans {n m k : Nat} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    C.comp (chainUp obj step h₂) (chainUp obj step h₁)
      = chainUp obj step (Nat.le_trans h₁ h₂) := by
  refine Nonempty.elim (Climb.nonempty h₁) (fun p => ?_)
  refine Nonempty.elim (Climb.nonempty h₂) (fun q => ?_)
  rw [chainUp_eq obj step p, chainUp_eq obj step q, chainUp_eq obj step (p.trans q)]
  exact (climbHom_trans obj step p q).symm

end

/-- **A leg after a composite of steps** (blueprint `lem:chain-steps-cocone-composite`): for objects
`X_i` (`obj i`), steps `x_i : X_i → X_{i+1}` (`step i`) and morphisms `λ_i : X_i → B` with
`λ_{i+1} ∘ x_i = λ_i` for every `i`, `λ_s ∘ x_{m,s} = λ_m` for all `m ≤ s`, where `x_{m,s}` is the
composite of the steps from `m` to `s` (`chainUp`, `def:chain-composite`). Only the equations
`λ_{i+1} ∘ x_i = λ_i` are assumed, not a colimit property. Proof: by induction on the climb from
`m` to `s`, with one equation `λ_{k+1} ∘ x_k = λ_k` per step. -/
theorem leg_comp_chainUp {C : Category.{u}} {obj : Nat → C.Obj}
    {step : (i : Nat) → C.Hom (obj i) (obj (i + 1))} {B : C.Obj}
    {ℓ : (i : Nat) → C.Hom (obj i) B} (hleg : ∀ i : Nat, C.comp (ℓ (i + 1)) (step i) = ℓ i)
    {m s : Nat} (h : m ≤ s) : C.comp (ℓ s) (chainUp obj step h) = ℓ m := by
  have hclimb : ∀ {k : Nat} (p : Climb m k), C.comp (ℓ k) (climbHom obj step p) = ℓ m := by
    intro k p
    induction p with
    | refl => exact C.comp_id _
    | step p ih =>
      refine Eq.trans (C.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => C.comp t _) (hleg _)) ?_
      exact ih
  refine Nonempty.elim (Climb.nonempty h) (fun p => ?_)
  rw [chainUp_eq obj step p]
  exact hclimb p

/-- **A cocone is compatible with the composites of the steps** (blueprint
`lem:chain-cocone-composite`): `γ_m ∘ x_{n,m} = γ_n` for every cocone `γ` under a chain and all
`n ≤ m`. It is `leg_comp_chainUp` (`lem:chain-steps-cocone-composite`) for the objects, the steps and
the legs of the cocone, whose cocone equations are the hypotheses there. -/
theorem ChainFrom.CoconeAt.leg_chainUp {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z : C.Obj} (d : c.CoconeAt Z) {n m : Nat} (h : n ≤ m) :
    C.comp (d.leg m) (chainUp c.obj c.step h) = d.leg n :=
  leg_comp_chainUp d.leg_step h

/-- **A leg through one more step** (blueprint `lem:chain-cocone-step`):
`γ_{M+1} ∘ (x_M ∘ x_{k,M}) = γ_k` for every cocone `γ` and all `k ≤ M`. Proof: the cocone
equation at `M`, then `ChainFrom.CoconeAt.leg_chainUp`. It gives `RelCellComplex.leg_eq_leg_step`
(`Models/Complex.lean`, blueprint `lem:complex-leg-step`): for a relative cell complex with steps
`i_n` and legs `λ_n`, for `k ≤ M` and an element `z` of stage `k`,
`λ_k(z) = λ_{M+1}(i_M(i_{k,M}(z)))`. -/
theorem ChainFrom.CoconeAt.leg_succ_step_chainUp {C : Category.{u}} {X : C.Obj}
    {c : ChainFrom C X} {Z : C.Obj} (d : c.CoconeAt Z) {k M : Nat} (hkM : k ≤ M) :
    C.comp (d.leg (M + 1)) (C.comp (c.step M) (chainUp c.obj c.step hkM)) = d.leg k :=
  Eq.trans (C.assoc _ _ _).symm
    (Eq.trans (congrArg (fun t => C.comp t (chainUp c.obj c.step hkM)) (d.leg_step M))
      (d.leg_chainUp hkM))

end HomotopyHypothesis.CategoryTheory
