import HomotopyHypothesis.Prerequisites.Chain
import HomotopyHypothesis.Prerequisites.TransfiniteChain

/-!
# A chain indexed by `ℕ` as a chain of length `ℕ`

This file formalizes the end of the section "Chains of length I" of the Prerequisites chapter
(blueprint `sec:transfinite-chains`): the stages of length `ℕ` and their indices
(`def:nat-stages`), the chain of length `ℕ` of a chain indexed by `ℕ` and its cocones
(`def:chain-length-nat`), the comparison of colimits and of steps (`lem:omega-chain-transfinite`),
and the fact that a natural number is the successor of the stage before it (`lem:nat-pred-succ`).

The stages of length `ℕ` are the base `∗` (`none`) and the natural numbers `n` (`some n`). The index
`ν(s)` of a stage (`natIdx`) is `ν(∗) = 0` and `ν(n) = n + 1`, and the stage before `n` (`natPred`)
is `0⁻ = ∗` and `(k + 1)⁻ = k`. Let `X = X₀ → X₁ → ⋯` be a chain in a category `C` starting at `X`
(`def:chain`), with steps `x_n`. Its chain of length `ℕ` (`ChainFrom.toT`) has the object `X_{ν(s)}`
at the stage `s` and the composite `x_{ν(s),ν(t)}` of the steps as its morphism from `s` to `t`; a
cocone `γ` under the chain gives the cocone with legs `γ_{ν(s)}` (`ChainFrom.CoconeAt.toT`).
Colimit cocones go to colimit cocones (`ChainFrom.CoconeAt.toT_isColimit`), and the step
`x_n : X_n → X_{n+1}` is the morphism from the stage `n⁻` to the stage `n`
(`ChainFrom.step_eq_toT_none`, `ChainFrom.step_eq_toT_some`), of which `n` is the successor
(`natPred_isSucc`). The converse comparison of colimits is not formalized; no result uses it
(`rem:omega-chain-transfinite`).

The chapter "Towers and complexes of ordinal length" (`ch:transfinite`;
`Transfinite/TowersNat.lean`, `Transfinite/ComplexesNat.lean`) reads in this way a presentation
indexed by `ℕ` as a presentation of length `ℕ` with the same generators, those of step `n`
adjoined at the stage `n` from the stage `n⁻`.

## Background

Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom C X` starting at `X`
(`def:chain`) has objects `c.obj n`, with `c.obj 0 = X` and `c.obj (n + 1) = c.next n` by
definition, and steps `c.step n : X_n → X_{n+1}`; that a cocone `d : c.CoconeAt Z`
(`def:chain-cocone`) has legs `d.leg n : X_n → Z` with `d_{n+1} ∘ x_n = d_n`, and is a colimit
(`d.IsColimit`, `def:chain-colimit`) when every cocone factors through it by exactly one morphism;
that `chainUp c.obj c.step h`, for `h : m ≤ n`, is the composite `x_{m,n}` of the steps from `m` to
`n` (`def:chain-composite`), with `x_{n,n} = id` (`chainUp_refl`), `x_{n,n+1} = x_n`
(`chainUp_succ`) and `x_{m,k} ∘ x_{n,m} = x_{n,k}` (`chainUp_trans`, `lem:chain-composite`); and
that `d_m ∘ x_{n,m} = d_n` for a cocone `d` (`ChainFrom.CoconeAt.leg_chainUp`,
`lem:chain-cocone-composite`). Chains of length `I` (`TChainFrom`), their cocones and colimits are
those of `Prerequisites/TransfiniteChain.lean`; `WellOrder.nat` is `ℕ` with its usual order, and
`WellOrder.nat.stages` the well-ordered set of its stages (`Prerequisites/WellOrder.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **The index of a stage of length `ℕ`** (blueprint `def:nat-stages` (1)): `ν(∗) = 0` for the
base, and `ν(n) = n + 1` for the element `n`. -/
def natIdx : Option Nat → Nat
  | none => 0
  | some n => n + 1

/-- **The index respects the order** (blueprint `def:nat-stages` (1)): if `s ≤ t` as stages of
length `ℕ`, then `ν(s) ≤ ν(t)`. By cases on the two stages; no element lies at or below the base.
-/
theorem natIdx_le {s t : Option Nat} (h : WellOrder.nat.stages.le s t) : natIdx s ≤ natIdx t := by
  cases s with
  | none => exact Nat.zero_le _
  | some m =>
    cases t with
    | none =>
      cases h with
      | inl h' => exact False.elim h'
      | inr h' => exact absurd h' (Option.some_ne_none m)
    | some n =>
      cases h with
      | inl h' =>
        have hmn : m ≤ n := Nat.le_of_lt h'
        exact Nat.succ_le_succ hmn
      | inr h' =>
        have hmn : m = n := Option.some.inj h'
        exact Nat.succ_le_succ (Nat.le_of_eq hmn)

variable {C : Category.{u}} {X : C.Obj}

/-- The morphisms of the chain of length `ℕ` of a chain `c` indexed by `ℕ` (blueprint
`def:chain-length-nat` (1)): for stages `s ≤ t`, the composite `x_{ν(s),ν(t)}` of the steps of `c`.
It is given by cases on the two stages, so that in each case the objects of `c` at the indices are
the objects at the stages by definition; the case of an element at or below the base does not
occur. -/
noncomputable def ChainFrom.toTMap (c : ChainFrom C X) :
    {s t : Option Nat} → WellOrder.nat.stages.le s t →
      C.Hom (stageObj X c.next s) (stageObj X c.next t)
  | none, none, h => chainUp c.obj c.step (natIdx_le h)
  | none, some _, h => chainUp c.obj c.step (natIdx_le h)
  | some _, none, h => False.elim (Nat.not_succ_le_zero _ (natIdx_le h))
  | some _, some _, h => chainUp c.obj c.step (natIdx_le h)

/-- **The chain of length `ℕ` of a chain** (blueprint `def:chain-length-nat` (1)). For a chain `c`
starting at `X` with objects `X_n` and steps `x_n`, the chain of length `ℕ` starting at `X` with
the object `X_{ν(s)}` at the stage `s` (so `X_{n+1}` at the element `n`) and the composite
`x_{ν(s),ν(t)}` from `s` to `t ≥ s`. Its conditions are `x_{n,n} = id` and
`x_{m,k} ∘ x_{n,m} = x_{n,k}` (`lem:chain-composite`), case by case. -/
noncomputable def ChainFrom.toT (c : ChainFrom C X) : TChainFrom C WellOrder.nat X where
  next := c.next
  map := c.toTMap
  map_refl s _ := by
    cases s with
    | none => exact chainUp_refl c.obj c.step 0
    | some n => exact chainUp_refl c.obj c.step (n + 1)
  map_comp {s t r} h₁ h₂ _ := by
    cases s with
    | none =>
      cases t with
      | none =>
        cases r with
        | none => exact chainUp_trans c.obj c.step (natIdx_le h₁) (natIdx_le h₂)
        | some _ => exact chainUp_trans c.obj c.step (natIdx_le h₁) (natIdx_le h₂)
      | some m =>
        cases r with
        | none =>
          have hle : m + 1 ≤ 0 := natIdx_le h₂
          exact absurd hle (Nat.not_succ_le_zero m)
        | some _ => exact chainUp_trans c.obj c.step (natIdx_le h₁) (natIdx_le h₂)
    | some m =>
      cases t with
      | none =>
        have hle : m + 1 ≤ 0 := natIdx_le h₁
        exact absurd hle (Nat.not_succ_le_zero m)
      | some n =>
        cases r with
        | none =>
          have hle : n + 1 ≤ 0 := natIdx_le h₂
          exact absurd hle (Nat.not_succ_le_zero n)
        | some _ => exact chainUp_trans c.obj c.step (natIdx_le h₁) (natIdx_le h₂)

/-- The legs of the cocone of `def:chain-length-nat` (2): for a cocone `γ` under a chain indexed by
`ℕ` and a stage `s`, the leg `γ_{ν(s)}`, by cases on `s`. -/
def ChainFrom.CoconeAt.toTLeg {c : ChainFrom C X} {Z : C.Obj} (d : c.CoconeAt Z) :
    (s : Option Nat) → C.Hom (c.toT.obj s) Z
  | none => d.leg 0
  | some n => d.leg (n + 1)

/-- **The cocone of a cocone under a chain** (blueprint `def:chain-length-nat` (2)). For a cocone
`γ` with vertex `Z` under the chain `c`, the cocone under the chain of length `ℕ` of `c` with the
leg `γ_{ν(s)}` at the stage `s`. Its condition is `γ_{ν(t)} ∘ x_{ν(s),ν(t)} = γ_{ν(s)}`
(`lem:chain-cocone-composite`). -/
noncomputable def ChainFrom.CoconeAt.toT {c : ChainFrom C X} {Z : C.Obj} (d : c.CoconeAt Z) :
    c.toT.CoconeAt Z where
  leg := d.toTLeg
  leg_map {s t} h := by
    cases s with
    | none =>
      cases t with
      | none => exact d.leg_chainUp (natIdx_le h)
      | some _ => exact d.leg_chainUp (natIdx_le h)
    | some m =>
      cases t with
      | none =>
        have hle : m + 1 ≤ 0 := natIdx_le h
        exact absurd hle (Nat.not_succ_le_zero m)
      | some _ => exact d.leg_chainUp (natIdx_le h)

/-- Among the stages of length `ℕ`, every element `m` is at or above the element `0`. It is used
for `lem:nat-pred-succ` and has no blueprint node of its own. -/
theorem nat_some_zero_le (m : Nat) : WellOrder.nat.stages.le (some 0) (some m) := by
  cases Nat.eq_or_lt_of_le (Nat.zero_le m) with
  | inl h => exact Or.inr (congrArg some h)
  | inr h => exact Or.inl h

/-- Among the stages of length `ℕ`, every element `m` above the element `k` is at or above
`k + 1`. It is used for `lem:nat-pred-succ` and has no blueprint node of its own. -/
theorem nat_some_succ_le (k m : Nat) (hr : WellOrder.nat.stages.lt (some k) (some m)) :
    WellOrder.nat.stages.le (some (k + 1)) (some m) := by
  have hle : k + 1 ≤ m := Nat.succ_le_of_lt hr
  cases Nat.eq_or_lt_of_le hle with
  | inl h => exact Or.inr (congrArg some h)
  | inr h => exact Or.inl h

/-- **The stage before a natural number** (blueprint `def:nat-stages` (2)): `0⁻ = ∗` and
`(k + 1)⁻ = k`. Its index `ν(n⁻)` is `n`, the index of the source of the step `x_n`
(`rem:omega-chain-transfinite`). -/
def natPred : Nat → Option Nat
  | 0 => none
  | k + 1 => some k

/-- **A natural number is the successor of the stage before it** (blueprint `lem:nat-pred-succ`):
for every `n`, the stage `n` of length `ℕ` is the successor of `n⁻`. By cases on `n`: `n⁻ < n`,
and every stage above `n⁻` is an element at or above `n`. -/
theorem natPred_isSucc : ∀ n : Nat, WellOrder.nat.stages.IsSucc (natPred n) (some n) := by
  intro n
  cases n with
  | zero =>
    refine ⟨trivial, fun r hr => ?_⟩
    cases r with
    | none => exact False.elim hr
    | some m => exact nat_some_zero_le m
  | succ k =>
    refine ⟨Nat.lt_succ_self k, fun r hr => ?_⟩
    cases r with
    | none => exact False.elim hr
    | some m => exact nat_some_succ_le k m hr

/-- **A chain indexed by `ℕ` as a chain of length `ℕ`**, part (2) for `x_0` (blueprint
`lem:omega-chain-transfinite`): the step `x_0 : X_0 → X_1` is the morphism of the chain of length
`ℕ` from the base `∗ = 0⁻` to the stage `0`, since `x_{0,1} = x_0`. The inequality `∗ ≤ 0` in the
statement is the one given by `natPred_isSucc 0`, as in the towers of length `ℕ`
(`Transfinite/TowersNat.lean`); any proof of it gives the same morphism. -/
theorem ChainFrom.step_eq_toT_none (c : ChainFrom C X) :
    c.step 0 = c.toT.map (WellOrder.nat.stages.le_of_lt (natPred_isSucc 0).left) :=
  (chainUp_succ c.obj c.step 0).symm

/-- **A chain indexed by `ℕ` as a chain of length `ℕ`**, part (2) for `x_{k+1}` (blueprint
`lem:omega-chain-transfinite`): the step `x_{k+1} : X_{k+1} → X_{k+2}` is the morphism of the chain
of length `ℕ` from the stage `k = (k + 1)⁻` to the stage `k + 1`, since `x_{k+1,k+2} = x_{k+1}`.
The inequality in the statement is the one given by `natPred_isSucc (k + 1)`. The two cases are
stated separately because the object at `n⁻` is `X_n` only after a case distinction on `n`
(`rem:omega-chain-transfinite`). -/
theorem ChainFrom.step_eq_toT_some (c : ChainFrom C X) (k : Nat) :
    c.step (k + 1) = c.toT.map (WellOrder.nat.stages.le_of_lt (natPred_isSucc (k + 1)).left) :=
  (chainUp_succ c.obj c.step (k + 1)).symm

/-- A cocone `δ` under the chain of length `ℕ` of a chain `c` indexed by `ℕ`, read as a cocone
`δ'` under `c`: `δ'_0 = δ_∗` and `δ'_{k+1} = δ_k`. The condition at the step `x_n` is the cocone
condition of `δ` for the stages `n⁻ ≤ n`, by part (2) of `lem:omega-chain-transfinite`. It is used
in the proof of part (1) and has no blueprint node of its own. -/
noncomputable def TChainFrom.CoconeAt.ofT {c : ChainFrom C X} {Z : C.Obj}
    (e : c.toT.CoconeAt Z) : c.CoconeAt Z where
  leg n := match n with
    | 0 => e.leg none
    | k + 1 => e.leg (some k)
  leg_step n := by
    cases n with
    | zero =>
      have hle : WellOrder.nat.stages.le none (some 0) := Or.inl trivial
      have hstep : c.step 0 = c.toT.map hle := c.step_eq_toT_none
      have he : C.comp (e.leg (some 0)) (c.toT.map hle) = e.leg none := e.leg_map hle
      refine Eq.trans ?_ he
      exact congrArg (fun m => C.comp (e.leg (some 0)) m) hstep
    | succ k =>
      have hle : WellOrder.nat.stages.le (some k) (some (k + 1)) := Or.inl (Nat.lt_succ_self k)
      have hstep : c.step (k + 1) = c.toT.map hle := c.step_eq_toT_some k
      have he : C.comp (e.leg (some (k + 1))) (c.toT.map hle) = e.leg (some k) := e.leg_map hle
      refine Eq.trans ?_ he
      exact congrArg (fun m => C.comp (e.leg (some (k + 1))) m) hstep

/-- **A chain indexed by `ℕ` as a chain of length `ℕ`**, part (1) (blueprint
`lem:omega-chain-transfinite`): if `γ` is a colimit cocone under the chain `c`, then the cocone
`ChainFrom.CoconeAt.toT γ` under the chain of length `ℕ` of `c` is a colimit. A cocone `δ` under
the chain of length `ℕ` is read as a cocone under `c` (`TChainFrom.CoconeAt.ofT`), and the
mediating morphism out of the vertex of `γ` and its uniqueness are read back by cases on the stage.
-/
theorem ChainFrom.CoconeAt.toT_isColimit {c : ChainFrom C X} {Z : C.Obj} {d : c.CoconeAt Z}
    (hd : d.IsColimit) : d.toT.IsColimit := by
  intro V e
  -- The mediating morphism `m` out of the vertex of `γ`, for `δ` read as a cocone under `c`.
  obtain ⟨m, hm, hmu⟩ := hd V (TChainFrom.CoconeAt.ofT e)
  refine ⟨m, fun s => ?_, fun m' hm' => hmu m' (fun n => ?_)⟩
  · cases s with
    | none => exact hm 0
    | some k => exact hm (k + 1)
  · cases n with
    | zero => exact hm' none
    | succ k => exact hm' (some k)

end HomotopyHypothesis.CategoryTheory
