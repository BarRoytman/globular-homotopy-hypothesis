import HomotopyHypothesis.Cellular.Tower

/-!
# The composites of the steps of a chain of globular extensions

This file formalizes def:tower-composite, lem:tower-composite-laws and lem:tower-composite-leg of
the section "Towers and cellular extensions" (`sec:towers`) of the blueprint chapter "Cellular
globular extensions".

For a chain `C = C_0 → C_1 → ⋯` of globular extensions with steps `F_ℓ : C_ℓ → C_{ℓ+1}`,
`chainUpTo c ℓ : C → C_ℓ` is the composite `F_{<ℓ}` of the first `ℓ` steps, defined by
recursion on `ℓ` (`F_{<0} = id`, `F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}`), and `chainH c h : C_ℓ → C_s`, for
`h : ℓ ≤ s`, is the composite `F_{ℓ,s}` of the steps from `ℓ` to `s` (`chainUp` of
Prerequisites/Chain.lean read in the category of globular extensions). The two are related
by `F_{ℓ,s} ∘ F_{<ℓ} = F_{<s}` and by one more step at either end. For a presentation
`(T, λ)` of a relative cellular morphism `F : C → D`, with legs `λ_ℓ : C_ℓ → D`,
`λ_ℓ ∘ F_{<ℓ} = F` (`RelCellular.legUpTo`).

Why two composites: `chainUpTo` is defined by recursion, so it reduces on `0` and on
`ℓ + 1`, which the gluing of models along a tower needs; `chainH` is the general composite
along a climb, with the laws of Prerequisites/Chain.lean. The two do not agree
definitionally for a variable `ℓ`; `chainUpTo_eq` relates them.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The composite of the first steps (blueprint def:tower-composite (1)). For a chain `c` of
globular extensions starting at `C`, with objects `C_ℓ` and steps `F_ℓ : C_ℓ → C_{ℓ+1}`, the
morphism `F_{<ℓ} : C → C_ℓ` defined by recursion on `ℓ`: `F_{<0} = id_C` and
`F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}`. -/
def chainUpTo {C : GlobularExtension} (c : ChainFrom extCat C) :
    (ℓ : Nat) → GlobularFunctor C (c.obj ℓ)
  | 0 => GlobularFunctor.id C
  | ℓ + 1 => GlobularFunctor.comp (c.step ℓ) (chainUpTo c ℓ)

/-- The composite of the steps from `ℓ` to `s` (blueprint def:tower-composite (2)). For a chain
`c` of globular extensions and natural numbers `ℓ ≤ s`, the morphism `F_{ℓ,s} : C_ℓ → C_s`: the
composite of def:chain-composite, for the objects `C_ℓ` and steps `F_ℓ` of `c` in the category
of globular extensions. -/
noncomputable def chainH {C : GlobularExtension} (c : ChainFrom extCat C) {ℓ s : Nat}
    (h : ℓ ≤ s) : GlobularFunctor (c.obj ℓ) (c.obj s) :=
  chainUp (C := extCat) c.obj c.step h

/-- Laws of the composites, first law (blueprint lem:tower-composite-laws (1)). For a chain `c`
of globular extensions starting at `C` and natural numbers `ℓ ≤ s`,
`F_{ℓ,s} ∘ F_{<ℓ} = F_{<s}`. The proof is by induction on a climb from `ℓ` to `s`: each step
composes on the left of both sides. -/
theorem chainUpTo_eq {C : GlobularExtension} (c : ChainFrom extCat C) {ℓ s : Nat}
    (h : ℓ ≤ s) : GlobularFunctor.comp (chainH c h) (chainUpTo c ℓ) = chainUpTo c s := by
  have hclimb : ∀ {t : Nat} (p : Climb ℓ t),
      GlobularFunctor.comp (climbHom (C := extCat) c.obj c.step p) (chainUpTo c ℓ)
        = chainUpTo c t := by
    intro t p
    induction p with
    | refl => rfl
    | step p ih => exact congrArg (fun G => GlobularFunctor.comp (c.step _) G) ih
  refine Nonempty.elim (Climb.nonempty h) (fun p => ?_)
  have hp : chainH c h = climbHom (C := extCat) c.obj c.step p :=
    chainUp_eq (C := extCat) c.obj c.step p
  rw [hp]
  exact hclimb p

/-- Laws of the composites, one more step at the top (blueprint lem:tower-composite-laws (2)).
For a chain `c` of globular extensions and natural numbers `ℓ ≤ s`,
`F_{ℓ,s+1} = F_s ∘ F_{ℓ,s}`; it follows from the laws `chainUp_trans` and `chainUp_succ` of
Prerequisites/Chain.lean. -/
theorem chainH_succ {C : GlobularExtension} (c : ChainFrom extCat C) {ℓ s : Nat}
    (h : ℓ ≤ s) :
    chainH c (Nat.le_succ_of_le h) = GlobularFunctor.comp (c.step s) (chainH c h) := by
  have h1 := chainUp_trans (C := extCat) c.obj c.step h (Nat.le_succ s)
  have h2 := chainUp_succ (C := extCat) c.obj c.step s
  refine Eq.trans h1.symm ?_
  exact congrArg (fun G => GlobularFunctor.comp G (chainH c h)) h2

/-- Laws of the composites, one more step at the bottom (blueprint lem:tower-composite-laws (3)).
For a chain `c` of globular extensions and natural numbers `ℓ`, `s` with `ℓ + 1 ≤ s`,
`F_{ℓ+1,s} ∘ F_ℓ = F_{ℓ,s}`; it follows from `chainUp_trans` and `chainUp_succ`. -/
theorem chainH_step {C : GlobularExtension} (c : ChainFrom extCat C) {ℓ s : Nat}
    (h : ℓ + 1 ≤ s) :
    GlobularFunctor.comp (chainH c h) (c.step ℓ) = chainH c (Nat.le_of_succ_le h) := by
  have h1 := chainUp_trans (C := extCat) c.obj c.step (Nat.le_succ ℓ) h
  have h2 := chainUp_succ (C := extCat) c.obj c.step ℓ
  refine Eq.trans ?_ h1
  exact (congrArg (fun G => GlobularFunctor.comp (chainH c h) G) h2).symm

/-- A leg after the composite of the first steps (blueprint lem:tower-composite-leg). Let
`F : C → D` be a morphism of globular extensions and `(T, λ)` a presentation of `F` as a relative
cellular morphism, where `T` has steps `F_ℓ : C_ℓ → C_{ℓ+1}` and `λ` has legs `λ_ℓ : C_ℓ → D`.
Then `λ_ℓ ∘ F_{<ℓ} = F` for every natural number `ℓ`. The proof is by induction on `ℓ`:
`λ_0 = F` is part of the presentation, and `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` is the cocone equation. -/
theorem RelCellular.legUpTo {C D : GlobularExtension} {F : GlobularFunctor C D}
    (P : RelCellular F) :
    ∀ ℓ : Nat, GlobularFunctor.comp (P.cocone.leg ℓ) (chainUpTo P.tower.chain ℓ) = F := by
  intro ℓ
  induction ℓ with
  | zero => exact P.leg_zero
  | succ ℓ ih =>
    exact Eq.trans (congrArg (fun G => GlobularFunctor.comp G (chainUpTo P.tower.chain ℓ))
      (P.cocone.leg_step ℓ)) ih

end HomotopyHypothesis.Globular
