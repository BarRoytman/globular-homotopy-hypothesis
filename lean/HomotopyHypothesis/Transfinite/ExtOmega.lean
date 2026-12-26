import HomotopyHypothesis.Transfinite.ExtStage

/-!
# `ω` suffices for globular extensions

Let `I` be a well-ordered set and `P` a presentation of length `I` of a morphism `F : C → D` of
globular extensions as a relative cellular morphism (`def:transfinite-rel-cellular`). This file
proves that `F` has a presentation `R` as a relative cellular morphism, indexed by the natural
numbers (`def:rel-cellular`), together with a bijection `e` from the generators of `R` onto those
of `P` such that the packaged filler in `D` of every generator `r` of `R` is the filler of `e(r)`
read in `D`. There is no hypothesis on `C`. It formalizes the first half of the blueprint section
"`ω` suffices" (`sec:omega-suffices`): the definition `def:rounds-ext-omega`
(`omegaPresentation`), the lemma `lem:rounds-ext-omega-gens` (`omegaPresentation_genCell`) and the
theorem `thm:omega-suffices-ext` (`exists_relCellular_of_transfinite`, restated as
`TRelCellular.exists_relCellular` in `Transfinite/Main.lean`, which the blueprint's `\lean` tag
names).

The presentation `R` is the presentation of the rounds at the top (`sec:transfinite-rounds`,
`Transfinite/ExtLevels.lean` to `Transfinite/ExtStage.lean`): its step `n` adjoins exactly the
fillers `φ^⊤_{n,g}` for the generators `g` of `P` new at the round `S_n`, and its legs
`π^⊤_n : B^⊤_n → D` form a colimit cocone by `isChainColimit_top`. Its generators are the pairs
`(n, g)` with `g` new at `S_n`, and `e(n, g) = g`; `e` is injective because a generator is new at
one round at most (`new_unique`), and surjective because every generator is new at some round
(`exists_new`). The fillers are compared as packaged cells (`rem:transfinite-gen-cell`,
`rem:omega-suffices`). The rounds enter only this proof and the corresponding proof for models
(`Transfinite/ModelOmega.lean`); the statement mentions only presentations and their generators
read in `D` (`rem:rounds-local`).

## Background

Recall from `Cellular/Tower.lean` that a presentation `R : RelCellular F` (`def:rel-cellular`) has
a cellular tower `R.tower` from `C`, indexed by `ℕ`, and a colimit cocone `R.cocone` with vertex
`D` whose leg at `0` is `F`; its generators `R.tower.Gen` (`def:tower-generator`) are the pairs
`(n, j)` of a step `n` and an index `j` of the filler data of step `n`. Recall from
`Transfinite/Towers.lean` that the packaged filler in `D` of a generator `r = (n, j)` of `R` is
`R.genCell r`, the packaged cell of the image of its filler under the leg at `n + 1`
(`def:gen-filler-cell`), and that the filler in `D` of a generator `g` of a presentation `P` of
length `I`, adjoined at `st(g)`, is `P.genCell g`, the packaged cell of `λ_{st(g)}(h_g)`
(`def:transfinite-rel-cellular`, part (3)). `Function.Injective e` and `Function.Surjective e` say
that a function `e` is injective and surjective (Lean's core library).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Omega

variable {C D : GlobularExtension} {F : GlobularFunctor C D} {I : Type} {W : WellOrder I}

/-- The presentation of the rounds at the top (`def:rounds-ext-omega`). For a presentation `P` of
length `I` of `F : C → D`, the presentation of `F` as a relative cellular morphism
(`def:rel-cellular`) whose tower is the tower of the rounds at the top (`levelTower`), with steps
`b^⊤_n` and filler data `K_⊤(S_n)`, and whose cocone has the legs `π^⊤_n : B^⊤_n → D`
(`levelCocone`), a colimit cocone by `isChainColimit_top`. Its leg at `0` is
`π^⊤_0 = F_{*,⊤} = λ_* = F`. -/
noncomputable def omegaPresentation (P : TRelCellular W F) : RelCellular F where
  tower := levelTower P .top
  cocone := levelCocone P .top
  leg_zero := P.leg_base
  isColimit := ChainFrom.ofStepsCocone_isColimit (isChainColimit_top P)

/-- The generators of the presentation of the rounds, read in the target
(`lem:rounds-ext-omega-gens`). For a presentation `P` of length `I` of `F : C → D`, a natural number
`n` and `g ∈ N_⊤(S_n)`, the packaged filler in `D` of the generator `(n, g)` of
`omegaPresentation P` is the filler of `g` read in `D`: `π^⊤_{n+1}(φ^⊤_{n,g}) = λ_{st(g)}(h_g)` as
packaged cells (`Round.nextPi_φ` at the top). The proof is by cases on `n`, so that the filler data
of step `n` of the tower are those of the round `S_n` by definition (`rem:rounds-encoding`). -/
theorem omegaPresentation_genCell (P : TRelCellular W F) :
    ∀ (n : Nat) (g : (rounds P n).Index .top),
      (omegaPresentation P).genCell ⟨n, g⟩ = P.genCell g.val
  | 0, g => (rounds P 0).nextPi_φ .top g
  | k + 1, g => (rounds P (k + 1)).nextPi_φ .top g

/-- `ω` suffices for globular extensions (`thm:omega-suffices-ext`). Let `I` be a well-ordered set
with well-order `W` and `P` a presentation of length `I` of a morphism `F : C → D` of globular
extensions as a relative cellular morphism (`def:transfinite-rel-cellular`). Then there are a
presentation `R` of `F` as a relative cellular morphism (`def:rel-cellular`) and a bijection `e`
from the generators of `R` onto the generators of `P` (`def:tower-generator`,
`def:transfinite-tower-generator`) such that, for every generator `r` of `R`, the packaged filler
of `r` in `D` (`def:gen-filler-cell`) is the filler of `e(r)` read in `D`. There is no hypothesis
on `C`. In the proof `R` is `omegaPresentation P` and `e(n, g) = g`. The blueprint's `\lean` tag
names the restatement `TRelCellular.exists_relCellular` in `Transfinite/Main.lean`. -/
theorem exists_relCellular_of_transfinite (P : TRelCellular W F) :
    ∃ (R : RelCellular F) (e : R.tower.Gen → P.tower.Gen),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : R.tower.Gen, R.genCell r = P.genCell (e r) := by
  refine ⟨omegaPresentation P, fun r => r.2.val, fun a b hab => ?_, fun g => ?_,
    fun r => omegaPresentation_genCell P r.1 r.2⟩
  · -- Injectivity: a generator is new at one round at most.
    obtain ⟨n, g⟩ := a
    obtain ⟨n', g'⟩ := b
    have hval : g.val = g'.val := hab
    have hn' : (rounds P n').New g.val :=
      Eq.subst (motive := fun x => (rounds P n').New x) hval.symm g'.property.1
    have hn : n = n' := new_unique P g.property.1 hn'
    subst hn
    exact congrArg (Sigma.mk n) (Subtype.ext hval)
  · -- Surjectivity: every generator is new at some round.
    obtain ⟨n, hn⟩ := exists_new P g
    exact ⟨⟨n, ⟨g, hn, trivial⟩⟩, rfl⟩

end Omega

end HomotopyHypothesis.Globular
