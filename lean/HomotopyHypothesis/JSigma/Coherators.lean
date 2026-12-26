import HomotopyHypothesis.JSigma.SourceWeq
import HomotopyHypothesis.CoheratorCylinders.FillerSet

/-!
# Relative J_σ-cell complexes over a coherator

This file formalizes the section "Coherators" (`sec:jsigma-coherators`) of the blueprint chapter
"Relative J_σ-cell complexes are weak equivalences" (`ch:jsigma`): the standing data of a coherator
(`lem:coherator-standing-data`, `IsCoherator.exists_standingData`) and Theorem J (`thm:jsigma`, the
declaration `IsCoherator.isWeakEquivalence_of_isSourceComplex`, restated in `Main.lean`, whose
restatement the blueprint tags). For a
coherator `C`, every relative J_σ-cell complex of models of `C` is a weak equivalence.

The formalization follows the blueprint. The standing data are taken from
`cor:contraction-filler-set` (b): a globular completion `Θ`, a morphism `λ : Θ → C` with a
presentation `P` as a relative cellular morphism, structures `s` on the arities of the generators
of `P`, a global contraction `κ` and a consistent filler set `Φ` for the composition operations
`O_κ` of `κ` on the presented extension `E_{P,s}` (`PresentedExt.ofRelCellular base P s`), defined
at every marked generator; the operations `O_κ` have left-inverse cells since `C` has fillers
(`lem:fillers-left-inverse-cells`). The globular extension of `E_{P,s}` is `C` by definition, so the
models of `C` and their morphisms are those of `E_{P,s}` without conversion, and Theorem J is
`thm:source-complex-weq-presented` for these data.

## Background

`IsCoherator C` (`Coherator/Coherator.lean`, `def:coherator`) says that `C` is cellular and has
fillers. `IsSourceComplex f` (`SourceAttachments/Complexes.lean`, `def:source-complex`) says that
the morphism of models `f` has a presentation as a relative J_σ-cell complex, and
`IsWeakEquivalence f` (`WeakEquivalences/Definition.lean`, `def:weak-equivalence`) that `f`
satisfies the lifting criterion; both are recalled in `SourceWeq.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

/-- **The standing data of a coherator** (blueprint `lem:coherator-standing-data`). Let `C` be a
coherator (`hC`). There are a globular completion `Θ` (`hΘ`), a morphism of globular extensions
`λ : Θ → C` (`base`) with a presentation `P` as a relative cellular morphism, a family `s` of
globular sum structures on the arities of the generators of `P`, a global contraction `κ` of `C`
and a filler set `Φ` on the presented extension `E_{P,s}` (`PresentedExt.ofRelCellular base P s`)
for the composition operations `O_κ` such that `Φ` is consistent, `Φ` is defined at every marked
generator (`Φ.IsTotal`), and `O_κ` has left-inverse cells. The globular extension of `E_{P,s}` is `C`
by definition, so the models of `E_{P,s}` and their morphisms are those of `C`. -/
theorem IsCoherator.exists_standingData {C : GlobularExtension} (hC : IsCoherator C) :
    ∃ (Θ : GlobularExtension) (hΘ : IsCompletion Θ) (base : GlobularFunctor Θ C)
      (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))
      (κ : GlobalContraction C)
      (Φ : FillerSet (PresentedExt.ofRelCellular base P s) κ.compositionOps),
      FillerSet.IsConsistent hΘ Φ ∧ Φ.IsTotal ∧ κ.compositionOps.HasLeftInverseCells := by
  -- `Θ`, `λ`, `P`, `s`, `κ` and the consistent filler set `Φ` on `E_{P,s}` for `O_κ`, defined at
  -- every marked generator (`cor:contraction-filler-set` (b)).
  refine Exists.elim hC.exists_fillerSet (fun Θ h₁ => Exists.elim h₁ (fun hΘ h₂ => ?_))
  refine Exists.elim h₂ (fun base h₃ => Exists.elim h₃ (fun P h₄ => ?_))
  refine Exists.elim h₄ (fun s h₅ => Exists.elim h₅ (fun κ h₆ => ?_))
  refine Exists.elim h₆ (fun Φ hΦ => ?_)
  -- `O_κ` has left-inverse cells, since the coherator `C` has fillers
  -- (`lem:fillers-left-inverse-cells`).
  exact ⟨Θ, hΘ, base, P, s, κ, Φ, hΦ.1, hΦ.2,
    CompositionOps.hasLeftInverseCells_of_hasFillers hC.2 κ.compositionOps⟩

/-- **Theorem J** (blueprint `thm:jsigma`). Let `C` be a coherator (`hC`). Every relative J_σ-cell
complex `f : X → Y` of models of `C` (`hf`) is a weak equivalence. -/
theorem IsCoherator.isWeakEquivalence_of_isSourceComplex {C : GlobularExtension}
    (hC : IsCoherator C) {X Y : Mod C} {f : (modelCat C).Hom X Y} (hf : IsSourceComplex f) :
    IsWeakEquivalence f := by
  -- Step 1: the standing data `Θ`, `λ`, `P`, `s`, `κ`, `Φ` of `C`
  -- (`lem:coherator-standing-data`).
  refine Exists.elim hC.exists_standingData (fun Θ h₁ => Exists.elim h₁ (fun hΘ h₂ => ?_))
  refine Exists.elim h₂ (fun base h₃ => Exists.elim h₃ (fun P h₄ => ?_))
  refine Exists.elim h₄ (fun s h₅ => Exists.elim h₅ (fun κ h₆ => ?_))
  refine Exists.elim h₆ (fun Φ hΦ => ?_)
  -- Step 2: `thm:source-complex-weq-presented` for `E_{P,s}`, `O_κ` and `Φ`; the globular
  -- extension of `E_{P,s}` is `C`.
  exact IsSourceComplex.isWeakEquivalence (E := PresentedExt.ofRelCellular base P s) hΘ hΦ.2.2 Φ
    hΦ.1 hΦ.2.1 hf

end HomotopyHypothesis.Globular
