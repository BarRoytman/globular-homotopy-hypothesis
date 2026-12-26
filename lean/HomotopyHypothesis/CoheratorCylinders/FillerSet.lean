import HomotopyHypothesis.CoheratorCylinders.Coherators
import HomotopyHypothesis.RelativeCylinder.FunctorFillerSet

/-!
# The filler set of a coherator and cylinders of pairs

This file formalizes the subsection "The filler set of a coherator" at the end of the section
"Coherators have relative cylinder functors" (`sec:coheratorcylinders-coherators`) of the blueprint
chapter "Relative cylinders over coherators": `cor:contraction-filler-set` and
`thm:contraction-pair-cylinders`. For a globular completion `Θ`, a morphism `λ : Θ → C` with a
presentation `P` as a relative cellular morphism, structures `s` on the arities of the generators of
`P` and a global contraction `κ` of `C`, the filler set `Φ_F` of the relative cylinder functor `F`
of `κ` (`def:functor-filler-set`) on the presented extension `E_{P,s}` for `O_κ` is consistent and
defined at every marked generator (`GlobalContraction.isConsistent_fillerSet`, part (a) of the
corollary). Every coherator has such data (`IsCoherator.exists_fillerSet`, part (b), restated in
`Main.lean`). For every model `B` of `C`, every pair over `C` relative to `B` has a cylinder
relative to `Φ_F` (`GlobalContraction.nonempty_pairCylinder`, the theorem, restated in `Main.lean`).

The formalization follows the blueprint: part (a) is `prop:functor-filler-set` (b) for the relative
cylinder functor of `κ` (`thm:contraction-relative-cylinder-functor`), part (b) chooses the data as
in the proof of `cor:coherators-relative-cylinder-functor`, and the theorem is
`lem:filler-set-defined-everywhere` (b) (`FillerSet.nonempty_pairCylinder_of_total`, in
`RelativeCylinder/Functors.lean`) for `Φ_F`, with the hypotheses given by part (a).

## Background

`PresentedExt.ofRelCellular base P s` is the presented extension `E_{P,s}` of `(P, s)`
(`def:presented-of-relcellular`), whose globular extension is `C` by definition, so that the models
of `C` and the pairs over `C` are those of `E_{P,s}` without conversion. `κ.relCylFunctor hΘ P s` is
the relative cylinder functor of `κ` (`Coherators.lean`, `def:contraction-relative-cylinder-functor`),
a relative cylinder functor for the chosen relative cylinders over `C` and the composition operations
`κ.compositionOps = O_κ` (`def:gc-composition-ops`), and `F.fillerSet E hΘ` its filler set `Φ_F`
(`RelativeCylinder/FunctorFillerSet.lean`). `FillerSet.IsConsistent hΘ Φ` is
`def:consistent-filler-set`, and `Φ.IsTotal` says that `Φ` is defined at every marked generator
(`RelativeCylinder/FillerSets.lean`, `def:filler-set-defined-everywhere`). `IsCoherator C`
(`def:coherator`) says that `C` is cellular and has fillers.

A pair over `C` relative to a model `B` (`ComplexPair C B`, in `PresentedComplexes/Pairs.lean`,
`def:complex-pair`) is a model `Z` with a morphism of models `i_Z : B → Z`, a presentation of `i_Z`
as a relative cell complex, and a closed set `A` of indices of that presentation; its subcomplex is
the submodel `Z_A` on `A`. A cylinder of the pair relative to a filler set `Φ`
(`FillerSet.PairCylinder hΘ Φ Q`, in `RelativeCylinder/PairCylinder.lean`, `def:pair-cylinder`) is a
complex `K` relative to `B` with a cylinder datum for the pair that is compatible relative to `Φ`,
whose base map is the bottom of the datum composed with `i_Z`, through which every compatible
cylinder datum factors by exactly one morphism of models, and whose presentation attaches exactly the
cells of its datum.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ C : GlobularExtension} {base : GlobularFunctor Θ C}

/-- **The filler set of a coherator**, part (a) (blueprint `cor:contraction-filler-set` (a)). Let
`Θ` be a globular completion (`hΘ`), `λ : Θ → C` a morphism of globular extensions (`base`) with a
presentation `P` as a relative cellular morphism, `s` a family of globular sum structures on the
arities of the generators of `P`, and `κ` a global contraction of `C`. Then the filler set `Φ_F` on
the presented extension `E_{P,s}` for `O_κ`, of the relative cylinder functor `F` of `κ`, is
consistent and defined at every marked generator. -/
theorem GlobalContraction.isConsistent_fillerSet (κ : GlobalContraction C) (hΘ : IsCompletion Θ)
    (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    FillerSet.IsConsistent hΘ
        ((κ.relCylFunctor hΘ P s).fillerSet (PresentedExt.ofRelCellular base P s) hΘ) ∧
      ((κ.relCylFunctor hΘ P s).fillerSet (PresentedExt.ofRelCellular base P s) hΘ).IsTotal :=
  -- `prop:functor-filler-set` (b), applied to the relative cylinder functor of `κ`.
  RelCylFunctor.isConsistent_fillerSet (E := PresentedExt.ofRelCellular base P s) hΘ
    (κ.relCylFunctor hΘ P s)

/-- **The filler set of a coherator**, part (b) (blueprint `cor:contraction-filler-set` (b);
restated in `Main.lean`). Let `C` be a coherator (`hC`). Then there are a globular completion `Θ`, a
morphism `λ : Θ → C` (`base`) with a presentation `P` as a relative cellular morphism, a family `s`
of globular sum structures on the arities of the generators of `P`, a global contraction `κ` of `C`,
and a consistent filler set `Φ` on the presented extension `E_{P,s}` for `O_κ` that is defined at
every marked generator. -/
theorem IsCoherator.exists_fillerSet {C : GlobularExtension} (hC : IsCoherator C) :
    ∃ (Θ : GlobularExtension) (hΘ : IsCompletion Θ) (base : GlobularFunctor Θ C)
      (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))
      (κ : GlobalContraction C) (Φ : FillerSet (PresentedExt.ofRelCellular base P s) κ.compositionOps),
      FillerSet.IsConsistent hΘ Φ ∧ Φ.IsTotal := by
  -- A coherator has fillers, hence a global contraction `κ` (`lem:global-contraction-exists`).
  refine Nonempty.elim ((nonempty_globalContraction_iff C).mpr hC.2) (fun κ => ?_)
  -- It is cellular: choose `Θ`, `λ` and `P` (`def:cellular`, `def:cellular-over`,
  -- `def:is-rel-cellular`), and `s` (`lem:arity-structures-exist`).
  refine Exists.elim hC.1 (fun Θ hΘ => ?_)
  refine Exists.elim hΘ.2 (fun F hF => Nonempty.elim hF (fun P => ?_))
  refine Nonempty.elim (exists_arityTables hΘ.1 P) (fun s => ?_)
  -- Part (a).
  exact ⟨Θ, hΘ.1, F, P, s, κ, _, κ.isConsistent_fillerSet hΘ.1 P s⟩

/-- **Cylinders of pairs relative to the filler set of a global contraction** (blueprint
`thm:contraction-pair-cylinders`; restated in `Main.lean`). Let `Θ` be a globular completion
(`hΘ`), `λ : Θ → C` a morphism of globular extensions (`base`) with a presentation `P` as a relative
cellular morphism, `s` a family of globular sum structures on the arities of the generators of `P`,
and `κ` a global contraction of `C`. Let `Φ_F` be the filler set on the presented extension
`E_{P,s}` for `O_κ` of the relative cylinder functor `F` of `κ`. Then, for every model `B` of `C`,
every pair `(Z, A)` over `C` relative to `B` (the pair `Q`) has a cylinder relative to `Φ_F`. -/
theorem GlobalContraction.nonempty_pairCylinder (κ : GlobalContraction C) (hΘ : IsCompletion Θ)
    (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {B : Mod C}
    (Q : ComplexPair C B) :
    Nonempty (FillerSet.PairCylinder hΘ
      ((κ.relCylFunctor hΘ P s).fillerSet (PresentedExt.ofRelCellular base P s) hΘ) Q) := by
  -- `Φ_F` is consistent and defined at every marked generator (part (a) of `cor:contraction-filler-set`).
  have hΦ := κ.isConsistent_fillerSet hΘ P s
  -- `lem:filler-set-defined-everywhere` (b) for `Φ_F`.
  exact FillerSet.nonempty_pairCylinder_of_total hΘ _ hΦ.1 hΦ.2 Q

end HomotopyHypothesis.Globular
