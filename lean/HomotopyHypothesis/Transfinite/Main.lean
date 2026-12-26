import HomotopyHypothesis.Transfinite.Towers
import HomotopyHypothesis.Transfinite.ClassicalTowers
import HomotopyHypothesis.Transfinite.TowersNat
import HomotopyHypothesis.Transfinite.Complexes
import HomotopyHypothesis.Transfinite.ClassicalComplexes
import HomotopyHypothesis.Transfinite.ComplexesNat
import HomotopyHypothesis.Transfinite.Levels
import HomotopyHypothesis.Transfinite.ModelLevels
import HomotopyHypothesis.Transfinite.ModelRounds
import HomotopyHypothesis.Transfinite.ModelRoundsLaws
import HomotopyHypothesis.Transfinite.ModelColimit
import HomotopyHypothesis.Transfinite.ModelStage
import HomotopyHypothesis.Transfinite.ModelOmega
import HomotopyHypothesis.Transfinite.ExtLevels
import HomotopyHypothesis.Transfinite.ExtRounds
import HomotopyHypothesis.Transfinite.ExtRoundsLaws
import HomotopyHypothesis.Transfinite.ExtRoundsColimit
import HomotopyHypothesis.Transfinite.ExtStage
import HomotopyHypothesis.Transfinite.ExtOmega
import HomotopyHypothesis.Transfinite.ChainColimitExt
import HomotopyHypothesis.Transfinite.CompositeExtTower
import HomotopyHypothesis.Transfinite.CompositeExt
import HomotopyHypothesis.Transfinite.CompositeModelsTower
import HomotopyHypothesis.Transfinite.CompositeModels

/-!
# Towers and complexes of ordinal length

This is the front file of the blueprint chapter "Towers and complexes of ordinal length"
(`chapter/transfinite.tex`). The chapter defines cellular towers and relative cell complexes whose
length is a well-ordered set `I` instead of `ℕ`, and proves that `ℕ` suffices: over every base, a
presentation of length `I` can be replaced by a presentation indexed by `ℕ` with the same
generators, for morphisms of globular extensions and for morphisms of models. So the notions of
some length give the same relative cellular morphisms, the same cellular extensions and the same
relative cell complexes as the notions indexed by `ℕ` (`def:rel-cellular`,
`def:rel-cell-complex`), which remain the ones the rest of the library uses (`rem:tower-omega`,
`rem:model-complex-omega`). The last section (`sec:transfinite-composites`) proves that every
chain of length `I` of globular extensions has a colimit cocone, and that transfinite composites of
relative cellular morphisms, and of relative cell complexes, are again relative cellular morphisms
and relative cell complexes.

The proof that `ℕ` suffices treats the target of a presentation `P` of length `I` as one more
stage, the top, above all the stages (`Transfinite/Levels.lean`), and builds rounds indexed by `ℕ`
at all the stages and at the top at once (`sec:transfinite-rounds`; `Transfinite/ExtLevels.lean`
to `Transfinite/ExtStage.lean` for globular extensions, `Transfinite/ModelLevels.lean` to
`Transfinite/ModelStage.lean` for models). A generator is adjoined at the round at which it is new;
the rounds at the top are the presentation indexed by `ℕ` (`Transfinite/ExtOmega.lean`,
`Transfinite/ModelOmega.lean`). The rounds are used only in these proofs (`rem:rounds-local`).

The principal definitions are in the files imported above: for globular extensions, freeness of a
stage (`IsFreeStage`, `def:free-stage`), cellular towers of length `I` and their generators
(`TCellularTower`, `TCellularTower.Gen`), presentations of length `I` and relative cellular
morphisms of some length (`TRelCellular`, `IsTransfiniteRelCellular`), and classical towers
(`ClassicalTower`); for models, freeness of a stage (`IsFreeStageModel`), towers of models of
length `I` (`TModelTower`), presentations of length `I` with their index sets and attached cells
(`TRelCellComplex`, `TRelCellComplex.Idx`, `TRelCellComplex.cellOf`), and classical towers of
models (`ClassicalComplex`).

This file restates the two theorems that `ω` suffices, `thm:omega-suffices-ext`
(`TRelCellular.exists_relCellular`) and `thm:omega-suffices-models`
(`TRelCellComplex.exists_relCellComplex`), and states and proves the three parts of
`cor:transfinite-iff` (`isRelativeCellular_iff_transfinite`, `isCellularOver_iff_transfinite`,
`isRelCellComplex_iff_transfinite`); the blueprint's `\lean` tags for these nodes name the
declarations of this file. The other headline results are stated in their own files, where the
blueprint's `\lean` tags point: the colimits of chains of length `I` of globular extensions
(`exists_transfinite_chain_colimit_extCat`, `thm:transfinite-chain-ext-colimit`,
`Transfinite/ChainColimitExt.lean`), and the transfinite composites of relative cellular morphisms
(`exists_relCellular_transfinite_composite`, `isRelativeCellular_transfinite_composite`,
`cor:transfinite-composite`, `Transfinite/CompositeExt.lean`) and of relative cell complexes
(`exists_relCellComplex_transfinite_composite`, `isRelCellComplex_transfinite_composite`,
`cor:transfinite-composite-model`, `Transfinite/CompositeModels.lean`). In both corollaries the
colimit cocone is given. Presentations indexed by `ℕ` are presentations of length `ℕ`
(`lem:omega-is-transfinite`, `Transfinite/TowersNat.lean`; `lem:omega-complex-transfinite`,
`Transfinite/ComplexesNat.lean`), and classical towers are towers of length `I`
(`lem:classical-tower`, `Transfinite/ClassicalTowers.lean`; `lem:classical-complex`,
`Transfinite/ClassicalComplexes.lean`).

Three points are not standard. A length is a well-ordered set, given as a parameter: no type of
ordinals is introduced (`rem:well-order`). A tower is defined by the same condition at every stage,
with no distinction between successor and limit stages, so a limit stage may adjoin generators; the
classical shape is a special case (`rem:transfinite-tower`, `rem:classical-tower`). And the
definitions and the proofs that `ω` suffices construct no colimit of a chain of length `I`: colimits
are conditions, used through their universal properties only.

## Background

The statements of this file use the following notions. A morphism `F : C → D` of globular
extensions is relative cellular (`IsRelativeCellular F`, `def:is-rel-cellular`,
`Cellular/Tower.lean`) if it has a presentation as a relative cellular morphism
(`def:rel-cellular`): a cellular tower from `C` indexed by `ℕ` and a colimit cocone under it with
vertex `D` whose leg at `0` is `F`. A globular extension `D` is cellular over `Θ`
(`IsCellularOver Θ D`, `def:cellular-over`, `Cellular/Tower.lean`) if `Θ` is a globular completion
(`IsCompletion Θ`, `def:completion`, `Globular/Completion.lean`) and some morphism `Θ → D` is
relative cellular. A morphism of models `i : X → X'` is a relative cell complex
(`IsRelCellComplex i`, `def:rel-cell-complex`, `Models/Complex.lean`) if it has a presentation as a
relative cell complex: a chain of models from `X` indexed by `ℕ` whose steps attach cells, and a
colimit cocone under it with vertex `X'` whose leg at `0` is `i`. `F` is relative cellular of some
length (`IsTransfiniteRelCellular F`, `def:transfinite-rel-cellular`, `Transfinite/Towers.lean`)
if, for some set `I` with a well-order `W` (`WellOrder I`, `def:well-order`), it has a
presentation of length `I` (`TRelCellular W F`); likewise `i` is a relative cell complex of some
length (`IsTransfiniteRelCellComplex i`, `def:transfinite-rel-cell-complex`,
`Transfinite/Complexes.lean`) if it has a presentation of length `I` (`TRelCellComplex W i`) for
some such `I` and `W`.

The restatements of `ω` suffices use the generators `R.tower.Gen` of a presentation
`R : RelCellular F` (`def:tower-generator`) and `P.tower.Gen` of a presentation
`P : TRelCellular W F` (`def:transfinite-tower-generator`), and their fillers in the target `D` as
packaged cells, `R.genCell r` (`def:gen-filler-cell`) and `P.genCell g`
(`def:transfinite-rel-cellular`, part (3)); and the attached cells `P.cellOf g` of a presentation
of length `I` of a morphism of models (`def:transfinite-presentation-index`) and the condition
`Q.AttachesExactly cell stage` (`def:attaches-exactly`): some bijection `e` from the index set of
`Q` onto the index set of `cell` satisfies `cell (e a) = Q.cellOf a` and `stage (e a) n` for every
index `a = (n, a')` of `Q`. `Function.Injective e` and `Function.Surjective e` say that `e` is
injective and surjective (Lean's core library).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- `ω` suffices for globular extensions (`thm:omega-suffices-ext`). Let `I` be a well-ordered set
with well-order `W` and `P` a presentation of length `I` of a morphism `F : C → D` of globular
extensions as a relative cellular morphism (`def:transfinite-rel-cellular`). Then there are a
presentation `R` of `F` as a relative cellular morphism (`def:rel-cellular`) and a bijection `e`
from the generators of `R` onto the generators of `P` (`def:tower-generator`,
`def:transfinite-tower-generator`) such that, for every generator `r` of `R`, the packaged filler
of `r` in `D` (`def:gen-filler-cell`) is the filler of `e(r)` read in `D`
(`def:transfinite-rel-cellular`, part (3)). There is no hypothesis on `C`. The proof is
`exists_relCellular_of_transfinite` (`Transfinite/ExtOmega.lean`). -/
theorem TRelCellular.exists_relCellular {C D : GlobularExtension} {F : GlobularFunctor C D}
    {I : Type} {W : WellOrder I} (P : TRelCellular W F) :
    ∃ (R : RelCellular F) (e : R.tower.Gen → P.tower.Gen),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : R.tower.Gen, R.genCell r = P.genCell (e r) :=
  exists_relCellular_of_transfinite P

/-- Relative cellular if and only if relative cellular of some length (`cor:transfinite-iff`, part
(1)): a morphism `F : C → D` of globular extensions is relative cellular (`def:is-rel-cellular`) if
and only if it is relative cellular of some length (`def:transfinite-rel-cellular`, part (2)). One
direction is `lem:omega-is-transfinite` (`IsRelativeCellular.isTransfinite`), the other
`thm:omega-suffices-ext` (`exists_relCellular_of_transfinite`), of whose conclusion only the
presentation is used. -/
theorem isRelativeCellular_iff_transfinite {C D : GlobularExtension} (F : GlobularFunctor C D) :
    IsRelativeCellular F ↔ IsTransfiniteRelCellular F := by
  refine ⟨IsRelativeCellular.isTransfinite, ?_⟩
  intro h
  obtain ⟨_, _, ⟨P⟩⟩ := h
  -- `thm:omega-suffices-ext`; the bijection of generators is not needed here.
  obtain ⟨R, _⟩ := exists_relCellular_of_transfinite P
  exact ⟨R⟩

/-- Cellular over a completion if and only if relative cellular of some length from it
(`cor:transfinite-iff`, part (2)): for globular extensions `Θ` and `D`, `D` is cellular over `Θ`
(`def:cellular-over`) if and only if `Θ` is a globular completion (`def:completion`) and some
morphism `Θ → D` of globular extensions is relative cellular of some length
(`def:transfinite-rel-cellular`, part (2)). Part (1), applied to that morphism in each direction. -/
theorem isCellularOver_iff_transfinite (Θ D : GlobularExtension) :
    IsCellularOver Θ D ↔
      IsCompletion Θ ∧ ∃ F : GlobularFunctor Θ D, IsTransfiniteRelCellular F := by
  constructor
  · intro h
    obtain ⟨hΘ, F, hF⟩ := h
    exact ⟨hΘ, F, (isRelativeCellular_iff_transfinite F).mp hF⟩
  · intro h
    obtain ⟨hΘ, F, hF⟩ := h
    exact ⟨hΘ, F, (isRelativeCellular_iff_transfinite F).mpr hF⟩

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- `ω` suffices for relative cell complexes (`thm:omega-suffices-models`). Let `E` be a globular
extension, `I` a well-ordered set with well-order `W` and `P` a presentation of length `I` of a
morphism of models `i : X → X'` of `E` as a relative cell complex
(`def:transfinite-rel-cell-complex`). Then `i` has a presentation `Q` as a relative cell complex
(`def:rel-cell-complex`) that attaches exactly the cells `cell_P(g)`, `g ∈ A_P`, with stage clauses
that hold at every step (`def:attaches-exactly`, `def:transfinite-presentation-index`): there is a
bijection `e : A_Q → A_P` with `cell_P(e(r)) = cell_Q(r)` for every `r ∈ A_Q`. There is no
hypothesis on `E`. The proof is `exists_relCellComplex_of_transfinite`
(`Transfinite/ModelOmega.lean`). -/
theorem TRelCellComplex.exists_relCellComplex {E : GlobularExtension} {X X' : Mod E}
    {i : (modelCat E).Hom X X'} {I : Type} {W : WellOrder I} (P : TRelCellComplex W i) :
    ∃ Q : RelCellComplex i, Q.AttachesExactly P.cellOf (fun _ _ => True) :=
  exists_relCellComplex_of_transfinite P

/-- A relative cell complex if and only if a relative cell complex of some length
(`cor:transfinite-iff`, part (3)): a morphism of models `i : X → X'` of a globular extension `E` is
a relative cell complex (`def:rel-cell-complex`) if and only if it is a relative cell complex of
some length (`def:transfinite-rel-cell-complex`, part (2)). One direction is
`lem:omega-complex-transfinite` (`IsRelCellComplex.isTransfinite`), the other
`thm:omega-suffices-models` (`exists_relCellComplex_of_transfinite`), of whose conclusion only the
presentation is used. -/
theorem isRelCellComplex_iff_transfinite {E : GlobularExtension} {X X' : Mod E}
    (i : (modelCat E).Hom X X') :
    IsRelCellComplex i ↔ IsTransfiniteRelCellComplex i := by
  refine ⟨IsRelCellComplex.isTransfinite, ?_⟩
  intro h
  obtain ⟨_, _, ⟨P⟩⟩ := h
  -- `thm:omega-suffices-models`; that the presentation attaches exactly the cells of `P` is not
  -- needed here.
  obtain ⟨Q, _⟩ := exists_relCellComplex_of_transfinite P
  exact ⟨Q⟩

end HomotopyHypothesis.Model
