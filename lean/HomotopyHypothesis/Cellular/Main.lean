import HomotopyHypothesis.Cellular.Filling
import HomotopyHypothesis.Cellular.Tower
import HomotopyHypothesis.Cellular.Composite
import HomotopyHypothesis.Cellular.Identity
import HomotopyHypothesis.Cellular.Lift
import HomotopyHypothesis.Cellular.Objects
import HomotopyHypothesis.Cellular.CompositeObjects
import HomotopyHypothesis.Cellular.Generators
import HomotopyHypothesis.Cellular.FillTerms
import HomotopyHypothesis.Cellular.FillExt
import HomotopyHypothesis.Cellular.FillLift
import HomotopyHypothesis.Cellular.FillUniversal
import HomotopyHypothesis.Cellular.FillingIso
import HomotopyHypothesis.Cellular.ChosenFilling

/-!
# Cellular globular extensions

Front file of the blueprint chapter "Cellular globular extensions" (`ch:cellular`).

Principal definitions: filler data `FillerData`, the strict universal property
of adjoining fillers `IsFillingBy` and `IsFilling`, fillers carried along a morphism
(`Filler.mapAlong`, `imageFillers`), and filler data carried back along an isomorphism
(`FillerData.precompIso`); cellular towers `CellularTower` and their generators,
and the constant tower of identities `constTower`; the composites `chainUpTo` and `chainH` of
the steps of a chain of globular extensions, and inverses on objects of the composites of
the first steps of a cellular tower, chosen once (`ObjSect`, `CellularTower.objSect`);
presentations of relative cellular morphisms `RelCellular`, `IsRelativeCellular`, and the
presentation of an identity `relCellularId`; cellular extensions `IsCellularOver`,
`IsCellular`; generator systems `GenSystem` and the generator system of filler data
`GenSystem.ofFiller`; for a presentation, the arities in the source of the generators of its
tower `RelCellular.genArity` and its generator system `RelCellular.genSystem`.

Headline results, restated here with one-line proofs; the blueprint's `\lean` tags for them
point at these names: every globular completion is cellular
(`isCellular_of_isCompletion`); every morphism from the source of a relative cellular
morphism into an extension that has fillers extends along it
(`exists_extension_of_isRelativeCellular`); relative cellular morphisms are bijective on
objects (`obj_bijective_of_isRelativeCellular`), and their targets are tabular when their
sources are (`isTabular_of_isRelativeCellular`); precomposed with an isomorphism of globular
extensions, a morphism that adjoins exactly a family of fillers adjoins exactly the same
fillers, for the pairs carried back along the isomorphism (`isFillingBy_precompIso`). The
morphisms of a cellular extension are described in the blueprint chapter "Restriction of cell
complexes" (ComplexRestriction/Main.lean).

That filling extensions exist, for every globular extension and every family of parallel pairs of it
(thm:filling-exists), is stated in Cellular/FillUniversal.lean under the top-level name
`exists_filling`, to which the blueprint's `\lean` tag points. Its proof builds the filling
extension as a term model in Cellular/FillTerms.lean, Cellular/FillExt.lean, Cellular/FillLift.lean
and Cellular/FillUniversal.lean. That construction is local to these four files: the rest of the
library uses only `exists_filling`, the choice made from it below, and the universal property of
def:is-filling-by. For every family of parallel pairs, Cellular/ChosenFilling.lean chooses one
filling extension from `exists_filling` (`chosenFillExt`, `chosenFillGlobular`, `chosenFillFiller`
and `isFillingBy_chosenFillGlobular`, def:chosen-filling).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

/-- Globular completions are cellular (blueprint thm:completion-cellular). Every globular
completion `Θ` is cellular: it is cellular over itself, by its identity
(`IsCompletion.isCellular`, Cellular/Identity.lean). -/
theorem isCellular_of_isCompletion {Θ : GlobularExtension} (h : IsCompletion Θ) :
    IsCellular Θ :=
  h.isCellular

/-- Extending along a relative cellular morphism (blueprint thm:lift-rel-cellular). Let
`F : C → D` be a relative cellular morphism of globular extensions, `W` a globular extension
that has fillers (every parallel pair of `W` has a filler, def:has-fillers), and `G : C → W` a
morphism of globular extensions. Then there is a morphism `U : D → W` with `U ∘ F = G`. The
morphism `U` need not be unique, since it is built from chosen fillers
(rem:lift-no-uniqueness). -/
theorem exists_extension_of_isRelativeCellular {C D : GlobularExtension}
    {F : GlobularFunctor C D} (hF : IsRelativeCellular F) {W : GlobularExtension}
    (hW : HasFillers W) (G : GlobularFunctor C W) :
    ∃ U : GlobularFunctor D W, GlobularFunctor.comp U F = G :=
  hF.exists_extension hW G

/-- Relative cellular morphisms are bijective on objects (blueprint thm:rel-cellular-bijective,
the last sentence; the inverse function is `IsRelativeCellular.exists_objInv`). For a relative
cellular morphism `F : C → D` of globular extensions, the function of `F` on objects is
injective and surjective. Surjectivity is proved by testing the universal property against an
indiscrete extension on the objects of `D`, not through the full subextension of `D` on the
objects in the image of `F` (rem:rel-cellular-bijective). -/
theorem obj_bijective_of_isRelativeCellular {C D : GlobularExtension} {F : GlobularFunctor C D}
    (hF : IsRelativeCellular F) :
    Function.Injective F.functor.obj ∧ Function.Surjective F.functor.obj :=
  ⟨hF.obj_injective, hF.obj_surjective⟩

/-- Tabularity along a relative cellular morphism (blueprint cor:tabular-of-rel-cellular). Let
`F : C → D` be a relative cellular morphism of globular extensions. If `C` is tabular, then `D`
is tabular. It holds because `F` is surjective on objects (thm:rel-cellular-bijective), and
tabularity passes along every morphism surjective on objects (`IsTabular.of_obj_surjective`,
lem:tabular-of-obj-surjective). -/
theorem isTabular_of_isRelativeCellular {C D : GlobularExtension} {F : GlobularFunctor C D}
    (hF : IsRelativeCellular F) (hC : IsTabular C) : IsTabular D :=
  IsTabular.of_isRelativeCellular hF hC

open CategoryTheory in
/-- A filling step after an isomorphism (blueprint lem:filling-precomp-iso). Let `F : X → Y` be a
morphism of globular extensions that adjoins exactly the fillers of filler data `K = (I, p, h)`,
and let `e : X₀ ≅ X` be an isomorphism of the category of globular extensions. Then `F ∘ e`
adjoins exactly the fillers of the filler data `K^e` carried back along `e`
(`FillerData.precompIso`, def:filler-data-precomp-iso): the fillers `h_i` of the pairs
`e⁻¹(p_i)` of `X₀`. -/
theorem isFillingBy_precompIso {X₀ X Y : GlobularExtension} {F : GlobularFunctor X Y}
    (e : Iso (C := extCat) X₀ X) {K : FillerData F} (hK : IsFillingBy K) :
    IsFillingBy (K.precompIso e) :=
  IsFillingBy.precompIso e hK

end HomotopyHypothesis.Globular
