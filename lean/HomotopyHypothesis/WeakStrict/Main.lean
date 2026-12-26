import HomotopyHypothesis.WeakStrict.Notions
import HomotopyHypothesis.WeakStrict.StrictWeak
import HomotopyHypothesis.WeakStrict.WeakUnique
import HomotopyHypothesis.WeakStrict.WeakIso
import HomotopyHypothesis.WeakStrict.Rectify
import HomotopyHypothesis.WeakStrict.ColimitClasses
import HomotopyHypothesis.WeakStrict.StrictTower
import HomotopyHypothesis.WeakStrict.Strictify
import HomotopyHypothesis.WeakStrict.WeaklyCellular

/-!
# Weak and strict

This is the front file of the blueprint chapter "Weak and strict" (`ch:weak-strict`).

The chapter compares the strict universal properties of the Cellular chapter, which hold on the
nose in the category of globular extensions, with their weak forms, which hold up to two-cells,
in the category of globular extensions up to two-cells (`extClassCat`, `def:ext-up-to`,
Globular/ClassCat.lean).

Principal definitions (WeakStrict/Notions.lean; section "The weak notions", `sec:weak-notions`): a
two-cell carrying the fillers of filler data to a family of fillers (`CarriesFillers`,
`def:carries-fillers`); a morphism that adjoins the fillers of filler data up to two-cells, or weak
filling extension (`IsWeakFillingBy`, `def:weak-filling`); the weak colimits, which are the colimits
of chains in the category of globular extensions up to two-cells (`def:weak-colimit`); the weakly
relative cellular classes, which are the legs at `0` of weak colimits of omega-chains of classes of
weak filling extensions (`ExtClass.IsWeaklyRelCellular`, `def:weakly-rel-cellular`); and the weakly
cellular globular extensions, which receive a weakly relative cellular class from some globular
completion (`IsWeaklyCellular`, `def:weakly-cellular`). The definitions are made for every source;
the results that need the source tabular assume it.

Headline results, restated here with one-line proofs; the blueprint's `\lean` tags for them
point at these names: a relative cellular morphism out of a tabular globular extension is weakly
relative cellular (`isWeaklyRelCellular_of_isRelativeCellular`), and a cellular globular
extension is weakly cellular (`isWeaklyCellular_of_isCellular`), both `cor:rel-cellular-weakly`;
and if a globular extension `C` is weakly cellular, then for every globular completion `Θ`
every class `Θ → C` is weakly relative cellular (`isWeaklyRelCellular_of_isWeaklyCellular`,
`prop:weakly-cellular-any-completion`). The other headline results of the chapter are stated in
their files under top-level names, to which the blueprint's `\lean` tags point; they are listed
below.

Further results, cited from their files with no restatement here:
* weak filling extensions of the same pairs are equivalent up to two-cells, compatibly with the
  morphisms from the source (`weakFilling_unique`, `lem:weak-filling-unique`), and a weak filling
  extension precomposed with an equivalence is a weak filling extension of the pairs carried back
  (`IsWeakFillingBy.precomp`, `lem:weak-filling-precomp`), both in WeakStrict/WeakUnique.lean;
* a weakly relative cellular class stays weakly relative cellular when composed with an
  isomorphism up to two-cells on either side (`ExtClass.IsWeaklyRelCellular.postcomp`,
  `ExtClass.IsWeaklyRelCellular.precomp`, `lem:weakly-rel-cellular-iso`); and a globular extension
  is weakly cellular if and only if its class from every globular completion is weakly relative
  cellular (`isWeaklyCellular_iff_forall`, `prop:weakly-cellular-any-completion`), all in
  WeakStrict/WeakIso.lean;
* strict implies weak (section "Strict implies weak", `sec:strict-weak`): a morphism that adjoins
  exactly the fillers of filler data adjoins them up to two-cells (`isWeakFillingBy_of_isFillingBy`,
  `thm:strict-weak-filling`, WeakStrict/StrictWeak.lean); a cocone up to two-cells over a cellular
  tower is the class of a cocone of globular extensions (`exists_rectified`, `lem:rectify`,
  WeakStrict/Rectify.lean); out of a tabular globular extension, a colimit cocone of a cellular
  tower is a weak colimit (`isWeakColimit_cls`, `thm:strict-weak-colimit`), so that a relative
  cellular morphism out of a tabular extension is weakly relative cellular and a cellular extension
  is weakly cellular (`cor:rel-cellular-weakly`, restated above); and a weak colimit over a chain
  out
  of a tabular extension, with steps surjective on objects and a bottom leg bijective on objects, is
  a colimit (`isColimit_of_isWeakColimit_cls`, `lem:weak-colimit-strict`), all in
  WeakStrict/ColimitClasses.lean;
* weak is essentially strict (section "Weak is essentially strict", `sec:weak-essential`): out of
  a tabular globular extension, a weakly relative cellular class is the class of a relative
  cellular morphism followed by an isomorphism up to two-cells
  (`exists_relCellular_of_isWeaklyRelCellular`, `thm:weak-strict`, WeakStrict/Strictify.lean),
  through the strict tower over the weak chain (`strictTower`, `strictIso`,
  `rem:weak-strict-tower`, WeakStrict/StrictTower.lean); and a cellular extension is equivalent to
  one cellular over any given completion (`exists_cellularOver_of_cellularOver`,
  `cor:cellular-over-any-completion`, WeakStrict/WeaklyCellular.lean).

Two choices are nonstandard. The hom-sets of the category up to two-cells are quotients, so that
weak colimits and isomorphisms up to two-cells are the general colimits of chains and
isomorphisms of the Prerequisites chapter in that category, with no bicategorical definitions.
And strict implies weak is proved by correcting a morphism along a filling extension, which is
bijective on objects (`lem:correction`), with no cylinder construction (`rem:no-cylinder`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Relative cellular morphisms are weakly relative cellular** (blueprint
`cor:rel-cellular-weakly` (1)). For a tabular globular extension `E` (`def:tabular`) and a
relative cellular morphism `F : E → E'` of globular extensions (`def:is-rel-cellular`), the class
`[F]` is weakly relative cellular (`def:weakly-rel-cellular`). The proof is
`IsRelativeCellular.isWeaklyRelCellular` (WeakStrict/ColimitClasses.lean). -/
theorem isWeaklyRelCellular_of_isRelativeCellular {E E' : GlobularExtension} (hE : IsTabular E)
    {F : GlobularFunctor E E'} (hF : IsRelativeCellular F) : F.cls.IsWeaklyRelCellular :=
  hF.isWeaklyRelCellular hE

/-- **Cellular globular extensions are weakly cellular** (blueprint
`cor:rel-cellular-weakly` (2)). Every cellular globular extension `C` (`def:cellular`) is weakly
cellular (`def:weakly-cellular`). The proof is `IsCellular.isWeaklyCellular`
(WeakStrict/ColimitClasses.lean). -/
theorem isWeaklyCellular_of_isCellular {C : GlobularExtension} (hC : IsCellular C) :
    IsWeaklyCellular C :=
  hC.isWeaklyCellular

/-- **Weak cellularity does not depend on the completion** (blueprint
`prop:weakly-cellular-any-completion`). For a weakly cellular globular extension `C`
(`def:weakly-cellular`) and a globular completion `Θ` (`def:completion`), every class `f : Θ → C`
of morphisms up to two-cells is weakly relative cellular (`def:weakly-rel-cellular`). There is
exactly one such class (`prop:completion-initial`). The proof is
`IsWeaklyCellular.isWeaklyRelCellular` (WeakStrict/WeakIso.lean). -/
theorem isWeaklyRelCellular_of_isWeaklyCellular {C : GlobularExtension} (hC : IsWeaklyCellular C)
    {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (f : ExtClass Θ C) : f.IsWeaklyRelCellular :=
  hC.isWeaklyRelCellular hΘ f

end HomotopyHypothesis.Globular
