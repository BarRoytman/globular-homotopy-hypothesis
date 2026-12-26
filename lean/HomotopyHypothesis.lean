import HomotopyHypothesis.Prerequisites.Elementary
import HomotopyHypothesis.Prerequisites.ElementaryNat
import HomotopyHypothesis.Prerequisites.Category
import HomotopyHypothesis.Prerequisites.Iso
import HomotopyHypothesis.Prerequisites.ArrowTriples
import HomotopyHypothesis.Prerequisites.NatIso
import HomotopyHypothesis.Prerequisites.Free
import HomotopyHypothesis.Prerequisites.FiniteSets
import HomotopyHypothesis.Prerequisites.Zigzag
import HomotopyHypothesis.Prerequisites.Terms
import HomotopyHypothesis.Prerequisites.Colimit
import HomotopyHypothesis.Prerequisites.Indiscrete
import HomotopyHypothesis.Prerequisites.Chain
import HomotopyHypothesis.Prerequisites.ChainSteps
import HomotopyHypothesis.Prerequisites.ChainOfSteps
import HomotopyHypothesis.Prerequisites.Directed
import HomotopyHypothesis.Prerequisites.WellOrder
import HomotopyHypothesis.Prerequisites.WellOrderLex
import HomotopyHypothesis.Prerequisites.WellOrderLexNat
import HomotopyHypothesis.Prerequisites.TransfiniteChain
import HomotopyHypothesis.Prerequisites.TransfiniteChainNat
import HomotopyHypothesis.Prerequisites.TransfiniteChainDiagram
import HomotopyHypothesis.Prerequisites.TransfiniteChainLex
import HomotopyHypothesis.Prerequisites.TransfiniteChainLexMap
import HomotopyHypothesis.Prerequisites.TransfiniteChainLexColimit
import HomotopyHypothesis.Prerequisites.FullSub
import HomotopyHypothesis.Prerequisites.Presheaf
import HomotopyHypothesis.Prerequisites.PresheafRestrict
import HomotopyHypothesis.Prerequisites.Lan
import HomotopyHypothesis.Prerequisites.Yoneda
import HomotopyHypothesis.Prerequisites.PresheafLimit
import HomotopyHypothesis.Prerequisites.EndCat
import HomotopyHypothesis.Prerequisites.EndSquare
import HomotopyHypothesis.Prerequisites.SubPresheaf
import HomotopyHypothesis.Prerequisites.SubPresheafMaps
import HomotopyHypothesis.Prerequisites.PresheafChain
import HomotopyHypothesis.Prerequisites.CoconeData
import HomotopyHypothesis.Prerequisites.ChainAmalgam
import HomotopyHypothesis.Prerequisites.ReflectStep
import HomotopyHypothesis.Prerequisites.ReflectStepLift
import HomotopyHypothesis.Prerequisites.Reflect
import HomotopyHypothesis.Prerequisites.Initial
import HomotopyHypothesis.Prerequisites.ColimitNatIso
import HomotopyHypothesis.Prerequisites.ChainIso
import HomotopyHypothesis.Prerequisites.Equivalence
import HomotopyHypothesis.Prerequisites.Adjunction
import HomotopyHypothesis.Prerequisites.DoubleChain
import HomotopyHypothesis.Prerequisites.DoubleChainDiagonal
import HomotopyHypothesis.Globular.Main
import HomotopyHypothesis.Cellular.Main
import HomotopyHypothesis.Models.Main
import HomotopyHypothesis.Restriction.Main
import HomotopyHypothesis.ComplexRestriction.Main
import HomotopyHypothesis.NormalForm.Main
import HomotopyHypothesis.Supports.Main
import HomotopyHypothesis.Composites.Main
import HomotopyHypothesis.Transfinite.Main
import HomotopyHypothesis.WeakStrict.Main
import HomotopyHypothesis.FreeModels.Main
import HomotopyHypothesis.Coherator.Main
import HomotopyHypothesis.Tables.Main
import HomotopyHypothesis.PresentedComplexes.Main
import HomotopyHypothesis.AraCoherator.Main
import HomotopyHypothesis.RelativeCylinder.Main
import HomotopyHypothesis.VerticalTable.Main
import HomotopyHypothesis.CoheratorFillers.Main
import HomotopyHypothesis.VerticalExtension.Main
import HomotopyHypothesis.CoheratorCylinders.Main
import HomotopyHypothesis.Lifting.Main
import HomotopyHypothesis.ModelCategories.Main
import HomotopyHypothesis.BallLifting.Main
import HomotopyHypothesis.SourceAttachments.Main
import HomotopyHypothesis.WeakEquivalences.Main
import HomotopyHypothesis.JSigma.Main
import HomotopyHypothesis.GlobeCylinders.Main
import HomotopyHypothesis.ModelStructure.Main

/-!
Root file of the library, which imports every chapter.

The library formalizes, blueprint-first, the theory set out in the chapters of the blueprint
(blueprint/src), chapter by chapter in their order. Every definition, lemma, proposition, theorem
and corollary of the blueprint names its formalization here; what the blueprint records in
remarks as not formalized has none. The chapters, by title and label, with the directory of
HomotopyHypothesis/ that formalizes each:

* Conventions and notation (ch:conventions): no directory, since the chapter has no definitions
  or results of its own;
* Prerequisites (ch:prerequisites): Prerequisites/;
* Globular extensions (ch:globular): Globular/;
* Cellular globular extensions (ch:cellular): Cellular/;
* Models (ch:models): Models/;
* Restriction and free models (ch:restriction): Restriction/;
* Restriction of cell complexes (ch:complex-restriction): ComplexRestriction/;
* Normal forms (ch:normal-forms): NormalForm/;
* Supports and subcomplexes (ch:supports): Supports/;
* Composites of relative cellular morphisms (ch:composites): Composites/;
* Towers and complexes of ordinal length (ch:transfinite): Transfinite/;
* Weak and strict (ch:weak-strict): WeakStrict/;
* Free models on globular sets (ch:free-models): FreeModels/;
* Coherators (ch:coherators): Coherator/;
* Tables and their cells (ch:tablecells): Tables/;
* Complexes over a presented extension (ch:presentedcomplexes): PresentedComplexes/;
* Ara coherators (ch:aracoherators): AraCoherator/;
* Relative cylinders (ch:relcylinders): RelativeCylinder/;
* Fillers through the vertical table (ch:verticaltable): VerticalTable/;
* Relative cylinders over Ara coherators (ch:coheratorfillers): CoheratorFillers/;
* The vertical extension (ch:verticalext): VerticalExtension/;
* Relative cylinders over coherators (ch:coheratorcylinders): CoheratorCylinders/;
* Lifting properties and the small object argument (ch:lifting): Lifting/;
* Model structures (ch:modelcategories): ModelCategories/;
* Homotopy lifting for balls (ch:balllifting): BallLifting/;
* Attaching cells along their sources (ch:sourceattach): SourceAttachments/;
* Weak equivalences (ch:weakequiv): WeakEquivalences/;
* Relative J_σ-cell complexes are weak equivalences (ch:jsigma): JSigma/;
* Cylinders of globes and boundaries (ch:globecylinders): GlobeCylinders/;
* The model structure on models of a coherator (ch:modelstructure): ModelStructure/.

Every directory but Prerequisites/ has a front file Main.lean, which restates the headline
results of its chapter; the files of Prerequisites/ are imported above one by one. The library
depends on Lean core alone.
-/

set_option autoImplicit false
