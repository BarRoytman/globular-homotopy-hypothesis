import HomotopyHypothesis.Lifting.Lifting
import HomotopyHypothesis.Lifting.Attachments
import HomotopyHypothesis.Lifting.Complexes
import HomotopyHypothesis.Lifting.Cofibrations
import HomotopyHypothesis.Lifting.SmallObject
import HomotopyHypothesis.Lifting.Cocomplete
import HomotopyHypothesis.Lifting.SmallObjectMaps
import HomotopyHypothesis.Lifting.SmallObjectFunctorial
import HomotopyHypothesis.Lifting.Models

/-!
# Lifting properties and the small object argument

This is the front file of the chapter "Lifting properties and the small object argument"
(blueprint chapter `ch:lifting`). Through its imports it imports the whole chapter. The chapter
works in an arbitrary category. It defines families of morphisms (`CategoryTheory.MorphismFamily`),
the lifting property (`CategoryTheory.HasLift`), the injectives of a family and the morphisms with
the left lifting property against them (`MorphismFamily.Inj`, `MorphismFamily.Llp`), the union of
two families (`MorphismFamily.union`), retracts of morphisms (`CategoryTheory.IsRetract`),
attachments of cells of a family by their universal
property (`MorphismFamily.IsCellAttachment`), chains whose steps attach cells of a family and
relative cell complexes of a family (`MorphismFamily.IsCellChain`, `MorphismFamily.IsCellComplex`),
retracts under the source and the cofibrations a family generates (`CategoryTheory.IsRetractUnder`,
`MorphismFamily.IsCofibration`), the hypotheses of the small object argument
(`MorphismFamily.HasAttachments`, `MorphismFamily.HasCellChainColimits`,
`MorphismFamily.IsSmallRel`), with separation relative to cell chains (`MorphismFamily.IsSeparatedRel`), which the chapter
"Homotopy lifting for balls" uses, functorial factorizations (`FunctorialFactorization`), and the
two conclusions of the small object argument (`MorphismFamily.HasCellFactorizations`,
`MorphismFamily.HasFunctorialCellFactorizations`). It proves that lifting properties are closed
under isomorphisms, composites and retracts, that the injectives of a union of two families are the
morphisms injective for both, that in a cocomplete category every family has attachments, that
relative cell complexes are cofibrations, that
relative cell complexes and cofibrations have the left lifting property against the injectives,
the retract argument, and the small object argument for chains indexed by the natural numbers, in
its functorial form: a square between two morphisms induces maps between the stages of their small
object chains, and so a morphism between the middle objects of their factorizations, compatible
with identities and composites. For models of a globular extension it defines the family `I` of
the boundary inclusions (`Model.boundaryInclusionFamily`), proves that attachments along cell data
are the attachments of `I`-cells and relative cell complexes the relative `I`-cell complexes, and
that the globe models and the boundary models are small relative to the cell chains of every family
of morphisms of models, and that every family of morphisms of models has attachments.

The file restates four results, each in the namespace `HomotopyHypothesis.Lifting` and proved by
the declaration it names, with the same hypotheses and the same conclusion:
- the small object argument in its functorial form (`thm:functorial-small-object-argument`);
- the small object argument (`thm:small-object-argument`);
- the cofibrations are the morphisms with the left lifting property against the injectives
  (`cor:cofibration-eq-llp`);
- relative cell complexes of models are the relative `I`-cell complexes
  (`cor:rel-cell-complex-family`).
The blueprint `\lean{}` tags of these results name the restatements of this file. The statements
do not depart from the blueprint, and no declaration of the chapter depends on `sorry`.

The sections of the chapter are formalized in the following files. "Lifting properties"
(`sec:lifting-properties`) is Lifting.lean. "Attaching cells of a family"
(`sec:lifting-attachments`) is Attachments.lean. "Relative cell complexes of a family"
(`sec:lifting-complexes`) is Complexes.lean. "Cofibrations and the retract argument"
(`sec:lifting-cofibrations`) is Cofibrations.lean. "The small object argument"
(`sec:lifting-small-object`) is SmallObject.lean (the hypotheses, the factorizations and the
chain), Cocomplete.lean (attachments in a cocomplete category), SmallObjectMaps.lean (the maps of
chains along squares) and SmallObjectFunctorial.lean (the factorization and the theorems).
"Boundary inclusions of models" (`sec:lifting-models`) is Models.lean.

## Background

A family of morphisms `A : MorphismFamily C` (`def:morphism-family`) is a set `A.Index` and morphisms
`A.map λ : A.src λ → A.tgt λ`. `A.IsCellComplex f` (`def:family-cell-complex`) says that `f` is the
first leg of a colimit cocone of a chain whose steps attach `A`-cells; `A.Inj p` (`def:injective`)
that `p` has the right lifting property against every member of `A`; `A.IsCofibration f`
(`def:generated-cofibration`) that `f` is a retract under its source of a relative `A`-cell
complex; and `A.Llp f` that `f` has the left lifting property against every `A`-injective. For
models, `IsRelCellComplex f` (`Models/Complex.lean`, `def:rel-cell-complex`) says that `f` has a
presentation as a relative cell complex, attaching cells along cell data at every step.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Lifting

open CategoryTheory Globular Model

universe u

/-- **The small object argument, functorial form** (blueprint
`thm:functorial-small-object-argument`). Let `A` be a family of morphisms of a category `C` such
that (i) `A` has attachments, (ii) every `A`-cell chain has a colimit cocone, and (iii) the source of
every member of `A` is small relative to `A`-cell chains. Then `A` has functorial cell
factorizations: there is a functorial factorization of `C` whose first factors are relative `A`-cell
complexes and whose second factors are `A`-injective. -/
theorem hasFunctorialCellFactorizations {C : Category.{u}} (A : MorphismFamily C)
    (hatt : A.HasAttachments) (hcol : A.HasCellChainColimits)
    (hsmall : ∀ l : A.Index, A.IsSmallRel (A.src l)) : A.HasFunctorialCellFactorizations :=
  A.hasFunctorialCellFactorizations hatt hcol hsmall

/-- **The small object argument** (blueprint `thm:small-object-argument`). Let `A` be a family of
morphisms of a category `C` such that (i) `A` has attachments, (ii) every `A`-cell chain has a
colimit cocone, and (iii) the source of every member of `A` is small relative to `A`-cell chains.
Then every morphism of `C` factors as a relative `A`-cell complex followed by an `A`-injective
morphism. -/
theorem hasCellFactorizations {C : Category.{u}} (A : MorphismFamily C) (hatt : A.HasAttachments)
    (hcol : A.HasCellChainColimits) (hsmall : ∀ l : A.Index, A.IsSmallRel (A.src l)) :
    A.HasCellFactorizations :=
  A.hasCellFactorizations hatt hcol hsmall

/-- **Cofibrations are the morphisms with the left lifting property against the injectives**
(blueprint `cor:cofibration-eq-llp`). If a family `A` of morphisms of a category `C` has cell
factorizations, then a morphism of `C` is an `A`-cofibration if and only if it has the left
lifting property against every `A`-injective morphism. -/
theorem isCofibration_iff_llp {C : Category.{u}} {A : MorphismFamily C}
    (hfac : A.HasCellFactorizations) {X Y : C.Obj} (f : C.Hom X Y) :
    A.IsCofibration f ↔ A.Llp f :=
  MorphismFamily.isCofibration_iff_llp hfac f

/-- **Relative cell complexes are the relative `I`-cell complexes** (blueprint
`cor:rel-cell-complex-family`). For a globular extension `E`, a morphism of models of `E` is a
relative cell complex if and only if it is a relative cell complex of the family `I` of the
boundary inclusions. -/
theorem isRelCellComplex_iff_isCellComplex {E : GlobularExtension} {X Y : Mod E}
    (f : (modelCat E).Hom X Y) : IsRelCellComplex f ↔ (boundaryInclusionFamily E).IsCellComplex f :=
  Model.isRelCellComplex_iff_isCellComplex f

end HomotopyHypothesis.Lifting
