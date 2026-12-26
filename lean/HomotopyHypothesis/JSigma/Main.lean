import HomotopyHypothesis.JSigma.Coherators

/-!
# Relative J_σ-cell complexes are weak equivalences

This is the front file of the chapter "Relative J_σ-cell complexes are weak equivalences"
(blueprint chapter `ch:jsigma`). Through `Coherators.lean` it imports the whole chapter. The chapter
proves Theorem J (`thm:jsigma`): for every coherator `C`, every relative J_σ-cell complex of models
of `C` is a weak equivalence. The route: composition operations with left-inverse cells
(`def:left-inverse-cells`), which every family of composition operations on an extension with
fillers has (`lem:fillers-left-inverse-cells`); the cylinder datum of an attachment along sources, a
cylinder datum from the identity to `i ∘ r` for the pair of the two-step presentation of the
attachment with the empty set of indices, compatible at its attached cells (`def:attachment-datum`,
`lem:attachment-datum-compatible`); the lifting criterion for
an attachment along sources over a presented extension with a consistent filler set defined at
every marked generator (`thm:source-attachment-weq`), then for relative J_σ-cell complexes
(`thm:source-complex-weq-presented`); finally the filler set that the relative cylinder functor of
a global contraction of a coherator provides (`cor:contraction-filler-set`), collected with the
left-inverse cells in the standing data of a coherator (`lem:coherator-standing-data`,
`Globular.IsCoherator.exists_standingData` in `Coherators.lean`).

The file restates four results, each in the namespace `HomotopyHypothesis.JSigma` and each with the
same hypotheses and the same conclusion as the declaration that proves it:
- fillers give left-inverse cells (`lem:fillers-left-inverse-cells`), proved by
  `Globular.CompositionOps.hasLeftInverseCells_of_hasFillers`;
- attachments along sources are weak equivalences over a presented extension
  (`thm:source-attachment-weq`), proved by `Model.AttachesAlongSources.isWeakEquivalence`;
- relative J_σ-cell complexes are weak equivalences over a presented extension
  (`thm:source-complex-weq-presented`), proved by `Model.IsSourceComplex.isWeakEquivalence`;
- Theorem J (`thm:jsigma`), proved by `Globular.IsCoherator.isWeakEquivalence_of_isSourceComplex`.
The blueprint `\lean{}` tags of these four results name the restatements of this file. The
statements do not depart from the blueprint; no declaration of the chapter depends on `sorry`.

The sections of the chapter are formalized in the following files. "Left-inverse cells"
(`sec:jsigma-left-inverse-cells`) is LeftInverseCells.lean, "The cylinder datum of an attachment
along sources" (`sec:jsigma-datum`) is AttachmentDatum.lean, "Attachments along sources are weak
equivalences" (`sec:jsigma-weq`) is SourceWeq.lean, and "Coherators" (`sec:jsigma-coherators`) is
Coherators.lean.

## Background

`HasFillers E` (`Globular/Cell.lean`, `def:has-fillers`) says that every parallel pair of cells of
`E` has a filler, and `IsCoherator C` (`Coherator/Coherator.lean`, `def:coherator`) that `C` is
cellular and has fillers. Composition operations `O : CompositionOps E`
(`Coherator/CompositionOps.lean`, `def:composition-operations`) compute composites, reversals and
identity cells in every model; `O.HasLeftInverseCells` is defined in `LeftInverseCells.lean`. A
presented extension `E : PresentedExt Θ` (`def:presented-extension`) has an underlying globular
extension `E.ext`, generators `E.Gen T n` and markings `S : T.Marking` of their tables;
`IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A filler set
`Φ : FillerSet E O` (`def:filler-set`) assigns to some marked generators `(W, S)` a cell
`Φ.val W S`, an optional value; `Φ` is defined at `(W, S)` when `(Φ.val W S).isSome`, and
`Φ.IsTotal` (`def:filler-set-defined-everywhere`) says that `Φ` is defined at every marked
generator. Its consistency
`FillerSet.IsConsistent hΘ Φ` is `def:consistent-filler-set`. Source data, `AttachesAlongSources i K c`,
`IsSourceComplex f` and `IsWeakEquivalence f` are recalled in `AttachmentDatum.lean` and
`SourceWeq.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.JSigma

open CategoryTheory Globular Model

/-- **Fillers give left-inverse cells** (blueprint `lem:fillers-left-inverse-cells`). Let `E` be a globular
extension in which every parallel pair of cells has a filler (`hE`). Then every family `O` of
composition operations on `E` has left-inverse cells. -/
theorem hasLeftInverseCells_of_hasFillers {E : GlobularExtension} (hE : HasFillers E)
    (O : CompositionOps E) : O.HasLeftInverseCells :=
  CompositionOps.hasLeftInverseCells_of_hasFillers hE O

/-- **Attachments along sources are weak equivalences** (blueprint
`thm:source-attachment-weq`). Let `Θ` be a globular completion (`hΘ`), `E` a presented extension
over `Θ`, `O` composition operations on `E` with left-inverse cells (`hO`), and `Φ` a consistent filler
set on `E` for `O` (`hΦ`) that is defined at every marked generator of `E` (`htot`). Then every
morphism of models `i : X → X'` of `E` that attaches cells `c_a` along source data `K` (`h`) is a
weak equivalence. -/
theorem isWeakEquivalence_of_attachesAlongSources {Θ : GlobularExtension} {E : PresentedExt Θ} (hΘ : IsCompletion Θ)
    {O : CompositionOps E.ext} (hO : O.HasLeftInverseCells) (Φ : FillerSet E O)
    (hΦ : FillerSet.IsConsistent hΘ Φ)
    (htot : Φ.IsTotal)
    {X X' : Mod E.ext} {i : (modelCat E.ext).Hom X X'} {K : SourceData X.val}
    {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)} (h : AttachesAlongSources i K c) :
    IsWeakEquivalence i :=
  h.isWeakEquivalence hΘ hO Φ hΦ htot

/-- **Relative J_σ-cell complexes are weak equivalences over a presented extension** (blueprint
`thm:source-complex-weq-presented`). Let `Θ` be a globular completion (`hΘ`), `E` a presented
extension over `Θ`, `O` composition operations on `E` with left-inverse cells (`hO`), and `Φ` a
consistent filler set on `E` for `O` (`hΦ`) that is defined at every marked generator of `E`
(`htot`). Then every relative J_σ-cell complex `f : X → Y` of models of `E` (`hf`) is a weak
equivalence. -/
theorem isWeakEquivalence_of_isSourceComplex_presented {Θ : GlobularExtension} {E : PresentedExt Θ}
    (hΘ : IsCompletion Θ) {O : CompositionOps E.ext} (hO : O.HasLeftInverseCells) (Φ : FillerSet E O)
    (hΦ : FillerSet.IsConsistent hΘ Φ)
    (htot : Φ.IsTotal)
    {X Y : Mod E.ext} {f : (modelCat E.ext).Hom X Y} (hf : IsSourceComplex f) :
    IsWeakEquivalence f :=
  hf.isWeakEquivalence hΘ hO Φ hΦ htot

/-- **Theorem J** (blueprint `thm:jsigma`). Let `C` be a coherator (`hC`). Every relative J_σ-cell
complex `f : X → Y` of models of `C` (`hf`) is a weak equivalence. -/
theorem isWeakEquivalence_of_isSourceComplex {C : GlobularExtension} (hC : IsCoherator C)
    {X Y : Mod C} {f : (modelCat C).Hom X Y} (hf : IsSourceComplex f) : IsWeakEquivalence f :=
  hC.isWeakEquivalence_of_isSourceComplex hf

end HomotopyHypothesis.JSigma
