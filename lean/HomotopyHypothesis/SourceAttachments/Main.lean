import HomotopyHypothesis.SourceAttachments.Attach
import HomotopyHypothesis.SourceAttachments.Pushout
import HomotopyHypothesis.SourceAttachments.Existence
import HomotopyHypothesis.SourceAttachments.Presentation
import HomotopyHypothesis.SourceAttachments.Retraction
import HomotopyHypothesis.SourceAttachments.Complexes
import HomotopyHypothesis.SourceAttachments.Generating
import HomotopyHypothesis.SourceAttachments.Injective
import HomotopyHypothesis.SourceAttachments.Free
import HomotopyHypothesis.SourceAttachments.FreeChain

/-!
# Attaching cells along their sources

This is the front file of the chapter "Attaching cells along their sources" (blueprint chapter
`ch:sourceattach`). Through its imports it imports the whole chapter. The chapter defines source
data on a presheaf (a family of cells `s_a`), attachments of cells along source data by their
universal property (`Model.AttachesAlongSources`), the source inclusions `j_n : D^n → D^{n+1}`, the
canonical retraction of an attachment along sources over composition operations, and relative
J_σ-cell complexes (`Model.SourceComplex`, `Model.IsSourceComplex`). It proves that `j_n` attaches
the generic `(n+1)`-cell along the generic `n`-cell, that attachments along sources are the pushouts
of families of source inclusions, that attachments along sources exist, that each has a
presentation as a relative cell complex with two steps that attaches exactly the targets `tgt(c_a)`
at step `0` and the cells `c_a` at step `1`, that free models preserve attachments along sources,
and that the morphism between free models induced by a relative J_σ-cell complex is a relative
J_σ-cell complex. It compares these notions with those of the chapter "Lifting properties and the
small object argument" for the family `J_σ` of the source inclusions (`Model.sourceInclusionFamily`):
a pushout of source inclusions (`Model.IsSourceInclusionPushout`) is defined as an attachment of
`J_σ`-cells, relative J_σ-cell complexes are the relative cell complexes of the family `J_σ`, the
source inclusions have the left lifting property against the `I`-injectives, the injectives of the
families `I` and `J_σ` are read in cells, and both families have functorial cell factorizations, by
the small object argument. That free models preserve colimits of chains is proved in the chapter "Complexes
over a presented extension" (`lem:free-chain-colimit`, `Model.FreeStages.cocone_isColimit`).

The file restates seven results, each in the namespace `HomotopyHypothesis.SourceAttachments` and
proved by the declaration with the same last name component in the namespace
`HomotopyHypothesis.Model` (for the fourth and fifth, in `Model.AttachesAlongSources` and
`Model.IsSourceComplex`), with the same hypotheses and the same conclusion:
- the source inclusion attaches the generic cell (`lem:source-inclusion-attaches`);
- attachments along sources are pushouts of source inclusions (`lem:source-attachment-pushout` (a));
- attachments along sources exist (`thm:source-attachment-exists`);
- every attachment along sources has a presentation with two steps
  (`lem:source-attachment-presentation` (2));
- the free model of a relative J_σ-cell complex is one (`cor:free-source-complex`);
- the families `I` and `J_σ` have functorial cell factorizations (`thm:model-small-object`, two
  declarations).
The blueprint `\lean{}` tags of these results name the restatements of this file. The statements
do not depart from the blueprint, and no declaration of the chapter depends on `sorry`.

The sections of the chapter are formalized in the following files. "Attaching cells along their
sources" (`sec:sourceattach-attaching`) is Attach.lean and Pushout.lean. "Two attachments of cells"
(`sec:sourceattach-existence`) is Existence.lean and Presentation.lean. "The canonical retraction"
(`sec:sourceattach-retraction`) is Retraction.lean. "Relative J_σ-cell complexes"
(`sec:sourceattach-complexes`) is Complexes.lean, Generating.lean and Injective.lean. "Free models" (`sec:sourceattach-free`) is
Free.lean and FreeChain.lean.

## Background

Source data `K : SourceData X.val` on a model `X` are a set `K.Index`, dimensions `K.dim a` and
cells `K.source a` of `X` (`def:source-data`); `AttachesAlongSources i K c` says that `i : X → X'`
attaches the cells `c a ∈ X'_{dim a + 1}` to `X` along `K` (`def:attaches-along-sources`); both are
in `Attach.lean`, with the globe models `globeModel E n` (`D^n`) and their generic cells
`globeCell E n`. A presentation `Q : RelCellComplex i` of a morphism of models as a relative cell
complex (`Models/Complex.lean`, `def:rel-cell-complex`) and the statement that it attaches exactly a
family of cells (`Q.AttachesExactly`, `def:attaches-exactly`) are recalled in `Presentation.lean`.
For a morphism of globular extensions `σ : E → E'`, `restrictModel σ Z` is the restriction `σ^*Z`
of a model of `E'` (`def:restrict-model`), `IsFreeModel σ η` says that `η : X → σ^*Z` exhibits `Z`
as a free model of `E'` on `X` along `σ` (`def:free-model`), and `hX.lift W f` is the
factorization of `f` through a free model (`def:free-model-lift`). The families of morphisms
`Model.boundaryInclusionFamily E` (`I`, the boundary inclusions `∂D^n → D^n`, in
`Lifting/Models.lean`) and `Model.sourceInclusionFamily E` (`J_σ`, in `Pushout.lean`) are indexed by
the natural numbers, and `A.HasFunctorialCellFactorizations` (`Lifting/SmallObject.lean`,
`def:functorial-cell-factorizations`) says that there is a functorial factorization of the category
(`FunctorialFactorization`, `def:functorial-factorization`: a factorization `f = R(f) ∘ L(f)` of
every morphism, with a morphism between the middle objects for every commutative square, compatible
with identities and composites of squares) whose first factors `L(f)` are relative cell complexes
of the family `A` and whose second factors `R(f)` have the right lifting property against every
member of `A`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.SourceAttachments

open CategoryTheory Globular Model

variable {E E' : GlobularExtension}

/-- **The source inclusion attaches the generic cell** (blueprint
`lem:source-inclusion-attaches`). For a globular extension `E` and `n ≥ 0`, the source inclusion
`j_n : D^n → D^{n+1}` attaches the generic `(n+1)`-cell to `D^n` along the source data of the
generic `n`-cell. -/
theorem attachesAlongSources_sourceInclusion (E : GlobularExtension) (n : Nat) :
    AttachesAlongSources (sourceInclusion E n) (SourceData.single (globeCell E n))
      (fun _ => globeCell E (n + 1)) :=
  Model.attachesAlongSources_sourceInclusion E n

/-- **Attachments along sources are pushouts of source inclusions** (blueprint
`lem:source-attachment-pushout` (a)). Let `i : X → X'` be a morphism of models of a globular
extension `E`, `K` source data on `X` with dimensions `n_a` and sources `s_a`, and `c_a ∈ X'_{n_a+1}`
cells. Then `i` attaches the cells `c` to `X` along `K` if and only if `i`, with the morphisms
`c̃_a : D^{n_a+1} → X'` naming the cells, is a pushout of the source inclusions `j_{n_a}` along the
morphisms `s̃_a : D^{n_a} → X`. -/
theorem attachesAlongSources_iff_isSourceInclusionPushout {X X' : Mod E}
    (i : (modelCat E).Hom X X') (K : SourceData X.val)
    (c : (a : K.Index) → X'.val.Cell (K.dim a + 1)) :
    AttachesAlongSources i K c ↔ IsSourceInclusionPushout K i (fun a => homOfCell (c a)) :=
  Model.attachesAlongSources_iff_isSourceInclusionPushout i K c

/-- **Cells can be attached along sources to every model** (blueprint
`thm:source-attachment-exists`). For every model `X` of a globular extension `E` and source data `K`
on `X`, there are a model `X'`, a morphism of models `i : X → X'` and cells `c_a ∈ X'_{n_a+1}` such
that `i` attaches the cells `c_a` to `X` along `K`. -/
theorem exists_attachesAlongSources (X : Mod E) (K : SourceData X.val) :
    ∃ (X' : Mod E) (i : (modelCat E).Hom X X')
      (c : (a : K.Index) → X'.val.Cell (K.dim a + 1)), AttachesAlongSources i K c :=
  Model.exists_attachesAlongSources X K

/-- **An attachment along sources is a relative cell complex with two steps** (blueprint
`lem:source-attachment-presentation` (2)). Let `i : X → X'` attach cells `c_a` to `X` along source
data `K` with dimensions `n_a`. Then `i` has a presentation as a relative cell complex that
attaches exactly the family of cells on `A ⊔ A` that is `(n_a, tgt(c_a))` at `inl a` and
`(n_a + 1, c_a)` at `inr a`, with the stage clauses `k = 0` at `inl a` and `k = 1` at `inr a`. -/
theorem exists_presentation {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : SourceData X.val}
    {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)} (h : AttachesAlongSources i K c) :
    ∃ Q : RelCellComplex i, Q.AttachesExactly
      (Sum.elim (fun a => (⟨K.dim a, X'.val.tgt (c a)⟩ : Σ k : Nat, X'.val.Cell k))
        (fun a => ⟨K.dim a + 1, c a⟩))
      (Sum.elim (fun _ k => k = 0) (fun _ k => k = 1)) :=
  h.exists_presentation

/-- **The free model of a relative J_σ-cell complex** (blueprint `cor:free-source-complex`). Let
`σ : E → E'` be a morphism of globular extensions, `f : X → Y` a relative J_σ-cell complex of models
of `E`, and `η_X : X → σ^*F_X`, `η_Y : Y → σ^*F_Y` morphisms of models that exhibit free models of
`E'` on `X` and on `Y` along `σ`. Then the factorization `lift(η_Y ∘ f) : F_X → F_Y` of `η_Y ∘ f`
through `η_X` is a relative J_σ-cell complex. -/
theorem freeLift {σ : GlobularFunctor E E'} {X Y : Mod E} {f : (modelCat E).Hom X Y}
    (hf : IsSourceComplex f) {FX FY : Mod E'} {ηX : (modelCat E).Hom X (restrictModel σ FX)}
    {ηY : (modelCat E).Hom Y (restrictModel σ FY)} (hX : IsFreeModel σ ηX)
    (hY : IsFreeModel σ ηY) : IsSourceComplex (hX.lift FY ((modelCat E).comp ηY f)) :=
  hf.freeLift hX hY

/-- **The families `I` and `J_σ` have functorial cell factorizations** (blueprint
`thm:model-small-object`, the family `I`). For every globular extension `E`, there is a functorial
factorization of the category of models of `E` whose first factors are relative `I`-cell complexes
and whose second factors are `I`-injective. -/
theorem hasFunctorialCellFactorizations_boundaryInclusionFamily (E : GlobularExtension) :
    (boundaryInclusionFamily E).HasFunctorialCellFactorizations :=
  Model.hasFunctorialCellFactorizations_boundaryInclusionFamily E

/-- **The families `I` and `J_σ` have functorial cell factorizations** (blueprint
`thm:model-small-object`, the family `J_σ`). For every globular extension `E`, there is a
functorial factorization of the category of models of `E` whose first factors are relative cell
complexes of the family `J_σ` and whose second factors are `J_σ`-injective. -/
theorem hasFunctorialCellFactorizations_sourceInclusionFamily (E : GlobularExtension) :
    (sourceInclusionFamily E).HasFunctorialCellFactorizations :=
  Model.hasFunctorialCellFactorizations_sourceInclusionFamily E

end HomotopyHypothesis.SourceAttachments
