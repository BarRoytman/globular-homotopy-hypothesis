import HomotopyHypothesis.SourceAttachments.Pushout
import HomotopyHypothesis.SourceAttachments.Existence
import HomotopyHypothesis.SourceAttachments.Presentation
import HomotopyHypothesis.SourceAttachments.Complexes
import HomotopyHypothesis.Lifting.SmallObjectFunctorial

/-!
# The source inclusions as a generating family

This file formalizes the end of the section "Relative J_σ-cell complexes"
(`sec:sourceattach-complexes`) of the blueprint chapter "Attaching cells along their sources"
(`ch:sourceattach`), which compares the notions of the chapter with the general notions of the
chapter "Lifting properties and the small object argument" (`ch:lifting`): relative
J_σ-cell complexes are the relative cell complexes of the family `J_σ`
(`isSourceComplex_iff_isCellComplex`, `cor:source-complex-family`); every source inclusion is a
relative `I`-cell complex, so has the left lifting property against the `I`-injectives
(`isCellComplex_sourceInclusion`, `llp_sourceInclusion`, `lem:source-inclusion-cofibration`); and
the families `I` and `J_σ` have functorial cell factorizations
(`hasFunctorialCellFactorizations_boundaryInclusionFamily`,
`hasFunctorialCellFactorizations_sourceInclusionFamily`, `thm:model-small-object`). The readings of the
injectives of the two families in cells are in `Injective.lean`.

The formalization follows the blueprint. The lemma `isSourceInclusionPushout_of_isCellAttachment`
has no blueprint node: it reads attaching maps for `J_σ` as source data, through the cells the
attaching maps name.

## Background

Recall from `Pushout.lean` the family `sourceInclusionFamily E` of the source inclusions
`j_n : D^n → D^{n+1}` (`J_σ`, `def:source-inclusion`) and `IsSourceInclusionPushout K i h`
(`def:source-inclusion-pushout`), which is `J_σ.IsCellAttachment` for the attaching maps
`(n_a, s̃_a)` of the source data `K`. Recall from `Lifting/Models.lean` the family
`boundaryInclusionFamily E` of the boundary inclusions `b_n : ∂D^n → D^n` (`I`,
`def:boundary-inclusion-family`). For a family `A`, `A.IsCellComplex f` (`def:family-cell-complex`)
says that `f` is the first leg of a colimit cocone of a chain whose steps attach `A`-cells;
`A.Llp f` (`def:injective`) that `f` has the left lifting property against every `A`-injective;
and `A.HasFunctorialCellFactorizations` (`def:functorial-cell-factorizations`) that there is
a functorial factorization (`FunctorialFactorization`, `def:functorial-factorization`) whose first
factors are relative `A`-cell complexes and whose second factors are `A`-injective. `IsSourceComplex f` (`Complexes.lean`,
`def:source-complex`) says that `f` has a presentation as a relative J_σ-cell complex, and
`IsRelCellComplex f` (`def:rel-cell-complex`) that it has one as a relative cell complex.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- An attachment of `J_σ`-cells along attaching maps `g`, with morphisms `g_k : D^{n_k} → X`, is a
pushout of source inclusions along the morphisms naming the cells `g_k(γ_{n_k})` (no blueprint
node; the source data of the cells `g_k(γ_{n_k})` have the attaching maps `g`, since each `g_k` is
the morphism naming `g_k(γ_{n_k})`, by `lem:globe-model-represents`). -/
theorem isSourceInclusionPushout_of_isCellAttachment {X X' : Mod E}
    {g : (sourceInclusionFamily E).AttachingMaps X} {i : (modelCat E).Hom X X'}
    {h : (k : g.Index) → (modelCat E).Hom ((sourceInclusionFamily E).tgt (g.label k)) X'}
    (p : (sourceInclusionFamily E).IsCellAttachment g i h) :
    IsSourceInclusionPushout ⟨g.Index, g.label, fun k => cellOfHom (g.map k)⟩ i h := by
  have hg : (fun k => homOfCell (cellOfHom (g.map k))) = g.map :=
    funext (fun k => homOfCell_cellOfHom (g.map k))
  show (sourceInclusionFamily E).IsCellAttachment
    ⟨g.Index, g.label, fun k => homOfCell (cellOfHom (g.map k))⟩ i h
  rw [hg]
  exact p

/-- **Relative J_σ-cell complexes are the relative cell complexes of the family `J_σ`** (blueprint
`cor:source-complex-family`): a morphism of models `f` is a relative J_σ-cell complex
(`def:source-complex`) if and only if it is a relative cell complex of the family `J_σ`
(`def:family-cell-complex`). The two notions have the same chain and the same colimit cocone; a step
that attaches cells along source data attaches `J_σ`-cells along the morphisms naming the sources,
and conversely (`lem:source-attachment-pushout`). -/
theorem isSourceComplex_iff_isCellComplex {X Y : Mod E} (f : (modelCat E).Hom X Y) :
    IsSourceComplex f ↔ (sourceInclusionFamily E).IsCellComplex f := by
  refine ⟨fun ⟨P⟩ => ?_, fun hf => ?_⟩
  · -- From a presentation: each step is a pushout of source inclusions.
    refine ⟨P.chain, P.cocone, fun n => ?_, P.isColimit, P.leg_zero⟩
    exact ⟨⟨(P.sources n).Index, (P.sources n).dim, fun a => homOfCell ((P.sources n).source a)⟩,
      fun a => homOfCell (P.newCell n a),
      (attachesAlongSources_iff_isSourceInclusionPushout (P.chain.step n) (P.sources n)
        (P.newCell n)).mp (P.attach n)⟩
  · -- From a `J_σ`-cell chain: each step attaches cells along the source data it names.
    obtain ⟨c, d, hc, hd, h0⟩ := hf
    exact ⟨{ chain := c
             sources := fun n => ⟨(hc n).choose.Index, (hc n).choose.label,
               fun k => cellOfHom ((hc n).choose.map k)⟩
             newCell := fun n k => cellOfHom ((hc n).choose_spec.choose k)
             attach := fun n => (isSourceInclusionPushout_of_isCellAttachment
               (hc n).choose_spec.choose_spec).attachesAlongSources
             cocone := d
             leg_zero := h0
             isColimit := hd }⟩

/-- **The source inclusions are relative `I`-cell complexes** (blueprint
`lem:source-inclusion-cofibration`, first part): for every `n`, the source inclusion
`j_n : D^n → D^{n+1}` is a relative `I`-cell complex. It attaches the generic `(n+1)`-cell along
the generic `n`-cell (`lem:source-inclusion-attaches`), so it has a presentation as a relative cell
complex with two steps (`lem:source-attachment-presentation`), and relative cell complexes are
relative `I`-cell complexes (`cor:rel-cell-complex-family`). -/
theorem isCellComplex_sourceInclusion (E : GlobularExtension) (n : Nat) :
    (boundaryInclusionFamily E).IsCellComplex (sourceInclusion E n) :=
  (isRelCellComplex_iff_isCellComplex (sourceInclusion E n)).mp
    ⟨(attachesAlongSources_sourceInclusion E n).exists_presentation.choose⟩

/-- **The source inclusions have the left lifting property against the `I`-injectives** (blueprint
`lem:source-inclusion-cofibration`, second part): every source inclusion `j_n` lies in
`Llp(Inj I)`, by the first part and `lem:cell-complex-lifting`. -/
theorem llp_sourceInclusion (E : GlobularExtension) (n : Nat) :
    (boundaryInclusionFamily E).Llp (sourceInclusion E n) :=
  fun p hp => (isCellComplex_sourceInclusion E n).hasLift p hp

/-- **The families `I` and `J_σ` have functorial cell factorizations** (blueprint
`thm:model-small-object`, the family `I`): for every globular extension `E`, there is a functorial
factorization of the category of models of `E` whose first factors are relative `I`-cell complexes
and whose second factors are `I`-injective. The hypotheses of the small object argument
(`thm:functorial-small-object-argument`) hold: every family of morphisms of models has attachments
(`lem:model-attachments`), cell chains of models have colimits, and the boundary models are small
(`lem:model-small`). -/
theorem hasFunctorialCellFactorizations_boundaryInclusionFamily (E : GlobularExtension) :
    (boundaryInclusionFamily E).HasFunctorialCellFactorizations :=
  (boundaryInclusionFamily E).hasFunctorialCellFactorizations
    (hasAttachments _) (hasCellChainColimits _)
    (fun n => isSmallRel_bdryModel _ n)

/-- **The families `I` and `J_σ` have functorial cell factorizations** (blueprint
`thm:model-small-object`, the family `J_σ`): for every globular extension `E`, there is a functorial
factorization of the category of models of `E` whose first factors are relative cell complexes of
the family `J_σ` and whose second factors are `J_σ`-injective. The hypotheses of the small object
argument hold: every family of morphisms of models has attachments (`lem:model-attachments`), cell
chains of models have colimits, and the globe models are small (`lem:model-small`). -/
theorem hasFunctorialCellFactorizations_sourceInclusionFamily (E : GlobularExtension) :
    (sourceInclusionFamily E).HasFunctorialCellFactorizations :=
  (sourceInclusionFamily E).hasFunctorialCellFactorizations
    (hasAttachments _) (hasCellChainColimits _)
    (fun n => isSmallRel_globeModel _ n)

end HomotopyHypothesis.Model
