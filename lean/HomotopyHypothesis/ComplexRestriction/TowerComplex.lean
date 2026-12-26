import HomotopyHypothesis.ComplexRestriction.TowerAttachInjective
import HomotopyHypothesis.ComplexRestriction.TowerAttachSurjective
import HomotopyHypothesis.ComplexRestriction.TowerAttachUniversal
import HomotopyHypothesis.Restriction.GlueLegs

/-!
# Restriction of attachments and of relative cell complexes along a relative cellular morphism

This file proves `lem:restriction-attachment-transfer`, `thm:restriction-tower-attachment` and
`thm:restriction-tower`, from the subsection "The attachment tower"
(`sec:restriction-towers-attach`) of the blueprint section "Towers".

Suppose that attaching cells to models of `C` is injective at the objects receiving a globe, and let
`P` present a relative cellular morphism `F : C → D`, with generators `g` of arities `a_g` in `C`
(`def:presentation-generators`). For a morphism of models `j : X → X''` of `D` that attaches cells
`c_a` along cell data `L` (code variable `z`), the restriction `F^* j` has a presentation that
attaches exactly the cells `c_a`, read in `F^* X''`, and the generated cells `φ_g^* w` for the
elements `w ∈ X''(F(a_g))` not of the form `j(x)`, the latter at a step whose source stage contains
`w` (`RelCellular.restrictsAttachments`). The proof is that of the blueprint.
* Step 1: the attachment tower of `L` on `X` (`def:attachment-tower`) glues to a model `Z` of `D`
  (`thm:glue-exists`), and the glued base map `b_∞ : X → Z` attaches the glued cells `c_{∞,a}` along
  `L` (`thm:attachment-tower`).
* Steps 2 to 5: the restricted leg `F_{<0}^* v_0` of the gluing is `F^* b_∞`
  (`lem:attachment-tower-glue` (2)); the presentation of it given by `thm:restriction-lax-system` is
  reindexed onto `R_{Γ_P}(b_∞, L)` by `attachTowerReindex`, a bijection that carries the cells and
  the stage clauses (`TowerAttachElements.lean`, `TowerAttachReindex.lean`,
  `TowerAttachInjective.lean`, `TowerAttachSurjective.lean`).
* Step 6: the attachments `b_∞` and `j` are isomorphic under `X`, by an isomorphism matching the
  cells (`lem:attachment-unique`), and the presentation moves along the restricted isomorphism
  together with its named cells (`attachIdx_transfer`).

The formalized proof first replaces `F` by the leg `λ_0` of `P`, which is equal to `F`
(`def:rel-cellular`), so that the restriction of the gluing is a morphism out of `F^* X` itself and
no presentation has to be moved along an equation of its source.

Since restriction of attachments gives restriction of relative cell complexes when attaching cells
to models of `C` is injective at the arities (`lem:restricts-complexes-of-attachments`), and the
arities receive globes (`lem:generator-arity-receives-globe` (1)), `F` restricts relative cell
complexes with `Γ_P` (`RelCellular.restrictsComplexes`).

## Background

From `RestrictComplexes.lean`: a morphism `G : C → D` restricts attachments with a generator system
`Γ` (`RestrictsAttachments Γ`, `def:restricts-attachments`) if for every morphism of models
`j : X → X''` of `D` attaching cells `c_a` along cell data `L`, `G^* j` has a presentation that
attaches exactly the cells of `R_Γ(j, L)` (`attachIdx Γ j z`: the cells `c_a` and the generated
cells `φ_g^* w` for `w ∈ X''(G(a_g))` not of the form `j(x)`) with their stage clauses
(`def:attachment-index`); and `G` restricts relative cell complexes with `Γ`
(`RestrictsComplexes Γ`, `def:restricts-complexes`) if the same holds for every presentation of a
relative cell complex, with dependencies (`def:restriction-index`). The generator system `Γ_P` of a
presentation `P` (`P.genSystem`, `def:presentation-generators`, in `Cellular/Generators.lean`) has
the fillers adjoined by the tower as generators, with their arities in `C`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Transfer

variable {C D : GlobularExtension} {G : GlobularFunctor C D} {Γ : GenSystem G}
  {X X₁ X₂ : Mod D} {z : CellData X.val} {i₁ : (modelCat D).Hom X X₁}
  {i₂ : (modelCat D).Hom X X₂}

/-- The map `R_Γ(i₁, L) → R_Γ(i₂, L)` along an isomorphism of models `e : X₁ ≅ X₂` with
`e ∘ i₁ = i₂`, from the proof of blueprint `lem:restriction-attachment-transfer`: an index of `L`
goes to itself, and a generated index `(g, w)` to `(g, e(w))`, which is again not of the form
`i₂(x)`. -/
def attachIdxMap (e : Iso (C := modelCat D) X₁ X₂) (he : (modelCat D).comp e.hom i₁ = i₂) :
    attachIdx Γ i₁ z → attachIdx Γ i₂ z
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨g, ⟨w, hw⟩⟩ => Sum.inr ⟨g, ⟨e.hom.app _ w, fun hx => hw (Exists.elim hx
      (fun x hx' => ⟨x, Eq.trans (Iso.inv_hom_app e _ _).symm
        (Eq.trans (congrArg (e.inv.app _) (Eq.trans (PresheafHom.congr_app he _ x) hx'))
          (Iso.inv_hom_app e _ w))⟩))⟩⟩

/-- The map `R_Γ(i₁, L) → R_Γ(i₂, L)` along `e` is a bijection, with inverse the map along `e⁻¹`,
since `e(w)` is of the form `i₂(x)` exactly when `w` is of the form `i₁(x)` (proof of blueprint
`lem:restriction-attachment-transfer`). -/
theorem attachIdxMap_bijective (e : Iso (C := modelCat D) X₁ X₂)
    (he : (modelCat D).comp e.hom i₁ = i₂) :
    Function.Injective (attachIdxMap (Γ := Γ) (z := z) e he) ∧
      Function.Surjective (attachIdxMap (Γ := Γ) (z := z) e he) := by
  refine ⟨fun s s' h => ?_, fun t => ?_⟩
  · match s, s', h with
    | Sum.inl a, Sum.inl a', h' => exact congrArg Sum.inl (Sum.inl.inj h')
    | Sum.inl _, Sum.inr _, h' => exact absurd h' Sum.inl_ne_inr
    | Sum.inr _, Sum.inl _, h' => exact absurd h' Sum.inr_ne_inl
    | Sum.inr ⟨g, ⟨w, hw⟩⟩, Sum.inr ⟨g', ⟨w', hw'⟩⟩, h' =>
      obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := Γ) (j := i₂) (z := z) h'
      subst hg
      have hw₁ : e.hom.app _ w' = e.hom.app _ w :=
        Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww
      have hw₂ : w' = w := Eq.trans (Iso.inv_hom_app e _ w').symm
        (Eq.trans (congrArg (e.inv.app _) hw₁) (Iso.inv_hom_app e _ w))
      subst hw₂
      rfl
  · match t with
    | Sum.inl a => exact ⟨Sum.inl a, rfl⟩
    | Sum.inr ⟨g, ⟨w₂, hw₂⟩⟩ =>
      refine ⟨Sum.inr ⟨g, ⟨e.inv.app _ w₂, fun hx => hw₂ (Exists.elim hx (fun x hx' =>
        ⟨x, Eq.trans (PresheafHom.congr_app he _ x).symm (Eq.trans (congrArg (e.hom.app _) hx')
          (Iso.hom_inv_app e _ w₂))⟩))⟩⟩, ?_⟩
      exact attachIdx_inr_eq (Γ := Γ) (j := i₂) (z := z) rfl _ _
        (Eq.trans (Presheaf.restrict_eqToHom_self _ _ w₂) (Iso.hom_inv_app e _ w₂).symm)

/-- **Restriction of attachments does not depend on the chosen attachment** (blueprint
`lem:restriction-attachment-transfer`). Let `G : C → D` be a morphism of globular extensions with a
generator system `Γ`, `X` a model of `D` and `L` cell data on `X`, and let `i₁ : X → X₁` and
`i₂ : X → X₂` attach cells `c₁` and `c₂` to `X` along `L`. If `G^* i₁` has a presentation `Q₁` that
attaches exactly the cells of `R_Γ(i₁, L)`, for the cells `c₁`, with their stage clauses for `Q₁`
(`def:attachment-index`), then `G^* i₂` has a presentation `Q₂` that attaches exactly the cells of
`R_Γ(i₂, L)`, for the cells `c₂`, with their stage clauses for `Q₂`. There is an isomorphism `e`
under `X` matching the cells (`lem:attachment-unique`); the presentation is pushed along `G^* e`
(`def:presentation-push`), its cells go to their images, and its indices along `attachIdxMap`
(`lem:attaches-exactly-transport`). -/
theorem attachIdx_transfer {c₁ : (a : z.Index) → X₁.val.Cell (z.dim a)}
    {c₂ : (a : z.Index) → X₂.val.Cell (z.dim a)}
    (h₁ : IsAttachment i₁ z c₁) (h₂ : IsAttachment i₂ z c₂)
    (Q₁ : RelCellComplex (restrictModelHom G i₁))
    (hQ₁ : Q₁.AttachesExactly (attachIdxCell Γ i₁ z c₁) (attachIdxStage Γ i₁ z Q₁)) :
    ∃ Q₂ : RelCellComplex (restrictModelHom G i₂),
      Q₂.AttachesExactly (attachIdxCell Γ i₂ z c₂) (attachIdxStage Γ i₂ z Q₂) := by
  obtain ⟨e, ⟨he, hec⟩, _⟩ := IsAttachment.exists_iso h₁ h₂
  have hE : (modelCat C).comp ((restrictFunctor G).mapIso e).hom (restrictModelHom G i₁)
      = restrictModelHom G i₂ := congrArg (restrictModelHom G) he
  refine ⟨(Q₁.pushIso ((restrictFunctor G).mapIso e)).ofEq hE, ?_⟩
  have hmap := attachIdxMap_bijective (Γ := Γ) (z := z) e he
  refine ((hQ₁.pushIso ((restrictFunctor G).mapIso e)
    (cell' := fun s => attachIdxCell Γ i₂ z c₂ (attachIdxMap e he s))
    (stage' := fun s n => attachIdxStage Γ i₂ z
      ((Q₁.pushIso ((restrictFunctor G).mapIso e)).ofEq hE) (attachIdxMap e he s) n)
    (fun s => ?_) (fun s n hs => ?_)).ofEq hE).reindex (attachIdxMap e he) hmap.left hmap.right
      (fun _ => rfl) (fun _ _ h => h)
  · match s with
    | Sum.inl a =>
      exact congrArg (Sigma.mk (z.dim a))
        (Eq.trans (congrArg (X₂.val.cellToRestrict G) (hec a).symm)
          (Presheaf.cellToRestrict_map G e.hom (c₁ a)).symm)
    | Sum.inr ⟨g, ⟨w, _⟩⟩ =>
      exact congrArg (Sigma.mk (Γ.pairDim g + 1))
        (Eq.trans (congrArg (X₂.val.cellToRestrict G) (e.hom.naturality (Γ.fill g) w).symm)
          (Presheaf.cellToRestrict_map G e.hom _).symm)
  · match s, hs with
    | Sum.inl _, _ => exact trivial
    | Sum.inr ⟨_, ⟨w, _⟩⟩, hs' => exact Q₁.inStage_pushIso _ n w hs'

end Transfer

section Steps

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **Restriction of attachments along a relative cellular morphism** (blueprint
`thm:restriction-tower-attachment`). Let `C` be a globular extension such that attaching cells to
models of `C` is injective at the objects receiving a globe (`def:attach-injective`), and let `P` be
a presentation of a morphism `F : C → D` as a relative cellular morphism (`def:rel-cellular`). Then
`F` restricts attachments with the generator system `Γ_P` of `P` (`def:restricts-attachments`): for
every morphism of models `j : X → X''` of `D` that attaches cells `c_a` to `X` along cell data `L`,
`F^* j` has a presentation `Q` that attaches exactly the cells `c_a`, read in `F^* X''`, and the
generated cells `φ_g^* w`, for the generators `g` of the tower and the elements `w ∈ X''(F(a_g))`
not in the image of `j`, the cell of `(g, w)` at a step `m` such that `w` lies in stage `m` of `Q`.

The attachment tower of `L` glues to an attachment `b_∞` of `L` (`thm:attachment-tower`); the
presentation of its restricted leg at `0` given by `thm:restriction-lax-system` is reindexed onto
`R_{Γ_P}(b_∞, L)` (`attachTowerReindex`, a bijection carrying the cells and the stage clauses), and
it is moved to `j` (`lem:restriction-attachment-transfer`). -/
theorem _root_.HomotopyHypothesis.Globular.RelCellular.restrictsAttachments
    (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) : RestrictsAttachments P.genSystem := by
  intro X X'' j z c hj
  obtain ⟨t, cc, h0, hcol⟩ := P
  cases h0
  obtain ⟨Z, v, hv, hZ⟩ := LaxSystem.exists_glue ⟨t, cc, rfl, hcol⟩
    (attachTower hC ⟨t, cc, rfl, hcol⟩ X z)
  obtain ⟨R, hR⟩ := LaxSystem.restrictLeg_relCellComplex ⟨t, cc, rfl, hcol⟩
    (fun ℓ => (t.restrictsComplexes_upTo hC ℓ).left)
    (attachTower hC ⟨t, cc, rfl, hcol⟩ X z) (attachTowerComplex hC ⟨t, cc, rfl, hcol⟩ X z)
    (attachTowerDep hC ⟨t, cc, rfl, hcol⟩ X z) v hZ
  have hR' := hR.reindex (attachTowerReindex hC ⟨t, cc, rfl, hcol⟩ X z v hv hZ)
    (attachTowerReindex_injective hC ⟨t, cc, rfl, hcol⟩ X z v hv hZ)
    (attachTowerReindex_surjective hC ⟨t, cc, rfl, hcol⟩ X z v hv hZ)
    (attachTowerReindex_cell hC ⟨t, cc, rfl, hcol⟩ X z v hv hZ)
    (attachTowerReindex_stage hC ⟨t, cc, rfl, hcol⟩ X z v hv hZ R)
  have hleg : (attachTower hC ⟨t, cc, rfl, hcol⟩ X z).restrictLeg ⟨t, cc, rfl, hcol⟩ v 0
      = restrictModelHom (cc.leg 0) (glueBase hC ⟨t, cc, rfl, hcol⟩ X z v hv) :=
    Eq.trans (attachTower_restrictLeg_zero hC ⟨t, cc, rfl, hcol⟩ X z v hv)
      (Eq.trans (congrArg (fun u => (modelCat C).comp
        (restrictModelHom (cc.leg 0) (glueBase hC ⟨t, cc, rfl, hcol⟩ X z v hv)) u)
        (eqToHom_of_refl _)) ((modelCat C).comp_id _))
  refine attachIdx_transfer (isAttachment_glue hC ⟨t, cc, rfl, hcol⟩ X z v hv hZ) hj
    (R.ofEq hleg) ((hR'.ofEq hleg).reindex id (fun _ _ h => h) (fun s => ⟨s, rfl⟩)
      (fun _ => rfl) (fun s n hs => ?_))
  match s, hs with
  | Sum.inl _, _ => exact trivial
  | Sum.inr ⟨_, ⟨_, _⟩⟩, hs' => exact hs'

/-- **Restriction of relative cell complexes along a relative cellular morphism** (blueprint
`thm:restriction-tower`). Let `C` be a globular extension such that attaching cells to models of `C`
is injective at the objects receiving a globe (`def:attach-injective`), and let `P` be a
presentation of a morphism `F : C → D` as a relative cellular morphism. Then `F` restricts relative
cell complexes with the generator system `Γ_P` (`def:restricts-complexes`): for every presentation
`Q` of a morphism of models `i : X → Y` of `D` and all dependencies for `Q` through `F`, `F^* i` has
a presentation that attaches exactly the cells of `R_{Γ_P}(Q)`, with the stage clauses of
`def:restriction-index`. It follows from `thm:restriction-tower-attachment` and
`lem:restricts-complexes-of-attachments`, since the arities `a_g` receive globes
(`lem:generator-arity-receives-globe` (1)). -/
theorem _root_.HomotopyHypothesis.Globular.RelCellular.restrictsComplexes
    (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) : RestrictsComplexes P.genSystem :=
  restrictsComplexes_of_restrictsAttachments (P.restrictsAttachments hC)
    (fun g => hC _ (P.genArity_receivesGlobe g))

end Steps

end HomotopyHypothesis.Model
