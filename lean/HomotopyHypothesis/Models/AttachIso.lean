import HomotopyHypothesis.Models.Attach
import HomotopyHypothesis.Prerequisites.SubPresheafMaps

/-!
# Bijective morphisms of models, and attachments followed by an isomorphism

This file formalizes the end of the section "Attaching cells" (`sec:models-attaching`) of the
blueprint chapter on models: def:model-iso-of-bijective and lem:attachment-comp-iso.

Let `E` be a globular extension. A morphism of models `f : X → Y` of `E` that is injective and
surjective at every object is the forward morphism of an isomorphism of models
(`isoOfBijective f hf`): the isomorphism of presheaves of def:presheaf-iso-of-bijective, read in
the category of models, whose morphisms are those of the underlying presheaves. Its forward
morphism is `f` by definition (`isoOfBijective_hom`, an unfolding equation with no node). If a
morphism of models `i : X → X'` attaches cells `c_a` to `X` along cell data `K`, and
`e : X' → X''` is an isomorphism of models, then `e ∘ i` attaches the cells `e(c_a)` to `X` along
`K` (`IsAttachment.comp_iso`). The two together carry an attachment along a morphism of models
bijective at every object; the proof of thm:attach-to-submodel (Supports/AttachSubmodel.lean)
uses them in this way.

## Background

Recall from Prerequisites/Iso.lean that an isomorphism `Iso (C := modelCat E) X Y` (def:iso) is
a pair of morphisms of models `hom : X → Y` and `inv : Y → X` with `inv ∘ hom = id` (`inv_hom`)
and `hom ∘ inv = id` (`hom_inv`), the composites taken in the category of models `modelCat E`
(def:model-cat), a full subcategory of the presheaves on `E`. From
Prerequisites/SubPresheafMaps.lean: for a morphism of presheaves `f` bijective at every object,
`PresheafHom.invOfBijective f hf` is the morphism of presheaves made of the inverse functions,
and `PresheafHom.isoOfBijective f hf` is the isomorphism of presheaves `(f, f⁻¹)`
(def:presheaf-iso-of-bijective). From Models/Attach.lean: `IsAttachment i K cell`
(def:is-attachment) says that the boundary of each cell `c_a = cell a` is the image `i(β_a)` of the
boundary datum `β_a` of `K`, and that for every model `W`, every morphism of models `g : X → W`
and all cells `z_a` of `W` with `∂z_a = g(β_a)` there is exactly one morphism of models
`g' : X' → W` with `g' ∘ i = g` and `g'(c_a) = z_a` for every `a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The isomorphism of a bijective morphism of models (blueprint def:model-iso-of-bijective). For a
morphism of models `f : X → Y` of `E` such that `f_b : X(b) → Y(b)` is injective and surjective
for every object `b` of `E` (the hypothesis `hf`), the isomorphism of models whose forward
morphism is `f` and whose inverse is the morphism `f⁻¹` made of the inverse functions
(def:presheaf-iso-of-bijective). Models form a full subcategory of the presheaves, so `f⁻¹` is a
morphism of models, and the two composites are identities as in def:presheaf-iso-of-bijective. -/
noncomputable def isoOfBijective {X Y : Mod E} (f : (modelCat E).Hom X Y)
    (hf : ∀ b : E.cat.Obj, Function.Injective (f.app b) ∧ Function.Surjective (f.app b)) :
    Iso (C := modelCat E) X Y where
  hom := f
  inv := PresheafHom.invOfBijective f hf
  inv_hom := (PresheafHom.isoOfBijective f hf).inv_hom
  hom_inv := (PresheafHom.isoOfBijective f hf).hom_inv

/-- The forward morphism of the isomorphism of models `isoOfBijective f hf` is `f`; an
unfolding equation, by `rfl`. No blueprint node. -/
theorem isoOfBijective_hom {X Y : Mod E} (f : (modelCat E).Hom X Y)
    (hf : ∀ b : E.cat.Obj, Function.Injective (f.app b) ∧ Function.Surjective (f.app b)) :
    (isoOfBijective f hf).hom = f := rfl

/-- Attachments followed by an isomorphism of the target (blueprint lem:attachment-comp-iso). Let
`i : X → X'` be a morphism of models of `E` that attaches cells `c_a` to `X` along cell data `K`,
and `e : X' → X''` an isomorphism of models of `E`. Then `e ∘ i` attaches the cells `e(c_a)` to `X`
along `K`. Boundaries: `∂(e(c_a)) = e(∂c_a) = e(i(β_a)) = (e ∘ i)(β_a)`
(lem:presheaf-bdry-of-map, lem:presheaf-bdry-map-comp). Universal property: for a morphism of
models `g : X → W` and cells `z_a` of `W` with `∂z_a = g(β_a)`, the attachment `i` gives
`g' : X' → W` with `g' ∘ i = g` and `g'(c_a) = z_a`, and `g' ∘ e⁻¹` is the required morphism.
Another such morphism `g''` satisfies `g'' ∘ e = g'`, by the uniqueness clause of `i`, so
`g'' = g' ∘ e⁻¹` (lem:presheaf-hom-ext). -/
theorem IsAttachment.comp_iso {X X' X'' : Mod E} {i : (modelCat E).Hom X X'}
    {K : CellData X.val} {cell : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K cell) (e : Iso (C := modelCat E) X' X'') :
    IsAttachment ((modelCat E).comp e.hom i) K (fun a => e.hom.app _ (cell a)) := by
  refine ⟨fun a => ?_, fun W g z hz => ?_⟩
  · refine Eq.trans (Presheaf.bdryOf_map e.hom _ (cell a)).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map e.hom _) (h.bdry_cell a)) ?_
    exact (Presheaf.Bdry.map_comp e.hom i _ _).symm
  · obtain ⟨g', hg', huniq⟩ := h.universal W g z hz
    refine ⟨(modelCat E).comp g' e.inv, ⟨PresheafHom.ext (fun b x => ?_), fun a => ?_⟩,
      fun g'' hg'' => PresheafHom.ext (fun b y => ?_)⟩
    · show g'.app b (e.inv.app b (e.hom.app b (i.app b x))) = g.app b x
      rw [Iso.inv_hom_app e b]
      exact PresheafHom.congr_app hg'.left b x
    · show g'.app _ (e.inv.app _ (e.hom.app _ (cell a))) = z a
      rw [Iso.inv_hom_app e]
      exact hg'.right a
    · -- Uniqueness: the composite `g'' ∘ e` satisfies the two conditions that determine `g'`.
      have h1 : (modelCat E).comp g'' e.hom = g' := huniq _
        ⟨PresheafHom.ext (fun b x => PresheafHom.congr_app hg''.left b x), fun a => hg''.right a⟩
      show g''.app b y = g'.app b (e.inv.app b y)
      rw [← h1]
      show g''.app b y = g''.app b (e.hom.app b (e.inv.app b y))
      rw [Iso.hom_inv_app e b y]

end HomotopyHypothesis.Model
