import HomotopyHypothesis.SourceAttachments.Attach
import HomotopyHypothesis.Lifting.Models

/-!
# Attachments along sources are pushouts of source inclusions

This file formalizes the end of the section "Attaching cells along their sources"
(`sec:sourceattach-attaching`) of the blueprint chapter "Attaching cells along their sources"
(`ch:sourceattach`): the family `J_σ` of the source inclusions (`sourceInclusionFamily`, the
second declaration of `def:source-inclusion`), and the comparison of attachments along source data
with pushouts of families of source inclusions. A morphism of models `i : X → X'`, together with
morphisms of models `h_a : D^{n_a+1} → X'`, is a pushout of the source inclusions `j_{n_a}` along the
morphisms `s̃_a : D^{n_a} → X` naming the sources of source data (`IsSourceInclusionPushout`,
`def:source-inclusion-pushout`) if it attaches `J_σ`-cells along the attaching maps `(n_a, s̃_a)`
with characteristic maps `h_a`, in the sense of the chapter "Lifting properties and the small
object argument" (`MorphismFamily.IsCellAttachment`, `def:family-attachment`): the notion is the
instance of that one for the family `J_σ`, and is defined as such. The file proves that `i`
attaches cells `c_a` along the source data exactly when `i`, with the morphisms
`c̃_a : D^{n_a+1} → X'` naming the cells, is such a pushout
(`attachesAlongSources_iff_isSourceInclusionPushout`, `lem:source-attachment-pushout` (a)), and that
every such pushout attaches the cells `h_a(γ_{n_a+1})` (`IsSourceInclusionPushout.attachesAlongSources`,
`lem:source-attachment-pushout` (b)). Part (a) is restated in `Main.lean`.

The formalization follows the blueprint. The lemma `homOfCell_comp_sourceInclusion`, which has no
blueprint node, is a computation of the blueprint proof: `z̃ ∘ j_n = (src z)~` for an `(n+1)`-cell
`z`. The two other computations of that proof, `g ∘ x̃ = (g x)~` for a morphism `g`
(`comp_homOfCell`) and `x̃ = ỹ` only if `x = y` (`homOfCell_injective`), are in
`Lifting/Models.lean`, where they are first used.

## Background

For an `n`-cell `x` of a presheaf, `homOfCell x : D^n → X` is the morphism `x̃` naming `x` (written
`(e)~` when the cell is an expression `e`, as in the blueprint's notation `\widetilde{e}`); it takes the
value `x` at the generic cell `globeCell E n` (`homOfCell_globeCell`), and a morphism out of `D^n`
is determined by its value there (`homOfGlobe_ext`, `lem:globe-model-represents`), so that
`homOfCell (g(γ_n)) = g` (`homOfCell_cellOfHom`). The source inclusion `sourceInclusion E n` is the
morphism `j_n : D^n → D^{n+1}` naming the source of the generic `(n+1)`-cell
(`def:source-inclusion`). Source data `K` and `AttachesAlongSources` are recalled in `Attach.lean`.
A family of morphisms `A : MorphismFamily C` (`Lifting/Lifting.lean`, `def:morphism-family`) has an
index set `A.Index` and members `A.map λ : A.src λ → A.tgt λ`; attaching maps `g` for `A` on `X`
(`Lifting/Attachments.lean`) are a set `g.Index`, members `g.label k` and morphisms
`g.map k : A.src (g.label k) → X`; and `A.IsCellAttachment g i h` says that (1)
`h_k ∘ A_{λ_k} = i ∘ g_k` for every `k` (`comm`) and (2) every morphism `φ : X → Y` with morphisms
`ψ_k` satisfying `ψ_k ∘ A_{λ_k} = φ ∘ g_k` extends to exactly one `χ : X' → Y` with `χ ∘ i = φ` and
`χ ∘ h_k = ψ_k` (`universal`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- `z̃ ∘ j_n = (src z)~` for an `(n+1)`-cell `z` of a model: both send the generic `n`-cell to
`src(z)` (no blueprint node; a step of the proof of `lem:source-attachment-pushout`). -/
theorem homOfCell_comp_sourceInclusion {Y : Mod E} {n : Nat} (z : Y.val.Cell (n + 1)) :
    (modelCat E).comp (homOfCell z) (sourceInclusion E n) = homOfCell (Y.val.src z) := by
  refine homOfGlobe_ext _ _ ?_
  show (homOfCell z).app _ ((sourceInclusion E n).app _ (globeCell E n))
    = (homOfCell (Y.val.src z)).app _ (globeCell E n)
  refine Eq.trans (congrArg ((homOfCell z).app _) (homOfCell_globeCell _)) ?_
  refine Eq.trans (Presheaf.map_src (homOfCell z) (globeCell E (n + 1))) ?_
  refine Eq.trans (congrArg Y.val.src (homOfCell_globeCell z)) ?_
  exact (homOfCell_globeCell (Y.val.src z)).symm

/-- **The family `J_σ` of the source inclusions** (blueprint `def:source-inclusion`, second
declaration): the family of morphisms of models indexed by the natural numbers whose member at `n`
is the source inclusion `j_n : D^n → D^{n+1}`. -/
def sourceInclusionFamily (E : GlobularExtension) : MorphismFamily (modelCat E) where
  Index := Nat
  src := globeModel E
  tgt n := globeModel E (n + 1)
  map := sourceInclusion E

/-- **Pushouts of source inclusions** (blueprint `def:source-inclusion-pushout`). Let `K` be source
data on a model `X` with set `A`, dimensions `n_a` and sources `s_a`, let `i : X → X'` be a morphism
of models and `h_a : D^{n_a+1} → X'` morphisms of models for `a ∈ A`. The pair `(i, h)` is a pushout
of the source inclusions `j_{n_a}` along the morphisms `s̃_a : D^{n_a} → X` if `i` attaches
`J_σ`-cells to `X` along the attaching maps `(n_a, s̃_a)_{a ∈ A}` with characteristic maps `h`
(`def:family-attachment`): (1) `h_a ∘ j_{n_a} = i ∘ s̃_a` for every `a` (`comm`), and (2) for every
model `Y`, every morphism of models `g : X → Y` and every family of morphisms of models
`g_a : D^{n_a+1} → Y` with `g_a ∘ j_{n_a} = g ∘ s̃_a` for every `a`, there is exactly one morphism of
models `g' : X' → Y` with `g' ∘ i = g` and `g' ∘ h_a = g_a` for every `a` (`universal`). It is an
abbreviation, so that the two conditions are read off its proofs as fields. -/
abbrev IsSourceInclusionPushout {X X' : Mod E} (K : SourceData X.val)
    (i : (modelCat E).Hom X X')
    (h : (a : K.Index) → (modelCat E).Hom (globeModel E (K.dim a + 1)) X') : Prop :=
  (sourceInclusionFamily E).IsCellAttachment ⟨K.Index, K.dim, fun a => homOfCell (K.source a)⟩ i h

/-- **Attachments along sources are pushouts of source inclusions** (blueprint
`lem:source-attachment-pushout` (a); restated in `Main.lean`). Let `i : X → X'` be a morphism of
models, `K` source data on `X` with dimensions `n_a` and sources `s_a`, and `c_a ∈ X'_{n_a+1}` cells.
Then `i` attaches the cells `c` to `X` along `K` if and only if `i`, with the morphisms
`c̃_a : D^{n_a+1} → X'` naming the cells, is a pushout of the source inclusions `j_{n_a}` along the
morphisms `s̃_a`. -/
theorem attachesAlongSources_iff_isSourceInclusionPushout {X X' : Mod E}
    (i : (modelCat E).Hom X X') (K : SourceData X.val)
    (c : (a : K.Index) → X'.val.Cell (K.dim a + 1)) :
    AttachesAlongSources i K c ↔ IsSourceInclusionPushout K i (fun a => homOfCell (c a)) := by
  refine ⟨fun h => ⟨fun a => ?_, fun Y g ga hga => ?_⟩, fun p => ⟨fun a => ?_, fun Y g z hz => ?_⟩⟩
  · -- "Only if", condition (1): `c̃_a ∘ j = (src c_a)~ = (i s_a)~ = i ∘ s̃_a`.
    refine Eq.trans (homOfCell_comp_sourceInclusion (c a)) ?_
    refine Eq.trans (congrArg homOfCell (h.src_cell a)) ?_
    exact (comp_homOfCell i (K.source a)).symm
  · -- "Only if", condition (2): the cells `z_a = g_a(γ)` have the sources `g(s_a)`, since
    -- `z̃_a = g_a` and `g_a ∘ j = g ∘ s̃_a`.
    have hz : ∀ a : K.Index, Y.val.src ((ga a).app _ (globeCell E (K.dim a + 1)))
        = g.app _ (K.source a) := by
      intro a
      refine homOfCell_injective ?_
      refine Eq.trans (homOfCell_comp_sourceInclusion ((ga a).app _ (globeCell E (K.dim a + 1)))).symm ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp t (sourceInclusion E (K.dim a)))
        (homOfCell_cellOfHom (ga a))) ?_
      exact Eq.trans (hga a) (comp_homOfCell g (K.source a))
    refine Exists.elim (h.universal Y g (fun a => (ga a).app _ (globeCell E (K.dim a + 1))) hz)
      (fun g' hg' => ⟨g', ⟨hg'.1.1, fun a => ?_⟩, fun g'' hg'' => hg'.2 g'' ⟨hg''.1, fun a => ?_⟩⟩)
    · -- `g' ∘ c̃_a = (g' c_a)~ = z̃_a = g_a`.
      refine Eq.trans (comp_homOfCell g' (c a)) ?_
      refine Eq.trans (congrArg homOfCell (hg'.1.2 a)) ?_
      exact homOfCell_cellOfHom (ga a)
    · -- `g''(c_a) = (g'' ∘ c̃_a)(γ) = g_a(γ)`.
      refine homOfCell_injective ?_
      exact Eq.trans (Eq.trans (comp_homOfCell g'' (c a)).symm (hg''.2 a))
        (homOfCell_cellOfHom (ga a)).symm
  · -- "If", condition (1): `src(c_a)` is the value at `γ_n` of `c̃_a ∘ j = i ∘ s̃_a`.
    exact homOfCell_injective (Eq.trans (homOfCell_comp_sourceInclusion (c a)).symm
      (Eq.trans (p.comm a) (comp_homOfCell i (K.source a))))
  · -- "If", condition (2): the morphisms `g_a = z̃_a` satisfy `z̃_a ∘ j = (src z_a)~ =
    -- (g s_a)~ = g ∘ s̃_a`.
    have hga : ∀ a : K.Index, (modelCat E).comp (homOfCell (z a)) (sourceInclusion E (K.dim a))
        = (modelCat E).comp g (homOfCell (K.source a)) := fun a =>
      Eq.trans (homOfCell_comp_sourceInclusion (z a))
        (Eq.trans (congrArg homOfCell (hz a)) (comp_homOfCell g (K.source a)).symm)
    refine Exists.elim (p.universal Y g (fun a => homOfCell (z a)) hga)
      (fun g' hg' => ⟨g', ⟨hg'.1.1, fun a => ?_⟩, fun g'' hg'' => hg'.2 g'' ⟨hg''.1, fun a => ?_⟩⟩)
    · -- `g'(c_a)` is the value at `γ` of `g' ∘ c̃_a = z̃_a`.
      exact homOfCell_injective (Eq.trans (comp_homOfCell g' (c a)).symm (hg'.1.2 a))
    · -- `g'' ∘ c̃_a = (g'' c_a)~ = z̃_a`.
      exact Eq.trans (comp_homOfCell g'' (c a)) (congrArg homOfCell (hg''.2 a))

/-- **Pushouts of source inclusions attach cells along sources** (blueprint
`lem:source-attachment-pushout` (b)). Let `K` be source data on a model `X` with dimensions `n_a`,
`i : X → X'` a morphism of models and `h_a : D^{n_a+1} → X'` morphisms of models such that `(i, h)`
is a pushout of the source inclusions `j_{n_a}` along the morphisms `s̃_a`. Then `i` attaches the
cells `h_a(γ_{n_a+1})` to `X` along `K`. -/
theorem IsSourceInclusionPushout.attachesAlongSources {X X' : Mod E} {K : SourceData X.val}
    {i : (modelCat E).Hom X X'}
    {h : (a : K.Index) → (modelCat E).Hom (globeModel E (K.dim a + 1)) X'}
    (p : IsSourceInclusionPushout K i h) :
    AttachesAlongSources i K (fun a => (h a).app _ (globeCell E (K.dim a + 1))) := by
  -- The morphism naming `h_a(γ)` is `h_a` (`lem:globe-model-represents`), so part (a) applies.
  have hh : (fun a => homOfCell ((h a).app _ (globeCell E (K.dim a + 1)))) = h :=
    funext (fun a => homOfCell_cellOfHom (h a))
  refine (attachesAlongSources_iff_isSourceInclusionPushout i K _).mpr ?_
  rw [hh]
  exact p

end HomotopyHypothesis.Model
