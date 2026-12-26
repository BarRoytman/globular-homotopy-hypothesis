import HomotopyHypothesis.Models.Attach
import HomotopyHypothesis.Models.Boundary

/-!
# Attaching cells along their sources

This file formalizes the section "Attaching cells along their sources"
(`sec:sourceattach-attaching`) of the blueprint chapter "Attaching cells along their sources"
(`ch:sourceattach`). It defines source data (`SourceData`, `def:source-data`), their images and the
source data of one cell (`SourceData.map`, `SourceData.single`, `def:source-data-operations`), and
attachments of cells along source data by their universal property (`AttachesAlongSources`,
`def:attaches-along-sources`), with the morphism out of an attachment given by a morphism and cells
(`AttachesAlongSources.lift`, `def:source-attachment-lift`) and its two properties
(`lem:source-attachment-hom-ext`, `lem:source-attachment-lift`). It defines the source inclusions
`j_n : D^n → D^{n+1}` (`sourceInclusion`, `def:source-inclusion`) and proves that `j_n` attaches
the generic `(n+1)`-cell along the generic `n`-cell (`attachesAlongSources_sourceInclusion`,
`lem:source-inclusion-attaches`, restated in `Main.lean`).

The definition of an attachment along sources has the form of `IsAttachment`
(`Models/Attach.lean`, `def:is-attachment`), with a prescribed source in place of a prescribed
boundary. The set `J_σ` of all source inclusions is notation of the blueprint and has no
declaration. The lemma `homOfGlobe_ext`, which has no blueprint node, is the uniqueness half of
`lem:globe-model-represents` in the form used in the proof of `lem:source-inclusion-attaches`.

## Background

A presheaf `X : Presheaf E.cat` on the category of the globular extension `E` has `n`-cells
`X.Cell n`, with sources and targets `X.src` and `X.tgt` (`Globular/PresheafCell.lean`,
`def:presheaf-cell`); a morphism of presheaves `g : PresheafHom X Y` sends a cell `x` to
`g.app _ x`. A model `X : Mod E` has the underlying presheaf `X.val`, and a morphism of models is a
member of `(modelCat E).Hom X Y` (`Models/Model.lean`, `def:model-cat`); `(modelCat E).comp g f`
is `g ∘ f`. The globe model `globeModel E n` is `D^n`, the model represented by the globe of
dimension `n` (`def:globe-model`), with its generic `n`-cell `globeCell E n` (`def:globe-cell`);
for an `n`-cell `x` of a presheaf, `homOfCell x : D^n → X` is the morphism naming `x`, which takes
the value `x` at the generic cell (`Models/Boundary.lean`, `def:globe-model-maps`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Source data** on a presheaf `X` (blueprint `def:source-data`): a set `A` (`Index`), a
dimension `n_a ≥ 0` (`dim a`) and an `n_a`-cell `s_a` of `X` (`source a`), the source of the
index `a`, for every `a ∈ A`. Source data on a model are source data on its underlying presheaf. -/
structure SourceData (X : Presheaf E.cat) : Type 1 where
  Index : Type
  dim : Index → Nat
  source : (a : Index) → X.Cell (dim a)

/-- **The image of source data** under a morphism of presheaves (blueprint
`def:source-data-operations` (1)). For source data `K` on `X` and a morphism of presheaves
`g : X → Y`, the source data `g(K)` on `Y` have the set and the dimensions of `K` and the sources
`g(s_a)`. -/
def SourceData.map {X Y : Presheaf E.cat} (g : PresheafHom X Y) (K : SourceData X) :
    SourceData Y where
  Index := K.Index
  dim := K.dim
  source a := g.app _ (K.source a)

/-- **The source data of one cell** (blueprint `def:source-data-operations` (2)). For an
`n`-cell `x` of a presheaf, the source data `⟨x⟩ˢ` with a set of one element (`Unit`, with its
element `()`), the dimension `n` and the source `x`. -/
def SourceData.single {X : Presheaf E.cat} {n : Nat} (x : X.Cell n) : SourceData X where
  Index := Unit
  dim _ := n
  source _ := x

/-- **Attaching cells along their sources** (blueprint `def:attaches-along-sources`). Let
`i : X → X'` be a morphism of models, `K` source data on `X` with set `A`, dimensions `n_a` and
sources `s_a`, and `c_a ∈ X'_{n_a+1}` (`cell a`) cells for `a ∈ A`. The morphism `i` attaches the
cells `c` to `X` along `K` if (1) `src(c_a) = i(s_a)` for every `a` (`src_cell`), and (2) for every
model `Y`, every morphism of models `g : X → Y` and every family of cells `z_a ∈ Y_{n_a+1}` with
`src(z_a) = g(s_a)` for every `a`, there is exactly one morphism of models `g' : X' → Y` with
`g' ∘ i = g` and `g'(c_a) = z_a` for every `a` (`universal`). -/
structure AttachesAlongSources {X X' : Mod E} (i : (modelCat E).Hom X X') (K : SourceData X.val)
    (cell : (a : K.Index) → X'.val.Cell (K.dim a + 1)) : Prop where
  src_cell : ∀ a : K.Index, X'.val.src (cell a) = i.app _ (K.source a)
  universal : ∀ (Y : Mod E) (g : (modelCat E).Hom X Y)
      (z : (a : K.Index) → Y.val.Cell (K.dim a + 1)),
    (∀ a : K.Index, Y.val.src (z a) = g.app _ (K.source a)) →
      ∃ g' : (modelCat E).Hom X' Y,
        ((modelCat E).comp g' i = g ∧ ∀ a : K.Index, g'.app _ (cell a) = z a) ∧
          ∀ g'' : (modelCat E).Hom X' Y,
            ((modelCat E).comp g'' i = g ∧ ∀ a : K.Index, g''.app _ (cell a) = z a) → g'' = g'

section Lift

variable {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : SourceData X.val}
  {cell : (a : K.Index) → X'.val.Cell (K.dim a + 1)}

/-- **Morphisms out of an attachment along sources** (blueprint `lem:source-attachment-hom-ext`).
Let `i : X → X'` attach the cells `c_a` to `X` along source data `K`, and let `g₁, g₂ : X' → Y` be
morphisms of models with `g₁ ∘ i = g₂ ∘ i` and `g₁(c_a) = g₂(c_a)` for every `a`. Then
`g₁ = g₂`. -/
theorem AttachesAlongSources.hom_ext (h : AttachesAlongSources i K cell) {Y : Mod E}
    (g₁ g₂ : (modelCat E).Hom X' Y) (hbase : (modelCat E).comp g₁ i = (modelCat E).comp g₂ i)
    (hcell : ∀ a : K.Index, g₁.app _ (cell a) = g₂.app _ (cell a)) : g₁ = g₂ := by
  -- First, the cells `g₁(c_a)` have source `(g₁ ∘ i)(s_a)`.
  have hz : ∀ a : K.Index, Y.val.src (g₁.app _ (cell a))
      = ((modelCat E).comp g₁ i).app _ (K.source a) := by
    intro a
    refine Eq.trans (Presheaf.map_src g₁ (cell a)).symm ?_
    exact congrArg (g₁.app _) (h.src_cell a)
  -- Next, condition (2) for `g₁ ∘ i` and these cells gives the only morphism `g'` with the two
  -- properties; finally, `g₁` and `g₂` both have them.
  refine Exists.elim (h.universal Y ((modelCat E).comp g₁ i) (fun a => g₁.app _ (cell a)) hz)
    (fun g' hg' => ?_)
  refine Eq.trans (hg'.right g₁ ⟨rfl, fun _ => rfl⟩) ?_
  exact (hg'.right g₂ ⟨hbase.symm, fun a => (hcell a).symm⟩).symm

/-- **The morphism out of an attachment along sources given by a morphism and cells** (blueprint
`def:source-attachment-lift`). Let `i : X → X'` attach the cells `c_a` to `X` along source data `K`
with sources `s_a`, let `g : X → Y` be a morphism of models and `z_a ∈ Y_{n_a+1}` cells with
`src(z_a) = g(s_a)` for every `a` (`hz`). The morphism `⟨g, z⟩ : X' → Y` is the only morphism `g'`
with `g' ∘ i = g` and `g'(c_a) = z_a` for every `a`, given by condition (2) of
`AttachesAlongSources` and chosen once. -/
noncomputable def AttachesAlongSources.lift (h : AttachesAlongSources i K cell) (Y : Mod E)
    (g : (modelCat E).Hom X Y) (z : (a : K.Index) → Y.val.Cell (K.dim a + 1))
    (hz : ∀ a : K.Index, Y.val.src (z a) = g.app _ (K.source a)) : (modelCat E).Hom X' Y :=
  (h.universal Y g z hz).choose

/-- **The morphism out of an attachment along sources extends the given data**, first equation
(blueprint `lem:source-attachment-lift`). For `i` attaching the cells `c_a` along `K`, a morphism
of models `g : X → Y` and cells `z_a` with `src(z_a) = g(s_a)`: `⟨g, z⟩ ∘ i = g`. -/
theorem AttachesAlongSources.lift_comp (h : AttachesAlongSources i K cell) (Y : Mod E)
    (g : (modelCat E).Hom X Y) (z : (a : K.Index) → Y.val.Cell (K.dim a + 1))
    (hz : ∀ a : K.Index, Y.val.src (z a) = g.app _ (K.source a)) :
    (modelCat E).comp (h.lift Y g z hz) i = g :=
  (h.universal Y g z hz).choose_spec.left.left

/-- **The morphism out of an attachment along sources extends the given data**, second equation
(blueprint `lem:source-attachment-lift`). For `i` attaching the cells `c_a` along `K`, a morphism
of models `g : X → Y` and cells `z_a` with `src(z_a) = g(s_a)`: `⟨g, z⟩(c_a) = z_a` for every
`a`. -/
theorem AttachesAlongSources.lift_cell (h : AttachesAlongSources i K cell) (Y : Mod E)
    (g : (modelCat E).Hom X Y) (z : (a : K.Index) → Y.val.Cell (K.dim a + 1))
    (hz : ∀ a : K.Index, Y.val.src (z a) = g.app _ (K.source a)) (a : K.Index) :
    (h.lift Y g z hz).app _ (cell a) = z a :=
  (h.universal Y g z hz).choose_spec.left.right a

end Lift

/-! ### The source inclusions -/

/-- **The source inclusion** (blueprint `def:source-inclusion`). For `n ≥ 0`, the morphism of
models `j_n : D^n → D^{n+1}` naming the source of the generic `(n+1)`-cell of `D^{n+1}`. -/
def sourceInclusion (E : GlobularExtension) (n : Nat) :
    (modelCat E).Hom (globeModel E n) (globeModel E (n + 1)) :=
  homOfCell ((globeModel E (n + 1)).val.src (globeCell E (n + 1)))

/-- Two morphisms of presheaves out of `D^n` that agree at the generic `n`-cell are equal. This is
the uniqueness half of `lem:globe-model-represents` and has no blueprint node of its own. -/
theorem homOfGlobe_ext {X : Presheaf E.cat} {n : Nat}
    (g₁ g₂ : PresheafHom (globeModel E n).val X)
    (h : g₁.app _ (globeCell E n) = g₂.app _ (globeCell E n)) : g₁ = g₂ := by
  refine Eq.trans (homOfCell_cellOfHom g₁).symm ?_
  refine Eq.trans ?_ (homOfCell_cellOfHom g₂)
  exact congrArg homOfCell h

/-- **The source inclusion attaches the generic cell** (blueprint
`lem:source-inclusion-attaches`). For `n ≥ 0`, the source inclusion `j_n : D^n → D^{n+1}` attaches
the generic `(n+1)`-cell to `D^n` along the source data `⟨γ_n⟩ˢ` of the generic `n`-cell `γ_n`. -/
theorem attachesAlongSources_sourceInclusion (E : GlobularExtension) (n : Nat) :
    AttachesAlongSources (sourceInclusion E n) (SourceData.single (globeCell E n))
      (fun _ => globeCell E (n + 1)) := by
  -- Condition (1): `j_n` names `src(γ_{n+1})`, so `j_n(γ_n) = src(γ_{n+1})`.
  refine ⟨fun _ => (homOfCell_globeCell _).symm, fun Y g z hz => ?_⟩
  -- Condition (2): the morphism `g' : D^{n+1} → Y` naming the cell `z ()`.
  refine ⟨homOfCell (z ()), ⟨?_, fun _ => homOfCell_globeCell (z ())⟩, ?_⟩
  · -- `g' ∘ j_n = g`, compared at the generic cell `γ_n`: `g'(src γ_{n+1}) = src(z) = g(γ_n)`.
    refine homOfGlobe_ext _ _ ?_
    show (homOfCell (z ())).app _ ((sourceInclusion E n).app _ (globeCell E n))
      = g.app _ (globeCell E n)
    refine Eq.trans (congrArg ((homOfCell (z ())).app _) (homOfCell_globeCell _)) ?_
    refine Eq.trans (Presheaf.map_src (homOfCell (z ())) (globeCell E (n + 1))) ?_
    refine Eq.trans (congrArg Y.val.src (homOfCell_globeCell (z ()))) ?_
    exact hz ()
  · -- Uniqueness: a morphism out of `D^{n+1}` is determined by its value at `γ_{n+1}`.
    intro g'' hg''
    exact homOfGlobe_ext _ _ (Eq.trans (hg''.right ()) (homOfCell_globeCell (z ())).symm)

end HomotopyHypothesis.Model
