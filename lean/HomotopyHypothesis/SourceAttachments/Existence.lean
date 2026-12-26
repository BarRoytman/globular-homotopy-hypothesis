import HomotopyHypothesis.SourceAttachments.Attach
import HomotopyHypothesis.Models.Main

/-!
# Attachments along sources exist

This file formalizes the first part of the section "Two attachments of cells"
(`sec:sourceattach-existence`) of the blueprint chapter "Attaching cells along their sources"
(`ch:sourceattach`). It defines the cell data of the boundaries of the sources
(`SourceData.bdryData`, `def:source-data-boundaries`) and of the pairs of the sources and the new
targets (`SourceData.pairData`, `def:source-data-pairs`), proves that two attachments along these
cell data compose to an attachment along sources (`attachesAlongSources_comp`,
`lem:source-attachment-two-steps`), and deduces that attachments along sources exist
(`exists_attachesAlongSources`, `thm:source-attachment-exists`, restated in `Main.lean`).
Conversely, for a given attachment along sources and an attachment of the targets, the morphism
out of the latter that sends each new target to the target of the corresponding cell attaches the
cells along the pairs (`AttachesAlongSources.bdryOf_tgt` and
`AttachesAlongSources.isAttachment_targetLift`, `lem:source-attachment-target-step`). The two-step
presentation built on it is in `Presentation.lean`.

The formalization follows the blueprint. The parallelism of the pairs, which the blueprint proves
in the proof environment of `def:source-data-pairs`, is the lemma `SourceData.parallel_pair`, and
the boundary of the target of a cell with a prescribed source is computed once in
`bdryOf_tgt_of_src_eq`; neither has a blueprint node of its own.

## Background

Cell data `L : CellData X` on a presheaf `X` (`Models/Attach.lean`, `def:cell-data`) are a set
`L.Index`, dimensions `L.dim a` and boundary data `L.bdry a` of `X` of these dimensions. A morphism
of models `i₀ : X → X₁` attaches cells `t_a` along `L` (`IsAttachment i₀ L t`,
`def:is-attachment`) if `∂t_a = i₀(L.bdry a)` for every `a` (`bdry_cell`) and every morphism of
models `g` out of `X` together with fillers of the boundary data `g(L.bdry a)` extends uniquely
along `i₀`; `IsAttachment.lift` is that extension (`def:attachment-lift`). Boundary data, the
boundary `∂x` of a cell (`Presheaf.bdryOf`) and the image `f(β)` of a boundary datum
(`Presheaf.Bdry.map`) are those of `Globular/PresheafCell.lean` (`def:presheaf-bdry`,
`def:presheaf-bdry-of`, `def:presheaf-bdry-map`); a boundary datum of dimension `m + 1` is a
parallel pair of `m`-cells (`Presheaf.PairOf`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The boundaries of the sources** (blueprint `def:source-data-boundaries`). For source data
`K` on a presheaf `X`, with set `A`, dimensions `n_a` and sources `s_a`, the cell data `∂K` on `X`
with the set `A`, the dimensions `n_a` and the boundary datum `∂s_a` at `a`. -/
def SourceData.bdryData {X : Presheaf E.cat} (K : SourceData X) : CellData X where
  Index := K.Index
  dim := K.dim
  bdry a := X.bdryOf (K.dim a) (K.source a)

/-- For a morphism of models `i₀ : X → X₁` and cells `t_a` of `X₁` with `∂t_a = i₀(∂s_a)`, the
cells `i₀(s_a)` and `t_a` are parallel. This is the proof environment of `def:source-data-pairs`
and has no blueprint node of its own. -/
theorem SourceData.parallel_pair {X X₁ : Mod E} (K : SourceData X.val)
    (i₀ : (modelCat E).Hom X X₁) (t : (a : K.Index) → X₁.val.Cell (K.dim a))
    (ht : ∀ a : K.Index, X₁.val.bdryOf (K.bdryData.dim a) (t a)
      = Presheaf.Bdry.map i₀ (K.bdryData.dim a) (K.bdryData.bdry a)) (a : K.Index) :
    X₁.val.Parallel (K.dim a) (i₀.app _ (K.source a)) (t a) := by
  refine Presheaf.parallel_of_bdryOf_eq (K.dim a) _ _ ?_
  refine Eq.trans (Presheaf.bdryOf_map i₀ (K.dim a) (K.source a)).symm ?_
  exact (ht a).symm

/-- **The pairs of the sources and the new targets** (blueprint `def:source-data-pairs`). Let `K`
be source data on a model `X`, with set `A`, dimensions `n_a` and sources `s_a`, let
`i₀ : X → X₁` be a morphism of models, and let `t_a ∈ X₁_{n_a}` be cells with `∂t_a = i₀(∂s_a)`
for every `a` (`ht`; `K.bdryData.bdry a` is `∂s_a`). The cell data `K[i₀, t]` on `X₁` have the set
`A`, the dimensions `n_a + 1` and, at `a`, the parallel pair `(i₀(s_a), t_a)`. -/
def SourceData.pairData {X X₁ : Mod E} (K : SourceData X.val) (i₀ : (modelCat E).Hom X X₁)
    (t : (a : K.Index) → X₁.val.Cell (K.dim a))
    (ht : ∀ a : K.Index, X₁.val.bdryOf (K.bdryData.dim a) (t a)
      = Presheaf.Bdry.map i₀ (K.bdryData.dim a) (K.bdryData.bdry a)) : CellData X₁.val where
  Index := K.Index
  dim a := K.dim a + 1
  bdry a := (⟨i₀.app _ (K.source a), t a, K.parallel_pair i₀ t ht a⟩ : X₁.val.PairOf (K.dim a))

/-- For a morphism of presheaves `g : X → Y`, an `n`-cell `s` of `X` and an `(n+1)`-cell `z` of
`Y` with `src(z) = g(s)`: `∂ tgt(z) = g(∂s)`, since the source and the target of `z` are parallel
(`lem:presheaf-src-tgt-parallel`). It is a step of the proofs of `lem:source-attachment-two-steps`
and `lem:source-attachment-target-step` and has no blueprint node of its own. -/
theorem bdryOf_tgt_of_src_eq {X Y : Presheaf E.cat} (g : PresheafHom X Y) {n : Nat}
    (s : X.Cell n) (z : Y.Cell (n + 1)) (hz : Y.src z = g.app _ s) :
    Y.bdryOf n (Y.tgt z) = Presheaf.Bdry.map g n (X.bdryOf n s) := by
  refine Eq.trans (Presheaf.bdryOf_eq_of_parallel n _ _ (Y.parallel_src_tgt n z)).symm ?_
  refine Eq.trans (congrArg (Y.bdryOf n) hz) ?_
  exact (Presheaf.bdryOf_map g n s).symm

/-- **Two attachments of cells attach cells along sources** (blueprint
`lem:source-attachment-two-steps`). Let `K` be source data on a model `X`, let `i₀ : X → X₁` be a
morphism of models that attaches cells `t_a` to `X` along `∂K`, and let `i₁ : X₁ → X'` be a
morphism of models that attaches cells `c_a ∈ X'_{n_a+1}` to `X₁` along `K[i₀, t]`. Then
`i₁ ∘ i₀` attaches the cells `c_a` to `X` along `K`. The cell data `K[i₀, t]` are formed with the
boundary condition `h₀.bdry_cell` of the first attachment. -/
theorem attachesAlongSources_comp {X X₁ X' : Mod E} {K : SourceData X.val}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) {i₁ : (modelCat E).Hom X₁ X'}
    {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)}
    (h₁ : IsAttachment i₁ (K.pairData i₀ t h₀.bdry_cell) c) :
    AttachesAlongSources ((modelCat E).comp i₁ i₀) K c := by
  -- Condition (1). The boundary condition of the second attachment, member by member:
  -- `src(c_a) = i₁(i₀(s_a))` and `tgt(c_a) = i₁(t_a)`.
  have hsrc : ∀ a : K.Index, X'.val.src (c a) = i₁.app _ (i₀.app _ (K.source a)) :=
    fun a => congrArg Presheaf.PairOf.src (h₁.bdry_cell a)
  have htgt : ∀ a : K.Index, X'.val.tgt (c a) = i₁.app _ (t a) :=
    fun a => congrArg Presheaf.PairOf.tgt (h₁.bdry_cell a)
  refine ⟨hsrc, fun Y g z hz => ?_⟩
  -- Condition (2), Step 1: the targets `tgt(z_a)` fill `g(∂s_a)`, so the first attachment gives
  -- `g₁ : X₁ → Y` with `g₁ ∘ i₀ = g` and `g₁(t_a) = tgt(z_a)`.
  have hz₀ : ∀ a : K.Index, Y.val.bdryOf (K.bdryData.dim a) (Y.val.tgt (z a))
      = Presheaf.Bdry.map g (K.bdryData.dim a) (K.bdryData.bdry a) :=
    fun a => bdryOf_tgt_of_src_eq g (K.source a) (z a) (hz a)
  refine Exists.elim (h₀.universal Y g (fun a => Y.val.tgt (z a)) hz₀) (fun g₁ hg₁ => ?_)
  -- Step 2: the cells `z_a` fill `g₁(i₀(s_a), t_a) = (g(s_a), tgt(z_a))`, so the second
  -- attachment gives `g' : X' → Y` with `g' ∘ i₁ = g₁` and `g'(c_a) = z_a`.
  have hz₁ : ∀ a : K.Index, Y.val.bdryOf ((K.pairData i₀ t h₀.bdry_cell).dim a) (z a)
      = Presheaf.Bdry.map g₁ ((K.pairData i₀ t h₀.bdry_cell).dim a)
          ((K.pairData i₀ t h₀.bdry_cell).bdry a) := by
    intro a
    refine Presheaf.PairOf.ext ?_ ?_
    · show Y.val.src (z a) = g₁.app _ (i₀.app _ (K.source a))
      exact Eq.trans (hz a) (congrArg (fun u : (modelCat E).Hom X Y => u.app _ (K.source a))
        hg₁.left.left.symm)
    · show Y.val.tgt (z a) = g₁.app _ (t a)
      exact (hg₁.left.right a).symm
  refine Exists.elim (h₁.universal Y g₁ z hz₁) (fun g' hg' => ?_)
  refine ⟨g', ⟨?_, hg'.left.right⟩, fun g'' hg'' => ?_⟩
  · -- Existence: `g' ∘ (i₁ ∘ i₀) = (g' ∘ i₁) ∘ i₀ = g₁ ∘ i₀ = g`.
    refine Eq.trans ((modelCat E).assoc g' i₁ i₀).symm ?_
    exact Eq.trans (congrArg (fun u => (modelCat E).comp u i₀) hg'.left.left) hg₁.left.left
  · -- Uniqueness: `g'' ∘ i₁` has the two properties of `g₁`, since
    -- `g''(i₁(t_a)) = g''(tgt c_a) = tgt(g''(c_a)) = tgt(z_a)`; so `g'' ∘ i₁ = g₁` and `g'' = g'`.
    have h₁'' : (modelCat E).comp g'' i₁ = g₁ := by
      refine hg₁.right _ ⟨?_, fun a => ?_⟩
      · exact Eq.trans ((modelCat E).assoc g'' i₁ i₀) hg''.left
      · show g''.app _ (i₁.app _ (t a)) = Y.val.tgt (z a)
        refine Eq.trans (congrArg (g''.app _) (htgt a).symm) ?_
        refine Eq.trans (Presheaf.map_tgt g'' (c a)) ?_
        exact congrArg Y.val.tgt (hg''.right a)
    exact hg'.right g'' ⟨h₁'', hg''.right⟩

/-- **Cells can be attached along sources to every model** (blueprint
`thm:source-attachment-exists`). For every model `X` of `E` and source data `K` on `X` with set
`A` and dimensions `n_a`, there are a model `X'`, a morphism of models `i : X → X'` and cells
`c_a ∈ X'_{n_a+1}` such that `i` attaches the cells `c_a` to `X` along `K`. -/
theorem exists_attachesAlongSources (X : Mod E) (K : SourceData X.val) :
    ∃ (X' : Mod E) (i : (modelCat E).Hom X X')
      (c : (a : K.Index) → X'.val.Cell (K.dim a + 1)), AttachesAlongSources i K c := by
  -- First attach the targets along `∂K` (`thm:attachment-exists`).
  refine Exists.elim (exists_attachment X K.bdryData) (fun X₁ h => ?_)
  refine Exists.elim h (fun i₀ h' => ?_)
  refine Exists.elim h' (fun t h₀ => ?_)
  -- Then attach the cells along `K[i₀, t]`, and compose (`lem:source-attachment-two-steps`).
  refine Exists.elim (exists_attachment X₁ (K.pairData i₀ t h₀.bdry_cell)) (fun X' k => ?_)
  refine Exists.elim k (fun i₁ k' => ?_)
  refine Exists.elim k' (fun c h₁ => ?_)
  exact ⟨X', (modelCat E).comp i₁ i₀, c, attachesAlongSources_comp h₀ h₁⟩

section TargetStep

variable {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : SourceData X.val}
  {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)}

/-- **The second step of an attachment along sources**, part (1) (blueprint
`lem:source-attachment-target-step` (1)). If `i : X → X'` attaches cells `c_a` to `X` along source
data `K` with sources `s_a`, then `∂ tgt(c_a) = i(∂s_a)` for every `a`. -/
theorem AttachesAlongSources.bdryOf_tgt (h : AttachesAlongSources i K c) (a : K.Index) :
    X'.val.bdryOf (K.bdryData.dim a) (X'.val.tgt (c a))
      = Presheaf.Bdry.map i (K.bdryData.dim a) (K.bdryData.bdry a) :=
  bdryOf_tgt_of_src_eq i (K.source a) (c a) (h.src_cell a)

/-- **The second step of an attachment along sources**, part (2) (blueprint
`lem:source-attachment-target-step` (2)). Let `i : X → X'` attach cells `c_a` to `X` along source
data `K`, and let `i₀ : X → X₁` attach cells `t_a` to `X` along `∂K`. Then the morphism of models
`k = ⟨i, (tgt c_a)_a⟩ : X₁ → X'` out of the attachment `i₀` (`IsAttachment.lift`,
`def:attachment-lift`), which is defined by part (1), attaches the cells `c_a` to `X₁` along
`K[i₀, t]`. -/
theorem AttachesAlongSources.isAttachment_targetLift (h : AttachesAlongSources i K c)
    {X₁ : Mod E} {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) :
    IsAttachment (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)
      (K.pairData i₀ t h₀.bdry_cell) c := by
  -- `k ∘ i₀ = i` and `k(t_a) = tgt(c_a)` (lem:attachment-lift).
  have hk₁ := h₀.lift_comp X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt
  have hk₂ := h₀.lift_cell X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt
  refine ⟨fun a => Presheaf.PairOf.ext ?_ ?_, fun Y g₁ z hz => ?_⟩
  · -- Condition (1), sources: `src(c_a) = i(s_a) = k(i₀(s_a))`.
    show X'.val.src (c a) = (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt).app _
      (i₀.app _ (K.source a))
    refine Eq.trans (h.src_cell a) ?_
    exact congrArg (fun u : (modelCat E).Hom X X' => u.app _ (K.source a)) hk₁.symm
  · -- Condition (1), targets: `tgt(c_a) = k(t_a)`.
    exact (hk₂ a).symm
  · -- Condition (2). The cells `z_a` fill `g₁(i₀(s_a), t_a)`: `src(z_a) = (g₁ ∘ i₀)(s_a)` and
    -- `tgt(z_a) = g₁(t_a)`. The attachment `i` gives `g' : X' → Y` with `g' ∘ i = g₁ ∘ i₀` and
    -- `g'(c_a) = z_a`.
    have hzs : ∀ a : K.Index, Y.val.src (z a) = ((modelCat E).comp g₁ i₀).app _ (K.source a) :=
      fun a => congrArg Presheaf.PairOf.src (hz a)
    have hzt : ∀ a : K.Index, Y.val.tgt (z a) = g₁.app _ (t a) :=
      fun a => congrArg Presheaf.PairOf.tgt (hz a)
    refine Exists.elim (h.universal Y ((modelCat E).comp g₁ i₀) z hzs) (fun g' hg' => ?_)
    refine ⟨g', ⟨?_, hg'.left.right⟩, fun g'' hg'' => ?_⟩
    · -- Existence: `g' ∘ k = g₁`, compared on the base and on the cells `t_a`
      -- (lem:attachment-hom-ext for `i₀`).
      refine h₀.hom_ext _ _ ?_ (fun a => ?_)
      · refine Eq.trans ((modelCat E).assoc g' _ i₀) ?_
        exact Eq.trans (congrArg ((modelCat E).comp g') hk₁) hg'.left.left
      · show g'.app _ ((h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt).app _ (t a))
          = g₁.app _ (t a)
        refine Eq.trans (congrArg (g'.app _) (hk₂ a)) ?_
        refine Eq.trans (Presheaf.map_tgt g' (c a)) ?_
        exact Eq.trans (congrArg Y.val.tgt (hg'.left.right a)) (hzt a)
    · -- Uniqueness: `g'' ∘ i = (g'' ∘ k) ∘ i₀ = g₁ ∘ i₀`, so `g'' = g'`.
      refine hg'.right g'' ⟨?_, hg''.right⟩
      refine Eq.trans (congrArg ((modelCat E).comp g'') hk₁.symm) ?_
      refine Eq.trans ((modelCat E).assoc g'' _ i₀).symm ?_
      exact congrArg (fun u => (modelCat E).comp u i₀) hg''.left

end TargetStep

end HomotopyHypothesis.Model
