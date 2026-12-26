import HomotopyHypothesis.JSigma.LeftInverseCells
import HomotopyHypothesis.SourceAttachments.Presentation
import HomotopyHypothesis.SourceAttachments.Retraction
import HomotopyHypothesis.RelativeCylinder.ValuesUnfold

/-!
# The cylinder datum of an attachment along sources

This file formalizes the section "The cylinder datum of an attachment along sources"
(`sec:jsigma-datum`) of the blueprint chapter "Relative J_σ-cell complexes are weak
equivalences" (`ch:jsigma`). Let `i : X → X'` attach cells `c_a` along source data `K` with sources
`s_a`, let `i₀ : X → X₁` attach cells to `X` along the boundaries `∂K` of the sources, and let
`O` be composition operations with left-inverse cells. The two-step presentation `Q(i; i₀)` of `i`
with the empty set of indices is a pair over `E` relative to `X` (`AttachesAlongSources.sourcePair`),
and the cylinder datum of `i` through `i₀` (`AttachesAlongSources.attachmentCylDatum`,
`def:attachment-datum`) is the cylinder datum `d_{i,i₀} = (id_{X'}, i ∘ r, x)` for that pair in
`X'`, where `r` is the canonical retraction of `i`, `x_{(0,a)} = c_a⁻¹` and `x_{(1,a)}` is a
left-inverse cell of `c_a`. It is compatible at its attached cells relative to every filler set
(`AttachesAlongSources.isCompatibleAtAttached_attachmentCylDatum`,
`lem:attachment-datum-compatible`).

The formalization follows the blueprint. The left-inverse cells are chosen with
`Classical.choose` from the hypothesis that `O` has left-inverse cells, as the blueprint chooses them
by the axiom of choice. The indices of `Q(i; i₀)` are the pairs `⟨0, a⟩` and `⟨1, a⟩`, and pairs
`⟨k + 2, e⟩` with `e` in an empty set, which the definition dismisses. The subcomplex of the pair
on the empty set is the submodel `Z_∅` of `X'`, which contains `i(X)`; the conjugates of the values
are formed relative to it, as for every pair. Two lemmas of this file have no blueprint node:
`conjugate_of_tgt_not_mem` (the conjugate along an `(n+1)`-cell whose target alone lies outside the
sub-presheaf) and `cellFace_tgt_mem_of_src_mem` (faces of the target below the source). They are the
steps of the proof of `lem:attachment-datum-compatible` that read the conjugates
(`def:conjugate-along`, `def:conjugate-step`, `lem:conjugate-faces-in-sub`) and the faces of faces
(`lem:iterated-face-face`); the faces of a cell below its source are `cellFace_mem_of_src_mem`
(`Coherator/FacesAndElements.lean`), also used in `SourceWeq.lean`.

## Background

Source data `K : SourceData X.val` (`SourceAttachments/Attach.lean`, `def:source-data`) are a set
`K.Index`, dimensions `K.dim a` and cells `K.source a = s_a` of `X`; `AttachesAlongSources i K c`
(`def:attaches-along-sources`) says that `i` attaches the cells `c a ∈ X'_{dim a + 1}` to `X` along
`K`. `IsAttachment i₀ K.bdryData t` (`Models/Attach.lean`, `def:is-attachment`) says that `i₀`
attaches the cells `t a` along the cell data `∂K` of the boundaries of the sources
(`def:source-data-boundaries`); `h.twoStep h₀` is the two-step presentation `Q(i; i₀)`
(`SourceAttachments/Presentation.lean`, `def:two-step-presentation`) and `h.retraction O` the
canonical retraction `r` (`SourceAttachments/Retraction.lean`, `def:canonical-retraction`). A pair
over `E` relative to `X` (`ComplexPair E X`, `PresentedComplexes/Pairs.lean`, `def:complex-pair`) is
a complex relative to `X` (a model `P.cx.model`, a base map `P.cx.base` and a presentation
`P.cx.pres` of it) with a closed set `P.sub` of indices; `P.Mem z` says that the cell `z` lies in the
subcomplex `Z_A`, the submodel on `A = P.sub` (`def:submodel-on`). A cylinder datum
`d : PairCylDatum P Y` (`RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) has a bottom
`d.bot`, a top `d.top`, components `d.comp a ha` at the indices `a ∉ A`, and the proofs
`d.agree_base` that bottom and top agree after the base map and `d.agree` that they agree at the
attached cells of the indices in `A`. `FillerSet.value hΘ Φ d` are the values of `d` relative to the
filler set `Φ` (`RelativeCylinder/Values.lean`, `def:pair-values`), and
`FillerSet.IsCompatibleAtAttached hΘ Φ d` (`def:relative-compatible`) says that they are compatible
with `d` at every attached cell outside `Z_A`. For the auxiliary lemmas:
`conjugateUpTo O W A Y hnb w x h j hj` is the partial conjugate `x^{h,w}_{<j}` and
`conjugate O W A Y w x h` the conjugate of `x` along `w` by the middle cells `h`
(`RelativeCylinder/ConjugateDefs.lean`, `def:conjugate-along`), `gsFace W hj ε w` and
`cellFace X hj ε z` are the faces `ε_{j,n}^* w` of a cell of a globular set and of a presheaf
(`def:gs-faces`, `def:iterated-face`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section General

variable {E : GlobularExtension}

/-- Let `O` be composition operations on `E`, `A` a sub-presheaf of a globular set `W`, `Y` a model
of `E`, `w` an `(n+1)`-cell of `W`, `x` an `(n+1)`-cell of `Y` and `h` a family of middle cells
below `n + 1`. Suppose that the faces `src_j(w)`, `tgt_j(w)` lie in `A` for every `j < n`, that
`tgt(w)` lies outside `A` (`hτ`) and that `src(w)` lies in `A` (`hσ`). Then the conjugate of `x`
along `w` by `h` is `h(tgt(w)) ∗_n x`, the composite of the middle cell at the target after `x`.
Steps `j < n` of the conjugation leave `x` unchanged (`lem:conjugate-faces-in-sub`) and step `n`
composes on the left only (`def:conjugate-along`, `def:conjugate-step`); the lemma has no blueprint
node of its own. -/
theorem conjugate_of_tgt_not_mem (O : CompositionOps E) (W : Presheaf Globe.category)
    (A : SubPresheaf W) (Y : Mod E) {n : Nat} (w : W.obj (n + 1)) (x : Y.val.Cell (n + 1))
    (h : MiddleCellsBelow W A Y (n + 1))
    (hbelow : ∀ (j : Nat) (hj : j < n + 1), j < n → ∀ ε : Globe.Face, A.mem j (gsFace W hj ε w))
    (hτ : ¬ A.mem n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w))
    (hσ : A.mem n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)) :
    conjugate O W A Y w x h
      = O.whiskerL Y (Nat.lt_succ_self n) (h n (Nat.lt_succ_self n) _ hτ) x := by
  show conjStep O W A Y (Nat.le_refl _) w h n (Nat.lt_succ_self n)
      (conjugateUpTo O W A Y (Nat.le_refl _) w x h n (Nat.le_succ n)) = _
  rw [conjugateUpTo_of_faces_mem O W A Y (Nat.le_refl _) (Nat.le_succ n) hbelow, conjStep_def,
    conjLeft_of_not_mem Y _ _ hτ, conjRight_of_mem Y _ _ hσ]

/-- Let `A` be a sub-presheaf of a presheaf `X` on `E` and `z` an `(m+1)`-cell of `X` whose source
lies in `A`. Then every face `ε_{j,m}^* tgt(z)` with `j < m` lies in `A`, since it is the face
`ε_{j,m}^* src(z)` (`lem:iterated-face-face` (1)). No blueprint node of its own. -/
theorem cellFace_tgt_mem_of_src_mem {X : Presheaf E.cat} (A : SubPresheaf X) {m : Nat}
    (z : X.Cell (m + 1)) (hz : A.mem _ (X.src z)) {j : Nat} (hj : j < m) (ε : Globe.Face) :
    A.mem _ (cellFace X hj ε (X.tgt z)) := by
  have h₁ : cellFace X hj ε (X.tgt z) = cellFace X hj ε (X.src z) :=
    Eq.trans (cellFace_cellFace X hj (Nat.lt_succ_self m) ε Globe.Face.tau z)
      (cellFace_cellFace X hj (Nat.lt_succ_self m) ε Globe.Face.sigma z).symm
  rw [h₁]
  exact A.restrict_mem _ hz

variable {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : SourceData X.val}
  {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)}

/-- **The pair of an attachment along sources** (blueprint `def:attachment-datum`, the pair named
there). Let `E` be a globular extension, `i : X → X'` a morphism of models that attaches cells `c_a`
along source data `K` (`h`), and `i₀ : X → X₁` a morphism of models that attaches cells to `X` along
`∂K` (`h₀`). The pair over `E` relative to `X` of the complex `(X', i, Q(i; i₀))` relative to `X`,
with the two-step presentation `Q(i; i₀)` of `i` (`def:two-step-presentation`), and the empty set of
indices, which is closed. -/
noncomputable def AttachesAlongSources.sourcePair (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) : ComplexPair E X where
  cx := { model := X', base := i, pres := h.twoStep h₀ }
  sub := fun _ => False
  closed := fun _ ha => False.elim ha

/-- **The cylinder datum of an attachment along sources** (blueprint `def:attachment-datum`). Let
`E` be a globular extension, `O` composition operations on `E` with left-inverse cells (`hO`),
`i : X → X'` a morphism of models that attaches cells `c_a` (`a ∈ A`) along source data `K` (`h`),
and `i₀ : X → X₁` a morphism of models that attaches cells `t_a` to `X` along `∂K` (`h₀`). The
cylinder datum of `i` through `i₀` is the cylinder datum `d_{i,i₀} = (id_{X'}, i ∘ r, x)` for the
pair `(Q(i; i₀), ∅)` relative to `X` in `X'` (`AttachesAlongSources.sourcePair`), with `r` the
canonical retraction of `i`, `x_{(0,a)} = c_a⁻¹` at the index of `tgt(c_a)`, and `x_{(1,a)} = u_a` at
the index of `c_a`, where `u_a` is a left-inverse cell of `c_a`, an `(n_a+2)`-cell from
`c_a⁻¹ ∗_{n_a} c_a` to `1_{src(c_a)}`, chosen by the axiom of choice. Every index lies outside the
empty set, so there is a component at every index, and no equation is required at the attached
cells. -/
noncomputable def AttachesAlongSources.attachmentCylDatum (O : CompositionOps E)
    (hO : O.HasLeftInverseCells) (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) : PairCylDatum (h.sourcePair h₀) X' where
  bot := (modelCat E).id X'
  top := (modelCat E).comp i (h.retraction O)
  comp := fun s _ => match s with
    | ⟨0, a⟩ => O.reversal X' (c a)
    | ⟨1, a⟩ => Classical.choose (hO X' (K.dim a) (c a))
    | ⟨_ + 2, e⟩ => Empty.elim e
  agree_base := by
    -- `id ∘ i = i = i ∘ (r ∘ i)`, since `r ∘ i = id_X` (`lem:canonical-retraction-target` (1)).
    refine Eq.trans ((modelCat E).id_comp i) ?_
    refine Eq.trans ?_ ((modelCat E).assoc i (h.retraction O) i).symm
    rw [h.retraction_comp O]
    exact ((modelCat E).comp_id i).symm
  agree := fun _ ha => False.elim ha

end General

section Presented

variable {Θ : GlobularExtension} {E : PresentedExt Θ}
variable {X X' : Mod E.ext} {i : (modelCat E.ext).Hom X X'} {K : SourceData X.val}
  {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)}

/-- **The cylinder datum of an attachment along sources is compatible** (blueprint
`lem:attachment-datum-compatible`). Let `Θ` be a globular completion (`hΘ`), `E` a presented
extension over `Θ`, `O` composition operations on `E` with left-inverse cells (`hO`) and `Φ` a filler set
on `E` for `O`. Let `i : X → X'` be a morphism of models of `E` that attaches cells `c_a` along
source data `K` (`h`), and `i₀ : X → X₁` a morphism of models that attaches cells to `X` along `∂K`
(`h₀`). Then the cylinder datum `d_{i,i₀}` of `i` through `i₀` is compatible at its attached cells
relative to `Φ`. -/
theorem AttachesAlongSources.isCompatibleAtAttached_attachmentCylDatum (hΘ : IsCompletion Θ)
    {O : CompositionOps E.ext} (hO : O.HasLeftInverseCells) (Φ : FillerSet E O)
    (h : AttachesAlongSources i K c) {X₁ : Mod E.ext} {i₀ : (modelCat E.ext).Hom X X₁}
    {t : (a : K.Index) → X₁.val.Cell (K.dim a)} (h₀ : IsAttachment i₀ K.bdryData t) :
    FillerSet.IsCompatibleAtAttached hΘ Φ (h.attachmentCylDatum O hO h₀) := by
  -- The attached cell of `(0, a)` is `tgt(c_a)` (`lem:two-step-presentation-cells` (1)). Every
  -- attached cell lies outside the subcomplex `Z_∅`: its value is defined
  -- (`lem:pair-values-unfold` (b)), and no value is defined on `Z_∅` (`lem:pair-values-unfold` (a)).
  -- The cell `src(c_a) = i(s_a)` lies in `Z_∅`, which contains `i(X)`
  -- (`lem:submodel-on-generators` (2)).
  have hy : ∀ a : K.Index, ((h.twoStep h₀).cellOf ⟨0, a⟩).2 = X'.val.tgt (c a) :=
    fun a => h₀.lift_cell X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt a
  have hout : ∀ (s : (h.twoStep h₀).Idx),
      ¬ (h.sourcePair h₀).Mem ((h.twoStep h₀).cellOf s).2 := fun s hm =>
    Option.some_ne_none _ (Eq.trans
      (FillerSet.value_cellOf hΘ Φ (h.attachmentCylDatum O hO h₀) s (fun hf => hf)).symm
      (FillerSet.value_of_mem hΘ Φ (h.attachmentCylDatum O hO h₀) hm))
  have hsrc : ∀ a : K.Index,
      ((h.twoStep h₀).submodelOn (fun _ => False)).mem _ (X'.val.src (c a)) := fun a =>
    Eq.subst (motive := fun y => ((h.twoStep h₀).submodelOn (fun _ => False)).mem _ y)
      (h.src_cell a).symm ((h.twoStep h₀).base_mem_submodelOn (fun _ => False) (K.source a))
  intro s hs
  cases h.twoStep_idx h₀ s with
  | inl h0 =>
    refine Exists.elim h0 (fun a ha => ?_)
    subst ha
    -- At `tgt(c_a)`: its proper faces are faces of `src(c_a) = i(s_a)`, in `Z_∅`, so the conjugate
    -- is `tgt(c_a)` itself (`lem:conjugate-faces-in-sub`); the value `c_a⁻¹` runs from `tgt(c_a)` to
    -- `src(c_a) = i(s_a) = i(r(tgt(c_a)))` (`lem:ops-reversal-faces` (1),
    -- `lem:canonical-retraction-target` (3)).
    have hget : (FillerSet.value hΘ Φ (h.attachmentCylDatum O hO h₀)
        ((h.twoStep h₀).cellOf ⟨0, a⟩).2).getD (O.identity X' ((h.attachmentCylDatum O hO h₀).bot.app _
          ((h.twoStep h₀).cellOf ⟨0, a⟩).2)) = O.reversal X' (c a) :=
      congrArg (fun t => Option.getD t _)
        (FillerSet.value_cellOf hΘ Φ (h.attachmentCylDatum O hO h₀) ⟨0, a⟩ (fun hf => hf))
    refine ⟨_, FillerSet.value_cellOf hΘ Φ (h.attachmentCylDatum O hO h₀) ⟨0, a⟩ (fun hf => hf),
      ?_, ?_⟩
    · refine Eq.trans (congrArg X'.val.src hget) ?_
      show X'.val.src (O.reversal X' (c a)) = _
      refine Eq.trans (O.reversal_src X' (c a)) (Eq.trans (hy a).symm ?_)
      refine (conjugateUpTo_of_faces_mem O (globCells X'.val)
        (globSub ((h.twoStep h₀).submodelOn (fun _ => False))) X' (Nat.le_refl _) (Nat.le_refl _)
        (fun j hj _ ε => ?_) _ _).symm
      show ((h.twoStep h₀).submodelOn (fun _ => False)).mem _
        (cellFace X'.val hj ε ((h.twoStep h₀).cellOf ⟨0, a⟩).2)
      rw [hy a]
      exact cellFace_tgt_mem_of_src_mem _ (c a) (hsrc a) hj ε
    · refine Eq.trans (congrArg X'.val.tgt hget) ?_
      show X'.val.tgt (O.reversal X' (c a))
        = i.app _ ((h.retraction O).app (E.ext.incl.obj (K.dim a)) ((h.twoStep h₀).cellOf ⟨0, a⟩).2)
      rw [O.reversal_tgt X' (c a), hy a, h.retraction_tgt O a]
      exact h.src_cell a
  | inr h1 =>
    refine Exists.elim h1 (fun a ha => ?_)
    subst ha
    -- At `c_a`: steps `j < n_a` of the conjugation leave `c_a` unchanged, its faces there being
    -- faces of `i(s_a)`; step `n_a` composes with the value `c_a⁻¹` at `tgt(c_a)`, which lies outside
    -- `Z_∅`, and with no cell over `src(c_a) ∈ Z_∅`. So the conjugate is `c_a⁻¹ ∗_{n_a} c_a`, the
    -- source of the left-inverse cell, whose target is `1_{src(c_a)} = i(1_{s_a}) = i(r(c_a))`
    -- (`lem:ops-identity-faces` (2), `lem:canonical-retraction-target` (2)).
    have hspec := Classical.choose_spec (hO X' (K.dim a) (c a))
    have hval0 : FillerSet.value hΘ Φ (h.attachmentCylDatum O hO h₀) (X'.val.tgt (c a))
        = some (O.reversal X' (c a)) := by
      rw [← hy a]
      exact FillerSet.value_cellOf hΘ Φ (h.attachmentCylDatum O hO h₀) ⟨0, a⟩ (fun hf => hf)
    have htout : ¬ ((h.twoStep h₀).submodelOn (fun _ => False)).mem _ (X'.val.tgt (c a)) := by
      rw [← hy a]
      exact hout ⟨0, a⟩
    have hget : (FillerSet.value hΘ Φ (h.attachmentCylDatum O hO h₀)
        ((h.twoStep h₀).cellOf ⟨1, a⟩).2).getD (O.identity X' ((h.attachmentCylDatum O hO h₀).bot.app _
          ((h.twoStep h₀).cellOf ⟨1, a⟩).2)) = Classical.choose (hO X' (K.dim a) (c a)) :=
      congrArg (fun t => Option.getD t _)
        (FillerSet.value_cellOf hΘ Φ (h.attachmentCylDatum O hO h₀) ⟨1, a⟩ (fun hf => hf))
    refine ⟨_, FillerSet.value_cellOf hΘ Φ (h.attachmentCylDatum O hO h₀) ⟨1, a⟩ (fun hf => hf),
      ?_, ?_⟩
    · refine Eq.trans (congrArg X'.val.src hget) ?_
      show X'.val.src (Classical.choose (hO X' (K.dim a) (c a))) = _
      refine Eq.trans hspec.1 ?_
      refine Eq.trans ?_ (conjugate_of_tgt_not_mem O (globCells X'.val)
        (globSub ((h.twoStep h₀).submodelOn (fun _ => False))) X' (c a) (c a) _
        (fun j _ hjd ε => cellFace_mem_of_src_mem _ (c a) (hsrc a) hjd ε) htout (hsrc a)).symm
      exact congrArg (fun m => O.whiskerL X' (Nat.lt_succ_self (K.dim a)) m (c a))
        (congrArg (fun t => Option.getD t _) hval0).symm
    · refine Eq.trans (congrArg X'.val.tgt hget) ?_
      show X'.val.tgt (Classical.choose (hO X' (K.dim a) (c a))) = i.app _ ((h.retraction O).app _ (c a))
      rw [hspec.2, h.retraction_cell O a, O.identity_map i, h.src_cell a]

end Presented

end HomotopyHypothesis.Model
