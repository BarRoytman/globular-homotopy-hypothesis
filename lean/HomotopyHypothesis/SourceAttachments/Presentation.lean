import HomotopyHypothesis.SourceAttachments.Existence

/-!
# The two-step presentation of an attachment along sources

This file formalizes the second part of the section "Two attachments of cells"
(`sec:sourceattach-existence`) of the blueprint chapter "Attaching cells along their sources"
(`ch:sourceattach`). Let `i : X → X'` attach cells `c_a` to `X` along source data `K`, and let
`i₀ : X → X₁` attach cells `t_a` to `X` along the boundaries `∂K` of the sources. The two-step
presentation `h.twoStep h₀` of `i` as a relative cell complex (`AttachesAlongSources.twoStep`, with
its chain `twoStepSourceChain`, `def:two-step-presentation`) has the chain
`X → X₁ → X' → X' → ⋯` with steps `i₀`, `k = ⟨i, (tgt c_a)_a⟩` and then identities; it attaches
the cells `t_a` at step `0` and the cells `c_a` at step `1`, and nothing afterwards. Its indices
are the pairs `(0, a)` and `(1, a)`, with the attached cells `tgt(c_a)` and `c_a`
(`twoStep_cellOf_zero`, `twoStep_cellOf_one`, `twoStep_idx`, `lem:two-step-presentation-cells`).
So it attaches exactly these cells, with the stage clauses `k = 0` and `k = 1`
(`twoStep_attachesExactly`, `lem:source-attachment-presentation` (1)), and every attachment along
sources has such a presentation (`exists_presentation`, `lem:source-attachment-presentation` (2),
restated in `Main.lean`).

The formalization follows the blueprint. The colimit argument is the one for the one-step
presentation `IsAttachment.oneStep` (`Models/OneStep.lean`): every cocone under the chain is
constant from stage `2` on. The bijection of the proof of `lem:source-attachment-presentation` is
the function `twoStepLabel`, which has no blueprint node of its own.

## Background

A presentation `Q : RelCellComplex i` of a morphism of models `i : X → X'` as a relative cell
complex (`Models/Complex.lean`, `def:rel-cell-complex`) is a chain `X = X_0 → X_1 → ⋯` of models
(`ChainFrom`, `def:chain`), cell data at every step with cells attached by the step, and a colimit
cocone with vertex `X'` whose leg at `0` is `i`. Its indices `Q.Idx` are the pairs `(n, a)` of a
step `n` and an index `a` of the cell data at step `n`, and `Q.cellOf (n, a)` is the attached cell
of the index, pushed to `X'` by the leg at `n + 1`, with its dimension (`def:presentation-index`).
`Q.AttachesExactly cell stage` (`def:attaches-exactly`) says that some bijection `e` from the
indices onto the index set `S` of a family `cell` of cells of `X'` satisfies
`cell (e (n, a)) = Q.cellOf (n, a)` and `stage (e (n, a)) n`. `CellData.empty` is the cell data with
the empty index set (`def:cell-data-empty-sum-cells`); `Sum K.Index K.Index` is the disjoint union
`A ⊔ A`, with the inclusions `Sum.inl` and `Sum.inr`, and `Sum.elim f g` is the map on it that is
`f` on the first summand and `g` on the second.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The chain of the two-step presentation** (blueprint `def:two-step-presentation` (1)). For
morphisms of models `i₀ : X → X₁` and `k : X₁ → X'`, the chain `X → X₁ → X' → X' → ⋯` starting at
`X`, with the steps `i₀`, `k`, and `id_{X'}` at every step `n ≥ 2`. -/
def twoStepSourceChain {X X₁ X' : Mod E} (i₀ : (modelCat E).Hom X X₁)
    (k : (modelCat E).Hom X₁ X') : ChainFrom (modelCat E) X where
  next := fun n => match n with
    | 0 => X₁
    | _ + 1 => X'
  step := fun n => match n with
    | 0 => i₀
    | 1 => k
    | _ + 2 => (modelCat E).id X'

section TwoStep

variable {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : SourceData X.val}
  {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)}

/-- **The two-step presentation of an attachment along sources** (blueprint
`def:two-step-presentation`). Let `i : X → X'` attach cells `c_a` to `X` along source data `K`
(`h`), and let `i₀ : X → X₁` attach cells `t_a` to `X` along `∂K` (`h₀`). With
`k = ⟨i, (tgt c_a)_a⟩ : X₁ → X'` the morphism out of the attachment `i₀`, the two-step presentation
`Q(i; i₀)` of `i` has (1) the chain `X → X₁ → X' → X' → ⋯` with steps `i₀`, `k` and then
`id_{X'}`; (2) the cell data `∂K` with the cells `t_a` at step `0`, the cell data `K[i₀, t]` with
the cells `c_a` at step `1`, and the empty cell data at every step `n ≥ 2`; (3) the cocone with
vertex `X'` and legs `i`, `k` and then `id_{X'}`. -/
noncomputable def AttachesAlongSources.twoStep (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) : RelCellComplex i where
  chain := twoStepSourceChain i₀ (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)
  cells := fun n => match n with
    | 0 => K.bdryData
    | 1 => K.pairData i₀ t h₀.bdry_cell
    | _ + 2 => CellData.empty X'.val
  newCell := fun n => match n with
    | 0 => t
    | 1 => c
    | _ + 2 => fun a => Empty.elim a
  attach := fun n => match n with
    | 0 => h₀
    | 1 => h.isAttachment_targetLift h₀
    | _ + 2 => isAttachment_id_empty X'
  cocone :=
    { leg := fun n => match n with
        | 0 => i
        | 1 => h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt
        | _ + 2 => (modelCat E).id X'
      leg_step := fun n => match n with
        | 0 => h₀.lift_comp X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt
        | 1 => (modelCat E).id_comp _
        | _ + 2 => (modelCat E).id_comp _ }
  leg_zero := rfl
  isColimit := by
    -- The cocone is a colimit, by the argument for the one-step presentation.
    intro W e
    -- Every cocone `e` is constant from stage `2` on: `e_{k+2} = e_2`.
    have hconst : ∀ k : Nat, e.leg (k + 2) = e.leg 2 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        exact Eq.trans ((modelCat E).comp_id _).symm (Eq.trans (e.leg_step (k + 2)) ih)
    have hk := h₀.lift_comp X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt
    refine ⟨e.leg 2, fun n => ?_, fun m' hm' => ?_⟩
    · match n with
      | 0 =>
        -- `e_2 ∘ i = e_2 ∘ k ∘ i₀ = e_1 ∘ i₀ = e_0`.
        show (modelCat E).comp (e.leg 2) i = e.leg 0
        refine Eq.trans (congrArg ((modelCat E).comp (e.leg 2)) hk.symm) ?_
        refine Eq.trans ((modelCat E).assoc _ _ i₀).symm ?_
        exact Eq.trans (congrArg (fun u => (modelCat E).comp u i₀) (e.leg_step 1)) (e.leg_step 0)
      | 1 => exact e.leg_step 1
      | k + 2 => exact Eq.trans ((modelCat E).comp_id _) (hconst k).symm
    · exact Eq.trans ((modelCat E).comp_id m').symm (hm' 2)

/-- **The attached cells of the two-step presentation**, part (1) (blueprint
`lem:two-step-presentation-cells` (1)). For `i` attaching cells `c_a` along source data `K` with
dimensions `n_a`, and `i₀` attaching cells along `∂K`: the attached cell of the index `(0, a)` of
`Q(i; i₀)` is the `n_a`-cell `tgt(c_a)`. -/
theorem AttachesAlongSources.twoStep_cellOf_zero (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) (a : K.Index) :
    (h.twoStep h₀).cellOf ⟨0, a⟩ = ⟨K.dim a, X'.val.tgt (c a)⟩ :=
  congrArg (Sigma.mk (K.dim a)) (h₀.lift_cell X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt a)

/-- **The attached cells of the two-step presentation**, part (2) (blueprint
`lem:two-step-presentation-cells` (2)). In the situation of part (1), the attached cell of the
index `(1, a)` of `Q(i; i₀)` is the `(n_a + 1)`-cell `c_a`. -/
theorem AttachesAlongSources.twoStep_cellOf_one (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) (a : K.Index) :
    (h.twoStep h₀).cellOf ⟨1, a⟩ = ⟨K.dim a + 1, c a⟩ :=
  rfl

/-- **The attached cells of the two-step presentation**, part (3) (blueprint
`lem:two-step-presentation-cells` (3)). In the situation of part (1), every index of `Q(i; i₀)` is
`(0, a)` or `(1, a)` for some `a ∈ A`. -/
theorem AttachesAlongSources.twoStep_idx (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) (s : (h.twoStep h₀).Idx) :
    (∃ a : K.Index, s = ⟨0, a⟩) ∨ (∃ a : K.Index, s = ⟨1, a⟩) :=
  match s with
  | ⟨0, a⟩ => Or.inl ⟨a, rfl⟩
  | ⟨1, a⟩ => Or.inr ⟨a, rfl⟩
  | ⟨_ + 2, e⟩ => Empty.elim e

/-- The map from the indices of `Q(i; i₀)` to `A ⊔ A` sending `(0, a)` to `inl a` and `(1, a)` to
`inr a`. It is the bijection of the proof of `lem:source-attachment-presentation` (1) and has no
blueprint node of its own. -/
def AttachesAlongSources.twoStepLabel (h : AttachesAlongSources i K c) {X₁ : Mod E}
    {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) : (h.twoStep h₀).Idx → Sum K.Index K.Index
  | ⟨0, a⟩ => Sum.inl a
  | ⟨1, a⟩ => Sum.inr a
  | ⟨_ + 2, e⟩ => Empty.elim e

/-- **An attachment along sources is a relative cell complex with two steps**, part (1)
(blueprint `lem:source-attachment-presentation` (1)). Let `i : X → X'` attach cells `c_a` to `X`
along source data `K` with dimensions `n_a`, and let `i₀ : X → X₁` attach cells to `X` along `∂K`.
Then `Q(i; i₀)` attaches exactly the family of cells on `A ⊔ A` that is `(n_a, tgt(c_a))` at
`inl a` and `(n_a + 1, c_a)` at `inr a`, with the stage clauses `k = 0` at `inl a` and `k = 1` at
`inr a`. -/
theorem AttachesAlongSources.twoStep_attachesExactly (h : AttachesAlongSources i K c)
    {X₁ : Mod E} {i₀ : (modelCat E).Hom X X₁} {t : (a : K.Index) → X₁.val.Cell (K.dim a)}
    (h₀ : IsAttachment i₀ K.bdryData t) :
    (h.twoStep h₀).AttachesExactly
      (Sum.elim (fun a => (⟨K.dim a, X'.val.tgt (c a)⟩ : Σ k : Nat, X'.val.Cell k))
        (fun a => ⟨K.dim a + 1, c a⟩))
      (Sum.elim (fun _ k => k = 0) (fun _ k => k = 1)) := by
  refine ⟨h.twoStepLabel h₀, ?_, ?_, ?_⟩
  · -- Injective: the label determines the step and the index.
    intro s s' hs
    cases h.twoStep_idx h₀ s with
    | inl hs0 =>
      cases h.twoStep_idx h₀ s' with
      | inl hs0' =>
        refine Exists.elim hs0 (fun a ha => Exists.elim hs0' (fun a' ha' => ?_))
        subst ha
        subst ha'
        have he : a = a' := Sum.inl.inj hs
        subst he
        rfl
      | inr hs1' =>
        refine Exists.elim hs0 (fun a ha => Exists.elim hs1' (fun a' ha' => ?_))
        subst ha
        subst ha'
        exact absurd hs Sum.inl_ne_inr
    | inr hs1 =>
      cases h.twoStep_idx h₀ s' with
      | inl hs0' =>
        refine Exists.elim hs1 (fun a ha => Exists.elim hs0' (fun a' ha' => ?_))
        subst ha
        subst ha'
        exact absurd hs Sum.inr_ne_inl
      | inr hs1' =>
        refine Exists.elim hs1 (fun a ha => Exists.elim hs1' (fun a' ha' => ?_))
        subst ha
        subst ha'
        have he : a = a' := Sum.inr.inj hs
        subst he
        rfl
  · -- Surjective: `inl a` and `inr a` are the labels of `(0, a)` and `(1, a)`.
    intro q
    cases q with
    | inl a => exact ⟨⟨0, a⟩, rfl⟩
    | inr a => exact ⟨⟨1, a⟩, rfl⟩
  · -- The cells and the stage clauses (lem:two-step-presentation-cells).
    intro s
    cases h.twoStep_idx h₀ s with
    | inl hs0 =>
      refine Exists.elim hs0 (fun a ha => ?_)
      subst ha
      exact ⟨(h.twoStep_cellOf_zero h₀ a).symm, rfl⟩
    | inr hs1 =>
      refine Exists.elim hs1 (fun a ha => ?_)
      subst ha
      exact ⟨(h.twoStep_cellOf_one h₀ a).symm, rfl⟩

/-- **An attachment along sources is a relative cell complex with two steps**, part (2)
(blueprint `lem:source-attachment-presentation` (2)). Let `i : X → X'` attach cells `c_a` to `X`
along source data `K` with dimensions `n_a`. Then `i` has a presentation as a relative cell complex
that attaches exactly the family of cells on `A ⊔ A` that is `(n_a, tgt(c_a))` at `inl a` and
`(n_a + 1, c_a)` at `inr a`, with the stage clauses `k = 0` at `inl a` and `k = 1` at `inr a`. -/
theorem AttachesAlongSources.exists_presentation (h : AttachesAlongSources i K c) :
    ∃ Q : RelCellComplex i, Q.AttachesExactly
      (Sum.elim (fun a => (⟨K.dim a, X'.val.tgt (c a)⟩ : Σ k : Nat, X'.val.Cell k))
        (fun a => ⟨K.dim a + 1, c a⟩))
      (Sum.elim (fun _ k => k = 0) (fun _ k => k = 1)) := by
  -- An attachment of the targets along `∂K` (`thm:attachment-exists`); apply part (1) to it.
  refine Exists.elim (exists_attachment X K.bdryData) (fun X₁ hX => ?_)
  refine Exists.elim hX (fun i₀ hi => ?_)
  refine Exists.elim hi (fun t h₀ => ?_)
  exact ⟨h.twoStep h₀, h.twoStep_attachesExactly h₀⟩

end TwoStep

end HomotopyHypothesis.Model
