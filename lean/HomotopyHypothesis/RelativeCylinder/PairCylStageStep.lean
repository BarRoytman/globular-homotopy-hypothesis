import HomotopyHypothesis.RelativeCylinder.PairCylStageStepDef

/-!
# One step of the construction of cylinders of pairs: the datum of the next cylinder stage

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a consistent filler set on `E` for `O`, and `(Z, A)` a pair over `E`
relative to a model `B` such that `Φ` is defined at the faces of `(Z, A)`. For `i ≥ 0` let `G_i`,
`N_i` and `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` be as in PairCylStageStepCells.lean, let `(C, ι, d_C)`,
with `d_C = (β, θ, ν)`, be a cylinder stage at `i` (`def:cylinder-stage`), let `α₁ : C → C₁` attach
cells `q_a` along the boundaries of the sources `w_a` of step `i` (`topCells`), and let
`α₂ : C₁ → C'` attach cells `c₂ a` along the pairs `(α₁(w_a), q_a)`, `a ∈ N_i` (`midCells`). This
file is Steps 2 and 4 of the blueprint proof of `lem:cylinder-stage-step`.

The top of the next cylinder stage (`PairCylStage.stepTop`): by `lem:stage-new-cells`, `α₁ ∘ θ`
extends along `j_{i,i+1}` to a morphism of models `Z_{G_{i+1}} → C₁` that sends `z_a` to `q_a`,
since `∂q_a = α₁(∂w_a) = α₁(θ(∂z_a))` (`lem:cylinder-stage-sources` (a)).

A datum for the sub-pair on `G_{i+1}` is built from a morphism `g : C → Y`, a top
`f₁ : Z_{G_{i+1}} → Y` with `f₁ ∘ j_{i,i+1} = g ∘ θ`, and a cell `c a` for each new index `a`
(`PairCylStage.extDatum`): bottom `g ∘ ι ∘ j_{G_{i+1}}`, top `f₁`, component `g(ν_t)` at an index
`t ∉ A` of step less than `i`, and `c a` at a new index. The morphism `g` carries `d_C` to its
restriction to `G_i` (`carries_extDatum`), so it is compatible at the cells `z_t` of the indices of
`G_i` (PairCylStageStepCells.lean) and at the proper faces of the new cells
(PairCylStageStepFaces.lean); it is compatible as soon as each `c a` runs from the conjugate of
`g(ι(z_a))` by its values to `f₁(z_a)` (`isCompatible_extDatum`). The datum of the next cylinder
stage (`PairCylStage.nextDatum`) is the extension of `α₂ ∘ α₁` by the top `α₂ ∘ stepTop` and the
cells `c₂`; the source of `c₂ a` is `α₂(α₁(w_a))`, the conjugate of the bottom by the values
(`lem:cylinder-stage-sources` (b), `map_source`), and its target is `α₂(q_a) = α₂(stepTop(z_a))`.
Hence it is compatible (`isCompatible_nextDatum`).

The attachments are hypotheses, `h₁ : IsAttachment α₁ (topCells) q` and
`h₂ : IsAttachment α₂ (midCells) c₂`; the proof of `lem:cylinder-stage-step` obtains them by
`exists_attachment`. No declaration of this file has a blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. A cylinder datum `d` for a pair
has bottom `d.bot`, top `d.top` and components `d.comp t ht`; `d.map g` is its image under `g` and
`d.Carries d' g` says that `g` carries `d` to `d'` (`def:pair-cylinder-datum`). `value hΘ Φ d` is
the family of the values (`def:pair-values`), and `IsCompatibleAtFaces`, `IsCompatible` are the
compatibility conditions of `def:pair-compatible`. `IsAttachment j K c` (`def:is-attachment`) says
that `j` attaches the cells `c` along `K`, and `h.lift Y g z hz` (`def:attachment-lift`) is the
morphism out of an attachment with base `g` and fillers `z`. From PairStageIncl.lean and
PairStageCells.lean: `stagePairIdx hΘ P i t` is an index `t` of `Z_{G_i}` read in `Z_{G_{i+1}}`,
`stagePairIdxOf hΘ P a h` is an index `a ∈ G_{i+1}` of `Z` read in `Z_{G_{i+1}}`,
`step_eq_of_not_stageSet` says that an index of `G_{i+1}` outside `G_i` is in `N_i`, and
`isAttachment_stagePairIncl` is `lem:stage-new-cells`.-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-! ### The top of the next cylinder stage -/

/-- The top of the next cylinder stage: let `Φ` be consistent and defined at the faces of `(Z, A)`,
`(C, ι, (β, θ, ν))` a cylinder stage at `i`, and `α₁ : C → C₁` a morphism of models that attaches
cells `q_a` along `topCells`. The morphism of models `Z_{G_{i+1}} → C₁` that extends `α₁ ∘ θ` along
`j_{i,i+1}` and sends `z_a` to `q_a` (`lem:stage-new-cells`, `def:attachment-lift`): the boundary of
`q_a` is `α₁(∂w_a) = α₁(θ(∂z_a))` (`bdryOf_source`). -/
noncomputable def PairCylStage.stepTop (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext} {α₁ : (modelCat E.ext).Hom U.model C₁}
    {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
    (h₁ : IsAttachment α₁ U.topCells q) :
    (modelCat E.ext).Hom (stagePair hΘ P (i + 1)).cx.model C₁ :=
  (isAttachment_stagePairIncl hΘ P i).lift C₁ ((modelCat E.ext).comp α₁ U.datum.top)
    (fun a => q a)
    (fun a => Eq.trans (h₁.bdry_cell a)
      (Eq.trans (congrArg (Presheaf.Bdry.map α₁ _) (U.bdryOf_source hΦ h a))
        (Presheaf.Bdry.map_comp α₁ U.datum.top _ ((stageNewCells hΘ P i).bdry a)).symm))

/-- The top of the next cylinder stage extends `α₁ ∘ θ`: `stepTop ∘ j_{i,i+1} = α₁ ∘ θ`. -/
theorem PairCylStage.stepTop_comp (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext} {α₁ : (modelCat E.ext).Hom U.model C₁}
    {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
    (h₁ : IsAttachment α₁ U.topCells q) :
    (modelCat E.ext).comp (U.stepTop hΦ h h₁) (stagePairIncl hΘ P i)
      = (modelCat E.ext).comp α₁ U.datum.top :=
  (isAttachment_stagePairIncl hΘ P i).lift_comp _ _ _ _

/-- The top of the next cylinder stage sends `z_a` to the cell `q_a`, for every `a ∈ N_i`. -/
theorem PairCylStage.stepTop_newStageCell (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext} {α₁ : (modelCat E.ext).Hom U.model C₁}
    {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
    (h₁ : IsAttachment α₁ U.topCells q) (a : PairStepIdx P i) :
    (U.stepTop hΦ h h₁).app _ (newStageCell hΘ P a) = q a :=
  (isAttachment_stagePairIncl hΘ P i).lift_cell _ _ _ _ a

/-! ### Extending a datum over the new indices -/

/-- **The extension of a datum over the cells of step `i`.** For a cylinder stage
`(C, ι, (β, θ, ν))` at `i`, a morphism of models `g : C → Y`, a morphism of models `f₁ : Z_{G_{i+1}} → Y` with
`f₁ ∘ j_{i,i+1} = g ∘ θ` (`hf₁`), and a cell `c a` of `Y` of dimension one more than `z_a` for each
new index `a ∈ N_i`: the cylinder datum for the sub-pair on `G_{i+1}` in `Y` with bottom
`g ∘ ι ∘ j_{G_{i+1}}`, top `f₁`, component `g(ν_t)` at an index `t ∉ A` of step less than `i`, and
component `c a` at the other indices `t ∉ A`, which are the new indices `a ∈ N_i`. The datum of the
next cylinder stage (`nextDatum`) is such an extension. -/
noncomputable def PairCylStage.extDatum (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext}
    (g : (modelCat E.ext).Hom U.model Y)
    (f₁ : (modelCat E.ext).Hom (stagePair hΘ P (i + 1)).cx.model Y)
    (hf₁ : (modelCat E.ext).comp f₁ (stagePairIncl hΘ P i) = (modelCat E.ext).comp g U.datum.top)
    (c : (a : PairStepIdx P i) → Y.val.Cell ((P.cx.pres.cellOf a.val).1 + 1)) :
    PairCylDatum (stagePair hΘ P (i + 1)) Y where
  bot := (modelCat E.ext).comp g ((modelCat E.ext).comp U.incl
    (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1))))
  top := f₁
  comp t ht := if hlt : t.1 < i then g.app _ (U.datum.comp ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht)
    else c ⟨⟨t.1, t.2.val⟩, step_eq_of_not_stageSet P t.2.property
      (PairCylStage.not_stageSet_of_not_lt t ht hlt)⟩
  agree_base := by
    -- The base map `i_{G_{i+1}}` is `j_{i,i+1} ∘ i_{G_i}`; the bottom read along `j_{i,i+1}` is
    -- `g ∘ β`, the top is `g ∘ θ`, and `β ∘ i_{G_i} = θ ∘ i_{G_i}`.
    have hj : (stagePair hΘ P (i + 1)).cx.base
        = (modelCat E.ext).comp (stagePairIncl hΘ P i) (stagePair hΘ P i).cx.base := rfl
    have hb : (modelCat E.ext).comp ((modelCat E.ext).comp g ((modelCat E.ext).comp U.incl
        (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)))))
        (stagePairIncl hΘ P i) = (modelCat E.ext).comp g U.datum.bot := by
      refine Eq.trans ((modelCat E.ext).assoc g _ (stagePairIncl hΘ P i)) ?_
      refine congrArg ((modelCat E.ext).comp g) ?_
      refine Eq.trans ((modelCat E.ext).assoc U.incl _ (stagePairIncl hΘ P i)) ?_
      exact Eq.trans (congrArg ((modelCat E.ext).comp U.incl)
        (subPairIncl_comp_stagePairIncl hΘ P i)) U.bot_eq.symm
    refine Eq.trans (congrArg ((modelCat E.ext).comp _) hj) ?_
    refine Eq.trans ((modelCat E.ext).assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (stagePair hΘ P i).cx.base) hb) ?_
    refine Eq.trans ((modelCat E.ext).assoc _ _ _) ?_
    refine Eq.trans (congrArg ((modelCat E.ext).comp g) U.datum.agree_base) ?_
    refine Eq.trans ((modelCat E.ext).assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (stagePair hΘ P i).cx.base)
      hf₁.symm) ?_
    exact Eq.trans ((modelCat E.ext).assoc _ _ _) (congrArg ((modelCat E.ext).comp f₁) hj.symm)
  agree t ht := by
    -- `t ∈ A` lies in `G_i`; read there it is an index `t'` with `j_{i,i+1}(z_{t'}) = z_t`.
    have hb : U.incl.app _ ((P.subPairIncl (E.isCellular hΘ) (stageSet P i)
        (isClosedSet_stageSet P i)).app _
          ((stagePair hΘ P i).cx.pres.cellOf ⟨t.1, ⟨t.2.val, ⟨true, ht⟩⟩⟩).2)
        = U.datum.bot.app _ ((stagePair hΘ P i).cx.pres.cellOf ⟨t.1, ⟨t.2.val, ⟨true, ht⟩⟩⟩).2 :=
      (PresheafHom.congr_app U.bot_eq _ _).symm
    have ht' := PresheafHom.congr_app hf₁ _
      ((stagePair hΘ P i).cx.pres.cellOf ⟨t.1, ⟨t.2.val, ⟨true, ht⟩⟩⟩).2
    have hagree := U.datum.agree ⟨t.1, ⟨t.2.val, ⟨true, ht⟩⟩⟩ ht
    exact Eq.trans (congrArg (g.app _) (Eq.trans hb hagree)) ht'.symm

variable (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext} (g : (modelCat E.ext).Hom U.model Y)
  (f₁ : (modelCat E.ext).Hom (stagePair hΘ P (i + 1)).cx.model Y)
  (hf₁ : (modelCat E.ext).comp f₁ (stagePairIncl hΘ P i) = (modelCat E.ext).comp g U.datum.top)
  (c : (a : PairStepIdx P i) → Y.val.Cell ((P.cx.pres.cellOf a.val).1 + 1))

/-- The component of `extDatum` at an index `t ∉ A` of step less than `i` is `g(ν_t)`, `t` read as
an index of `Z_{G_i}`. -/
theorem PairCylStage.extDatum_comp_of_lt (t : (stagePair hΘ P (i + 1)).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P (i + 1)).sub t) (hlt : t.1 < i) :
    (U.extDatum g f₁ hf₁ c).comp t ht = g.app _ (U.datum.comp ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht) :=
  dite_eq_left hlt

/-- The component of `extDatum` at an index `t ∉ A` of step not less than `i` is `c a` for the new
index `a ∈ N_i` that `t` is. -/
theorem PairCylStage.extDatum_comp_of_not_lt (t : (stagePair hΘ P (i + 1)).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P (i + 1)).sub t) (hlt : ¬ t.1 < i) :
    (U.extDatum g f₁ hf₁ c).comp t ht
      = c ⟨⟨t.1, t.2.val⟩, step_eq_of_not_stageSet P t.2.property
          (PairCylStage.not_stageSet_of_not_lt t ht hlt)⟩ :=
  dite_eq_right hlt

/-- The component of `extDatum` at `t̄`, the index `t` of `Z_{G_i}` outside `A|_{G_i}` read in
`Z_{G_{i+1}}`, is `g(ν_t)`. -/
theorem PairCylStage.extDatum_comp_stagePairIdx (t : (stagePair hΘ P i).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P i).sub t) :
    (U.extDatum g f₁ hf₁ c).comp (stagePairIdx hΘ P i t) ht = g.app _ (U.datum.comp t ht) :=
  U.extDatum_comp_of_lt g f₁ hf₁ c (stagePairIdx hΘ P i t) ht (PairCylStage.step_lt_of_not_sub t ht)

/-- The component of `extDatum` at a new index `a ∈ N_i`, read as an index of `Z_{G_{i+1}}`, is
`c a`. -/
theorem PairCylStage.extDatum_comp_new (a : PairStepIdx P i) :
    (U.extDatum g f₁ hf₁ c).comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a))
      a.property.right = c a :=
  U.extDatum_comp_of_not_lt g f₁ hf₁ c (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a))
    a.property.right
    (fun hlt => Nat.lt_irrefl i (Eq.subst (motive := fun n => n < i) a.property.left hlt))

/-- The morphism `g` carries `d_C` to the restriction of `extDatum` to `G_i`: the bottom read along
`j_{i,i+1}` is `g ∘ β`, the top is `g ∘ θ` (`hf₁`), and the components at the indices of `G_i`
outside `A` are `g(ν_t)`. -/
theorem PairCylStage.carries_extDatum :
    U.datum.Carries ((U.extDatum g f₁ hf₁ c).stageRestrict hΘ) g := by
  refine ⟨?_, hf₁.symm, fun t ht => (U.extDatum_comp_stagePairIdx g f₁ hf₁ c t ht).symm⟩
  show (modelCat E.ext).comp g U.datum.bot = (modelCat E.ext).comp ((modelCat E.ext).comp g
    ((modelCat E.ext).comp U.incl (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1))
      (isClosedSet_stageSet P (i + 1))))) (stagePairIncl hΘ P i)
  refine Eq.symm (Eq.trans ((modelCat E.ext).assoc g _ (stagePairIncl hΘ P i)) ?_)
  refine congrArg ((modelCat E.ext).comp g) ?_
  refine Eq.trans ((modelCat E.ext).assoc U.incl _ (stagePairIncl hΘ P i)) ?_
  exact Eq.trans (congrArg ((modelCat E.ext).comp U.incl)
    (subPairIncl_comp_stagePairIncl hΘ P i)) U.bot_eq.symm

/-- **The extension is compatible.** Let `Φ` be consistent and defined at the faces of `(Z, A)`,
`(C, ι, d_C)` a cylinder stage at `i`, and `g`, `f₁`, `c` as in `extDatum`, such that for every `a ∈ N_i` the
cell `c a` runs from the conjugate of `g(ι(z_a))` along `z_a` by the values of the extension
(`hsrc`) to `f₁(z_a)` (`htgt`). Then the extension is compatible relative to `Φ`: at the cell `z_t`
of an index `t ∉ A` of step less than `i`, because `d_C` is compatible there and `g` carries `d_C`
to the restriction; at a new index `a`, at the proper faces of `z_a` by
`isCompatibleAt_face_new_of_carries`, and at `z_a`, whose value is `c a`
(`lem:pair-values-unfold` (b)), by `hsrc` and `htgt`. -/
theorem PairCylStage.isCompatible_extDatum (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (hsrc : ∀ a : PairStepIdx P i, Y.val.src (c a)
      = conjByValues hΘ Φ (U.extDatum g f₁ hf₁ c) (Nat.le_refl _) (newStageCell hΘ P a)
          ((U.extDatum g f₁ hf₁ c).bot.app _ (newStageCell hΘ P a)) _ (Nat.le_refl _))
    (htgt : ∀ a : PairStepIdx P i, Y.val.tgt (c a) = f₁.app _ (newStageCell hΘ P a)) :
    IsCompatible hΘ Φ (U.extDatum g f₁ hf₁ c) := by
  intro t ht
  cases Classical.em (t.1 < i) with
  | inl hlt =>
    exact U.isCompatibleAtFaces_stagePairIncl_of_carries _ _ (U.carries_extDatum g f₁ hf₁ c) _
      (U.compatible ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht)
  | inr hlt =>
    let a : PairStepIdx P i := ⟨⟨t.1, t.2.val⟩,
      step_eq_of_not_stageSet P t.2.property (PairCylStage.not_stageSet_of_not_lt t ht hlt)⟩
    refine ⟨fun hz => ?_, fun k hk ε hy => U.isCompatibleAt_face_new_of_carries hΦ h _ _
      (U.carries_extDatum g f₁ hf₁ c) a hk ε hy⟩
    -- The value at `z_a` is `c a`.
    have hv : value hΘ Φ (U.extDatum g f₁ hf₁ c) (newStageCell hΘ P a) = some (c a) :=
      Eq.trans (value_cellOf hΘ Φ _ (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a))
        a.property.right) (congrArg some (U.extDatum_comp_new g f₁ hf₁ c a))
    have hget : (value hΘ Φ (U.extDatum g f₁ hf₁ c) (newStageCell hΘ P a)).getD
        (O.identity Y ((U.extDatum g f₁ hf₁ c).bot.app _ (newStageCell hΘ P a))) = c a :=
      congrArg (fun t => Option.getD t _) hv
    refine ⟨c a, hv, ?_, ?_⟩
    · exact Eq.trans (congrArg Y.val.src hget) (hsrc a)
    · exact Eq.trans (congrArg Y.val.tgt hget) (htgt a)

/-! ### The datum of the next cylinder stage -/

/-- The datum of the next cylinder stage: let `Φ` be consistent and defined at the faces of
`(Z, A)`, `(C, ι, (β, θ, ν))` a cylinder stage at `i`, `α₁ : C → C₁` a morphism of models that
attaches cells `q_a` along `topCells`, `α₂ : C₁ → C'` a morphism of models, and `c₂ a` a cell of `C'`
of dimension one more than `z_a` for each `a ∈ N_i`: the extension (`extDatum`) of `α₂ ∘ α₁` by the
top `α₂ ∘ stepTop` and the cells `c₂`. In the construction, `α₂` attaches the cells `c₂` along
`midCells`; the datum is defined without that hypothesis. -/
noncomputable def PairCylStage.nextDatum (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext} {α₁ : (modelCat E.ext).Hom U.model C₁}
    {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
    (h₁ : IsAttachment α₁ U.topCells q) {C' : Mod E.ext} (α₂ : (modelCat E.ext).Hom C₁ C')
    (c₂ : (a : PairStepIdx P i) → C'.val.Cell ((P.cx.pres.cellOf a.val).1 + 1)) :
    PairCylDatum (stagePair hΘ P (i + 1)) C' :=
  U.extDatum ((modelCat E.ext).comp α₂ α₁) ((modelCat E.ext).comp α₂ (U.stepTop hΦ h h₁))
    (Eq.trans ((modelCat E.ext).assoc α₂ _ _)
      (congrArg ((modelCat E.ext).comp α₂) (U.stepTop_comp hΦ h h₁)))
    c₂

variable (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P) {C₁ : Mod E.ext}
  {α₁ : (modelCat E.ext).Hom U.model C₁}
  {q : (a : U.topCells.Index) → C₁.val.Cell (U.topCells.dim a)}
  (h₁ : IsAttachment α₁ U.topCells q) {C' : Mod E.ext} (α₂ : (modelCat E.ext).Hom C₁ C')
  (c₂ : (a : PairStepIdx P i) → C'.val.Cell ((P.cx.pres.cellOf a.val).1 + 1))

/-- The component of `nextDatum` at an index `t ∉ A` of step less than `i` is `α₂(α₁(ν_t))`. -/
theorem PairCylStage.nextDatum_comp_of_lt (t : (stagePair hΘ P (i + 1)).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P (i + 1)).sub t) (hlt : t.1 < i) :
    (U.nextDatum hΦ h h₁ α₂ c₂).comp t ht
      = α₂.app _ (α₁.app _ (U.datum.comp ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht)) :=
  U.extDatum_comp_of_lt _ _ _ c₂ t ht hlt

/-- The component of `nextDatum` at an index `t ∉ A` of step not less than `i` is `c₂ a`. -/
theorem PairCylStage.nextDatum_comp_of_not_lt (t : (stagePair hΘ P (i + 1)).cx.pres.Idx)
    (ht : ¬ (stagePair hΘ P (i + 1)).sub t) (hlt : ¬ t.1 < i) :
    (U.nextDatum hΦ h h₁ α₂ c₂).comp t ht
      = c₂ ⟨⟨t.1, t.2.val⟩, step_eq_of_not_stageSet P t.2.property
          (PairCylStage.not_stageSet_of_not_lt t ht hlt)⟩ :=
  U.extDatum_comp_of_not_lt _ _ _ c₂ t ht hlt

/-- The component of `nextDatum` at a new index `a ∈ N_i` is `c₂ a`. -/
theorem PairCylStage.nextDatum_comp_new (a : PairStepIdx P i) :
    (U.nextDatum hΦ h h₁ α₂ c₂).comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a))
      a.property.right = c₂ a :=
  U.extDatum_comp_new _ _ _ c₂ a

/-- The morphism `α₂ ∘ α₁` carries `d_C` to the restriction of `nextDatum` to `G_i`. -/
theorem PairCylStage.carries_nextDatum :
    U.datum.Carries ((U.nextDatum hΦ h h₁ α₂ c₂).stageRestrict hΘ) ((modelCat E.ext).comp α₂ α₁) :=
  U.carries_extDatum _ _ _ c₂

/-! ### Compatibility of the datum of the next cylinder stage -/

/-- Let `Φ` be consistent and defined at the faces of `(Z, A)`, `(C, ι, d_C)` a cylinder stage at
`i`, `α₁ : C → C₁` a morphism of models that attaches cells `q_a` along `topCells`, and
`α₂ : C₁ → C'` one that attaches the cells `c₂` along `midCells`. Then the datum `nextDatum` of the
next cylinder stage is compatible relative to `Φ` (`isCompatible_extDatum`): the source of `c₂ a` is
`α₂(α₁(w_a))`, the conjugate of the bottom at `z_a` by the values of `nextDatum` (`map_source`),
and its target is `α₂(q_a) = α₂(stepTop(z_a))`, by the boundary of the attached cell. -/
theorem PairCylStage.isCompatible_nextDatum
    {c₂' : (s : (U.midCells h₁).Index) → C'.val.Cell ((U.midCells h₁).dim s)}
    {α₂' : (modelCat E.ext).Hom C₁ C'} (h₂ : IsAttachment α₂' (U.midCells h₁) c₂') :
    IsCompatible hΘ Φ (U.nextDatum hΦ h h₁ α₂' c₂') :=
  U.isCompatible_extDatum _ _ _ c₂' hΦ h
    (fun a => Eq.trans (congrArg Presheaf.PairOf.src (h₂.bdry_cell a))
      (U.map_source hΦ h ((modelCat E.ext).comp α₂' α₁) (U.nextDatum hΦ h h₁ α₂' c₂') rfl
        (U.carries_nextDatum hΦ h h₁ α₂' c₂') a))
    (fun a => Eq.trans (congrArg Presheaf.PairOf.tgt (h₂.bdry_cell a))
      (congrArg (α₂'.app _) (U.stepTop_newStageCell hΦ h h₁ a).symm))

end HomotopyHypothesis.Globular.FillerSet
