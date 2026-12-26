import HomotopyHypothesis.RelativeCylinder.PairCylStageStep
import HomotopyHypothesis.Models.Main

/-!
# One step of the construction of cylinders of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a consistent filler set on `E` for `O`, and `(Z, A)` a pair over `E`
relative to a model `B` such that `Φ` is defined at the faces of `(Z, A)`. For `i ≥ 0` let `G_i`,
`N_i` and `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` be as in PairCylStageStepCells.lean, and let
`(C, ι, d_C)` be a cylinder stage at `i` (`def:cylinder-stage`). This file proves blueprint
`lem:cylinder-stage-step` (`PairCylStage.exists_next`): there are a cylinder stage at `i + 1` and a
step from `(C, ι, d_C)` to it (`def:cylinder-stage-step`). These are Steps 3 and 5 of the blueprint
proof; Steps 2 and 4 are in PairCylStageStep.lean.

Let `α₁ : C → C₁` attach cells `q_a` along the boundaries of the sources `w_a` of step `i` and
`α₂ : C₁ → C₂` cells `c₂ a` along the pairs `(α₁(w_a), q_a)`, let `ι' = α₂ ∘ α₁ ∘ ι`, and let `d'` be
the datum `nextDatum` of the next cylinder stage, with bottom `ι' ∘ j_{G_{i+1}}`. The universal
property (`universal_nextDatum`): let `f₀ : Z → Y` and let `d` be a compatible datum for the
sub-pair on `G_{i+1}` in a model `Y` with bottom `f₀ ∘ j_{G_{i+1}}`. The restriction `d|_{G_i}` is
compatible with bottom `f₀ ∘ j_{G_i}`, so exactly one `g₀ : C → Y` satisfies `g₀ ∘ ι = f₀` and
carries `d_C` to it; `g₀` extends to `g₁ : C₁ → Y` sending `q_a` to `d.top(z_a)`; and `g₁` extends
to `g₂ : C₂ → Y` sending `c₂ a` to the component of `d` at `a`, whose source is the conjugate of
`d.bot(z_a)` by the values of `d`, that is, `g₀(w_a)` (`map_source`), because `d` is compatible at
`z_a`. Each extension is unique by the uniqueness clause of the attachment, and every morphism `g'`
with `g' ∘ ι' = f₀` carrying `d'` to `d` restricts to these. Hence `C₂` with `ι'` and `d'` is a
cylinder stage at `i + 1` (`PairCylStage.nextStage`), and `(α₁, α₂)` is a step to it.

The two attachments enter only through their universal properties: they are obtained only in the
proof of `exists_next`, by `exists_attachment` (`thm:attachment-exists`), and every other
declaration takes them as hypotheses. The declarations other than `PairCylStage.exists_next` have
no blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. `IsAttachment j K c`
(`def:is-attachment`) says that `j` attaches the cells `c` along the cell data `K`; its field
`universal` gives, for a morphism of the base and fillers of the images of the boundary data,
exactly one extension. From PairCylStage.lean and PairCylStageStepDef.lean: `PairCylStage hΘ Φ P i`
is a cylinder stage at `i`, `U.topCells` and `U.midCells h₁` the cell data of the two attachments of
a step, and `U.Step U'` the type of steps from `U` to a cylinder stage `U'` at `i + 1`.-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

/-! ### The universal property of the next cylinder stage -/

/-- The universal property of the next cylinder stage. Let `Φ` be consistent and defined at the faces
of `(Z, A)`, `(C, ι, d_C)` a cylinder stage at `i`, `α₁ : C → C₁` a morphism of models that attaches
cells `q_a` along `topCells`, and `α₂ : C₁ → C₂` one that attaches the cells `c₂` along `midCells`.
Then for every model `Y`, every morphism of models `f₀ : Z → Y` and every cylinder datum `d` for the
sub-pair on `G_{i+1}` in `Y` with bottom `f₀ ∘ j_{G_{i+1}}` that is compatible relative to `Φ`,
exactly one morphism of models `g : C₂ → Y` satisfies `g ∘ α₂ ∘ α₁ ∘ ι = f₀` and carries
`nextDatum` to `d`. -/
theorem PairCylStage.universal_nextDatum (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext}
    {α₁ : (modelCat E.ext).Hom U.model C₁}
    {q : (s : U.topCells.Index) → C₁.val.Cell (U.topCells.dim s)}
    (h₁ : IsAttachment α₁ U.topCells q) {C₂ : Mod E.ext} {α₂ : (modelCat E.ext).Hom C₁ C₂}
    {c₂ : (s : (U.midCells h₁).Index) → C₂.val.Cell ((U.midCells h₁).dim s)}
    (h₂ : IsAttachment α₂ (U.midCells h₁) c₂) :
    ∀ (Y : Mod E.ext) (f₀ : (modelCat E.ext).Hom P.cx.model Y)
      (d : PairCylDatum (stagePair hΘ P (i + 1)) Y),
      d.bot = (modelCat E.ext).comp f₀
        (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1))) →
      IsCompatible hΘ Φ d →
      ∃ g : (modelCat E.ext).Hom C₂ Y,
        ((modelCat E.ext).comp g ((modelCat E.ext).comp α₂ ((modelCat E.ext).comp α₁ U.incl)) = f₀ ∧
          (U.nextDatum hΦ h h₁ α₂ c₂).Carries d g) ∧
        ∀ g' : (modelCat E.ext).Hom C₂ Y,
          ((modelCat E.ext).comp g' ((modelCat E.ext).comp α₂ ((modelCat E.ext).comp α₁ U.incl))
            = f₀ ∧ (U.nextDatum hΦ h h₁ α₂ c₂).Carries d g') → g' = g := by
  intro Y f₀ d hbot hd
  -- Step 1: exactly one `g₀ : C → Y` with `g₀ ∘ ι = f₀` carries `d_C` to `d|_{G_i}`, which is
  -- compatible (`cor:stage-restriction` (c)) and has the bottom `f₀ ∘ j_{G_i}`.
  have hbot₀ : (d.stageRestrict hΘ).bot = (modelCat E.ext).comp f₀
      (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) := by
    show (modelCat E.ext).comp d.bot (stagePairIncl hΘ P i) = _
    rw [hbot]
    exact Eq.trans ((modelCat E.ext).assoc f₀ _ (stagePairIncl hΘ P i))
      (congrArg ((modelCat E.ext).comp f₀) (subPairIncl_comp_stagePairIncl hΘ P i))
  refine Exists.elim (U.universal Y f₀ (d.stageRestrict hΘ) hbot₀
    (isCompatible_stageRestrict hΘ Φ d hd)) (fun g₀ hg₀ => ?_)
  -- Step 2: exactly one `g₁ : C₁ → Y` extends `g₀` and sends `q_a` to `d.top(z_a)`, whose boundary
  -- is `g₀(θ(∂z_a)) = g₀(∂w_a)` (`lem:cylinder-stage-sources` (a)).
  have hz₁ : ∀ a : U.topCells.Index,
      Y.val.bdryOf (U.topCells.dim a) (d.top.app _ (newStageCell hΘ P a))
        = Presheaf.Bdry.map g₀ _ (U.topCells.bdry a) := by
    intro a
    refine Eq.trans (Presheaf.bdryOf_map d.top _ (newStageCell hΘ P a)).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map d.top _)
      ((isAttachment_stagePairIncl hΘ P i).bdry_cell a)) ?_
    refine Eq.trans (Presheaf.Bdry.map_comp d.top (stagePairIncl hΘ P i) _ _).symm ?_
    refine Eq.trans
      (congrArg (fun t => Presheaf.Bdry.map t _ ((stageNewCells hΘ P i).bdry a)) hg₀.1.2.2.1.symm) ?_
    exact Eq.trans (Presheaf.Bdry.map_comp g₀ U.datum.top _ _)
      (congrArg (Presheaf.Bdry.map g₀ _) (U.bdryOf_source hΦ h a).symm)
  refine Exists.elim (h₁.universal Y g₀ (fun a => d.top.app _ (newStageCell hΘ P a)) hz₁)
    (fun g₁ hg₁ => ?_)
  -- Step 3: `g₁ ∘ α₁ ∘ ι ∘ j_{G_{i+1}} = d.bot` and `g₁ ∘ stepTop = d.top`
  -- (`lem:attachment-hom-ext` for `j_{i,i+1}`).
  have hb₀ : d.bot = (modelCat E.ext).comp g₀ ((modelCat E.ext).comp U.incl
      (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)))) :=
    Eq.trans hbot (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t _) hg₀.1.1.symm)
      ((modelCat E.ext).assoc g₀ U.incl _))
  have hA : (modelCat E.ext).comp g₁ ((modelCat E.ext).comp α₁ ((modelCat E.ext).comp U.incl
      (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)))))
      = d.bot :=
    Eq.trans ((modelCat E.ext).assoc g₁ α₁ _).symm
      (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t _) hg₁.1.1) hb₀.symm)
  have hB : (modelCat E.ext).comp g₁ (U.stepTop hΦ h h₁) = d.top :=
    (isAttachment_stagePairIncl hΘ P i).hom_ext _ _
      (Eq.trans (congrArg ((modelCat E.ext).comp g₁) (U.stepTop_comp hΦ h h₁))
        (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t U.datum.top) hg₁.1.1) hg₀.1.2.2.1))
      (fun a => Eq.trans (congrArg (g₁.app _) (U.stepTop_newStageCell hΦ h h₁ a)) (hg₁.1.2 a))
  -- Step 4: the component of `d` at `a ∈ N_i` runs from `g₁(α₁(w_a)) = g₀(w_a)` to
  -- `g₁(stepTop(z_a))`: `d` is compatible at `z_a` (`PairCylDatum.src_tgt_comp_new`), and `g₀(w_a)`
  -- is the conjugate of `d.bot(z_a)` by the values of `d` (`lem:cylinder-stage-sources` (b)).
  have hz₂ : ∀ a : PairStepIdx P i, Y.val.bdryOf ((U.midCells h₁).dim a)
      (d.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
      = Presheaf.Bdry.map g₁ ((U.midCells h₁).dim a) ((U.midCells h₁).bdry a) := by
    intro a
    have hc := PairCylDatum.src_tgt_comp_new d hd a
    have hsrc : Y.val.src
        (d.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
        = g₁.app _ (α₁.app _ (U.source a)) :=
      Eq.trans hc.1 (Eq.trans (U.map_source hΦ h g₀ d hb₀ hg₀.1.2 a).symm
        (PresheafHom.congr_app hg₁.1.1 _ (U.source a)).symm)
    have htgt : Y.val.tgt
        (d.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)
        = g₁.app _ (q a) :=
      Eq.trans hc.2 (Eq.trans (PresheafHom.congr_app hB _ (newStageCell hΘ P a)).symm
        (congrArg (g₁.app _) (U.stepTop_newStageCell hΦ h h₁ a)))
    exact Presheaf.PairOf.ext hsrc htgt
  -- Step 5: exactly one `g₂ : C₂ → Y` extends `g₁` and sends the middle cell of `a` to `d_a`.
  refine Exists.elim (h₂.universal Y g₁ (fun (a : PairStepIdx P i) =>
      d.comp (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right) hz₂)
    (fun g₂ hg₂ => ⟨g₂, ⟨?_, ?_, ?_, ?_⟩, ?_⟩)
  · -- `g₂ ∘ α₂ ∘ α₁ ∘ ι = g₁ ∘ α₁ ∘ ι = g₀ ∘ ι = f₀`.
    exact Eq.trans ((modelCat E.ext).assoc g₂ α₂ _).symm
      (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t _) hg₂.1.1)
        (Eq.trans ((modelCat E.ext).assoc g₁ α₁ _).symm
          (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t _) hg₁.1.1) hg₀.1.1)))
  · exact Eq.trans (congrArg (fun t => (modelCat E.ext).comp t ((modelCat E.ext).comp α₁
      ((modelCat E.ext).comp U.incl (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1))
        (isClosedSet_stageSet P (i + 1)))))) hg₂.1.1) hA
  · exact Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (U.stepTop hΦ h h₁)) hg₂.1.1) hB
  · intro t ht
    cases Classical.em (t.1 < i) with
    | inl hlt =>
      -- An index of `G_i`: `g₂(α₂(α₁(ν_t))) = g₀(ν_t) = d_t`.
      refine Eq.trans (congrArg (g₂.app _) (U.nextDatum_comp_of_lt hΦ h h₁ α₂ c₂ t ht hlt)) ?_
      refine Eq.trans (PresheafHom.congr_app hg₂.1.1 _
        (α₁.app _ (U.datum.comp ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht))) ?_
      refine Eq.trans (PresheafHom.congr_app hg₁.1.1 _
        (U.datum.comp ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht)) ?_
      exact hg₀.1.2.2.2 ⟨t.1, ⟨t.2.val, ⟨false, hlt⟩⟩⟩ ht
    | inr hlt =>
      -- A new index: `g₂` sends its middle cell to `d_t`.
      exact Eq.trans (congrArg (g₂.app _) (U.nextDatum_comp_of_not_lt hΦ h h₁ α₂ c₂ t ht hlt))
        (hg₂.1.2 (⟨⟨t.1, t.2.val⟩, step_eq_of_not_stageSet P t.2.property
          (PairCylStage.not_stageSet_of_not_lt t ht hlt)⟩ : PairStepIdx P i))
  · -- Step 6: a morphism `g'` with `g' ∘ ι' = f₀` carrying `nextDatum` to `d` restricts to `g₀` on
    -- `C`, hence to `g₁` on `C₁`, hence is `g₂`.
    intro g' hg'
    have hres : ((U.nextDatum hΦ h h₁ α₂ c₂).stageRestrict hΘ).Carries (d.stageRestrict hΘ) g' :=
      (PairCylDatum.carries_iff_eq_map _ _ _).mpr (Eq.trans (stageRestrict_map hΘ _ g')
        (congrArg (fun e => e.stageRestrict hΘ) ((PairCylDatum.carries_iff_eq_map _ _ _).mp hg'.2)))
    have h₀' : (modelCat E.ext).comp ((modelCat E.ext).comp g' α₂) α₁ = g₀ := by
      refine hg₀.2 _ ⟨?_, (U.carries_nextDatum hΦ h h₁ α₂ c₂).comp hres⟩
      exact Eq.trans ((modelCat E.ext).assoc _ α₁ U.incl)
        (Eq.trans ((modelCat E.ext).assoc g' α₂ _) hg'.1)
    have h₁' : (modelCat E.ext).comp g' α₂ = g₁ := by
      refine hg₁.2 _ ⟨h₀', fun a => ?_⟩
      exact Eq.trans
        (congrArg (fun x => g'.app _ (α₂.app _ x)) (U.stepTop_newStageCell hΦ h h₁ a).symm)
        (PresheafHom.congr_app hg'.2.2.1 _ (newStageCell hΘ P a))
    refine hg₂.2 g' ⟨h₁', fun a => ?_⟩
    exact Eq.trans (congrArg (g'.app _) (U.nextDatum_comp_new hΦ h h₁ α₂ c₂ a).symm)
      (hg'.2.2.2 (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right)

/-- The next cylinder stage: let `Φ` be consistent and defined at the faces of `(Z, A)`, `(C, ι, d_C)`
a cylinder stage at `i`, `α₁ : C → C₁` a morphism of models that attaches cells `q_a` along
`topCells`, and `α₂ : C₁ → C₂` one that attaches the cells `c₂` along `midCells`. The model `C₂` with
`ι' = α₂ ∘ α₁ ∘ ι` and the datum `nextDatum`, whose bottom is `ι' ∘ j_{G_{i+1}}`, is a cylinder stage
at `i + 1` (`isCompatible_nextDatum`, `universal_nextDatum`). -/
noncomputable def PairCylStage.nextStage (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {C₁ : Mod E.ext}
    {α₁ : (modelCat E.ext).Hom U.model C₁}
    {q : (s : U.topCells.Index) → C₁.val.Cell (U.topCells.dim s)}
    (h₁ : IsAttachment α₁ U.topCells q) {C₂ : Mod E.ext} {α₂ : (modelCat E.ext).Hom C₁ C₂}
    {c₂ : (s : (U.midCells h₁).Index) → C₂.val.Cell ((U.midCells h₁).dim s)}
    (h₂ : IsAttachment α₂ (U.midCells h₁) c₂) : PairCylStage hΘ Φ P (i + 1) where
  model := C₂
  incl := (modelCat E.ext).comp α₂ ((modelCat E.ext).comp α₁ U.incl)
  datum := U.nextDatum hΦ h h₁ α₂ c₂
  bot_eq := Eq.trans (congrArg ((modelCat E.ext).comp α₂) ((modelCat E.ext).assoc α₁ U.incl _).symm)
    ((modelCat E.ext).assoc α₂ _ _).symm
  compatible := U.isCompatible_nextDatum hΦ h h₁ h₂
  universal := U.universal_nextDatum hΦ h h₁ h₂

/-! ### One step of the construction -/

/-- **One step of the construction** (blueprint `lem:cylinder-stage-step`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B` such that `Φ` is defined at the faces of `(Z, A)`. Let `i ≥ 0` and let `(C, ι, d_C)` be a
cylinder stage at `i`. Then there are a cylinder stage `(C', ι', d')` at `i + 1` and a step from
`(C, ι, d_C)` to it (`def:cylinder-stage-step`): morphisms of models `α₁ : C → C₁` attaching cells
`q_a` along the boundaries of the sources `w_a` of step `i`, and `α₂ : C₁ → C'` attaching the
components of `d'` at the new indices along the pairs `(α₁(w_a), q_a)`, with `α₂ ∘ α₁ ∘ ι = ι'` and
`α₂ ∘ α₁` carrying `d_C` to `d'|_{G_i}`. -/
theorem PairCylStage.exists_next (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) :
    ∃ U' : PairCylStage hΘ Φ P (i + 1), Nonempty (U.Step U') := by
  -- Attach the top cells along the boundaries of the sources (`thm:attachment-exists`).
  refine Exists.elim (exists_attachment U.model U.topCells) (fun C₁ hC₁ => ?_)
  refine Exists.elim hC₁ (fun α₁ hα₁ => Exists.elim hα₁ (fun q h₁ => ?_))
  -- Attach the middle cells along the pairs `(α₁(w_a), q_a)`.
  refine Exists.elim (exists_attachment C₁ (U.midCells h₁)) (fun C₂ hC₂ => ?_)
  refine Exists.elim hC₂ (fun α₂ hα₂ => Exists.elim hα₂ (fun c₂ h₂ => ?_))
  -- The attached middle cells are the components of the next datum at the new indices.
  have hc : (fun a : PairStepIdx P i => (U.nextDatum hΦ h h₁ α₂ c₂).comp
      (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a)) a.property.right) = c₂ :=
    funext (fun a => U.nextDatum_comp_new hΦ h h₁ α₂ c₂ a)
  exact ⟨U.nextStage hΦ h h₁ h₂, ⟨{
    mid := C₁
    first := α₁
    topCell := q
    first_attaches := h₁
    second := α₂
    second_attaches := Eq.subst (motive := fun c => IsAttachment α₂ (U.midCells h₁) c) hc.symm h₂
    incl_comp := (modelCat E.ext).assoc α₂ α₁ U.incl
    carries := U.carries_nextDatum hΦ h h₁ α₂ c₂ }⟩⟩

end HomotopyHypothesis.Globular.FillerSet
