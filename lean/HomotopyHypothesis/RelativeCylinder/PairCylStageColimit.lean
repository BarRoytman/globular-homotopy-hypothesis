import HomotopyHypothesis.RelativeCylinder.PairCylStageStepDef

/-!
# The datum on the colimit of a chain of cylinder stages

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, `B` a model of `E` and `(Z, A)` a pair over
`E` relative to `B`, with base map `i_Z : B → Z`. For `i ≥ 0` let `G_i = A ∪ {a : step(a) < i}`, let
`j_{G_i} : Z_{G_i} → Z` be the inclusion of the sub-pair on `G_i`, `i_{G_i} : B → Z_{G_i}` its base
map, and `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` the inclusion of consecutive stages. Let a chain of
cylinder stages be given (`PairCylStageChain`, `def:cylinder-stage-chain`): cylinder stages
`(C_i, ι_i, d_i)`, `d_i = (ι_i ∘ j_{G_i}, θ_i, ν^i)`, steps with morphisms `m_i : C_i → C_{i+1}`
(each with `m_i ∘ ι_i = ι_{i+1}` and carrying `d_i` to `d_{i+1}|_{G_i}`), and a presentation of
`ι_0 ∘ i_Z : B → C_0`. This file formalizes the chain of models of a chain of cylinder stages
(`def:cylinder-stage-chain`), the datum on the vertex of a cocone under it
(`def:cylinder-stage-colimit-datum`), and parts (a) and (b) of `lem:cylinder-stage-colimit-universal`;
part (c) is in PairCylStageColimitUniv.lean, and `lem:cylinder-of-stages` is in
PairCylStageColimitPres.lean.

The chain. The chain `B → C_0 → C_1 → ⋯` (`PairCylStageChain.chain`) has the step
`ι_0 ∘ i_Z` at `0` and the step `m_i` at `i + 1`, so that the leg at `B` is the morphism that a
presentation of the cylinder presents. Let morphisms `λ_B : B → C_ω` and `λ_i : C_i → C_ω` satisfy
the cocone equations of this chain (in Lean, `leg 0` and `leg (i + 1)`, with the hypothesis `hleg`).

The datum. The bottom is `β = λ_0 ∘ ι_0` (`PairCylStageChain.colimBot`); since
`λ_i ∘ ι_i = λ_0 ∘ ι_0` for every `i` (`leg_comp_incl`), `β ∘ j_{G_i} = λ_i ∘ β_i`
(`colimBot_comp`). The morphisms `λ_i ∘ θ_i : Z_{G_i} → C_ω` form a cocone under the chain of the
`j_{i,i+1}` (`PairCylStageChain.leg_comp_stage_step`), and `Z` is its colimit
(`lem:pair-stage-union`), so there is a morphism `θ : Z → C_ω` with `θ ∘ j_{G_i} = λ_i ∘ θ_i` for
every `i` (`colimTop`, `colimTop_comp`). The component at `a ∉ A` is
`ν_a = λ_{step(a)+1}(ν^{step(a)+1}_a)`. These make a cylinder datum `D = (β, θ, ν)` for `(Z, A)` in
`C_ω` (`PairCylStageChain.colimDatum`): the equation `β ∘ i_Z = θ ∘ i_Z` (`colimBot_comp_base_eq`)
holds because `i_Z = j_{G_0} ∘ i_{G_0}` (`comp_base_eq_comp_stage_zero`) and
`β_0 ∘ i_{G_0} = θ_0 ∘ i_{G_0}`. The leg at `B` is `β ∘ i_Z` (`PairCylStageChain.leg_zero_eq`),
condition (o) of `def:pair-cylinder`. The component of `d_n` at `a` is carried to `ν_a` for every
`n > step(a)` (`PairCylStageChain.leg_comp`), so `D|_{G_i} = (λ_i)_* d_i` for every `i`
(`PairCylStageChain.restrict_colimDatum`). Hence `D` is compatible relative to `Φ`
(`PairCylStageChain.isCompatible_colimDatum`): its compatibility at `a ∉ A` is that of
`D|_{G_{step(a)+1}}` (`lem:pair-datum-restrict` (c)), which is the image of the compatible datum
`d_{step(a)+1}` (`cor:compatible-image`).

The colimit enters only through its universal property: every declaration here is stated for an
arbitrary cocone under the chain, and the proof of the lemma obtains a colimit cocone by
`thm:model-chain-objectwise` (1). No declaration of this file has a blueprint node of its own. The
vertex of the cocone is written `Cω` in Lean.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. A chain `c` starting at `X`
(`ChainFrom`, `def:chain`) has objects `c.obj n`, with `c.obj 0 = X`, and steps
`c.step n : c.obj n → c.obj (n + 1)`. A pair over `E` relative to `B` (`ComplexPair E.ext B`,
`def:complex-pair`) is a complex `Z` relative to `B` (`P.cx`, with base map `P.cx.base` and
presentation `P.cx.pres`) with a closed set `A` of indices (`P.sub`). A cylinder datum
`d : PairCylDatum P Y` (`def:pair-cylinder-datum`) has bottom `d.bot`, top `d.top`, components
`d.comp a ha` and the equations `d.agree_base` (on the base) and `d.agree` (at the indices of `A`);
`d.map g` is its image `g_* d`, `d.Carries d' g` says that `g` carries `d` to `d'`, and
`d.restrict hE G hG` is the restriction `d|_G` to the sub-pair on `G` (`def:sub-pair`), whose
inclusion is `P.subPairIncl hE G hG`. From PairCylinderStages.lean, PairStageIncl.lean and
PairCylStage.lean: `stageSet P i` is `G_i`, `stagePair hΘ P i` the sub-pair on `G_i`,
`stagePairIncl hΘ P i` the inclusion `j_{i,i+1}`, `stagePairIdxOf hΘ P a h` an index `a ∈ G_i` read
as an index of `Z_{G_i}`, and `PairCylStageChain` a chain of cylinder stages with fields `stage`, `base`,
`base_attaches` and `step`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B}

/-! ### The chain of the cylinder stages -/

/-- The base map of `Z` factors through the first stage: for a pair `(Z, A)` relative to `B` with
base map `i_Z : B → Z`, `i_Z = j_{G_0} ∘ i_{G_0}`, where `i_{G_0} : B → Z_{G_0}` is the base map of
the sub-pair on `G_0` (`def:sub-pair`); so `F ∘ i_Z = (F ∘ j_{G_0}) ∘ i_{G_0}` for every morphism of
models `F : Z → Y`. No blueprint node of its own. -/
theorem comp_base_eq_comp_stage_zero (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) {Y : Mod E.ext}
    (F : (modelCat E.ext).Hom P.cx.model Y) :
    (modelCat E.ext).comp F P.cx.base
      = (modelCat E.ext).comp ((modelCat E.ext).comp F
          (P.subPairIncl (E.isCellular hΘ) (stageSet P 0) (isClosedSet_stageSet P 0)))
        (stagePair hΘ P 0).cx.base :=
  Eq.trans (congrArg ((modelCat E.ext).comp F)
      (P.subPairIncl_comp_base (E.isCellular hΘ) (stageSet P 0) (isClosedSet_stageSet P 0)).symm)
    ((modelCat E.ext).assoc _ _ _).symm

/-- **The chain of the cylinder stages** (blueprint `def:cylinder-stage-chain`): for a chain of cylinder stages `(C_i, ι_i, d_i, m_i)` of a pair `(Z, A)`
relative to `B`, the chain `B → C_0 → C_1 → ⋯` of models starting at `B`, whose step `0` is
`ι_0 ∘ i_Z : B → C_0` and whose step `i + 1` is `m_i : C_i → C_{i+1}`. -/
noncomputable def PairCylStageChain.chain (Ch : PairCylStageChain hΘ Φ P) :
    ChainFrom (modelCat E.ext) B where
  next n := (Ch.stage n).model
  step n := match n with
    | 0 => (modelCat E.ext).comp (Ch.stage 0).incl P.cx.base
    | k + 1 => (Ch.step k).mor

variable (Ch : PairCylStageChain hΘ Φ P) {Cω : Mod E.ext}
  {leg : (n : Nat) → (modelCat E.ext).Hom (Ch.chain.obj n) Cω}

/-- The cocone equations of the chain at the steps `m_i`: for a chain of cylinder stages `(C_i, d_i, m_i)`
and morphisms `λ_B = leg 0 : B → C_ω` and `λ_i = leg (i + 1) : C_i → C_ω` satisfying the cocone
equations of the chain, `λ_{i+1} ∘ m_i = λ_i` for every `i ≥ 0`. -/
theorem PairCylStageChain.leg_mor
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) (i : Nat) :
    (modelCat E.ext).comp (leg (i + 1 + 1)) (Ch.step i).mor = leg (i + 1) :=
  hleg (i + 1)

/-- Morphisms on the cylinder stages compatible with the steps `m_i` give a cocone under the chain of the
inclusions of consecutive stages. For a chain of cylinder stages `(C_i, d_i, m_i)` of `(Z, A)`, morphisms
`λ_i : C_i → C_ω` satisfying the cocone equations of the chain, and morphisms of models
`f_i : Z_{G_i} → C_i` with `m_i ∘ f_i = f_{i+1} ∘ j_{i,i+1}` for every `i`, the morphisms
`λ_i ∘ f_i : Z_{G_i} → C_ω` satisfy `(λ_{i+1} ∘ f_{i+1}) ∘ j_{i,i+1} = λ_i ∘ f_i`. It applies to the
bottoms `β_i` and to the tops `θ_i`, by the carrying equations of the steps `m_i`. -/
theorem PairCylStageChain.leg_comp_stage_step
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n)
    (f : (i : Nat) → (modelCat E.ext).Hom (stagePair hΘ P i).cx.model (Ch.stage i).model)
    (hf : ∀ i : Nat, (modelCat E.ext).comp (Ch.step i).mor (f i)
      = (modelCat E.ext).comp (f (i + 1)) (stagePairIncl hΘ P i)) (i : Nat) :
    (modelCat E.ext).comp ((modelCat E.ext).comp (leg (i + 1 + 1)) (f (i + 1)))
        (stagePairIncl hΘ P i)
      = (modelCat E.ext).comp (leg (i + 1)) (f i) := by
  have h₁ : (modelCat E.ext).comp ((modelCat E.ext).comp (leg (i + 1 + 1)) (f (i + 1)))
        (stagePairIncl hΘ P i)
      = (modelCat E.ext).comp (leg (i + 1 + 1))
          ((modelCat E.ext).comp (f (i + 1)) (stagePairIncl hΘ P i)) :=
    (modelCat E.ext).assoc _ _ _
  have h₂ : (modelCat E.ext).comp (leg (i + 1 + 1))
        ((modelCat E.ext).comp (f (i + 1)) (stagePairIncl hΘ P i))
      = (modelCat E.ext).comp (leg (i + 1 + 1)) ((modelCat E.ext).comp (Ch.step i).mor (f i)) :=
    congrArg ((modelCat E.ext).comp (leg (i + 1 + 1))) (hf i).symm
  have h₃ : (modelCat E.ext).comp (leg (i + 1 + 1)) ((modelCat E.ext).comp (Ch.step i).mor (f i))
      = (modelCat E.ext).comp ((modelCat E.ext).comp (leg (i + 1 + 1)) (Ch.step i).mor) (f i) :=
    ((modelCat E.ext).assoc _ _ _).symm
  have h₄ : (modelCat E.ext).comp ((modelCat E.ext).comp (leg (i + 1 + 1)) (Ch.step i).mor) (f i)
      = (modelCat E.ext).comp (leg (i + 1)) (f i) :=
    congrArg (fun g => (modelCat E.ext).comp g (f i)) (Ch.leg_mor hleg i)
  exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ h₄))

/-- The legs after the inclusions of `Z` into the cylinder stages agree: for a chain of cylinder stages
`(C_i, ι_i, d_i, m_i)` and morphisms `λ_i : C_i → C_ω` satisfying the cocone equations of the
chain, `λ_i ∘ ι_i = λ_0 ∘ ι_0` for every `i`, by induction on `i` with `m_i ∘ ι_i = ι_{i+1}`. -/
theorem PairCylStageChain.leg_comp_incl
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    ∀ i : Nat, (modelCat E.ext).comp (leg (i + 1)) (Ch.stage i).incl
      = (modelCat E.ext).comp (leg 1) (Ch.stage 0).incl
  | 0 => rfl
  | i + 1 => by
    refine Eq.trans (congrArg ((modelCat E.ext).comp (leg (i + 1 + 1))) (Ch.step i).incl_comp.symm) ?_
    refine Eq.trans ((modelCat E.ext).assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (Ch.stage i).incl)
      (Ch.leg_mor hleg i)) ?_
    exact PairCylStageChain.leg_comp_incl hleg i

/-- The bottom of the datum on the colimit (blueprint `def:cylinder-stage-colimit-datum`): for a
chain of cylinder stages `(C_i, ι_i, d_i, m_i)` and morphisms `λ_i : C_i → C_ω` satisfying the cocone
equations of the chain, the morphism of models `β = λ_0 ∘ ι_0 : Z → C_ω`. -/
noncomputable def PairCylStageChain.colimBot
    (_hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    (modelCat E.ext).Hom P.cx.model Cω :=
  (modelCat E.ext).comp (leg 1) (Ch.stage 0).incl

/-- The bottom of the datum on the colimit restricts to the bottoms of the cylinder stages: in the situation
of `PairCylStageChain.colimBot`, `β ∘ j_{G_i} = λ_i ∘ β_i` for every `i ≥ 0`, since
`β_i = ι_i ∘ j_{G_i}` and `λ_i ∘ ι_i = λ_0 ∘ ι_0` (`leg_comp_incl`). -/
theorem PairCylStageChain.colimBot_comp
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) (i : Nat) :
    (modelCat E.ext).comp (Ch.colimBot hleg)
        (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))
      = (modelCat E.ext).comp (leg (i + 1)) (Ch.stage i).datum.bot := by
  rw [(Ch.stage i).bot_eq]
  refine Eq.trans (congrArg (fun t => (modelCat E.ext).comp t _) (Ch.leg_comp_incl hleg i).symm) ?_
  exact (modelCat E.ext).assoc _ _ _

/-- The top of the datum on the colimit (blueprint `def:cylinder-stage-colimit-datum`): for
a chain of cylinder stages `(C_i, d_i, m_i)` of `(Z, A)` with `d_i = (β_i, θ_i, ν^i)` and morphisms
`λ_i : C_i → C_ω` satisfying the cocone equations of the chain, the morphism of models
`θ : Z → C_ω` with `θ ∘ j_{G_i} = λ_i ∘ θ_i` for every `i`, picked by the axiom of choice. -/
noncomputable def PairCylStageChain.colimTop
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    (modelCat E.ext).Hom P.cx.model Cω :=
  Classical.choose ((isChainColimit_stagePairIncl hΘ P).desc Cω
    (fun i => (modelCat E.ext).comp (leg (i + 1)) (Ch.stage i).datum.top)
    (Ch.leg_comp_stage_step hleg (fun i => (Ch.stage i).datum.top)
      (fun i => (Ch.step i).carries.2.1)))

/-- The top of the datum on the colimit restricts to the tops of the cylinder stages: in the situation of
`PairCylStageChain.colimTop`, `θ ∘ j_{G_i} = λ_i ∘ θ_i` for every `i ≥ 0`. -/
theorem PairCylStageChain.colimTop_comp
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) (i : Nat) :
    (modelCat E.ext).comp (Ch.colimTop hleg)
        (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))
      = (modelCat E.ext).comp (leg (i + 1)) (Ch.stage i).datum.top :=
  Classical.choose_spec ((isChainColimit_stagePairIncl hΘ P).desc Cω
    (fun i => (modelCat E.ext).comp (leg (i + 1)) (Ch.stage i).datum.top)
    (Ch.leg_comp_stage_step hleg (fun i => (Ch.stage i).datum.top)
      (fun i => (Ch.step i).carries.2.1))) i

/-- The bottom and the top of the datum on the colimit agree on the cells of `A`: in the situation
of `PairCylStageChain.colimBot`, for every index `a ∈ A`, `β(z_a) = θ(z_a)`. Through stage `0`:
`a ∈ G_0`, `β(z_a) = λ_0(β_0(z_a))`, and `β_0`, `θ_0` agree at `z_a` because `d_0` is a cylinder
datum. -/
theorem PairCylStageChain.colimBot_app_eq_colimTop_app
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n)
    (a : P.cx.pres.Idx) (ha : P.sub a) :
    (Ch.colimBot hleg).app _ (P.cx.pres.cellOf a).2
      = (Ch.colimTop hleg).app _ (P.cx.pres.cellOf a).2 := by
  have h₀ : stageSet P 0 a := sub_stageSet P 0 a ha
  have hb : (Ch.colimBot hleg).app _ (P.cx.pres.cellOf a).2
      = (leg 1).app _ ((Ch.stage 0).datum.bot.app _
          ((stagePair hΘ P 0).cx.pres.cellOf (stagePairIdxOf hΘ P a h₀)).2) :=
    PresheafHom.congr_app (Ch.colimBot_comp hleg 0) _
      ((stagePair hΘ P 0).cx.pres.cellOf (stagePairIdxOf hΘ P a h₀)).2
  have ht : (Ch.colimTop hleg).app _ (P.cx.pres.cellOf a).2
      = (leg 1).app _ ((Ch.stage 0).datum.top.app _
          ((stagePair hΘ P 0).cx.pres.cellOf (stagePairIdxOf hΘ P a h₀)).2) :=
    PresheafHom.congr_app (Ch.colimTop_comp hleg 0) _
      ((stagePair hΘ P 0).cx.pres.cellOf (stagePairIdxOf hΘ P a h₀)).2
  have h0 : (Ch.stage 0).datum.bot.app _
        ((stagePair hΘ P 0).cx.pres.cellOf (stagePairIdxOf hΘ P a h₀)).2
      = (Ch.stage 0).datum.top.app _
        ((stagePair hΘ P 0).cx.pres.cellOf (stagePairIdxOf hΘ P a h₀)).2 :=
    (Ch.stage 0).datum.agree (stagePairIdxOf hΘ P a h₀) ha
  exact Eq.trans hb (Eq.trans (congrArg ((leg 1).app _) h0) ht.symm)

/-- The bottom and the top of the datum on the colimit agree on the base: in the situation of
`PairCylStageChain.colimBot`, `β ∘ i_Z = θ ∘ i_Z`. Through stage `0`: `i_Z = j_{G_0} ∘ i_{G_0}`, so
`β ∘ i_Z = λ_0 ∘ β_0 ∘ i_{G_0}`, and `β_0 ∘ i_{G_0} = θ_0 ∘ i_{G_0}` because `d_0` is a cylinder
datum. -/
theorem PairCylStageChain.colimBot_comp_base_eq
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    (modelCat E.ext).comp (Ch.colimBot hleg) P.cx.base
      = (modelCat E.ext).comp (Ch.colimTop hleg) P.cx.base := by
  have hb : (modelCat E.ext).comp (Ch.colimBot hleg) P.cx.base
      = (modelCat E.ext).comp (leg 1)
          ((modelCat E.ext).comp (Ch.stage 0).datum.bot (stagePair hΘ P 0).cx.base) :=
    Eq.trans (comp_base_eq_comp_stage_zero hΘ P _)
      (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (stagePair hΘ P 0).cx.base)
        (Ch.colimBot_comp hleg 0)) ((modelCat E.ext).assoc _ _ _))
  have ht : (modelCat E.ext).comp (Ch.colimTop hleg) P.cx.base
      = (modelCat E.ext).comp (leg 1)
          ((modelCat E.ext).comp (Ch.stage 0).datum.top (stagePair hΘ P 0).cx.base) :=
    Eq.trans (comp_base_eq_comp_stage_zero hΘ P _)
      (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (stagePair hΘ P 0).cx.base)
        (Ch.colimTop_comp hleg 0)) ((modelCat E.ext).assoc _ _ _))
  exact Eq.trans hb (Eq.trans (congrArg ((modelCat E.ext).comp (leg 1))
    (Ch.stage 0).datum.agree_base) ht.symm)

/-- **The datum on the colimit** (blueprint `def:cylinder-stage-colimit-datum`). For a chain
of stages `(C_i, d_i, m_i)` of `(Z, A)` with `d_i = (β_i, θ_i, ν^i)` and morphisms `λ_i : C_i → C_ω`
satisfying the cocone equations of the chain, the cylinder datum `D = (β, θ, ν)` for
`(Z, A)` in `C_ω` with bottom `β` (`colimBot`), top `θ` (`colimTop`), and component
`ν_a = λ_{step(a)+1}(ν^{step(a)+1}_a)` at an index `a ∉ A`, read at the index `a` of
`Z_{G_{step(a)+1}}`. -/
noncomputable def PairCylStageChain.colimDatum
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    PairCylDatum P Cω where
  bot := Ch.colimBot hleg
  top := Ch.colimTop hleg
  comp a ha := (leg (a.1 + 1 + 1)).app _
    ((Ch.stage (a.1 + 1)).datum.comp (stagePairIdxOf hΘ P a (stageSet_succ_step P a)) ha)
  agree_base := Ch.colimBot_comp_base_eq hleg
  agree a ha := Ch.colimBot_app_eq_colimTop_app hleg a ha

/-- The leg at `B` is the base map of the datum on the colimit: in the situation of
`PairCylStageChain.colimDatum`, `λ_B = β ∘ i_Z`. Indeed `λ_B = λ_0 ∘ ι_0 ∘ i_Z` by the cocone
equation at step `0`. It is condition (o) of `def:pair-cylinder` for the colimit. -/
theorem PairCylStageChain.leg_zero_eq
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    leg 0 = (modelCat E.ext).comp (Ch.colimDatum hleg).bot P.cx.base :=
  Eq.trans (hleg 0).symm ((modelCat E.ext).assoc _ _ _).symm

/-- The components of the later cylinder stages give the same component on the colimit: in the situation of
`PairCylStageChain.colimDatum`, for an index `a ∉ A`, every `r ≥ 0` and every proof `h` that
`a ∈ G_{step(a)+1+r}`, `λ_{step(a)+1+r}(ν^{step(a)+1+r}_a) = ν_a`. By induction on `r`: the
step `m_n` carries `ν^n_a` to `ν^{n+1}_a`, and `λ_{n+1} ∘ m_n = λ_n`. -/
theorem PairCylStageChain.leg_comp
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n)
    (a : P.cx.pres.Idx) (ha : ¬ P.sub a) (r : Nat) (h : stageSet P (a.1 + 1 + r) a) :
    (leg (a.1 + 1 + r + 1)).app _
        ((Ch.stage (a.1 + 1 + r)).datum.comp (stagePairIdxOf hΘ P a h) ha)
      = (Ch.colimDatum hleg).comp a ha := by
  revert h
  induction r with
  | zero =>
    intro h
    rfl
  | succ r ih =>
    intro h
    have hn : stageSet P (a.1 + 1 + r) a :=
      ⟨false, Nat.lt_of_lt_of_le (Nat.lt_succ_self a.1) (Nat.le_add_right (a.1 + 1) r)⟩
    have hc : (Ch.step (a.1 + 1 + r)).mor.app _
          ((Ch.stage (a.1 + 1 + r)).datum.comp (stagePairIdxOf hΘ P a hn) ha)
        = (Ch.stage (a.1 + 1 + r + 1)).datum.comp (stagePairIdxOf hΘ P a h) ha :=
      (Ch.step (a.1 + 1 + r)).carries.2.2 (stagePairIdxOf hΘ P a hn) ha
    have hl : (leg (a.1 + 1 + r + 1 + 1)).app _ ((Ch.step (a.1 + 1 + r)).mor.app _
          ((Ch.stage (a.1 + 1 + r)).datum.comp (stagePairIdxOf hΘ P a hn) ha))
        = (leg (a.1 + 1 + r + 1)).app _
          ((Ch.stage (a.1 + 1 + r)).datum.comp (stagePairIdxOf hΘ P a hn) ha) :=
      PresheafHom.congr_app (Ch.leg_mor hleg (a.1 + 1 + r)) _ _
    exact Eq.trans (congrArg ((leg (a.1 + 1 + r + 1 + 1)).app _) hc.symm) (Eq.trans hl (ih hn))

/-- **The datum on the colimit restricts to the images of the cylinder stages** (blueprint
`lem:cylinder-stage-colimit-universal` (a)): in the situation of `PairCylStageChain.colimDatum`,
`D|_{G_i} = (λ_i)_* d_i` for every `i ≥ 0`. The bottoms and the tops by
`colimBot_comp` and `colimTop_comp`; at an index `t ∉ A|_{G_i}`, the step `s` of `t` is less than
`i`, so `i = s + 1 + r` for some `r`, and `PairCylStageChain.leg_comp` applies. -/
theorem PairCylStageChain.restrict_colimDatum
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) (i : Nat) :
    (Ch.colimDatum hleg).restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)
      = (Ch.stage i).datum.map (leg (i + 1)) := by
  refine PairCylDatum.ext (Ch.colimBot_comp hleg i) (Ch.colimTop_comp hleg i) (fun t ht => ?_)
  cases t with
  | mk s y =>
    cases y with
    | mk x hx =>
      have hlt : s < i := by
        cases hx with
        | intro b hb =>
          cases b with
          | true => exact absurd hb ht
          | false => exact hb
      refine Exists.elim (Nat.le.dest hlt) (fun r hr => ?_)
      subst hr
      exact (Ch.leg_comp hleg ⟨s, x⟩ ht r hx).symm

/-- **The datum on the colimit is compatible** (blueprint `lem:cylinder-stage-colimit-universal`
(b)). Let `Θ` be a globular completion, `E` a presented extension over `Θ`
with composition operations `O` on its globular extension, `Φ` a filler set on `E` for `O`, `B` a
model of `E`, `(Z, A)` a pair over `E` relative to `B`, `(C_i, d_i, m_i)` a chain of cylinder stages of
`(Z, A)` relative to `Φ`, and `λ_B : B → C_ω`, `λ_i : C_i → C_ω` morphisms of models satisfying the
cocone equations of the chain. Then the datum `D` on `C_ω` is compatible relative to `Φ`. At
`a ∉ A`, with `i = step(a) + 1`:
`d_i` is compatible, so is its image `(λ_i)_* d_i = D|_{G_i}` (`cor:compatible-image`), and the
compatibility of `D|_{G_i}` gives that of `D` at the indices of `G_i` (`lem:pair-datum-restrict`
(c)). -/
theorem PairCylStageChain.isCompatible_colimDatum
    (hleg : ∀ n : Nat, (modelCat E.ext).comp (leg (n + 1)) (Ch.chain.step n) = leg n) :
    IsCompatible hΘ Φ (Ch.colimDatum hleg) := by
  intro a ha
  have h₁ : IsCompatible hΘ Φ ((Ch.stage (a.1 + 1)).datum.map (leg (a.1 + 1 + 1))) :=
    isCompatible_map hΘ Φ (Ch.stage (a.1 + 1)).datum (leg (a.1 + 1 + 1))
      (Ch.stage (a.1 + 1)).compatible
  have h₂ : IsCompatible hΘ Φ ((Ch.colimDatum hleg).restrict (E.isCellular hΘ)
      (stageSet P (a.1 + 1)) (isClosedSet_stageSet P (a.1 + 1))) :=
    Eq.mpr (congrArg (IsCompatible hΘ Φ) (Ch.restrict_colimDatum hleg (a.1 + 1))) h₁
  exact (isCompatible_restrict_iff hΘ Φ (Ch.colimDatum hleg) (stageSet P (a.1 + 1))
    (isClosedSet_stageSet P (a.1 + 1)) (sub_stageSet P (a.1 + 1))).mp h₂ a
    (stageSet_succ_step P a) ha

end HomotopyHypothesis.Globular.FillerSet
