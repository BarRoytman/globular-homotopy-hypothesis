import HomotopyHypothesis.RelativeCylinder.PairCylStageColimit

/-!
# The universal property of the datum on the colimit of a chain of cylinder stages

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, `B` a model of `E` and `(Z, A)` a pair over
`E` relative to `B`. For a chain of cylinder stages `(C_i, ι_i, d_i, m_i)` of `(Z, A)` relative to `Φ` and a
colimit cocone `λ_B : B → C_ω`, `λ_i : C_i → C_ω` of the chain `B → C_0 → C_1 → ⋯`, the datum
`D = (β, θ, ν)` for `(Z, A)` in `C_ω` of PairCylStageColimit.lean is universal among the compatible
cylinder data (`PairCylStageChain.universal_colimDatum`). This is part (c) of
`lem:cylinder-stage-colimit-universal`: for a compatible datum `d` in a model `Y`, the lifts `g_i : C_i → Y` with
`g_i ∘ ι_i = d.bot` carrying `d_i` to the compatible restrictions `d|_{G_i}` satisfy
`g_{i+1} ∘ m_i = g_i`; together with `d.bot ∘ i_Z : B → Y` they form a cocone under the chain, and
the morphism `C_ω → Y` is the one they induce. The declaration has no blueprint node of its own.

## Background

The notation is that of PairCylStageColimit.lean: `PairCylStageChain` is a chain of cylinder stages with
fields `stage`, `base`, `base_attaches` and `step`, `Ch.chain` its chain starting at `B`,
`Ch.colimDatum` the datum `D` on the vertex of a cocone, and `IsChainColimit obj step leg`
(`def:chain-colimit-unbundled`) says that the `leg n` form a colimit cocone. A cylinder datum is
compatible relative to `Φ` (`IsCompatible`, `def:pair-compatible` (2)) if, for every index `a ∉ A`,
the values of the datum are compatible with it at `z_a` and at the proper faces of `z_a` outside
`Z_A`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B}

variable (Ch : PairCylStageChain hΘ Φ P) {Cω : Mod E.ext}
  {leg : (n : Nat) → (modelCat E.ext).Hom (Ch.chain.obj n) Cω}

/-- **The universal property of the datum on the colimit** (blueprint
`lem:cylinder-stage-colimit-universal` (c)). Let `Θ` be a globular completion, `E` a presented extension over `Θ`
with composition operations `O` on its globular extension, `Φ` a filler set on `E` for `O`, `B` a
model of `E`, `(Z, A)` a pair over `E` relative to `B`, `(C_i, d_i, m_i)` a chain of cylinder stages of
`(Z, A)` relative to `Φ`, and `λ_B : B → C_ω`, `λ_i : C_i → C_ω` a colimit cocone of the chain
`B → C_0 → C_1 → ⋯` (`hcol`). Then for every model `Y` and every cylinder datum `d` for `(Z, A)` in
`Y` that is compatible relative to `Φ`, exactly one morphism of models `C_ω → Y` carries the datum
`D` on `C_ω` to `d`. -/
theorem PairCylStageChain.universal_colimDatum
    (hcol : IsChainColimit (C := modelCat E.ext) Ch.chain.obj Ch.chain.step leg) :
    ∀ (Y : Mod E.ext) (d : PairCylDatum P Y), IsCompatible hΘ Φ d →
      ∃ g : (modelCat E.ext).Hom Cω Y, (Ch.colimDatum hcol.leg_step).Carries d g ∧
        ∀ g' : (modelCat E.ext).Hom Cω Y, (Ch.colimDatum hcol.leg_step).Carries d g' → g' = g := by
  intro Y d hd
  -- Step 1: the restriction `d|_{G_i}` is compatible, so exactly one morphism `g_i : C_i → Y`
  -- carries `d_i` to it.
  have hres : ∀ i : Nat, IsCompatible hΘ Φ
      (d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) :=
    fun i => (isCompatible_restrict_iff hΘ Φ d (stageSet P i) (isClosedSet_stageSet P i)
      (sub_stageSet P i)).mpr (fun a _ ha => hd a ha)
  have hlift : ∀ i : Nat, ∃ g : (modelCat E.ext).Hom (Ch.stage i).model Y,
      ((modelCat E.ext).comp g (Ch.stage i).incl = d.bot ∧ (Ch.stage i).datum.Carries
          (d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) g) ∧
        ∀ g' : (modelCat E.ext).Hom (Ch.stage i).model Y,
          ((modelCat E.ext).comp g' (Ch.stage i).incl = d.bot ∧ (Ch.stage i).datum.Carries
            (d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) g') →
          g' = g :=
    fun i => (Ch.stage i).universal Y d.bot _ rfl (hres i)
  refine Exists.elim (Classical.axiomOfChoice hlift) (fun g hg => ?_)
  -- Step 2: the cocone equations `g_{i+1} ∘ m_i = g_i`, since `g_{i+1} ∘ m_i` carries `d_i` to
  -- `(d|_{G_{i+1}})|_{G_i} = d|_{G_i}`.
  have hstep : ∀ i : Nat, (modelCat E.ext).comp (g (i + 1)) (Ch.step i).mor = g i := by
    intro i
    have hmap : (Ch.stage (i + 1)).datum.map (g (i + 1))
        = d.restrict (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)) :=
      ((Ch.stage (i + 1)).datum.carries_iff_eq_map _ (g (i + 1))).mp (hg (i + 1)).1.2
    have hmap' : ((Ch.stage (i + 1)).datum.stageRestrict hΘ).map (g (i + 1))
        = d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i) :=
      Eq.trans (stageRestrict_map hΘ (Ch.stage (i + 1)).datum (g (i + 1)))
        (Eq.trans (congrArg (fun x => PairCylDatum.stageRestrict hΘ (P := P) (i := i) x) hmap)
          (stageRestrict_restrict hΘ d))
    have hcar : ((Ch.stage (i + 1)).datum.stageRestrict hΘ).Carries
        (d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) (g (i + 1)) :=
      (PairCylDatum.carries_iff_eq_map _ _ _).mpr hmap'
    refine (hg i).2 _ ⟨?_, PairCylDatum.Carries.comp (Ch.step i).carries hcar⟩
    exact Eq.trans ((modelCat E.ext).assoc _ _ _)
      (Eq.trans (congrArg ((modelCat E.ext).comp (g (i + 1))) (Ch.step i).incl_comp)
        (hg (i + 1)).1.1)
  -- Step 3: the cocone `d.bot ∘ i_Z : B → Y`, `g_0`, `g_1`, … under the chain, and its mediating
  -- morphism `m : C_ω → Y`.
  have he : ∀ n : Nat, (modelCat E.ext).comp
      (Nat.rec (motive := fun n => (modelCat E.ext).Hom (Ch.chain.obj n) Y)
        ((modelCat E.ext).comp d.bot P.cx.base) (fun i _ => g i) (n + 1)) (Ch.chain.step n)
      = Nat.rec (motive := fun n => (modelCat E.ext).Hom (Ch.chain.obj n) Y)
        ((modelCat E.ext).comp d.bot P.cx.base) (fun i _ => g i) n := by
    intro n
    cases n with
    | zero =>
      -- `g_0 ∘ (ι_0 ∘ i_Z) = d.bot ∘ i_Z`.
      show (modelCat E.ext).comp (g 0)
          ((modelCat E.ext).comp (Ch.stage 0).incl P.cx.base)
        = (modelCat E.ext).comp d.bot P.cx.base
      exact Eq.trans ((modelCat E.ext).assoc _ _ _).symm
        (congrArg (fun t => (modelCat E.ext).comp t P.cx.base) (hg 0).1.1)
    | succ i => exact hstep i
  refine Exists.elim (hcol.desc Y _ he) (fun m hm => ⟨m, ?_, fun g' hg' => ?_⟩)
  · -- Step 4: `m` carries the datum on `C_ω` to `d`. The bottoms (and the tops) agree after every
    -- inclusion `j_{G_i}`, both composites being `g_i ∘ β_i`; at a component, `m ∘ λ_i = g_i`.
    have hend : ∀ (F : (modelCat E.ext).Hom P.cx.model Cω)
        (f : (i : Nat) → (modelCat E.ext).Hom (stagePair hΘ P i).cx.model (Ch.stage i).model)
        (F' : (modelCat E.ext).Hom P.cx.model Y),
        (∀ i : Nat, (modelCat E.ext).comp F
            (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))
          = (modelCat E.ext).comp (leg (i + 1)) (f i)) →
        (∀ i : Nat, (modelCat E.ext).comp (g i) (f i) = (modelCat E.ext).comp F'
            (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))) →
        (modelCat E.ext).comp m F = F' := by
      intro F f F' hF hF'
      refine (isChainColimit_stagePairIncl hΘ P).hom_ext Y _ _ (fun i => ?_)
      have h₁ : (modelCat E.ext).comp ((modelCat E.ext).comp m F)
            (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))
          = (modelCat E.ext).comp m ((modelCat E.ext).comp (leg (i + 1)) (f i)) :=
        Eq.trans ((modelCat E.ext).assoc _ _ _) (congrArg ((modelCat E.ext).comp m) (hF i))
      have h₂ : (modelCat E.ext).comp m ((modelCat E.ext).comp (leg (i + 1)) (f i))
          = (modelCat E.ext).comp (g i) (f i) :=
        Eq.trans ((modelCat E.ext).assoc _ _ _).symm
          (congrArg (fun t => (modelCat E.ext).comp t (f i)) (hm (i + 1)))
      exact Eq.trans h₁ (Eq.trans h₂ (hF' i))
    refine ⟨hend _ _ _ (Ch.colimBot_comp hcol.leg_step) (fun i => (hg i).1.2.1),
      hend _ _ _ (Ch.colimTop_comp hcol.leg_step) (fun i => (hg i).1.2.2.1), fun a ha => ?_⟩
    have hc : (g (a.1 + 1)).app _ ((Ch.stage (a.1 + 1)).datum.comp
          (stagePairIdxOf hΘ P a (stageSet_succ_step P a)) ha) = d.comp a ha :=
      (hg (a.1 + 1)).1.2.2.2 (stagePairIdxOf hΘ P a (stageSet_succ_step P a)) ha
    exact Eq.trans (PresheafHom.congr_app (hm (a.1 + 1 + 1)) _ _) hc
  · -- Step 5: uniqueness. A morphism `g'` carrying the datum on `C_ω` to `d` satisfies
    -- `g' ∘ λ_i = g_i`, because `g' ∘ λ_i` carries `d_i` to `d|_{G_i}`; and the leg at `B` is
    -- `λ_0 ∘ β_0 ∘ i_{G_0}`.
    have hsucc : ∀ i : Nat, (modelCat E.ext).comp g' (leg (i + 1))
        = (modelCat E.ext).comp m (leg (i + 1)) := by
      intro i
      have hmap : (Ch.colimDatum hcol.leg_step).map g' = d :=
        ((Ch.colimDatum hcol.leg_step).carries_iff_eq_map d g').mp hg'
      have h₁ : (Ch.stage i).datum.map ((modelCat E.ext).comp g' (leg (i + 1)))
          = ((Ch.colimDatum hcol.leg_step).restrict (E.isCellular hΘ) (stageSet P i)
              (isClosedSet_stageSet P i)).map g' :=
        Eq.trans ((Ch.stage i).datum.map_map (leg (i + 1)) g').symm
          (congrArg (fun x => PairCylDatum.map x g') (Ch.restrict_colimDatum hcol.leg_step i).symm)
      have h₂ : ((Ch.colimDatum hcol.leg_step).restrict (E.isCellular hΘ) (stageSet P i)
            (isClosedSet_stageSet P i)).map g'
          = d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i) :=
        Eq.trans (PairCylDatum.restrict_map (E.isCellular hΘ) _ _ _ g')
          (congrArg (fun x => PairCylDatum.restrict (E.isCellular hΘ) x (stageSet P i)
            (isClosedSet_stageSet P i)) hmap)
      have hmap' : (Ch.stage i).datum.map ((modelCat E.ext).comp g' (leg (i + 1)))
          = d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i) :=
        Eq.trans h₁ h₂
      have hincl : (modelCat E.ext).comp ((modelCat E.ext).comp g' (leg (i + 1))) (Ch.stage i).incl
          = d.bot :=
        Eq.trans ((modelCat E.ext).assoc _ _ _)
          (Eq.trans (congrArg ((modelCat E.ext).comp g') (Ch.leg_comp_incl hcol.leg_step i))
            hg'.1)
      have hgi : (modelCat E.ext).comp g' (leg (i + 1)) = g i :=
        (hg i).2 _ ⟨hincl, ((Ch.stage i).datum.carries_iff_eq_map _ _).mpr hmap'⟩
      exact Eq.trans hgi (hm (i + 1)).symm
    refine hcol.hom_ext Y g' m (fun n => ?_)
    cases n with
    | zero =>
      have hl : leg 0 = (modelCat E.ext).comp (leg 1) (Ch.chain.step 0) := (hcol.leg_step 0).symm
      exact Eq.trans (congrArg ((modelCat E.ext).comp g') hl)
        (Eq.trans ((modelCat E.ext).assoc _ _ _).symm
          (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t (Ch.chain.step 0)) (hsucc 0))
            (Eq.trans ((modelCat E.ext).assoc _ _ _) (congrArg ((modelCat E.ext).comp m) hl.symm))))
    | succ i => exact hsucc i

end HomotopyHypothesis.Globular.FillerSet
