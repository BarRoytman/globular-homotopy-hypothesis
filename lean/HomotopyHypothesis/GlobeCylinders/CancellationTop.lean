import HomotopyHypothesis.GlobeCylinders.Cancellation

/-!
# Backward transport and cancellation, reversed then forward

This file formalizes `def:backward-transport`, `lem:backward-transport-cells`,
`def:reversal-cancel-cell-top` and `lem:reversal-cancel-cell-top` (section "Reversal and
cancellation", `sec:globecylinders-reversal`). Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses,
`(F, R)` a family of reversal cells, `n ≥ 0`, `Y` a model and `K : Cyl(∂D^n, ∅) → Y`; write `r` for
`r^∂_n`.
- For `n`-cells `e`, `e'` with `K ∘ β = g_e ∘ b_n = g_{e'} ∘ b_n` and an `(n+1)`-cell `φ`, the backward
  transport is `φ^{←K} = (ω_{e',K})^{-1} ∗_n (φ^{K ∘ r} ∗_n ω_{e,K})` (`backTransport`); if
  `φ : e^K ⇒ e'^K`, it runs from `e` to `e'` (`backTransport_src_tgt`), since `φ^{K ∘ r}` runs from
  `(e^K)^{K ∘ r}` to `(e'^K)^{K ∘ r}` (`lem:boundary-conjugate` (b)), where `ω_{e,K}` ends and
  `ω_{e',K}` ends (`lem:reversal-cancel-cell`).
- For an `n`-cell `t` with `K ∘ θ = g_t ∘ b_n`, the cancellation cell in the other order is
  `ω'_{t,K} = ((ω_{t^{K∘r},K})^{←(K ∘ r)})^{-1}` (`cancelB`); it runs from `(t^{K ∘ r})^K` to `t`
  (`cancelB_src_tgt`): with `L = K ∘ r` and `c = t^L`, `ω_{c,K}` runs from `t^L` to `((c^K))^L`, and the
  backward transport along `L` runs from `t` to `c^K`.
Both are natural in morphisms of models (`map_backTransport`, `map_cancelB`).

The notation is that of Cancellation.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The boundary equation of a cell carried by a morphism of models: if `K ∘ β = g_x ∘ b_n`, then
`(g ∘ K) ∘ β = g_{g(x)} ∘ b_n` (`lem:globe-model-represents`). No node of its own. -/
theorem comp_bot_map {n : Nat} {B Y Y' : Mod E.ext} (K : (modelCat E.ext).Hom B Y)
    (β : (modelCat E.ext).Hom (bdryModel E.ext n) B) (x : Y.val.Cell n)
    (g : (modelCat E.ext).Hom Y Y')
    (h : (modelCat E.ext).comp K β
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp ((modelCat E.ext).comp g K) β
      = (modelCat E.ext).comp (homOfCell (g.app _ x)) ((boundaryInclusionFamily E.ext).map n) :=
  Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp g) h)
    (Eq.trans ((modelCat E.ext).assoc _ _ _).symm
      (congrArg (fun q => (modelCat E.ext).comp q ((boundaryInclusionFamily E.ext).map n))
        (comp_homOfCell g x))))

/-! ### Backward transport -/

/-- **Backward transport** (blueprint `def:backward-transport`). Under the hypotheses of `cancelA`, for
a family of reversal cells `(F, R)`, `n`-cells `e`, `e'` of `Y` with `K ∘ β = g_e ∘ b_n` and
`K ∘ β = g_{e'} ∘ b_n`, and an `(n+1)`-cell `φ` of `Y`, the cell
`φ^{←K} = (ω_{e',K})^{-1} ∗_n (φ^{K ∘ r} ∗_n ω_{e,K})`, `r` the reversal `r^∂_n`. -/
noncomputable def backTransport (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (e e' : Y.val.Cell n)
    (he : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e) ((boundaryInclusionFamily E.ext).map n))
    (he' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e') ((boundaryInclusionFamily E.ext).map n))
    (φ : Y.val.Cell (n + 1)) : Y.val.Cell (n + 1) :=
  O.whiskerL Y (Nat.lt_succ_self n) (O.reversal Y (cancelA hΘ Φ hΦ htot F K e' he'))
    (O.whiskerL Y (Nat.lt_succ_self n)
      (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (Nat.le_succ n) φ) (cancelA hΘ Φ hΦ htot F K e he))

/-- The composites of the backward transport are composable, and its faces (no node of its own): the
step of `backTransport_src_tgt` and `map_backTransport`. -/
theorem backTransport_composable (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (e e' : Y.val.Cell n)
    (he : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e) ((boundaryInclusionFamily E.ext).map n))
    (he' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e') ((boundaryInclusionFamily E.ext).map n))
    (φ : Y.val.Cell (n + 1)) (hφs : Y.val.src φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) e)
    (hφt : Y.val.tgt φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) e') :
    Y.val.src (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (Nat.le_succ n) φ) = Y.val.tgt (cancelA hΘ Φ hΦ htot F K e he) ∧
      Y.val.src (O.reversal Y (cancelA hΘ Φ hΦ htot F K e' he'))
        = Y.val.tgt (O.whiskerL Y (Nat.lt_succ_self n)
          (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
            (Nat.le_succ n) φ) (cancelA hΘ Φ hΦ htot F K e he)) := by
  have h₁ := Eq.trans (bdryConj_src_tgt hΘ Φ hΦ htot _ φ).1 (Eq.trans
    (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n)) hφs)
    (cancelA_tgt hΘ Φ hΦ htot F R hFR K e he).symm)
  refine ⟨h₁, Eq.trans (O.reversal_src _ _) (Eq.trans (cancelA_tgt hΘ Φ hΦ htot F R hFR K e' he')
    (Eq.trans ?_ (O.whiskerL_tgt_base _ _ _ h₁).symm))⟩
  exact Eq.trans (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n)) hφt.symm)
    (bdryConj_src_tgt hΘ Φ hΦ htot _ φ).2.symm

/-- **Backward transport**, the faces (blueprint `lem:backward-transport-cells`). Under the hypotheses
of `backTransport`, if `φ` runs from `e^K` to `e'^K`, then `φ^{←K}` runs from `e` to `e'`
(`lem:ops-composites-faces` (1), `lem:reversal-cancel-cell`). -/
theorem backTransport_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (e e' : Y.val.Cell n)
    (he : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e) ((boundaryInclusionFamily E.ext).map n))
    (he' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e') ((boundaryInclusionFamily E.ext).map n))
    (φ : Y.val.Cell (n + 1)) (hφs : Y.val.src φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) e)
    (hφt : Y.val.tgt φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) e') :
    Y.val.src (backTransport hΘ Φ hΦ htot F R hFR K e e' he he' φ) = e ∧
      Y.val.tgt (backTransport hΘ Φ hΦ htot F R hFR K e e' he he' φ) = e' := by
  have hc := backTransport_composable hΘ Φ hΦ htot F R hFR K e e' he he' φ hφs hφt
  exact ⟨Eq.trans (O.whiskerL_src_base _ _ _ hc.2) (Eq.trans (O.whiskerL_src_base _ _ _ hc.1)
      (cancelA_src hΘ Φ hΦ htot F R hFR K e he)),
    Eq.trans (O.whiskerL_tgt_base _ _ _ hc.2) (Eq.trans (O.reversal_tgt _ _)
      (cancelA_src hΘ Φ hΦ htot F R hFR K e' he'))⟩

/-- The backward transport depends on its arguments only through their values. No node of its own. -/
theorem backTransport_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    {K K' : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y} {e₁ e₂ e₁' e₂' : Y.val.Cell n}
    {φ φ' : Y.val.Cell (n + 1)} (hK : K = K') (he : e₁ = e₂) (he' : e₁' = e₂') (hφ : φ = φ')
    (h₁ : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e₁) ((boundaryInclusionFamily E.ext).map n))
    (h₁' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e₁') ((boundaryInclusionFamily E.ext).map n))
    (h₂ : (modelCat E.ext).comp K' (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e₂) ((boundaryInclusionFamily E.ext).map n))
    (h₂' : (modelCat E.ext).comp K' (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e₂') ((boundaryInclusionFamily E.ext).map n)) :
    backTransport hΘ Φ hΦ htot F R hFR K e₁ e₁' h₁ h₁' φ
      = backTransport hΘ Φ hΦ htot F R hFR K' e₂ e₂' h₂ h₂' φ' := by
  subst hK
  subst he
  subst he'
  subst hφ
  rfl

/-- **Backward transport**, naturality (blueprint `lem:backward-transport-cells`). Under the hypotheses
of `backTransport_src_tgt`, for a morphism of models `g : Y → Y'`, `g(φ^{←K}) = (g(φ))^{←(g ∘ K)}`
(`lem:ops-composites-natural`, `lem:boundary-conjugate-natural`, `lem:reversal-cancel-cell`). The
hypotheses `hg`, `hg'` hold whenever `he`, `he'` do; they are arguments because the right side needs
them. -/
theorem map_backTransport (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y Y' : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (e e' : Y.val.Cell n)
    (he : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e) ((boundaryInclusionFamily E.ext).map n))
    (he' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell e') ((boundaryInclusionFamily E.ext).map n))
    (φ : Y.val.Cell (n + 1)) (hφs : Y.val.src φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) e)
    (hφt : Y.val.tgt φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) e') (g : (modelCat E.ext).Hom Y Y')
    (hg : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (g.app _ e)) ((boundaryInclusionFamily E.ext).map n))
    (hg' : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (g.app _ e')) ((boundaryInclusionFamily E.ext).map n)) :
    g.app _ (backTransport hΘ Φ hΦ htot F R hFR K e e' he he' φ)
      = backTransport hΘ Φ hΦ htot F R hFR ((modelCat E.ext).comp g K) (g.app _ e) (g.app _ e')
          hg hg' (g.app _ φ) := by
  have hc := backTransport_composable hΘ Φ hΦ htot F R hFR K e e' he he' φ hφs hφt
  -- `φ^{K ∘ r}`: its source has the top of `K` as boundary (`lem:boundary-conjugate` (a)).
  have hh : (modelCat E.ext).comp ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
      (bdryCyl hΘ Φ hΦ htot n).datum.bot
        = (modelCat E.ext).comp (homOfCell (Y.val.src φ)) ((boundaryInclusionFamily E.ext).map n) :=
    Eq.trans (comp_sphereRev_bot hΘ Φ hΦ htot F R hFR K) (Eq.trans
      (bdryConj_bdry hΘ Φ hΦ htot K e he).symm (congrArg (fun z => (modelCat E.ext).comp
        (homOfCell z) ((boundaryInclusionFamily E.ext).map n)) hφs.symm))
  have hψ := Eq.trans (map_bdryConj_succ hΘ Φ hΦ htot _ g φ hh)
    (congrArg (fun L => bdryConj hΘ Φ hΦ htot L (Nat.le_succ n) (g.app _ φ))
      ((modelCat E.ext).assoc g K (sphereRev hΘ Φ hΦ htot F R hFR n)).symm)
  refine Eq.trans (O.whiskerL_map g _ _ _ hc.2) ?_
  rw [O.reversal_map, O.whiskerL_map g _ _ _ hc.1, hψ, map_cancelA hΘ Φ hΦ htot F K e he g hg,
    map_cancelA hΘ Φ hΦ htot F K e' he' g hg']
  rfl

/-! ### Cancellation, reversed then forward -/

/-- The boundary equations used by the cancellation cell in the other order (no node of its own).
Under the hypotheses of `cancelB`, with `L = K ∘ r` and `c = t^L`: (1) `L ∘ β = g_t ∘ b_n`; (2) `K ∘
β = g_c ∘ b_n` (`lem:boundary-conjugate` (a), `lem:sphere-reversal` (b)); (3) `L ∘ β = g_{c^K} ∘
b_n`. -/
theorem cancelB_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (t : Y.val.Cell n)
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell t) ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell t) ((boundaryInclusionFamily E.ext).map n) ∧
    (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (bdryConj hΘ Φ hΦ htot
          ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n) t))
        ((boundaryInclusionFamily E.ext).map n) ∧
    (modelCat E.ext).comp ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n)
          (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
            (Nat.le_refl n) t))) ((boundaryInclusionFamily E.ext).map n) := by
  have h₁ := Eq.trans (comp_sphereRev_bot hΘ Φ hΦ htot F R hFR K) ht
  have h₂ := Eq.trans (comp_sphereRev_top hΘ Φ hΦ htot F R hFR K).symm
    (bdryConj_bdry hΘ Φ hΦ htot _ t h₁).symm
  exact ⟨h₁, h₂, Eq.trans (comp_sphereRev_bot hΘ Φ hΦ htot F R hFR K)
    (bdryConj_bdry hΘ Φ hΦ htot K _ h₂).symm⟩

/-- **Cancellation, reversed then forward** (blueprint `def:reversal-cancel-cell-top`). Under the
hypotheses of `backTransport`, for an `n`-cell `t` of `Y` with `K ∘ θ = g_t ∘ b_n`, let `L = K ∘ r`
and `c = t^L`. The cancellation cell in the other order is `ω'_{t,K} = ((ω_{c,K})^{←L})^{-1}`, the
reversal of the backward transport along `L` of `ω_{c,K}`, from `t` to `c^K` (`cancelB_bdry` gives
the hypotheses). -/
noncomputable def cancelB (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (t : Y.val.Cell n)
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell t) ((boundaryInclusionFamily E.ext).map n)) :
    Y.val.Cell (n + 1) :=
  O.reversal Y (backTransport hΘ Φ hΦ htot F R hFR
    ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) t
    (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (bdryConj hΘ Φ hΦ htot
      ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n) t))
    (cancelB_bdry hΘ Φ hΦ htot F R hFR K t ht).1 (cancelB_bdry hΘ Φ hΦ htot F R hFR K t ht).2.2
    (cancelA hΘ Φ hΦ htot F K _ (cancelB_bdry hΘ Φ hΦ htot F R hFR K t ht).2.1))

/-- **Cancellation, reversed then forward**, the faces (blueprint `lem:reversal-cancel-cell-top`).
Under the hypotheses of `cancelB`, `ω'_{t,K}` runs from `(t^{K ∘ r})^K` to `t`: with `L = K ∘ r` and
`c = t^L`, `ω_{c,K}` runs from `t^L` to `(c^K)^L` (`lem:reversal-cancel-cell`), so its backward
transport along `L` runs from `t` to `c^K` (`lem:backward-transport-cells`). Only cancellation in
the first order is used. -/
theorem cancelB_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (t : Y.val.Cell n)
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell t) ((boundaryInclusionFamily E.ext).map n)) :
    Y.val.src (cancelB hΘ Φ hΦ htot F R hFR K t ht)
        = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (bdryConj hΘ Φ hΦ htot
          ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n) t) ∧
      Y.val.tgt (cancelB hΘ Φ hΦ htot F R hFR K t ht) = t := by
  have hb := cancelB_bdry hΘ Φ hΦ htot F R hFR K t ht
  have h := backTransport_src_tgt hΘ Φ hΦ htot F R hFR _ _ _ hb.1 hb.2.2 _
    (cancelA_src hΘ Φ hΦ htot F R hFR K _ hb.2.1) (cancelA_tgt hΘ Φ hΦ htot F R hFR K _ hb.2.1)
  exact ⟨Eq.trans (O.reversal_src _ _) h.2, Eq.trans (O.reversal_tgt _ _) h.1⟩

/-- **Cancellation, reversed then forward**, naturality (blueprint `lem:reversal-cancel-cell-top`).
Under the hypotheses of `cancelB`, for a morphism of models `g : Y → Y'`, `g(ω'_{t,K}) = ω'_{g(t), g
∘ K}`: by the naturality of the backward transport, of `ω` and of conjugation
(`lem:backward-transport-cells`, `lem:reversal-cancel-cell`, `lem:boundary-conjugate-natural`). The
hypothesis `ht'` holds whenever `ht` does; it is an argument because the right side needs it. -/
theorem map_cancelB (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y Y' : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (t : Y.val.Cell n)
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell t) ((boundaryInclusionFamily E.ext).map n))
    (g : (modelCat E.ext).Hom Y Y')
    (ht' : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell (g.app _ t)) ((boundaryInclusionFamily E.ext).map n)) :
    g.app _ (cancelB hΘ Φ hΦ htot F R hFR K t ht)
      = cancelB hΘ Φ hΦ htot F R hFR ((modelCat E.ext).comp g K) (g.app _ t) ht' := by
  have hb := cancelB_bdry hΘ Φ hΦ htot F R hFR K t ht
  have hassoc := ((modelCat E.ext).assoc g K (sphereRev hΘ Φ hΦ htot F R hFR n)).symm
  -- `g(c) = (g t)^{(g ∘ K) ∘ r}` and `g(c^K) = (g(c))^{g ∘ K}`.
  have hc : g.app _ (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
      (Nat.le_refl n) t) = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp ((modelCat E.ext).comp g K)
        (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n) (g.app _ t) :=
    Eq.trans (map_bdryConj hΘ Φ hΦ htot _ g t hb.1)
      (congrArg (fun L => bdryConj hΘ Φ hΦ htot L (Nat.le_refl n) (g.app _ t)) hassoc)
  have hy := Eq.trans (map_bdryConj hΘ Φ hΦ htot K g _ hb.2.1)
    (congrArg (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp g K) (Nat.le_refl n)) hc)
  refine Eq.trans (O.reversal_map g _) (congrArg (O.reversal Y') ?_)
  refine Eq.trans (map_backTransport hΘ Φ hΦ htot F R hFR _ _ _ hb.1 hb.2.2 _
    (cancelA_src hΘ Φ hΦ htot F R hFR K _ hb.2.1) (cancelA_tgt hΘ Φ hΦ htot F R hFR K _ hb.2.1) g
    (comp_bot_map _ _ t g hb.1) (comp_bot_map _ _ _ g hb.2.2)) ?_
  refine Eq.trans (congrArg (backTransport hΘ Φ hΦ htot F R hFR _ _ _ _ _)
    (map_cancelA hΘ Φ hΦ htot F K _ hb.2.1 g (comp_bot_map _ _ _ g hb.2.1))) ?_
  have hω : cancelA hΘ Φ hΦ htot F ((modelCat E.ext).comp g K) (g.app _ (bdryConj hΘ Φ hΦ htot
      ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n) t))
        (comp_bot_map _ _ _ g hb.2.1)
      = cancelA hΘ Φ hΦ htot F ((modelCat E.ext).comp g K) (bdryConj hΘ Φ hΦ htot
        ((modelCat E.ext).comp ((modelCat E.ext).comp g K) (sphereRev hΘ Φ hΦ htot F R hFR n))
          (Nat.le_refl n) (g.app _ t))
        (cancelB_bdry hΘ Φ hΦ htot F R hFR _ _ ht').2.1 := by
    have key : ∀ (z : Y'.val.Cell n) (hz : z = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp
          ((modelCat E.ext).comp g K) (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n) (g.app _ t))
        (h₁ : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
          = (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n))
        (h₂ : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
          = (modelCat E.ext).comp (homOfCell (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp
            ((modelCat E.ext).comp g K) (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n)
              (g.app _ t))) ((boundaryInclusionFamily E.ext).map n)),
        cancelA hΘ Φ hΦ htot F ((modelCat E.ext).comp g K) z h₁
          = cancelA hΘ Φ hΦ htot F ((modelCat E.ext).comp g K) _ h₂ := by
      intro z hz _ _
      subst hz
      rfl
    exact key _ hc _ _
  refine Eq.trans (congrArg (backTransport hΘ Φ hΦ htot F R hFR _ _ _ _ _) hω) ?_
  exact backTransport_congr hΘ Φ hΦ htot F R hFR hassoc rfl hy rfl _ _ _ _

end HomotopyHypothesis.GlobeCylinders
