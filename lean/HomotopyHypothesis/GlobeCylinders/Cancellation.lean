import HomotopyHypothesis.GlobeCylinders.SphereReversal

/-!
# Cancellation of conjugation, forward then reversed

This file formalizes `def:reversal-cancel-cell` and `lem:reversal-cancel-cell` (section "Reversal and
cancellation", `sec:globecylinders-reversal`). Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses,
`(F, R)` a family of reversal cells, `n ≥ 0`, `Y` a model, `K : Cyl(∂D^n, ∅) → Y` and `x` an `n`-cell
of `Y` with `K ∘ β = g_x ∘ b_n`. The cancellation cell `ω_{x,K} = Ξ_{g_x,K}(F_n^{-1})` is the image of
the reversed filler `F_n^{-1}` under the homotopy extension of `(g_x, K)` (`cancelA`). It runs from `x`
to `(x^K)^{K ∘ r^∂_n}` (`cancelA_src`, `cancelA_tgt`): `F_n^{-1}` runs from `β_n(γ_n)` to
`(s(ν_{γ_n}))^{ν̄_n} = ((β_n(γ_n))^{K_C})^{K_C ∘ r^∂_n}` (`lem:generic-middle-cell`,
`lem:sphere-reversal` (c)), and `Ξ_{g_x,K}` carries this to `(x^K)^{K ∘ r^∂_n}` by
`lem:boundary-conjugate-natural` twice. A morphism of models `g` carries `ω_{x,K}` to `ω_{g(x), g ∘ K}`
(`map_cancelA`), by the naturality of the homotopy extension (`comp_globeExtension`, from
`lem:globe-datum-natural`).

The notation is that of BoundaryConjugate.lean, Reversal.lean and SphereReversal.lean;
`globeExtension` is `Ξ` (`def:globe-extension`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### Naturality of the homotopy extension -/

/-- Lifts of `Ξ̄_{p,t}(K, m)` and `Ξ̄_{p',t'}(K', m')` for equal bottoms, tops, boundary homotopies
and middle cells are equal. No node of its own. -/
theorem extensionLift_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    {p p' t t' : (modelCat E.ext).Hom (globeModel E.ext n) Y}
    {K K' : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y} {m m' : Y.val.Cell (n + 1)}
    (hp : p = p') (ht : t = t') (hK : K = K') (hm : m = m')
    (hd : IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m))
    (hd' : IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot p' t' K' m')) :
    (globeCyl hΘ Φ hΦ htot n).lift _ hd = (globeCyl hΘ Φ hΦ htot n).lift _ hd' := by
  subst hp
  subst ht
  subst hK
  subst hm
  rfl

/-- The homotopy extension depends on the bottom only through its value. No node of its own. -/
theorem globeExtension_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} {p p' : (modelCat E.ext).Hom (globeModel E.ext n) Y}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (h : p = p')
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (hK' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p' ((boundaryInclusionFamily E.ext).map n)) :
    globeExtension hΘ Φ hΦ htot p K hK = globeExtension hΘ Φ hΦ htot p' K hK' := by
  subst h
  rfl

/-- **Naturality of the homotopy extension** (no node of its own; used by
`lem:reversal-cancel-cell`). Under the hypotheses of `globeExtension`, for a morphism of models `g :
Y → Y'`, `g ∘ Ξ_{p,K} = Ξ_{g ∘ p, g ∘ K}`: by `lem:globe-datum-natural` the left side is the lift of
`Ξ̄_{g ∘ p, g ∘ g_y}(g ∘ K, g(1_y))`, and `g ∘ g_y = g_{g(y)}`, `g(y) = (g(p(γ_n)))^{g ∘ K}`
(`lem:boundary-conjugate-natural`) and `g(1_y) = 1_{g(y)}` (`lem:ops-identity-faces`). The
hypothesis `hK'` holds whenever `hK` does; it is an argument because the right side needs it. -/
theorem comp_globeExtension (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y Y' : Mod E.ext} (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (g : (modelCat E.ext).Hom Y Y')
    (hK' : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp ((modelCat E.ext).comp g p) ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp g (globeExtension hΘ Φ hΦ htot p K hK)
      = globeExtension hΘ Φ hΦ htot ((modelCat E.ext).comp g p) ((modelCat E.ext).comp g K) hK' := by
  have hy := map_bdryConj hΘ Φ hΦ htot K g (p.app _ (globeCell E.ext n)) (comp_bot_homOfCell K _ p hK)
  refine Eq.trans (comp_lift_extensionDatum hΘ Φ hΦ htot p _ K _ hK
    (bdryConj_bdry hΘ Φ hΦ htot K _ (comp_bot_homOfCell K _ p hK)).symm
    (O.identity_src_tgt Y _).1 (Eq.trans (O.identity_src_tgt Y _).2 (homOfCell_globeCell _).symm) g) ?_
  exact extensionLift_congr hΘ Φ hΦ htot rfl (Eq.trans (comp_homOfCell g _) (congrArg homOfCell hy))
    rfl (Eq.trans (O.identity_map g _) (congrArg (O.identity Y') hy)) _ _

/-! ### The cancellation cell -/

/-- **Cancellation, forward then reversed** (blueprint `def:reversal-cancel-cell`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a consistent filler set on `E` defined at every marked generator, `F` a
family of `(k+1)`-cells of `C_k`, `n ≥ 0`, `Y` a model, `K : Cyl(∂D^n, ∅) → Y` and `x` an `n`-cell
of `Y` with `K ∘ β = g_x ∘ b_n`. The cancellation cell is `ω_{x,K} = Ξ_{g_x,K}(F_n^{-1})`, the image
of the reversal of `F_n` under the homotopy extension of `(g_x, K)`. -/
noncomputable def cancelA (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    {n : Nat} {Y : Mod E.ext} (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (x : Y.val.Cell n)
    (hx : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n)) :
    Y.val.Cell (n + 1) :=
  (globeExtension hΘ Φ hΦ htot (homOfCell x) K hx).app _ (O.reversal _ (F n))

/-- **Cancellation, forward then reversed**, the source (blueprint `lem:reversal-cancel-cell`).
Under the hypotheses of `cancelA`, if `(F, R)` is a family of reversal cells, then `ω_{x,K}` starts
at `x`: `F_n^{-1}` starts at `t(F_n) = β_n(γ_n)`, and `Ξ_{g_x,K} ∘ β_n = g_x`
(`lem:globe-homotopy-extension`). -/
theorem cancelA_src (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (x : Y.val.Cell n)
    (hx : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n)) :
    Y.val.src (cancelA hΘ Φ hΦ htot F K x hx) = x :=
  Eq.trans (Presheaf.map_src _ _).symm (Eq.trans (congrArg (PresheafHom.app _ _)
    (Eq.trans (O.reversal_src _ _) (hFR n).2.1)) (Eq.trans (PresheafHom.congr_app
      (globeExtension_comp_bot hΘ Φ hΦ htot (homOfCell x) K hx) _ (globeCell E.ext n))
      (homOfCell_globeCell x)))

/-- **Cancellation, forward then reversed**, the target (blueprint `lem:reversal-cancel-cell`).
Under the hypotheses of `cancelA_src`, `ω_{x,K}` ends at `(x^K)^{K ∘ r^∂_n}`. The cell `F_n^{-1}`
ends at `s(F_n) = (s(ν_{γ_n}))^{ν̄_n}`, which is `((β_n(γ_n))^{K_C})^{K_C ∘ r^∂_n}`
(`lem:generic-middle-cell`, `lem:sphere-reversal` (c)); `Ξ = Ξ_{g_x,K}` carries it to
`(Ξ(β_n(γ_n))^{Ξ ∘ K_C})^{Ξ ∘ K_C ∘ r^∂_n}` (`lem:boundary-conjugate-natural`, at
`(β_n(γ_n))^{K_C}`, whose boundary is the top of `K_C`, `lem:boundary-conjugate` (a), and at
`β_n(γ_n)`), with `Ξ ∘ K_C = K` and `Ξ(β_n(γ_n)) = x` (`lem:globe-homotopy-extension`). -/
theorem cancelA_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (x : Y.val.Cell n)
    (hx : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n)) :
    Y.val.tgt (cancelA hΘ Φ hΦ htot F K x hx)
      = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
          (Nat.le_refl n) (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) x) := by
  -- Abbreviations: `Ξ`, the bottom `β_n(γ_n)` and the boundary of the conjugate by `K_C`.
  have hx₀ := comp_bot_homOfCell (bdryCylIncl hΘ Φ hΦ htot n) (bdryCyl hΘ Φ hΦ htot n).datum.bot
    (globeCyl hΘ Φ hΦ htot n).datum.bot (complexCylMap_comp_bot hΘ Φ hΦ htot _)
  have hx₁ := Eq.trans (comp_sphereRev_bot hΘ Φ hΦ htot F R hFR (bdryCylIncl hΘ Φ hΦ htot n))
    (bdryConj_bdry hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) _ hx₀).symm
  have hXi := globeExtension_comp_bdry hΘ Φ hΦ htot (homOfCell x) K hx
  have hbot : (globeExtension hΘ Φ hΦ htot (homOfCell x) K hx).app _
      ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)) = x :=
    Eq.trans (PresheafHom.congr_app (globeExtension_comp_bot hΘ Φ hΦ htot (homOfCell x) K hx) _
      (globeCell E.ext n)) (homOfCell_globeCell x)
  -- The target of `F_n^{-1}`.
  have hF : (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (O.reversal _ (F n))
      = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n)
          (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n)
        (bdryConj hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) (Nat.le_refl n)
          ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n))) :=
    Eq.trans (O.reversal_tgt _ _) (Eq.trans (hFR n).1 (Eq.trans (congrArg (fun z =>
      Model.conjugate O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
        (globeCyl hΘ Φ hΦ htot n).cx.model (globeCell E.ext n) z (revFamily hΘ Φ hΦ htot R n))
      (globeMid_src hΘ Φ hΦ htot n)) (bdryConj_sphereRev hΘ Φ hΦ htot F R hFR _ _).symm))
  refine Eq.trans (Presheaf.map_tgt _ _).symm (Eq.trans (congrArg (PresheafHom.app _ _) hF) ?_)
  refine Eq.trans (map_bdryConj hΘ Φ hΦ htot _ _ _ hx₁) ?_
  refine Eq.trans (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n))
    (map_bdryConj hΘ Φ hΦ htot _ _ _ hx₀)) ?_
  rw [← (modelCat E.ext).assoc, hXi, hbot]

/-- **Cancellation, forward then reversed**, naturality (blueprint `lem:reversal-cancel-cell`).
Under the hypotheses of `cancelA`, for a morphism of models `g : Y → Y'`, `g(ω_{x,K}) = ω_{g(x), g ∘
K}`: by the naturality of the homotopy extension, `g ∘ Ξ_{g_x,K} = Ξ_{g ∘ g_x, g ∘ K}`, and `g ∘ g_x
= g_{g(x)}`. The hypothesis `hx'` holds whenever `hx` does; it is an argument because the right side
needs it. -/
theorem map_cancelA (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    {n : Nat} {Y Y' : Mod E.ext} (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (x : Y.val.Cell n)
    (hx : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n))
    (g : (modelCat E.ext).Hom Y Y')
    (hx' : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (g.app _ x)) ((boundaryInclusionFamily E.ext).map n)) :
    g.app _ (cancelA hΘ Φ hΦ htot F K x hx)
      = cancelA hΘ Φ hΦ htot F ((modelCat E.ext).comp g K) (g.app _ x) hx' := by
  have hK' : (modelCat E.ext).comp ((modelCat E.ext).comp g K) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp ((modelCat E.ext).comp g (homOfCell x))
        ((boundaryInclusionFamily E.ext).map n) :=
    Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp g) hx)
      ((modelCat E.ext).assoc _ _ _).symm)
  have h := Eq.trans (comp_globeExtension hΘ Φ hΦ htot (homOfCell x) K hx g hK')
    (globeExtension_congr hΘ Φ hΦ htot _ (comp_homOfCell g x) hK' hx')
  exact PresheafHom.congr_app h _ (O.reversal _ (F n))

end HomotopyHypothesis.GlobeCylinders
