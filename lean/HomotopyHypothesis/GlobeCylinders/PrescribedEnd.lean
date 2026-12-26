import HomotopyHypothesis.GlobeCylinders.PrescribedEndCells
import HomotopyHypothesis.GlobeCylinders.TargetFillers
import HomotopyHypothesis.SourceAttachments.Injective

/-!
# Prescribed-end lifting for the cylinders of models

This file formalizes `thm:coherator-prescribed-end-lifting` (section "The ball cylinders of models",
`sec:globecylinders-ballcylinders`). Let `Θ` be a globular completion, `E` a presented extension over
`Θ` with composition operations `O` on its globular extension, such that the globular extension has
fillers and `O` has left-inverse cells, `Φ` a consistent filler set on `E` defined at every marked
generator, and `χ` a family of constant cells. The cylinders of models have prescribed-end lifting
(`hasPrescribedEndLifting_modelBallCylinders`). Unfolded (`exists_lift_globeCyl`): for a
`J_σ`-injective morphism of models `q : X → Y`, `n ≥ 0` and morphisms `G : C_n → Y`,
`K : Cyl(∂D^n, ∅) → X`, `a : D^n → X` with `q ∘ K = G ∘ K_C`, `q ∘ a = G ∘ θ` and
`K ∘ θ_∂ = a ∘ b_n`, there is `G' : C_n → X` with `q ∘ G' = G`, `G' ∘ K_C = K` and `G' ∘ θ = a`.

The proof follows the blueprint: two liftings along source inclusions, of the images under `G` of
the cells `Λ_n^{-1}` and `Π_n` of `C_n` (`def:prescribed-end-cells`; `Π_n` is a filler from `M_n` to
`ν`, `cor:globe-cylinder-fillers`). With `w = a(γ_n)` and `L = K ∘ r`:
- the first lift `e` of `G(Λ_n^{-1})` starts at `w^L` (`exists_lift_prescribedEndCell`); let `b` be its
  target;
- the computed middle cell `μ = ω'_{w,K} ∗_n (e^{-1})^K` runs from `b^K` to `w`, and
  `q(μ) = G(M_n)` (`map_prescribedEndMid_lift`), by the naturality of the cancellation cell, of
  conjugation, of composites and of reversals;
- the second lift `Ψ` of `G(Π_n)` starts at `μ`, and its target `m` is the middle cell of the lift
  `G'`, the lift of the cylinder datum `Ξ̄_{g_b, a}(K, m)` (`lem:globe-datum-of-homotopy`); it
  lies over `G` by `lem:globe-datum-natural` and `lem:globe-datum-of-morphism`.

The notation is that of PrescribedEndCells.lean. `(sourceInclusionFamily E).Inj q` says that `q` is
`J_σ`-injective (`def:injective`); its reading in cells is `inj_sourceInclusionFamily_iff`
(`lem:injective-cells` (2)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The source and the target of an `(n+1)`-cell `h` have the same boundary: `g_{s h} ∘ b_n =
g_{t h} ∘ b_n` (`lem:presheaf-src-tgt-parallel`, `lem:presheaf-parallel-bdry`,
`lem:boundary-inclusion-square`). No node of its own. -/
theorem comp_bdry_src_eq_tgt {Y : Mod E.ext} {n : Nat} (h : Y.val.Cell (n + 1)) :
    (modelCat E.ext).comp (homOfCell (Y.val.src h)) ((boundaryInclusionFamily E.ext).map n)
      = (modelCat E.ext).comp (homOfCell (Y.val.tgt h)) ((boundaryInclusionFamily E.ext).map n) :=
  ((homOfCell_comp_bdry_eq_iff (Y.val.tgt h) _).mpr
    (Eq.trans (Presheaf.bdryOf_eq_of_parallel n _ _ (Presheaf.parallel_src_tgt Y.val n h)).symm
      ((homOfCell_comp_bdry_eq_iff (Y.val.src h) _).mp rfl))).symm

/-- The cancellation cell in the other order depends on its arguments only through their values.
No node of its own. -/
theorem cancelB_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    {K K' : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y} {t t' : Y.val.Cell n}
    (hK : K = K') (ht : t = t')
    (h : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell t) ((boundaryInclusionFamily E.ext).map n))
    (h' : (modelCat E.ext).comp K' (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp (homOfCell t') ((boundaryInclusionFamily E.ext).map n)) :
    cancelB hΘ Φ hΦ htot F R hFR K t h = cancelB hΘ Φ hΦ htot F R hFR K' t' h' := by
  subst hK
  subst ht
  rfl

/-- The first lift (Steps 1 and 2 of the proof of `thm:coherator-prescribed-end-lifting`; no node of
its own). Under the hypotheses of `exists_lift_globeCyl`, with a family of reversal cells `(F, R)`,
`w = a(γ_n)` and `L = K ∘ r^∂_n`: `G` carries the source `(θ(γ_n))^{K_C ∘ r}` of `Λ_n^{-1}` to
`(q w)^{q ∘ L} = q(w^L)` (`lem:boundary-conjugate-natural`, with `G ∘ K_C = q ∘ K` and
`G(θ(γ_n)) = q(w)`), so `J_σ`-injectivity gives an `(n+1)`-cell `e` of `X` with `s(e) = w^L` and
`q(e) = G(Λ_n^{-1})` (`lem:injective-cells` (2)). -/
theorem exists_lift_prescribedEndCell (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {X Y : Mod E.ext} (q : (modelCat E.ext).Hom X Y)
    (hq : (sourceInclusionFamily E.ext).Inj q) {n : Nat}
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model X)
    (a : (modelCat E.ext).Hom (globeModel E.ext n) X)
    (hGK : (modelCat E.ext).comp q K = (modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n))
    (hGa : (modelCat E.ext).comp q a = (modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top)
    (hKa : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp a ((boundaryInclusionFamily E.ext).map n)) :
    ∃ e : X.val.Cell (n + 1),
      X.val.src e = bdryConj hΘ Φ hΦ htot
        ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n)
        (a.app _ (globeCell E.ext n)) ∧
      q.app _ e = G.app _ (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n)) := by
  -- The boundary of `w` is the bottom of `L`, and that of `θ(γ_n)` the bottom of `K_C ∘ r`.
  have ht := comp_bot_homOfCell K (bdryCyl hΘ Φ hΦ htot n).datum.top a hKa
  have hL := (cancelB_bdry hΘ Φ hΦ htot F R hFR K _ ht).1
  have hθ := Eq.trans (comp_sphereRev_bot hΘ Φ hΦ htot F R hFR (bdryCylIncl hΘ Φ hΦ htot n))
    (bdryCylIncl_comp_top_eq hΘ Φ hΦ htot n)
  -- `G ∘ (K_C ∘ r) = q ∘ (K ∘ r)` and `G(θ(γ_n)) = q(w)`.
  have hGL : (modelCat E.ext).comp G ((modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n)
      (sphereRev hΘ Φ hΦ htot F R hFR n))
      = (modelCat E.ext).comp q ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) :=
    Eq.trans ((modelCat E.ext).assoc _ _ _).symm (Eq.trans (congrArg (fun f =>
      (modelCat E.ext).comp f (sphereRev hΘ Φ hΦ htot F R hFR n)) hGK.symm)
      ((modelCat E.ext).assoc _ _ _))
  have hGθ : G.app _ ((globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n))
      = q.app _ (a.app _ (globeCell E.ext n)) :=
    (PresheafHom.congr_app hGa _ (globeCell E.ext n)).symm
  -- Step 1: `G` carries the source of `Λ_n^{-1}` to `q(t^L)`.
  have hsrc : Y.val.src (G.app _ (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n)))
      = q.app _ (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (Nat.le_refl n) (a.app _ (globeCell E.ext n))) := by
    refine Eq.trans (Presheaf.map_src G _).symm ?_
    refine Eq.trans (congrArg (G.app _) (Eq.trans (O.reversal_src _ _)
      (prescribedEndCell_src_tgt hΘ Φ hΦ htot F R hFR n).2)) ?_
    refine Eq.trans (map_bdryConj hΘ Φ hΦ htot _ G _ hθ) ?_
    refine Eq.trans ?_ (map_bdryConj hΘ Φ hΦ htot _ q _ hL).symm
    rw [hGL, hGθ]
  -- Step 2: the first lift, along the source inclusion `j_n`.
  exact (inj_sourceInclusionFamily_iff q).mp hq n _ _ hsrc

/-- The computed middle cell lies over `M_n` (Step 3 of the proof of
`thm:coherator-prescribed-end-lifting`; no node of its own). Under the hypotheses of
`exists_lift_prescribedEndCell` without `hq`, let `e` be an `(n+1)`-cell of `X` with `s(e) = w^L` and
`q(e) = G(Λ_n^{-1})`. Then `ω'_{w,K}` and `(e^{-1})^K` are composable, and their composite
`μ = ω'_{w,K} ∗_n (e^{-1})^K` satisfies `q(μ) = G(M_n)`: `q` and `G` preserve composites and
reversals (`lem:ops-composites-natural`), conjugates (`lem:boundary-conjugate-natural`) and the
cancellation cells (`lem:reversal-cancel-cell-top`), and `q ∘ K = G ∘ K_C`, `q(w) = G(θ(γ_n))`. -/
theorem map_prescribedEndMid_lift (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {X Y : Mod E.ext} (q : (modelCat E.ext).Hom X Y)
    {n : Nat} (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model X)
    (a : (modelCat E.ext).Hom (globeModel E.ext n) X)
    (hGK : (modelCat E.ext).comp q K = (modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n))
    (hGa : (modelCat E.ext).comp q a = (modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top)
    (hKa : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp a ((boundaryInclusionFamily E.ext).map n))
    (e : X.val.Cell (n + 1))
    (hes : X.val.src e = bdryConj hΘ Φ hΦ htot
      ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n)
      (a.app _ (globeCell E.ext n)))
    (heq : q.app _ e = G.app _ (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n))) :
    X.val.src (cancelB hΘ Φ hΦ htot F R hFR K (a.app _ (globeCell E.ext n))
        (comp_bot_homOfCell K _ a hKa))
        = X.val.tgt (bdryConj hΘ Φ hΦ htot K (Nat.le_succ n) (O.reversal X e)) ∧
      q.app _ (O.whiskerL X (Nat.lt_succ_self n) (cancelB hΘ Φ hΦ htot F R hFR K
        (a.app _ (globeCell E.ext n)) (comp_bot_homOfCell K _ a hKa))
        (bdryConj hΘ Φ hΦ htot K (Nat.le_succ n) (O.reversal X e)))
        = G.app _ (prescribedEndMid hΘ Φ hΦ htot F R hFR n) := by
  have ht := comp_bot_homOfCell K (bdryCyl hΘ Φ hΦ htot n).datum.top a hKa
  have hb := cancelB_bdry hΘ Φ hΦ htot F R hFR K _ ht
  -- The two cells of `μ` are composable.
  have hc : X.val.src (cancelB hΘ Φ hΦ htot F R hFR K (a.app _ (globeCell E.ext n)) ht)
      = X.val.tgt (bdryConj hΘ Φ hΦ htot K (Nat.le_succ n) (O.reversal X e)) :=
    Eq.trans (cancelB_src_tgt hΘ Φ hΦ htot F R hFR K _ ht).1
      (Eq.trans (congrArg (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n))
        (Eq.trans hes.symm (O.reversal_tgt X e).symm))
        (bdryConj_src_tgt hΘ Φ hΦ htot K (O.reversal X e)).2.symm)
  -- The boundary of the source of `e^{-1}`, the target of `e`, is the bottom of `K`.
  have hKe : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (X.val.src (O.reversal X e)))
        ((boundaryInclusionFamily E.ext).map n) :=
    Eq.trans hb.2.1 (Eq.trans (congrArg (fun z => (modelCat E.ext).comp (homOfCell z)
      ((boundaryInclusionFamily E.ext).map n)) hes.symm) (Eq.trans (comp_bdry_src_eq_tgt e)
      (congrArg (fun z => (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n))
        (O.reversal_src X e).symm)))
  -- The same facts inside `M_n`.
  have hcM := prescribedEndMid_composable hΘ Φ hΦ htot F R hFR n
  have hh₀ : (modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell ((globeCyl hΘ Φ hΦ htot n).cx.model.val.src (O.reversal _
        (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n))))) ((boundaryInclusionFamily E.ext).map n) :=
    Eq.trans (bdryCylIncl_comp_bot_eq hΘ Φ hΦ htot n) (congrArg (fun z => (modelCat E.ext).comp
      (homOfCell z) ((boundaryInclusionFamily E.ext).map n)) hcM.1.symm)
  have hqt : q.app _ (a.app _ (globeCell E.ext n))
      = G.app _ ((globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n)) :=
    PresheafHom.congr_app hGa _ (globeCell E.ext n)
  refine ⟨hc, Eq.trans (O.whiskerL_map q (Nat.lt_succ_self n) _ _ hc)
    (Eq.trans ?_ (O.whiskerL_map G (Nat.lt_succ_self n) _ _ hcM.2).symm)⟩
  refine congr (congrArg (O.whiskerL Y (Nat.lt_succ_self n)) ?_) ?_
  · -- The cancellation cells: `q(ω'_{w,K}) = ω'_{q w, q ∘ K} = ω'_{G θ(γ_n), G ∘ K_C}`
    -- `= G(ω'_{θ(γ_n), K_C})`.
    refine Eq.trans (map_cancelB hΘ Φ hΦ htot F R hFR K _ ht q (comp_bot_map K _ _ q ht)) ?_
    refine Eq.trans (cancelB_congr hΘ Φ hΦ htot F R hFR hGK hqt _
      (comp_bot_map _ _ _ G (bdryCylIncl_comp_top_eq hΘ Φ hΦ htot n))) ?_
    exact (map_cancelB hΘ Φ hΦ htot F R hFR _ _ (bdryCylIncl_comp_top_eq hΘ Φ hΦ htot n) G
      (comp_bot_map _ _ _ G (bdryCylIncl_comp_top_eq hΘ Φ hΦ htot n))).symm
  · -- The conjugates: `q((e^{-1})^K) = (q(e)^{-1})^{q ∘ K} = (G(Λ_n^{-1})^{-1})^{G ∘ K_C}
    -- = G(((Λ_n^{-1})^{-1})^{K_C})`.
    refine Eq.trans (map_bdryConj_succ hΘ Φ hΦ htot K q (O.reversal X e) hKe) ?_
    refine Eq.trans (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_succ n))
      (Eq.trans (O.reversal_map q e) (congrArg (O.reversal Y) heq))) ?_
    refine Eq.trans (congrArg (fun L => bdryConj hΘ Φ hΦ htot L (Nat.le_succ n)
      (O.reversal Y (G.app _ (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n)))))
      hGK) ?_
    refine Eq.trans (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_succ n))
      (O.reversal_map G (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n))).symm) ?_
    exact (map_bdryConj_succ hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) G _ hh₀).symm

/-- **Prescribed-end lifting for the cylinders of models**, unfolded (the statement of
`thm:coherator-prescribed-end-lifting` read through `def:model-ball-cylinders` and
`def:prescribed-end-lifting`; no node of its own). Let `Θ` be a globular completion, `E` a presented
extension over `Θ` with composition operations `O` on its globular extension, such that the globular
extension has fillers (`hfill`) and `O` has left-inverse cells (`hO`), `Φ` a consistent filler set on
`E` defined at every marked generator, `q : X → Y` a `J_σ`-injective morphism of models, `n ≥ 0`, and
`G : C_n → Y`, `K : Cyl(∂D^n, ∅) → X`, `a : D^n → X` morphisms of models with `q ∘ K = G ∘ K_C`,
`q ∘ a = G ∘ θ` and `K ∘ θ_∂ = a ∘ b_n`. Then there is `G' : C_n → X` with `q ∘ G' = G`,
`G' ∘ K_C = K` and `G' ∘ θ = a`.

Proof: choose a family of reversal cells (`lem:reversal-cells` (1)) and a filler `Π_n` from `M_n` to
`ν` (`cor:globe-cylinder-fillers`; `M_n` and `ν` are parallel by `lem:prescribed-end-cells` and
`lem:generic-middle-cell`). The first lift `e` of `G(Λ_n^{-1})` and the computed middle cell `μ` are
those of `exists_lift_prescribedEndCell` and `map_prescribedEndMid_lift`. The second lift `Ψ` of
`G(Π_n)` starts at `μ`; its target `m` is parallel to `μ`, so it runs from `b^K` to `a(γ_n)`, where `b`
is the target of `e`, and
`q(m) = G(ν)`. The lift `G'` of `Ξ̄_{g_b, a}(K, m)` (compatible by `lem:globe-extension-datum`)
has `G' ∘ K_C = K` and `G' ∘ θ = a` (`lem:globe-datum-of-homotopy`), and `q ∘ G'` is the lift of
`Ξ̄_{q ∘ g_b, q ∘ a}(q ∘ K, q(m))` (`lem:globe-datum-natural`), whose data are those of `G`, so
it is `G` (`lem:globe-datum-of-morphism`). -/
theorem exists_lift_globeCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells) {X Y : Mod E.ext}
    (q : (modelCat E.ext).Hom X Y) (hq : (sourceInclusionFamily E.ext).Inj q) (n : Nat)
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model X)
    (a : (modelCat E.ext).Hom (globeModel E.ext n) X)
    (hGK : (modelCat E.ext).comp q K = (modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n))
    (hGa : (modelCat E.ext).comp q a = (modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top)
    (hKa : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp a ((boundaryInclusionFamily E.ext).map n)) :
    ∃ G' : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model X,
      (modelCat E.ext).comp q G' = G ∧
        (modelCat E.ext).comp G' (bdryCylIncl hΘ Φ hΦ htot n) = K ∧
          (modelCat E.ext).comp G' (globeCyl hΘ Φ hΦ htot n).datum.top = a := by
  refine Exists.elim (exists_isReversalCells hΘ Φ hΦ htot hfill hO)
    (fun F hF => Exists.elim hF (fun R hFR => ?_))
  -- The filler `Π_n` from `M_n` to `ν`, written `P` (`Π` is a keyword of Lean).
  have hM := prescribedEndMid_src_tgt hΘ Φ hΦ htot F R hFR n
  refine Exists.elim (hasCellFillers_globeCyl hΘ Φ hΦ htot hfill hO n (n + 1)
    (prescribedEndMid hΘ Φ hΦ htot F R hFR n) (globeMid hΘ Φ hΦ htot n)
    ⟨Eq.trans hM.1 (globeMid_src hΘ Φ hΦ htot n).symm, Eq.trans hM.2 (globeMid_tgt hΘ Φ hΦ htot n).symm⟩)
    (fun P hP => ?_)
  -- Steps 1 and 2: the first lift `e`; its target is `b`.
  refine Exists.elim (exists_lift_prescribedEndCell hΘ Φ hΦ htot F R hFR q hq G K a hGK hGa hKa)
    (fun e he => ?_)
  -- Step 3: the computed middle cell `μ` lies over `M_n`.
  have hμ := map_prescribedEndMid_lift hΘ Φ hΦ htot F R hFR q G K a hGK hGa hKa e he.1 he.2
  -- Step 4: the second lift `Ψ`, along the source inclusion `j_{n+1}`.
  refine Exists.elim ((inj_sourceInclusionFamily_iff q).mp hq (n + 1) _ (G.app _ P)
    (Eq.trans (Presheaf.map_src G P).symm (Eq.trans (congrArg (G.app _) hP.1) hμ.2.symm)))
    (fun Ψ hΨ => ?_)
  have ht := comp_bot_homOfCell K (bdryCyl hΘ Φ hΦ htot n).datum.top a hKa
  have hpar := Presheaf.parallel_src_tgt X.val (n + 1) Ψ
  -- The boundary of the target `b` of `e` is the bottom of `K`.
  have hKb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (X.val.tgt e)) ((boundaryInclusionFamily E.ext).map n) :=
    Eq.trans (cancelB_bdry hΘ Φ hΦ htot F R hFR K _ ht).2.1 (Eq.trans (congrArg (fun z =>
      (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n)) he.1.symm)
      (comp_bdry_src_eq_tgt e))
  -- The middle cell `m = t(Ψ)` runs from `b^K` to `a(γ_n)` and lies over `ν`.
  have hms : X.val.src (X.val.tgt Ψ) = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n)
      ((homOfCell (X.val.tgt e)).app _ (globeCell E.ext n)) :=
    Eq.trans hpar.1.symm (Eq.trans (congrArg X.val.src hΨ.1) (Eq.trans
      (O.whiskerL_src_base _ _ _ hμ.1) (Eq.trans (bdryConj_src_tgt hΘ Φ hΦ htot K _).1
      (congrArg (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n)) (Eq.trans (O.reversal_src X e)
        (homOfCell_globeCell (X.val.tgt e)).symm)))))
  have hmt : X.val.tgt (X.val.tgt Ψ) = a.app _ (globeCell E.ext n) :=
    Eq.trans hpar.2.symm (Eq.trans (congrArg X.val.tgt hΨ.1) (Eq.trans
      (O.whiskerL_tgt_base _ _ _ hμ.1) (cancelB_src_tgt hΘ Φ hΦ htot F R hFR K _ ht).2))
  have hqm : q.app _ (X.val.tgt Ψ) = G.app _ (globeMid hΘ Φ hΦ htot n) :=
    Eq.trans (Presheaf.map_tgt q Ψ) (Eq.trans (congrArg Y.val.tgt hΨ.2)
      (Eq.trans (Presheaf.map_tgt G P).symm (congrArg (G.app _) hP.2)))
  -- `q ∘ g_b = G ∘ β`: `q(b) = t(G(Λ_n^{-1})) = G(s(Λ_n)) = G(β(γ_n))`.
  have hqb : (modelCat E.ext).comp q (homOfCell (X.val.tgt e))
      = (modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot :=
    Eq.trans (comp_homOfCell q _) (Eq.trans (congrArg homOfCell (Eq.trans (Presheaf.map_tgt q e)
      (Eq.trans (congrArg Y.val.tgt he.2) (Eq.trans (Presheaf.map_tgt G _).symm
        (congrArg (G.app _) (Eq.trans (O.reversal_tgt _ _)
          (prescribedEndCell_src_tgt hΘ Φ hΦ htot F R hFR n).1))))))
      (homOfCell_cellOfHom ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot)))
  -- Step 5: the lift `G'` of `Ξ̄_{g_b, a}(K, m)`.
  have hd := isCompatible_extensionDatum hΘ Φ hΦ htot (homOfCell (X.val.tgt e)) a K (X.val.tgt Ψ)
    hKb hKa hms hmt
  refine ⟨(globeCyl hΘ Φ hΦ htot n).lift _ hd, ?_,
    extensionLift_comp_bdry hΘ Φ hΦ htot _ a K _ hKb hKa hd,
    (extensionLift_comp_bot_top hΘ Φ hΦ htot _ a K _ hd).2⟩
  -- Step 6: `G'` lies over `G`.
  refine Eq.trans (comp_lift_extensionDatum hΘ Φ hΦ htot _ a K _ hKb hKa hms hmt q) ?_
  exact Eq.trans (extensionLift_congr hΘ Φ hΦ htot hqb hGa hGK hqm _ _)
    (eq_lift_extensionDatum hΘ Φ hΦ htot G).symm

end HomotopyHypothesis.GlobeCylinders

namespace HomotopyHypothesis.Model

open CategoryTheory Globular FillerSet GlobeCylinders

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Prescribed-end lifting for the cylinders of models** (blueprint
`thm:coherator-prescribed-end-lifting`). Let `Θ` be a globular completion, `E` a presented extension
over `Θ` with composition operations `O` on its globular extension, such that the globular
extension has fillers (`hfill`) and `O` has left-inverse cells (`hO`), `Φ` a consistent filler set
on `E` defined at every marked generator, and `χ` a family of constant cells. Then the cylinders of
models (`def:model-ball-cylinders`) have prescribed-end lifting (`def:prescribed-end-lifting`). The
property does not involve the projection and the collapse, so `χ` enters only through the
cylinders. -/
theorem hasPrescribedEndLifting_modelBallCylinders (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells) :
    (modelBallCylinders hΘ Φ hΦ htot χ hχ).HasPrescribedEndLifting :=
  fun q hq n G K a hGK hGa hKa => exists_lift_globeCyl hΘ Φ hΦ htot hfill hO q hq n G K a hGK hGa hKa

end HomotopyHypothesis.Model
