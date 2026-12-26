import HomotopyHypothesis.GlobeCylinders.CancellationTop

/-!
# The cells of the prescribed-end lifting

This file formalizes `def:prescribed-end-cells` and `lem:prescribed-end-cells` (section "The ball
cylinders of models", `sec:globecylinders-ballcylinders`). Let `Θ`, `E`, `O`, `Φ` be as in the
standing hypotheses, `(F, R)` a family of reversal cells and `n ≥ 0`. Write `C_n = Cyl(D^n, ∅)`, with
bottom `β` and top `θ`, `K_C = (b_n)_♯` for its canonical boundary homotopy, `ν = ν_{γ_n}` for its
generic middle cell and `r = r^∂_n` for the reversal of the cylinder of the boundary. Two
`(n+1)`-cells of `C_n` are fixed:
- `Λ_n = ν^{K_C ∘ r} ∗_n ω_{β(γ_n), K_C}` (`prescribedEndCell`), from `β(γ_n)` to
  `(θ(γ_n))^{K_C ∘ r}`;
- `M_n = ω'_{θ(γ_n), K_C} ∗_n ((Λ_n^{-1})^{-1})^{K_C}` (`prescribedEndMid`), from `(β(γ_n))^{K_C}` to
  `θ(γ_n)`, so that `M_n` and `ν` are parallel (`prescribedEndCell_src_tgt`,
  `prescribedEndMid_src_tgt`).
The proof of the prescribed-end lifting (`PrescribedEnd.lean`) lifts the images of `Λ_n^{-1}` and of a
filler from `M_n` to `ν`. The double reversal in `M_n` is not simplified: a morphism of models
carries `Λ_n^{-1}` to a cell whose lift `e` enters the lifted middle cell through `(e^{-1})^K`.

The notation is that of Cancellation.lean and CancellationTop.lean; `bdryCylIncl` is `K_C`, `globeMid`
is `ν`, `sphereRev` is `r`, `cancelA` and `cancelB` are the cancellation cells `ω` and `ω'`, and
`O.whiskerL Y (Nat.lt_succ_self n) m x` is the composite `m ∗_n x` (`def:ops-composites`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The bottom of the canonical boundary homotopy is the boundary of `β(γ_n)`: `K_C ∘ β_∂ = g_{β(γ_n)} ∘
b_n` (`lem:complex-cylinder-maps` (a), `lem:globe-model-represents`). No node of its own. -/
theorem bdryCylIncl_comp_bot_eq (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    (modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n) (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp
        (homOfCell ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)))
        ((boundaryInclusionFamily E.ext).map n) :=
  comp_bot_homOfCell _ _ _ (complexCylMap_comp_bot hΘ Φ hΦ htot _)

/-- The top of the canonical boundary homotopy is the boundary of `θ(γ_n)`: `K_C ∘ θ_∂ = g_{θ(γ_n)} ∘
b_n` (`lem:complex-cylinder-maps` (a), `lem:globe-model-represents`). No node of its own. -/
theorem bdryCylIncl_comp_top_eq (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    (modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n) (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp
        (homOfCell ((globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n)))
        ((boundaryInclusionFamily E.ext).map n) :=
  comp_bot_homOfCell _ _ _ (complexCylMap_comp_top hΘ Φ hΦ htot _)

/-- **The cells of the prescribed-end lifting**, the first cell (blueprint `def:prescribed-end-cells`
(1)). Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition
operations `O` on its globular extension, `Φ` a consistent filler set on `E` defined at every marked
generator, `(F, R)` a family of reversal cells and `n ≥ 0`. The `(n+1)`-cell
`Λ_n = ν^{K_C ∘ r} ∗_n ω_{β(γ_n), K_C}` of `C_n`: the composite of the conjugate of the generic middle
cell by `K_C ∘ r^∂_n` after the cancellation cell of `β(γ_n)` and `K_C`. -/
noncomputable def prescribedEndCell (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.Cell (n + 1) :=
  O.whiskerL (globeCyl hΘ Φ hΦ htot n).cx.model (Nat.lt_succ_self n)
    (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n)
      (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_succ n) (globeMid hΘ Φ hΦ htot n))
    (cancelA hΘ Φ hΦ htot F (bdryCylIncl hΘ Φ hΦ htot n)
      ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n))
      (bdryCylIncl_comp_bot_eq hΘ Φ hΦ htot n))

/-- **The cells of the prescribed-end lifting**, the second cell (blueprint `def:prescribed-end-cells`
(2)). Under the hypotheses of `prescribedEndCell`, the `(n+1)`-cell
`M_n = ω'_{θ(γ_n), K_C} ∗_n ((Λ_n^{-1})^{-1})^{K_C}` of `C_n`: the composite of the cancellation cell in
the other order of `θ(γ_n)` and `K_C` after the conjugate by `K_C` of the double reversal of `Λ_n`. -/
noncomputable def prescribedEndMid (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.Cell (n + 1) :=
  O.whiskerL (globeCyl hΘ Φ hΦ htot n).cx.model (Nat.lt_succ_self n)
    (cancelB hΘ Φ hΦ htot F R hFR (bdryCylIncl hΘ Φ hΦ htot n)
      ((globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n))
      (bdryCylIncl_comp_top_eq hΘ Φ hΦ htot n))
    (bdryConj hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) (Nat.le_succ n)
      (O.reversal _ (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n))))

/-- **The cells of the prescribed-end lifting**, the first cell (blueprint `lem:prescribed-end-cells`
(1)). Under the hypotheses of `prescribedEndCell`, `Λ_n` runs from `β(γ_n)` to
`(θ(γ_n))^{K_C ∘ r^∂_n}`: `ν^{K_C ∘ r}` runs from `((β(γ_n))^{K_C})^{K_C ∘ r}`, where
`ω_{β(γ_n), K_C}` ends, to `(θ(γ_n))^{K_C ∘ r}` (`lem:generic-middle-cell`, `lem:boundary-conjugate`
(b), `lem:reversal-cancel-cell`), and the composite is that of composable cells
(`lem:ops-composites-faces` (1)). -/
theorem prescribedEndCell_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.src (prescribedEndCell hΘ Φ hΦ htot F R hFR n)
        = (globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n) ∧
      (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (prescribedEndCell hΘ Φ hΦ htot F R hFR n)
        = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n)
          (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_refl n)
          ((globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n)) := by
  -- The two cells are composable: `ν^{K_C ∘ r}` starts where `ω_{β(γ_n), K_C}` ends.
  have hc : (globeCyl hΘ Φ hΦ htot n).cx.model.val.src
      (bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n)
        (sphereRev hΘ Φ hΦ htot F R hFR n)) (Nat.le_succ n) (globeMid hΘ Φ hΦ htot n))
      = (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (cancelA hΘ Φ hΦ htot F
        (bdryCylIncl hΘ Φ hΦ htot n) ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n))
        (bdryCylIncl_comp_bot_eq hΘ Φ hΦ htot n)) :=
    Eq.trans (bdryConj_src_tgt hΘ Φ hΦ htot _ _).1
      (Eq.trans (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n)) (globeMid_src hΘ Φ hΦ htot n))
        (cancelA_tgt hΘ Φ hΦ htot F R hFR _ _ (bdryCylIncl_comp_bot_eq hΘ Φ hΦ htot n)).symm)
  exact ⟨Eq.trans (O.whiskerL_src_base _ _ _ hc)
      (cancelA_src hΘ Φ hΦ htot F R hFR _ _ (bdryCylIncl_comp_bot_eq hΘ Φ hΦ htot n)),
    Eq.trans (O.whiskerL_tgt_base _ _ _ hc) (Eq.trans (bdryConj_src_tgt hΘ Φ hΦ htot _ _).2
      (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n)) (globeMid_tgt hΘ Φ hΦ htot n)))⟩

/-- The two cells of `M_n` are composable, and the double reversal `(Λ_n^{-1})^{-1}` starts at
`β(γ_n)` (`lem:ops-reversal-faces` (1)): the conjugate `((Λ_n^{-1})^{-1})^{K_C}` ends at
`((θ(γ_n))^{K_C ∘ r})^{K_C}`, where `ω'_{θ(γ_n), K_C}` starts (`lem:boundary-conjugate` (b),
`lem:reversal-cancel-cell-top`). A step of `lem:prescribed-end-cells` (2); no node of its own. -/
theorem prescribedEndMid_composable (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.src (O.reversal _ (O.reversal _
        (prescribedEndCell hΘ Φ hΦ htot F R hFR n)))
        = (globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n) ∧
      (globeCyl hΘ Φ hΦ htot n).cx.model.val.src (cancelB hΘ Φ hΦ htot F R hFR
        (bdryCylIncl hΘ Φ hΦ htot n) ((globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n))
        (bdryCylIncl_comp_top_eq hΘ Φ hΦ htot n))
        = (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (bdryConj hΘ Φ hΦ htot
          (bdryCylIncl hΘ Φ hΦ htot n) (Nat.le_succ n)
          (O.reversal _ (O.reversal _ (prescribedEndCell hΘ Φ hΦ htot F R hFR n)))) := by
  have hΛ := prescribedEndCell_src_tgt hΘ Φ hΦ htot F R hFR n
  -- The target of the double reversal is the target of `Λ_n`.
  have ht : (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (O.reversal _ (O.reversal _
      (prescribedEndCell hΘ Φ hΦ htot F R hFR n)))
      = (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (prescribedEndCell hΘ Φ hΦ htot F R hFR n) :=
    Eq.trans (O.reversal_tgt _ _) (O.reversal_src _ _)
  refine ⟨Eq.trans (O.reversal_src _ _) (Eq.trans (O.reversal_tgt _ _) hΛ.1), ?_⟩
  refine Eq.trans (cancelB_src_tgt hΘ Φ hΦ htot F R hFR _ _ _).1 ?_
  refine Eq.trans ?_ (bdryConj_src_tgt hΘ Φ hΦ htot _ _).2.symm
  exact congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n)) (Eq.trans hΛ.2.symm ht.symm)

/-- **The cells of the prescribed-end lifting**, the second cell (blueprint `lem:prescribed-end-cells`
(2)). Under the hypotheses of `prescribedEndCell`, `M_n` runs from `(β(γ_n))^{K_C}` to `θ(γ_n)`, as
the generic middle cell `ν` does (`lem:generic-middle-cell`): the conjugate
`((Λ_n^{-1})^{-1})^{K_C}` starts at `(β(γ_n))^{K_C}` (`lem:boundary-conjugate` (b)) and
`ω'_{θ(γ_n), K_C}` ends at `θ(γ_n)` (`lem:reversal-cancel-cell-top`). -/
theorem prescribedEndMid_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.src (prescribedEndMid hΘ Φ hΦ htot F R hFR n)
        = bdryConj hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) (Nat.le_refl n)
          ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)) ∧
      (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (prescribedEndMid hΘ Φ hΦ htot F R hFR n)
        = (globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n) := by
  have hc := prescribedEndMid_composable hΘ Φ hΦ htot F R hFR n
  exact ⟨Eq.trans (O.whiskerL_src_base _ _ _ hc.2) (Eq.trans (bdryConj_src_tgt hΘ Φ hΦ htot _ _).1
      (congrArg (bdryConj hΘ Φ hΦ htot _ (Nat.le_refl n)) hc.1)),
    Eq.trans (O.whiskerL_tgt_base _ _ _ hc.2) (cancelB_src_tgt hΘ Φ hΦ htot F R hFR _ _ _).2⟩

end HomotopyHypothesis.GlobeCylinders
