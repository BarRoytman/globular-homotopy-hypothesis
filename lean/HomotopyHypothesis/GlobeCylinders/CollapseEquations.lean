import HomotopyHypothesis.GlobeCylinders.Collapse

/-!
# The equations of the collapse

This file proves the three equations of the collapse `ζ_n : Cyl(D^n, ∅) → D^{n+1}` (blueprint
`lem:globe-collapse`): `ζ_n ∘ β = j_n`, `ζ_n ∘ θ = k_n` (`collapse_comp_bot`, `collapse_comp_top`, the
lift carries the datum of the cylinder to the collapse datum), and
`ζ_n ∘ (b_n)_♯ = j_n ∘ b_n ∘ ϖ_{∂D^n}` (`collapse_comp_bdry`). For the last, `ζ_n ∘ (b_n)_♯` is the lift
of the collapse datum pulled back along `b_n` (`lem:pair-cylinder-map-lift`), and `j_n ∘ b_n ∘ ϖ`
carries the datum of the cylinder of `∂D^n` to it: on the bottoms and the tops by
`lem:sphere-constant-homotopy` and `j_n ∘ b_n = k_n ∘ b_n` (`lem:ball-shapes-globular`); at the
component of an index with attached cell `z` of dimension `i`, the pulled-back datum has the value of
the collapse datum at the proper face `b_n(z)` of `γ_n` (`lem:boundary-complex-cells` (2)), which is
`j_n(g_{b_n(z)}(χ_i))`, and `ϖ` sends the component to `g_z(χ_i)`.

The notation is that of Collapse.lean; `complexCylMap … f` is the map `f_♯` of cylinders of complexes
(`def:complex-cylinders`) and `constHomotopy` the constant homotopy (`def:sphere-constant-homotopy`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The collapse**, the bottom (blueprint `lem:globe-collapse` (1)). Under the hypotheses of
`collapse`, `ζ_n ∘ β = j_n` for the bottom `β` of `Cyl(D^n, ∅)`. -/
theorem collapse_comp_bot (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) (n : Nat) :
    (modelCat E.ext).comp (collapse hΘ Φ hΦ htot χ hχ n) (globeCyl hΘ Φ hΦ htot n).datum.bot
      = sourceInclusion E.ext n :=
  ((globeCyl hΘ Φ hΦ htot n).lift_carries _ _).1

/-- **The collapse**, the top (blueprint `lem:globe-collapse` (1)). Under the hypotheses of
`collapse`, `ζ_n ∘ θ = k_n` for the top `θ` of `Cyl(D^n, ∅)`. -/
theorem collapse_comp_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) (n : Nat) :
    (modelCat E.ext).comp (collapse hΘ Φ hΦ htot χ hχ n) (globeCyl hΘ Φ hΦ htot n).datum.top
      = targetInclusion E.ext n :=
  ((globeCyl hΘ Φ hΦ htot n).lift_carries _ _).2.1

/-- The value of the collapse datum at the image under `b_n` of an attached cell `z` of `∂D^n`, of
dimension `k`, is `j_n(g_{b_n(z)}(χ_k))`: `b_n(z)` is a proper face of `γ_n`
(`lem:boundary-complex-cells` (2)), an attached cell of `D^n` of dimension `k < n`. No node of its
own. -/
theorem value_collapseDatum_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n : Nat)
    (c : (bdryComplex E.ext n).pres.Idx) :
    value hΘ Φ (collapseDatum O χ n)
        (((boundaryInclusionFamily E.ext).map n).app _ ((bdryComplex E.ext n).pres.cellOf c).2)
      = some ((sourceInclusion E.ext n).app _ ((homOfCell (((boundaryInclusionFamily E.ext).map n).app _
          ((bdryComplex E.ext n).pres.cellOf c).2)).app _ (χ ((bdryComplex E.ext n).pres.cellOf c).1))) := by
  cases n with
  | zero => exact absurd (bdryComplexLabel E.ext 0 c).1.isLt (Nat.not_lt_zero _)
  | succ m =>
    have key : ∀ s : Σ k : Nat, (bdryModel E.ext (m + 1)).val.Cell k,
        s = ⟨(bdryComplexLabel E.ext (m + 1) c).1.val, bdryGlobCell E.ext (m + 1) _
          (bdryComplexLabel E.ext (m + 1) c).1.isLt (bdryComplexLabel E.ext (m + 1) c).2⟩ →
        value hΘ Φ (collapseDatum O χ (m + 1))
            (((boundaryInclusionFamily E.ext).map (m + 1)).app _ s.2)
          = some ((sourceInclusion E.ext (m + 1)).app _ ((homOfCell
              (((boundaryInclusionFamily E.ext).map (m + 1)).app _ s.2)).app _ (χ s.1))) := by
      intro s hs
      subst hs
      have hb := bdryIncl_bdryGlobCell (E := E.ext) (m + 1) _ (bdryComplexLabel E.ext (m + 1) c).1.isLt
        (bdryComplexLabel E.ext (m + 1) c).2
      refine Exists.elim ((globeComplex_attached (E := E.ext) (m + 1)).2 _
        (bdryComplexLabel E.ext (m + 1) c).1.isLt (bdryComplexLabel E.ext (m + 1) c).2)
        (fun c' hc' => ?_)
      refine Eq.trans (value_collapseDatum_of_cellOf hΘ Φ χ (m + 1) c'
        (Eq.trans hc' (congrArg (Sigma.mk _) hb.symm))) ?_
      exact congrArg some (collapseComp_ne χ (m + 1)
        (Nat.ne_of_lt (bdryComplexLabel E.ext (m + 1) c).1.isLt) _)
    exact key _ (bdryComplex_cellOf (m + 1) c)

/-- **The collapse**, the boundary (blueprint `lem:globe-collapse` (2)). Under the hypotheses of
`collapse`, `ζ_n ∘ (b_n)_♯ = j_n ∘ b_n ∘ ϖ_{∂D^n}`, where `(b_n)_♯` is the map of cylinders along the
boundary inclusion and `ϖ_{∂D^n}` the constant homotopy of the boundary. -/
theorem collapse_comp_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) (n : Nat) :
    (modelCat E.ext).comp (collapse hΘ Φ hΦ htot χ hχ n)
        (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
          (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
      = (modelCat E.ext).comp ((modelCat E.ext).comp (sourceInclusion E.ext n)
          ((boundaryInclusionFamily E.ext).map n))
          (constHomotopy hΘ Φ hΦ htot χ hχ (bdryComplex_isFaceClosed n)) := by
  have hjk : (modelCat E.ext).comp (sourceInclusion E.ext n) ((boundaryInclusionFamily E.ext).map n)
      = (modelCat E.ext).comp (targetInclusion E.ext n) ((boundaryInclusionFamily E.ext).map n) :=
    (modelBallShapes E.ext).src_comp_bdry n
  have hϖ := (complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)).lift_carries
    (constDatum χ (bdryComplex E.ext n)) (isCompatible_constDatum hΘ Φ χ hχ (bdryComplex_isFaceClosed n))
  -- `ζ_n ∘ (b_n)_♯` is the lift of the collapse datum pulled back along `b_n`
  -- (`lem:pair-cylinder-map-lift`); `j_n ∘ b_n ∘ ϖ` carries the datum of `Cyl(∂D^n, ∅)` to it.
  refine Eq.trans ((complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)).lift_comp_mapAlong
    (complexCyl hΘ Φ hΦ htot (tableRepComplex E.ext (Table.point n)))
    ((boundaryInclusionFamily E.ext).map n) (RelComplex.isMorphismUnder_emptyPair _)
    (complexCyl_compatible hΘ Φ hΦ htot _) (collapseDatum O χ n)
    (isCompatible_collapseDatum hΘ Φ χ hχ n)) ?_
  refine ((complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)).lift_unique _ _ _
    ⟨?_, ?_, fun c hc => ?_⟩).symm
  · -- The bottoms: `j_n ∘ b_n ∘ ϖ ∘ β = j_n ∘ b_n`.
    refine Eq.trans ((modelCat E.ext).assoc _ _ _) ?_
    exact Eq.trans (congrArg ((modelCat E.ext).comp _) hϖ.1) ((modelCat E.ext).comp_id _)
  · -- The tops: `j_n ∘ b_n ∘ ϖ ∘ θ = j_n ∘ b_n = k_n ∘ b_n`.
    refine Eq.trans ((modelCat E.ext).assoc _ _ _) ?_
    exact Eq.trans (congrArg ((modelCat E.ext).comp _) hϖ.2.1)
      (Eq.trans ((modelCat E.ext).comp_id _) hjk)
  · -- The components: both sides are `j_n(g_{b_n(z_c)}(χ_k))`.
    show (sourceInclusion E.ext n).app _ (((boundaryInclusionFamily E.ext).map n).app _
        ((constHomotopy hΘ Φ hΦ htot χ hχ (bdryComplex_isFaceClosed n)).app _
          ((complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)).datum.comp c hc)))
      = (value hΘ Φ (collapseDatum O χ n) (((boundaryInclusionFamily E.ext).map n).app _
          ((bdryComplex E.ext n).pres.cellOf c).2)).getD _
    rw [value_collapseDatum_bdry hΘ Φ χ n c]
    refine Eq.trans (congrArg (fun t => (sourceInclusion E.ext n).app _
      (((boundaryInclusionFamily E.ext).map n).app _ t)) (hϖ.2.2 c hc)) ?_
    exact congrArg ((sourceInclusion E.ext n).app _) (homOfCell_map_app _ _ _).symm

end HomotopyHypothesis.GlobeCylinders
