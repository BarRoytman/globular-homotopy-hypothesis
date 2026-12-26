import HomotopyHypothesis.PresentedComplexes.Steps

/-!
# Cells over a colimit come from a stage

This file formalizes `cor:colimit-cells-stage`, the last result of the subsection "Faces of outputs
and cells of colimits" of the blueprint section `sec:presentedcomplexes-enlarging`
(`PresentedExt.colim_exists_stage_cell` for part (a), `PresentedExt.colim_exists_stage_pair` for
part (b)). Let `(ϖ_n, γ_n) : E_n → E_{n+1}` be cellular morphisms of presented extensions over a
globular completion `Θ`, and `E_∞` the colimit of their chain along a colimit cocone with vertex `L`
and legs `(d_n, γ^∞_n)`, and write `im γ^∞_N` for the set of the generators `γ^∞_N(X)` of `E_∞`.
Every cell `x` of `D^T_L` is the value `ζ^{d_n}_T(y)` of the comparison morphism at a cell `y` of
`D^T_{E_n}` for some stage `n`, and so is every pair of parallel cells, at one common stage.

The formalization departs from the blueprint in two places. In part (a) the stages are bounded
over the occurrences `(X, f)` of `x`, which the value map of the normal form sends injectively to
subterms of `x`; past the bound `n₀`, `x` is over `im γ^∞_N` for every `N`
(`PresentedExt.colim_isOver_stage`), and `thm:enlarge` (c) at `N` gives the cell of `D^T_{E_N}`
(`PresentedExt.colim_stage_cell_of_isOver`). In part (b) both cells are found at the stage
`n₀ + n₀'` past both bounds, instead of being moved to a later stage along the comparisons of the
steps, so `lem:representable-comparison-compose` is not used. The lemma
`PresentedExt.colimLeg_gen_lift` has no blueprint node. The faces of cells are those of
`def:gs-faces` for the underlying globular set, as in `Steps.lean`, whose lemma
`gsFace_cellOfRestrict_app` the proof uses.

## Background

A presented extension `E : PresentedExt Θ` (`def:presented-extension`) has sets `E.Gen T n` of
generators of arity table `T` and dimension `n`, with outputs, `(n+1)`-cells of the representable
`D^T_E = tableRep E.ext T`. For cellular morphisms `(ϖ_n, γ_n)` (the argument `σ`, with
`ϖ_n = (σ n).map` and `γ_n = (σ n).gen`) and a colimit cocone `d` with vertex `L` under the chain
`ChainFrom.ofSteps (C := extCat) _ _` of the stages and steps (`def:chain-of-steps`,
`def:chain-colimit`), `colim E σ d hd` is the colimit `E_∞` and `colimLeg E σ d hd n` its leg
`(d_n, γ^∞_n) : E_n → E_∞` (`Colimit.lean`, `def:presented-colimit`). The comparison morphism
`ζ^σ_T : D^T_E → σ^*D^T_{E'}` is `repCompare σ T` (`def:representable-comparison`), and its value at
`y`, read in `D^T_{E'}`, is `Presheaf.cellOfRestrict σ _ ((repCompare σ T).app _ y)`
(`def:cell-to-restrict`). The predicate `E.IsOver H x` (`def:subterm`) says that the generator of
every occurrence of the cell `x` lies in `H`. Two cells are parallel (`Parallel`,
`def:presheaf-parallel`) in dimension `0` or if they have the same source and target.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- A generator of `E_∞` of the form `γ^∞_m(X₀)` is of the form `γ^∞_{m+j}(X₁)` for every `j ≥ 0`,
by the equation `γ^∞_{n+1} ∘ γ_n = γ^∞_n` of `lem:presented-colimit-steps` and induction on `j`; a
step of the proof of `cor:colimit-cells-stage` (a). -/
theorem PresentedExt.colimLeg_gen_lift (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (m : Nat) {T : Table} {k : Nat} (X₀ : (E m).Gen T k) (j : Nat) :
    ∃ X₁ : (E (m + j)).Gen T k, (colimLeg E σ d hd (m + j)).gen X₁ = (colimLeg E σ d hd m).gen X₀ := by
  induction j with
  | zero => exact ⟨X₀, rfl⟩
  | succ j ih =>
    -- Induction step: from `γ^∞_{m+j}(X₁) = γ^∞_m(X₀)`, the generator `γ_{m+j}(X₁)` of `E_{m+j+1}`.
    refine Exists.elim ih (fun X₁ hX₁ => ⟨(σ (m + j)).gen X₁, ?_⟩)
    exact Eq.trans (colimLeg_gen_succ E σ d hd (m + j) X₁) hX₁

/-- The first half of the proof of `cor:colimit-cells-stage` (a): in the setting of that corollary,
every cell `x` of `D^T_L` has a stage `n₀` such that `x` is over `im γ^∞_N` for every `N ≥ n₀`. Over
a globular completion, it rests on `lem:subterms-finite` and `thm:presented-colimit` (c). -/
theorem PresentedExt.colim_isOver_stage (hΘ : IsCompletion Θ) (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (T : Table) (x : Σ k : Nat, (tableRep L T).val.Cell k) :
    ∃ n₀ : Nat, ∀ N : Nat, n₀ ≤ N →
      (colim E σ d hd).IsOver (fun T k Y => ∃ X : (E N).Gen T k, (colimLeg E σ d hd N).gen X = Y) x := by
  let Z := tableRepComplex (colim E σ d hd).ext T
  -- Step 1: the occurrences `(X, f)` of `x` form a finite set (lem:subterms-finite): the value map
  -- of the normal form sends them injectively to subterms of `x` (thm:presented-normal-form).
  let O := {o : Σ T' : Table, Σ k' : Nat, (colim E σ d hd).Gen T' k' ×
      (modelCat L).Hom (tableRep L T') Z.model //
    (colim E σ d hd).IsSubterm ((colim E σ d hd).nfMap Z (Sum.inr o)) x}
  have hfin : IsFinite O :=
    IsFinite.of_injective ((colim E σ d hd).isFinite_subterms hΘ Z x)
      (fun o => ⟨(colim E σ d hd).nfMap Z (Sum.inr o.val), o.property⟩)
      (fun o o' h => Subtype.ext (Sum.inr.inj (((colim E σ d hd).nfMap_bijective hΘ Z).1
        (congrArg Subtype.val h))))
  -- Step 2: the generator of each occurrence is `γ^∞_m(X₀)` for some stage `m`
  -- (thm:presented-colimit (c)); the stages are bounded by `n₀` (def:finite-set).
  have hstage : ∀ o : O, ∃ (m : Nat) (X₀ : (E m).Gen o.val.1 o.val.2.1),
      (colimLeg E σ d hd m).gen X₀ = o.val.2.2.1 :=
    fun o => colimLeg_gen_surjective E σ d hd o.val.2.2.1
  refine Exists.elim (hfin (fun o => Classical.choose (hstage o))) (fun n₀ hn₀ => ⟨n₀, ?_⟩)
  -- Step 3: for `N ≥ n₀`, each generator `γ^∞_m(X₀)`, with `m ≤ N`, is some `γ^∞_N(X₁)`.
  intro N hN T' k' X f hX
  let o : O := ⟨⟨T', k', X, f⟩, hX⟩
  have hm : Classical.choose (hstage o) ≤ N := Nat.le_trans (hn₀ o) hN
  refine Exists.elim (Classical.choose_spec (hstage o)) (fun X₀ hX₀ => ?_)
  refine Exists.elim (Nat.le.dest hm) (fun j hj => ?_)
  subst hj
  refine Exists.elim (colimLeg_gen_lift E σ d hd _ X₀ j) (fun X₁ hX₁ => ⟨X₁, ?_⟩)
  exact Eq.trans hX₁ hX₀

/-- The second half of the proof of `cor:colimit-cells-stage` (a): in the setting of that corollary,
a `k`-cell `x` of `D^T_L` over `im γ^∞_N` is `ζ^{d_N}_T(y)` for a `k`-cell `y` of `D^T_{E_N}`; it is
`thm:enlarge` (c) for the leg `(d_N, γ^∞_N)` and the representable complex of `T` over `E_N`. -/
theorem PresentedExt.colim_stage_cell_of_isOver (hΘ : IsCompletion Θ) (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (T : Table) (N : Nat) {k : Nat} (x : (tableRep L T).val.Cell k)
    (hx : (colim E σ d hd).IsOver
      (fun T k Y => ∃ X : (E N).Gen T k, (colimLeg E σ d hd N).gen X = Y) ⟨k, x⟩) :
    ∃ y : (tableRep (E N).ext T).val.Cell k,
      x = Presheaf.cellOfRestrict (colimLeg E σ d hd N).map _
        ((repCompare (colimLeg E σ d hd N).map T).app _ y) := by
  -- Step 1: thm:enlarge (c) for the leg `(d_N, γ^∞_N)` and the unit `ζ^{d_N}_T`, which exhibits
  -- `D^T_L` as a free model on `D^T_{E_N}` (thm:representable-comparison-free (b)).
  have hz := ((colimLeg E σ d hd N).mem_range_freeUnit_iff hΘ (tableRepComplex (E N).ext T)
    (isFreeModel_repCompare (colimLeg E σ d hd N).map T) ⟨k, x⟩).2 hx
  -- Step 2: the cell found has the dimension `k` of `x`.
  refine Exists.elim hz (fun z h => ?_)
  cases z with
  | mk k' y =>
    have h1 := Sigma.mk.inj h
    have hk : k = k' := h1.1
    subst hk
    exact ⟨y, eq_of_heq h1.2⟩

/-- **Cells over a colimit come from a stage**, part (a) (blueprint `cor:colimit-cells-stage` (a)).
Let `Θ` be a globular completion, `(ϖ_n, γ_n) : E_n → E_{n+1}` for `n ≥ 0` cellular morphisms of
presented extensions over `Θ`, `d` a colimit cocone with vertex `L` and legs `d_n` under the chain
of the stages and steps `(E_n, ϖ_n)` in `Ext`, and `T` a table. For every `k ≥ 0` and every
`k`-cell `x` of `D^T_L` there are `n ≥ 0` and a `k`-cell `y` of `D^T_{E_n}` with
`x = ζ^{d_n}_T(y)`. -/
theorem PresentedExt.colim_exists_stage_cell (hΘ : IsCompletion Θ) (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (T : Table) {k : Nat} (x : (tableRep L T).val.Cell k) :
    ∃ (n : Nat) (y : (tableRep (E n).ext T).val.Cell k),
      x = Presheaf.cellOfRestrict (colimLeg E σ d hd n).map _
        ((repCompare (colimLeg E σ d hd n).map T).app _ y) := by
  -- The cell `x` is over `im γ^∞_{n₀}` for a stage `n₀` (`colim_isOver_stage`), and thm:enlarge (c)
  -- at `n₀` gives `y` (`colim_stage_cell_of_isOver`).
  refine Exists.elim (colim_isOver_stage hΘ E σ d hd T ⟨k, x⟩) (fun n₀ hn₀ => ?_)
  refine Exists.elim (colim_stage_cell_of_isOver hΘ E σ d hd T n₀ x (hn₀ n₀ (Nat.le_refl n₀)))
    (fun y hy => ⟨n₀, y, hy⟩)

/-- **Cells over a colimit come from a stage**, part (b) (blueprint `cor:colimit-cells-stage` (b)).
Let `Θ` be a globular completion, `(ϖ_n, γ_n) : E_n → E_{n+1}` for `n ≥ 0` cellular morphisms of
presented extensions over `Θ`, `d` a colimit cocone with vertex `L` and legs `d_n` under the chain
of the stages and steps `(E_n, ϖ_n)` in `Ext`, and `T` a table. For every `k ≥ 0` and all parallel
`k`-cells `x`, `x'` of `D^T_L` there are `n ≥ 0` and parallel `k`-cells `y`, `y'` of `D^T_{E_n}`
with `x = ζ^{d_n}_T(y)` and `x' = ζ^{d_n}_T(y')`. -/
theorem PresentedExt.colim_exists_stage_pair (hΘ : IsCompletion Θ) (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (T : Table) {k : Nat} (x x' : (tableRep L T).val.Cell k)
    (hxx' : (tableRep L T).val.Parallel k x x') :
    ∃ (n : Nat) (y y' : (tableRep (E n).ext T).val.Cell k),
      (tableRep (E n).ext T).val.Parallel k y y' ∧
      x = Presheaf.cellOfRestrict (colimLeg E σ d hd n).map _
        ((repCompare (colimLeg E σ d hd n).map T).app _ y) ∧
      x' = Presheaf.cellOfRestrict (colimLeg E σ d hd n).map _
        ((repCompare (colimLeg E σ d hd n).map T).app _ y') := by
  -- Step 1: a common stage `N = n₀ + n₀'` past the stages of `x` and `x'` (`colim_isOver_stage`),
  -- instead of moving a cell to a later stage along the comparisons of the steps.
  refine Exists.elim (colim_isOver_stage hΘ E σ d hd T ⟨k, x⟩) (fun n₀ hn₀ => ?_)
  refine Exists.elim (colim_isOver_stage hΘ E σ d hd T ⟨k, x'⟩) (fun n₀' hn₀' => ?_)
  refine Exists.elim (colim_stage_cell_of_isOver hΘ E σ d hd T (n₀ + n₀') x
    (hn₀ (n₀ + n₀') (Nat.le_add_right n₀ n₀'))) (fun y hy => ?_)
  refine Exists.elim (colim_stage_cell_of_isOver hΘ E σ d hd T (n₀ + n₀') x'
    (hn₀' (n₀ + n₀') (Nat.le_add_left n₀' n₀))) (fun y' hy' => ⟨n₀ + n₀', y, y', ?_, hy, hy'⟩)
  subst hy
  subst hy'
  -- Step 2: case split on `k`; for `k ≥ 1`, `ζ^{d_N}_T` commutes with faces and is injective
  -- (thm:enlarge (a)), so `y` and `y'` have the same source and the same target.
  cases k with
  | zero => exact True.intro
  | succ k₀ =>
    let κ := colimLeg E σ d hd (n₀ + n₀')
    have hface : ∀ (e : Globe.Face) (w : (tableRep (E (n₀ + n₀')).ext T).val.Cell (k₀ + 1)),
        (tableRep L T).val.restrictCell e
            (Presheaf.cellOfRestrict κ.map _ ((repCompare κ.map T).app _ w))
          = Presheaf.cellOfRestrict κ.map _ ((repCompare κ.map T).app _
              ((tableRep (E (n₀ + n₀')).ext T).val.restrictCell e w)) :=
      fun e w => gsFace_cellOfRestrict_app κ.map (repCompare κ.map T) (Nat.lt_succ_self k₀) e w
    have hinj := κ.injective_freeUnit hΘ (tableRepComplex (E (n₀ + n₀')).ext T)
      (isFreeModel_repCompare κ.map T) k₀
    exact ⟨hinj (Eq.trans (hface Globe.Face.sigma y).symm
        (Eq.trans hxx'.1 (hface Globe.Face.sigma y'))),
      hinj (Eq.trans (hface Globe.Face.tau y).symm (Eq.trans hxx'.2 (hface Globe.Face.tau y')))⟩

end HomotopyHypothesis.Globular
