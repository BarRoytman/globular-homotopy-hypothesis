import HomotopyHypothesis.GlobeCylinders.Constant

/-!
# Existence of constant cells, and the constant homotopies

This file completes the subsection "Constant homotopies" of the section "The cylinders of the globe
and boundary complexes" (`sec:globecylinders-cylinders`). If a globular extension `E` with
composition operations `O` has fillers, there is a family of constant cells (`exists_isConstantCells`,
blueprint `lem:constant-homotopy-cells` (1)). The cells are chosen dimension by dimension, by a
recursion stated once for any condition on families that reads only the members up to its index
(`exists_family_of_step`, used again for the reversal cells in ReversalExists.lean): the cell in
dimension `m` is a filler from the conjugate of `γ_m` to `γ_m` (`exists_constStep`, `constFiller`). The
conjugate is parallel to `γ_m` because the constant family `η_{D^m}` is compatible at the proper faces
of `γ_m` (`conjugate_parallel_globe`, by `cor:conjugate-parallel` and
`lem:constant-family-compatible`).

Under the standing hypotheses of the chapter, for a family of constant cells `χ` and a complex `Z`
closed under faces, the constant homotopy `ϖ_Z : Cyl(Z, ∅) → Z` is the lift of the constant datum
(`constHomotopy`, `def:sphere-constant-homotopy`), and `ϖ_Z ∘ β = ϖ_Z ∘ θ = id_Z`
(`constHomotopy_comp_bot`, `constHomotopy_comp_top`, `lem:sphere-constant-homotopy`).

## Background

`HasFillers E` says that `E` has fillers (`def:has-fillers`), and `hasCellFillers_yonedaModel` that
then every representable model, `D^m` among them, has fillers (`lem:representable-fillers`).
`Model.conjugate` is the conjugate (`def:conjugate-along`) and `conjugate_parallel` is
`cor:conjugate-parallel` (2). The other notation is that of Constant.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {E : GlobularExtension} {O : CompositionOps E}

/-! ### Choosing a family dimension by dimension -/

section Recursion

universe v

/-- The family `f` with its member at `m` replaced by `x`. No node of its own. -/
def familyUpdate {X : Nat → Sort v} (f : (k : Nat) → X k) (m : Nat) (x : X m) (k : Nat) : X k :=
  if h : k = m then h ▸ x else f k

/-- The replaced family has `x` at `m`. No node of its own. -/
theorem familyUpdate_self {X : Nat → Sort v} (f : (k : Nat) → X k) (m : Nat) (x : X m) :
    familyUpdate f m x m = x :=
  dite_eq_left_of_eq_true (eq_true rfl)

/-- The replaced family agrees with `f` at every index other than `m`. No node of its own. -/
theorem familyUpdate_ne {X : Nat → Sort v} (f : (k : Nat) → X k) (m : Nat) (x : X m) {k : Nat}
    (hk : k ≠ m) : familyUpdate f m x k = f k :=
  dite_eq_right_of_eq_false (eq_false hk)

variable {X : Nat → Sort v} (P : ((k : Nat) → X k) → Nat → Prop) (f₀ : (k : Nat) → X k)
  (hcongr : ∀ (f g : (k : Nat) → X k) (k : Nat), (∀ i : Nat, i ≤ k → f i = g i) → P f k → P g k)
  (hstep : ∀ (f : (k : Nat) → X k) (m : Nat), (∀ j : Nat, j < m → P f j) →
    ∃ x : X m, P (familyUpdate f m x) m)

/-- The families below `m`, by recursion on `m`: the family below `m + 1` is the family below `m`
with its member at `m` replaced by a member chosen by `hstep`. No node of its own. -/
noncomputable def familyBelow (m : Nat) : {f : (k : Nat) → X k // ∀ j : Nat, j < m → P f j} :=
  Nat.rec (motive := fun m => {f : (k : Nat) → X k // ∀ j : Nat, j < m → P f j})
    ⟨f₀, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    (fun m prev => ⟨familyUpdate prev.1 m (Classical.choose (hstep prev.1 m prev.2)), by
      intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt =>
        exact hcongr prev.1 _ j (fun i hi =>
          (familyUpdate_ne _ _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hi hlt))).symm) (prev.2 j hlt)
      | inr heq =>
        subst heq
        exact Classical.choose_spec (hstep prev.1 j prev.2)⟩) m

/-- The families of `familyBelow` extend each other: for `k < N`, the member at `k` of the family
below `N` is that of the family below `k + 1`. No node of its own. -/
theorem familyBelow_coherent (k : Nat) :
    ∀ N : Nat, k < N → (familyBelow P f₀ hcongr hstep N).1 k
      = (familyBelow P f₀ hcongr hstep (k + 1)).1 k := by
  intro N
  induction N with
  | zero => exact fun hk => absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    intro hk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact Eq.trans (familyUpdate_ne _ _ _ (Nat.ne_of_lt hlt)) (ih hlt)
    | inr heq =>
      subst heq
      rfl

/-- **Choosing a family dimension by dimension** (no node of its own; the recursion of the proofs of
`lem:constant-homotopy-cells` (1) and `lem:reversal-cells` (1)). Let `P f k` be a condition on families
`f` and indices `k` that reads only the members `f_i`, `i ≤ k` (`hcongr`), and suppose that every
family satisfying the condition below `m` can be changed at `m` so that it holds at `m` (`hstep`).
Then some family satisfies the condition at every index: its member at `k` is the member at `k` of
the family chosen below `k + 1`. -/
theorem exists_family_of_step (P : ((k : Nat) → X k) → Nat → Prop) (f₀ : (k : Nat) → X k)
    (hcongr : ∀ (f g : (k : Nat) → X k) (k : Nat), (∀ i : Nat, i ≤ k → f i = g i) → P f k → P g k)
    (hstep : ∀ (f : (k : Nat) → X k) (m : Nat), (∀ j : Nat, j < m → P f j) →
      ∃ x : X m, P (familyUpdate f m x) m) :
    ∃ f : (k : Nat) → X k, ∀ k : Nat, P f k :=
  ⟨fun k => (familyBelow P f₀ hcongr hstep (k + 1)).1 k, fun m =>
    hcongr _ _ m (fun i hi => familyBelow_coherent P f₀ hcongr hstep i (m + 1)
      (Nat.lt_succ_of_le hi)) ((familyBelow P f₀ hcongr hstep (m + 1)).2 m (Nat.lt_succ_self m))⟩

end Recursion

/-- Constancy of `χ_m` depends only on the cells `χ_k`, `k ≤ m` (`lem:compatible-transport` with the
identity of the cells of `D^m`). No node of its own. -/
theorem isConstantCellAt_congr {χ χ' : (k : Nat) → (globeModel E k).val.Cell (k + 1)} (m : Nat)
    (h : ∀ k : Nat, k ≤ m → χ k = χ' k) : IsConstantCellAt O χ m ↔ IsConstantCellAt O χ' m :=
  Model.isCompatibleAt_transport_iff (O := O) (PresheafHom.id (globCells (globeModel E m).val))
    (fun _ _ => Iff.rfl) _ _ rfl rfl
    (congrArg ((homOfCell (globeCell E m)).app _) (h m (Nat.le_refl m)))
    (fun k hk _ _ => congrArg ((homOfCell _).app _) (h k (Nat.le_of_lt hk)))

/-- The conjugate of `γ_m` by the constant family `η_{D^m}` is parallel to `γ_m` when the cells `χ_j`,
`j < m`, are constant: `cor:conjugate-parallel` (2), whose hypothesis, the compatibility of `η_{D^m}`
at the proper faces of `γ_m`, is `lem:constant-family-compatible`. No node of its own. -/
theorem conjugate_parallel_globe (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (m : Nat)
    (hgood : ∀ j : Nat, j < m → IsConstantCellAt O χ j) :
    (globeModel E m).val.Parallel m
      (Model.conjugate O (globCells (globeModel E m).val) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point m)).emptyPair.sub)) (globeModel E m)
        (globeCell E m) (globeCell E m)
        (fun k _ => constFamily χ (globeModel E m) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point m)).emptyPair.sub)) k))
      (globeCell E m) := by
  cases m with
  | zero => trivial
  | succ j =>
    exact conjugate_parallel (O := O) (W := globCells (globeModel E (j + 1)).val)
      (A := globSub ((tableRepComplex E (Table.point (j + 1))).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point (j + 1))).emptyPair.sub)) (Y := globeModel E (j + 1))
      (f₀ := PresheafHom.id _) (f₁ := PresheafHom.id _)
      (fun _ _ _ => rfl) (globeCell E (j + 1))
      (fun k hk _ _ => isCompatibleAt_constFamily O χ k
        (fun i hi => hgood i (Nat.lt_of_le_of_lt hi hk)) (globeModel E (j + 1))
        (globSub ((tableRepComplex E (Table.point (j + 1))).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point (j + 1))).emptyPair.sub))
        (fun _ v => (tableRepComplex E (Table.point (j + 1))).not_mem_emptyPair v) _)

/-- A filler from the conjugate of `γ_m` to `γ_m` in `D^m`, chosen by the axiom of choice
(`lem:representable-fillers`). No node of its own. -/
noncomputable def constFiller (hfill : HasFillers E)
    (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (m : Nat)
    (hpar : (globeModel E m).val.Parallel m
      (Model.conjugate O (globCells (globeModel E m).val) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point m)).emptyPair.sub)) (globeModel E m)
        (globeCell E m) (globeCell E m)
        (fun k _ => constFamily χ (globeModel E m) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point m)).emptyPair.sub)) k))
      (globeCell E m)) : (globeModel E m).val.Cell (m + 1) :=
  Classical.choose (Globular.hasCellFillers_yonedaModel hfill (E.incl.obj m) m _ _ hpar)

/-- The step of the recursion (no node of its own): if the cells `χ_j`, `j < m`, are constant, the
family `χ` with its cell in dimension `m` replaced by a filler from the conjugate of `γ_m` to `γ_m`
(`constFiller`) has a constant cell in dimension `m`. -/
theorem exists_constStep (hfill : HasFillers E)
    (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (m : Nat)
    (hgood : ∀ j : Nat, j < m → IsConstantCellAt O χ j) :
    ∃ x : (globeModel E m).val.Cell (m + 1), IsConstantCellAt O (familyUpdate χ m x) m := by
  refine ⟨constFiller hfill χ m (conjugate_parallel_globe χ m hgood), ?_⟩
  have hspec := Classical.choose_spec (Globular.hasCellFillers_yonedaModel hfill (E.incl.obj m) m
    _ _ (conjugate_parallel_globe χ m hgood))
  have hid : (homOfCell (globeCell E m)).app _
      (familyUpdate χ m (constFiller hfill χ m (conjugate_parallel_globe χ m hgood)) m)
      = constFiller hfill χ m (conjugate_parallel_globe χ m hgood) :=
    Eq.trans (PresheafHom.congr_app (homOfCell_cellOfHom (PresheafHom.id (globeModel E m).val)) _
      (familyUpdate χ m (constFiller hfill χ m (conjugate_parallel_globe χ m hgood)) m))
      (familyUpdate_self _ _ _)
  have hconj := conjugateUpTo_congr (O := O) (globeModel E m) (Nat.le_refl m)
    (globeCell E m) (globeCell E m)
    (h := fun k _ => constFamily (familyUpdate χ m
      (constFiller hfill χ m (conjugate_parallel_globe χ m hgood))) (globeModel E m)
        (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
      (tableRepComplex E (Table.point m)).emptyPair.sub)) k)
    (h' := fun k _ => constFamily χ (globeModel E m) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
      (tableRepComplex E (Table.point m)).emptyPair.sub)) k)
    (fun k hk _ _ => congrArg ((homOfCell _).app _) (familyUpdate_ne _ _ _ (Nat.ne_of_lt hk))) m
    (Nat.le_refl m)
  exact ⟨Eq.trans (congrArg (globeModel E m).val.src hid) (Eq.trans hspec.1 hconj.symm),
    Eq.trans (congrArg (globeModel E m).val.tgt hid) hspec.2⟩

/-- **Constant cells and the constant datum**, part (1) (blueprint `lem:constant-homotopy-cells`
(1)). Let `E` be a globular extension with composition operations `O` that has fillers. Then there is
a family of constant cells: the cells are chosen dimension by dimension (`exists_family_of_step`),
constancy in dimension `m` reading only the cells `χ_k`, `k ≤ m` (`isConstantCellAt_congr`), with the
step `exists_constStep`. -/
theorem exists_isConstantCells (hfill : HasFillers E) :
    ∃ χ : (k : Nat) → (globeModel E k).val.Cell (k + 1), IsConstantCells O χ :=
  exists_family_of_step (fun χ m => IsConstantCellAt O χ m)
    (fun k => O.identity (globeModel E k) (globeCell E k))
    (fun _ _ m h hm => (isConstantCellAt_congr m h).mp hm)
    (fun χ m hgood => exists_constStep hfill χ m hgood)

/-! ### Constant homotopies -/

section Homotopy

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The constant homotopy** (blueprint `def:sphere-constant-homotopy`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E` defined at every marked generator, `χ` a family of
constant cells and `Z` a complex over `E` closed under faces. The constant homotopy
`ϖ_Z : Cyl(Z, ∅) → Z` is the lift of the constant datum of `Z` (`lem:constant-homotopy-cells` (2)).
For the boundary complex `∂D^n`, closed under faces by `lem:globe-complexes-face-closed`, it is the
constant homotopy `ϖ_{∂D^n}` of the boundary. -/
noncomputable def constHomotopy (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) {Z : CellComplex E.ext} (hZ : IsFaceClosed Z) :
    (modelCat E.ext).Hom (complexCyl hΘ Φ hΦ htot Z).cx.model Z.model :=
  (complexCyl hΘ Φ hΦ htot Z).lift (constDatum χ Z) (isCompatible_constDatum hΘ Φ χ hχ hZ)

/-- **The constant homotopy is constant**, the bottom (blueprint `lem:sphere-constant-homotopy`).
Under the hypotheses of `constHomotopy`, `ϖ_Z ∘ β = id_Z` for the bottom `β` of `Cyl(Z, ∅)`. -/
theorem constHomotopy_comp_bot (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) {Z : CellComplex E.ext} (hZ : IsFaceClosed Z) :
    (modelCat E.ext).comp (constHomotopy hΘ Φ hΦ htot χ hχ hZ) (complexCyl hΘ Φ hΦ htot Z).datum.bot
      = (modelCat E.ext).id Z.model :=
  ((complexCyl hΘ Φ hΦ htot Z).lift_carries _ _).1

/-- **The constant homotopy is constant**, the top (blueprint `lem:sphere-constant-homotopy`).
Under the hypotheses of `constHomotopy`, `ϖ_Z ∘ θ = id_Z` for the top `θ` of `Cyl(Z, ∅)`. -/
theorem constHomotopy_comp_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) {Z : CellComplex E.ext} (hZ : IsFaceClosed Z) :
    (modelCat E.ext).comp (constHomotopy hΘ Φ hΦ htot χ hχ hZ) (complexCyl hΘ Φ hΦ htot Z).datum.top
      = (modelCat E.ext).id Z.model :=
  ((complexCyl hΘ Φ hΦ htot Z).lift_carries _ _).2.1

end Homotopy

end HomotopyHypothesis.GlobeCylinders
