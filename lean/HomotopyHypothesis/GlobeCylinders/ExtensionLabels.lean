import HomotopyHypothesis.GlobeCylinders.GlobularCells

/-!
# The faces of the generic cell and the boundary lift

This file formalizes the first part of the section "Homotopy extension and gluing"
(`sec:globecylinders-extension`) of the chapter "Cylinders of globes and boundaries". Let `Θ` be a
globular completion and `E` a presented extension over `Θ`. For `k < n`, the faces of the generic
cell `γ_n` of `D^n` with labels `σ` and `τ` in dimension `k` are distinct (`cellFace_globeCell_inj`,
blueprint `lem:globe-face-labels`): they are the attached cells of the indices of the cells
`[L_0, σ_{k,n}]` and `[L_0, τ_{k,n}]` of the point table, distinct indices of a complex over a
cellular extension have distinct attached cells (`lem:complex-attached-cells`), and a face of globes
determines its label.

The *boundary lift* of a `k`-cell `v` of `D^n`, `k < n`, is the attached cell `c^k_{ε,n}` of the
boundary complex `∂D^n` when `v = ε_{k,n}^* γ_n`, and `c^k_{σ,n}` otherwise (`bdryLift`, blueprint
`def:boundary-lift`). It is a section of the boundary inclusion `b_n : ∂D^n → D^n` on the proper
faces of `γ_n`: `b_n^♭(ε_{k,n}^* γ_n) = c^k_{ε,n}` and `b_n(c^k_{ε,n}) = ε_{k,n}^* γ_n`
(`bdryLift_cellFace`, `lem:boundary-lift`; `bdryIncl_bdryGlobCell` is `lem:boundary-complex-cells` (2)). Likewise the attached cells `c^k_{ε,n}` of `∂D^n` with different labels are different
(`bdryGlobCell_inj`, `lem:globe-face-labels` (2)), so the label of such a cell can be read off the cell
(`bdryCellLabel`, used by the proof of `lem:sphere-cylinder-pushout`).

## Background

`cellFace X hk ε x` is the face of `x` with label `ε` in dimension `k` (`def:iterated-face`),
`globeCell E n` the generic cell `γ_n` of `D^n = globeModel E n`, `bdryGlobCell E n k hk ε` the
attached cell `c^k_{ε,n}` of the boundary complex (`def:boundary-complex`), and
`(boundaryInclusionFamily E).map n` the boundary inclusion `b_n`. `tableRepIdx`, `tableRepCell` are the
bijection between the indices of a representable complex and the cells of its table
(`def:representable-complex`), and `RelComplex.cellOf_injective` is `lem:complex-attached-cells`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-! ### The faces of the generic cell -/

/-- **The faces of the generic cell determine their labels** (blueprint `lem:globe-face-labels`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `k < n` and `ε`, `ε'` labels.
If `ε_{k,n}^* γ_n = ε'_{k,n}^* γ_n` in `D^n`, then `ε = ε'`. The two faces are the attached cells of
the indices of `[L_0, ε_{k,n}]` and `[L_0, ε'_{k,n}]` in the representable complex of the point table
`⟨n⟩`; equal attached cells have equal indices (`lem:complex-attached-cells`, `E` being cellular by
`lem:presented-cellular`), so the two cells of `⟨n⟩` are equal, hence the two faces of globes
(`lem:point-table-cells-unique`), hence the labels (`lem:globe-face-label`). -/
theorem cellFace_globeCell_inj {Θ : GlobularExtension} {E : PresentedExt Θ} (hΘ : IsCompletion Θ)
    {n k : Nat} (hk : k < n) {ε ε' : Globe.Face}
    (h : cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)
      = cellFace (globeModel E.ext n).val hk ε' (globeCell E.ext n)) : ε = ε' := by
  have hidx : ∀ e : Globe.Face, (tableRepComplex E.ext (Table.point n)).pres.cellOf
      (tableRepIdx E.ext (Table.point n)
        ⟨k, (Table.point n).cell (Table.pointVert n) (Globe.face k n hk e)⟩)
      = ⟨k, cellFace (globeModel E.ext n).val hk e (globeCell E.ext n)⟩ := fun e =>
    Eq.trans (cellOf_tableRepIdx _ _)
      (congrArg (Sigma.mk k) (Eq.trans (tableGen_point n k _) (cellFace_globeCell n k hk e).symm))
  have ha := RelComplex.cellOf_injective (E.isCellular hΘ) (tableRepComplex E.ext (Table.point n))
    (Eq.trans (hidx ε) (Eq.trans (congrArg (Sigma.mk k) h) (hidx ε').symm))
  have hc := Eq.trans (tableRepCell_idx (E := E.ext) (Table.point n) _).symm
    (Eq.trans (congrArg (tableRepCell E.ext (Table.point n)) ha)
      (tableRepCell_idx (E := E.ext) (Table.point n) _))
  have hy := Table.point_cell_injective n (eq_of_heq (Sigma.mk.inj hc).2)
  exact Globe.face_inj hk hy

/-! ### The boundary lift -/

variable {D : GlobularExtension}

open Classical in
/-- **The boundary lift** (blueprint `def:boundary-lift`). For a globular extension `D`, `k < n` and
a `k`-cell `v` of `D^n`, the boundary lift `b_n^♭(v)` is the attached cell `c^k_{ε,n}` of the
boundary complex `∂D^n` if `v` is the face `ε_{k,n}^* γ_n` of the generic cell, the label `ε` being
chosen by the axiom of choice, and `c^k_{σ,n}` otherwise. Over a presented extension the label is
unique (`lem:globe-face-labels`). -/
noncomputable def bdryLift (n k : Nat) (hk : k < n) (v : (globeModel D n).val.Cell k) :
    (bdryModel D n).val.Cell k :=
  bdryGlobCell D n k hk
    (if h : ∃ ε : Globe.Face, v = cellFace (globeModel D n).val hk ε (globeCell D n)
      then Classical.choose h else Globe.Face.sigma)

open Classical in
/-- **The boundary lift at the faces** (blueprint `lem:boundary-lift`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `k < n` and `ε` a label. Then
`b_n^♭(ε_{k,n}^* γ_n) = c^k_{ε,n}`: the label chosen in `def:boundary-lift` is `ε` by
`lem:globe-face-labels`. -/
theorem bdryLift_cellFace {Θ : GlobularExtension} {E : PresentedExt Θ} (hΘ : IsCompletion Θ)
    {n k : Nat} (hk : k < n) (ε : Globe.Face) :
    bdryLift n k hk (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
      = bdryGlobCell E.ext n k hk ε := by
  have hex : ∃ ε' : Globe.Face, cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)
      = cellFace (globeModel E.ext n).val hk ε' (globeCell E.ext n) := ⟨ε, rfl⟩
  have hlab := cellFace_globeCell_inj hΘ hk (Classical.choose_spec hex)
  have hd : (if h : ∃ ε' : Globe.Face, cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)
        = cellFace (globeModel E.ext n).val hk ε' (globeCell E.ext n)
      then Classical.choose h else Globe.Face.sigma) = ε :=
    Eq.trans (dite_eq_left hex) hlab.symm
  exact congrArg (bdryGlobCell E.ext n k hk) hd

/-- The members of the universal boundary datum `u_{m+1}` of `∂D^{m+1}` are the attached cells
`c^m_{ε,m+1}` of the boundary complex: `e_{m+1,m+1}` is the identity (`lem:chain-composite`). No node
of its own. -/
theorem bdryModelBdry_face (m : Nat) (ε : Globe.Face) :
    (bdryModelBdry D (m + 1) : (bdryModel D (m + 1)).val.PairOf m).face ε
      = bdryGlobCell D (m + 1) m (Nat.lt_succ_self m) ε := by
  have hrefl : bdryInc D (Nat.lt_succ_self m) = (modelCat D).id (bdryModel D (m + 1)) :=
    chainUp_refl (bdryModel D) _ (m + 1)
  refine Eq.trans ?_ (PresheafHom.congr_app hrefl _ _).symm
  cases ε with
  | sigma => rfl
  | tau => rfl

/-- Every cell `c^k_{ε,n}` is the attached cell of an index of the boundary complex: every position
`(k, ε)` is the position of an index (`def:boundary-complex`). No node of its own. -/
theorem exists_bdryComplex_cellOf (n k : Nat) (hk : k < n) (ε : Globe.Face) :
    ∃ c : (bdryComplex D n).pres.Idx,
      (bdryComplex D n).pres.cellOf c = ⟨k, bdryGlobCell D n k hk ε⟩ := by
  refine Exists.elim ((bdryComplexLabel_spec D n).2.1 (⟨k, hk⟩, ε)) (fun c hc => ⟨c, ?_⟩)
  refine Eq.trans (bdryComplex_cellOf n c) ?_
  rw [hc]

/-! ### The labels of the attached cells of the boundary complex -/

/-- **The faces of the generic cell determine their labels**, the boundary complex (blueprint
`lem:globe-face-labels` (2)). Let `Θ` be a globular completion, `E` a presented extension over `Θ`,
`k < n` and `ε`, `ε'` labels. If `c^k_{ε,n} = c^k_{ε',n}` in `∂D^n`, then `ε = ε'`: the two cells are
the attached cells of the indices at the positions `(k, ε)` and `(k, ε')`, equal attached cells have
equal indices (`lem:complex-attached-cells`), and the positions form a bijection. -/
theorem bdryGlobCell_inj {Θ : GlobularExtension} {E : PresentedExt Θ} (hΘ : IsCompletion Θ)
    {n k : Nat} (hk : k < n) {ε ε' : Globe.Face}
    (h : bdryGlobCell E.ext n k hk ε = bdryGlobCell E.ext n k hk ε') : ε = ε' := by
  have hidx : ∀ e : Globe.Face, ∃ c : (bdryComplex E.ext n).pres.Idx,
      bdryComplexLabel E.ext n c = (⟨k, hk⟩, e) ∧
        (bdryComplex E.ext n).pres.cellOf c = ⟨k, bdryGlobCell E.ext n k hk e⟩ := by
    intro e
    refine Exists.elim ((bdryComplexLabel_spec E.ext n).2.1 (⟨k, hk⟩, e)) (fun c hc => ⟨c, hc, ?_⟩)
    refine Eq.trans (bdryComplex_cellOf n c) ?_
    rw [hc]
  refine Exists.elim (hidx ε) (fun c hc => Exists.elim (hidx ε') (fun c' hc' => ?_))
  have hcc := RelComplex.cellOf_injective (E.isCellular hΘ) (bdryComplex E.ext n)
    (Eq.trans hc.2 (Eq.trans (congrArg (Sigma.mk k) h) hc'.2.symm))
  have hl := Eq.trans hc.1.symm (Eq.trans (congrArg (bdryComplexLabel E.ext n) hcc) hc'.1)
  exact congrArg Prod.snd hl

open Classical in
/-- The label `ε` of a `k`-cell `z = c^k_{ε,n}` of `∂D^n`, chosen by the axiom of choice, and `σ` for a
cell that is not of this form. It reads the components of the datum glued from two cylinders of
hemispheres (proof of `lem:sphere-cylinder-pushout`); no node of its own. -/
noncomputable def bdryCellLabel (n k : Nat) (z : (bdryModel D n).val.Cell k) : Globe.Face :=
  if h : ∃ (hk : k < n) (ε : Globe.Face), z = bdryGlobCell D n k hk ε
    then Classical.choose (Classical.choose_spec h) else Globe.Face.sigma

open Classical in
/-- The label of `c^k_{ε,n}` is `ε` (`lem:globe-face-labels` (2)). No node of its own. -/
theorem bdryCellLabel_bdryGlobCell {Θ : GlobularExtension} {E : PresentedExt Θ} (hΘ : IsCompletion Θ)
    {n k : Nat} (hk : k < n) (ε : Globe.Face) :
    bdryCellLabel n k (bdryGlobCell E.ext n k hk ε) = ε := by
  have hex : ∃ (hk' : k < n) (ε' : Globe.Face), bdryGlobCell E.ext n k hk ε
      = bdryGlobCell E.ext n k hk' ε' := ⟨hk, ε, rfl⟩
  have hlab := bdryGlobCell_inj hΘ hk (Classical.choose_spec (Classical.choose_spec hex))
  exact Eq.trans (dite_eq_left hex) hlab.symm

end HomotopyHypothesis.GlobeCylinders
