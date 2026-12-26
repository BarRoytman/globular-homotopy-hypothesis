import HomotopyHypothesis.GlobeCylinders.Cylinders

/-!
# The attached cells of the globe and boundary complexes

This file formalizes the subsection "The globe and boundary complexes" of the section "The cylinders
of the globe and boundary complexes" (`sec:globecylinders-cylinders`). A complex is *closed
under faces* if every proper face of an attached cell is an attached cell (`IsFaceClosed`, blueprint
`def:face-closed-complex`). The representable complex of every table is closed under faces, since the
generating cells form a globular set (`tableRepComplex_isFaceClosed`), and so is the boundary complex
(`bdryComplex_isFaceClosed`); both are `lem:globe-complexes-face-closed`.

For the boundary complex `∂D^n`, the attached cell of the index at position `(k, ε)` is the cell
`c^k_{ε,n} = e_{k+1,n}(c^k_ε)` (`bdryGlobCell`). Its faces are the cells of the lower positions, the
boundary inclusion `b_n : ∂D^n → D^n` sends it to the face of the generic cell `γ_n` with label `ε` in
dimension `k`, and the hemispheres `D^n → ∂D^{n+1}` send `γ_n` to `c^n_ε` and its faces to the
cells of the lower positions (`lem:boundary-complex-cells`, `lem:hemisphere-cells`). The attached
cells of the representable complex of the point table `⟨n⟩`, whose model is `D^n`, are `γ_n` and its
proper faces (`lem:globe-complex-cells`).

## Background

`cellFace X h ε x` is the face of the cell `x` with label `ε` in a lower dimension
(`def:iterated-face`), `restrictCell ε x` the face in codimension one, and `cellFace_cellFace`,
`cellFace_map` say that a face of a face is a face and that morphisms commute with faces
(`lem:iterated-face-face`). `globeCell E n` is the generic cell `γ_n = id` of `D^n = y(ι(D_n))`
(`def:globe-cell`), whose `k`-cells are the morphisms `ι(D_k) → ι(D_n)`; `homOfCell x` is the morphism
naming a cell (`def:globe-model-maps`). `bdryInc E h` is the composite `e_{a,b} : ∂D^a → ∂D^b` of the
attachments (`def:chain-composite`). `tableGen E T` sends a cell of the globular set `[T]` to its
generating cell in `D^T` (`def:table-representable`), and `tableRepCell`, `tableRepIdx` are the
bijection between the indices of the representable complex and the cells of `[T]`
(`def:representable-complex`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-! ### Complexes closed under faces -/

/-- **Complexes closed under faces** (blueprint `def:face-closed-complex`). A complex `Z` over a
globular extension `E` is closed under faces if every proper face of an attached cell of `Z` is an
attached cell: for every index `a`, with `z_a` of dimension `k`, every `i < k` and every label `ε`,
there is an index `b` with `z_b = ε_{i,k}^* z_a`. -/
def IsFaceClosed {E : GlobularExtension} (Z : CellComplex E) : Prop :=
  ∀ (a : Z.pres.Idx) (i : Nat) (hi : i < (Z.pres.cellOf a).1) (ε : Globe.Face),
    ∃ b : Z.pres.Idx, Z.pres.cellOf b = ⟨i, cellFace Z.model.val hi ε (Z.pres.cellOf a).2⟩

variable {E : GlobularExtension}

/-- **Globe and boundary complexes are closed under faces**, the representable complexes (blueprint
`lem:globe-complexes-face-closed` (1)). For every table `T`, the representable complex of `T` is
closed under faces: the attached cell of an index is the generating cell of a cell `e` of `[T]`, and
its faces are the generating cells of the faces of `e`, which are attached cells. -/
theorem tableRepComplex_isFaceClosed (T : Table) : IsFaceClosed (tableRepComplex E T) := by
  intro a
  have key : ∀ (c : Σ k : Nat, (tableRep E T).val.Cell k),
      c = ⟨(tableRepCell E T a).1, (tableGen E T).app _ (tableRepCell E T a).2⟩ →
      ∀ (i : Nat) (hi : i < c.1) (ε : Globe.Face),
        ∃ b, (tableRepComplex E T).pres.cellOf b = ⟨i, cellFace (tableRep E T).val hi ε c.2⟩ := by
    intro c hc i hi ε
    subst hc
    refine ⟨tableRepIdx E T ⟨i, gsFace T.cellSet hi ε (tableRepCell E T a).2⟩, ?_⟩
    refine Eq.trans (cellOf_tableRepIdx T _) ?_
    exact congrArg (Sigma.mk i)
      ((tableGen E T).naturality (Globe.face i _ hi ε) (tableRepCell E T a).2)
  exact key _ ((tableRepCell_spec E T).2.2 a).1

/-! ### The cells of the boundary complex -/

variable (E) in
/-- The attached cell `c^k_{ε,n} = e_{k+1,n}(c^k_ε)` of the boundary complex `∂D^n` at the position
`(k, ε)`, for `k < n` (`def:boundary-complex`; no node of its own). -/
noncomputable def bdryGlobCell (n k : Nat) (hk : k < n) (ε : Globe.Face) : (bdryModel E n).val.Cell k :=
  (chainUp (bdryModel E) (fun j => attachIncl (bdryModel E j) (CellData.pair (bdryModelBdry E j)))
    hk).app _ (attachCell (bdryModel E k) (CellData.pair (bdryModelBdry E k)) ε)

/-- The faces of the attached cells of `∂D^{j+2}` in codimension one: the `ε'`-face of `c^{j+1}_ε`
is the image of `c^j_{ε'}` under the attachment `∂D^{j+1} → ∂D^{j+2}`, by condition (1) of
`def:is-attachment` and the definition of `u_{j+1} = (c^j_σ, c^j_τ)`. No node of its own. -/
theorem restrictCell_attachCell_bdry (j : Nat) (ε ε' : Globe.Face) :
    (bdryModel E (j + 2)).val.restrictCell ε'
        (attachCell (bdryModel E (j + 1)) (CellData.pair (bdryModelBdry E (j + 1))) ε)
      = (attachIncl (bdryModel E (j + 1)) (CellData.pair (bdryModelBdry E (j + 1)))).app _
          (attachCell (bdryModel E j) (CellData.pair (bdryModelBdry E j)) ε') := by
  have hb := (isAttachment_attachIncl (bdryModel E (j + 1))
    (CellData.pair (bdryModelBdry E (j + 1)))).bdry_cell ε
  have h₁ := congrArg (fun p : (bdryModel E (j + 2)).val.PairOf j => p.face ε') hb
  refine Eq.trans (Presheaf.bdryOf_face _ _ ε').symm (Eq.trans h₁ ?_)
  refine Eq.trans (Presheaf.PairOf.map_face _ (bdryModelBdry E (j + 1) :
    (bdryModel E (j + 1)).val.PairOf j) ε') ?_
  cases ε' with
  | sigma => rfl
  | tau => rfl

/-- The faces in codimension one of the attached cells of `∂D^n`: the `ε'`-face of `c^{j+1}_{ε,n}`
is `c^j_{ε',n}`. No node of its own. -/
theorem restrictCell_bdryGlobCell (n j : Nat) (hk : j + 1 < n) (ε ε' : Globe.Face) :
    (bdryModel E n).val.restrictCell ε' (bdryGlobCell E n (j + 1) hk ε)
      = bdryGlobCell E n j (Nat.lt_trans (Nat.lt_succ_self j) hk) ε' := by
  have htr : (modelCat E).comp (bdryInc E hk) (bdryInc E (Nat.le_succ (j + 1)))
      = bdryInc E (Nat.lt_trans (Nat.lt_succ_self j) hk) :=
    chainUp_trans (bdryModel E) _ (Nat.le_succ (j + 1)) hk
  have hs : bdryInc E (Nat.le_succ (j + 1))
      = attachIncl (bdryModel E (j + 1)) (CellData.pair (bdryModelBdry E (j + 1))) :=
    chainUp_succ (bdryModel E) _ (j + 1)
  rw [hs] at htr
  refine Eq.trans ((bdryInc E hk).naturality _ _).symm ?_
  refine Eq.trans (congrArg ((bdryInc E hk).app _) (restrictCell_attachCell_bdry j ε ε')) ?_
  exact PresheafHom.congr_app htr _ _

/-- **The attached cells of the boundary complex**, faces (blueprint `lem:boundary-complex-cells`
(1)). For `i < k < n` and labels `ε`, `ε'`, the face of `c^k_{ε,n}` with label `ε'` in dimension `i`
is `c^i_{ε',n}`. By induction on `k`: in codimension one this is `restrictCell_bdryGlobCell`, and a
face in a lower dimension is a face of the source (`lem:iterated-face-face`). -/
theorem cellFace_bdryGlobCell (n : Nat) : ∀ (k : Nat) (hk : k < n) (i : Nat) (hik : i < k)
    (ε ε' : Globe.Face),
    cellFace (bdryModel E n).val hik ε' (bdryGlobCell E n k hk ε)
      = bdryGlobCell E n i (Nat.lt_trans hik hk) ε'
  | 0, _, i, hik, _, _ => absurd hik (Nat.not_lt_zero i)
  | j + 1, hk, i, hik, ε, ε' => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with
    | inl hlt =>
      exact Eq.trans (cellFace_cellFace (bdryModel E n).val hlt (Nat.lt_succ_self j) ε'
          Globe.Face.sigma _).symm
        (Eq.trans (congrArg (cellFace (bdryModel E n).val hlt ε')
          (restrictCell_bdryGlobCell n j hk ε Globe.Face.sigma))
          (cellFace_bdryGlobCell n j _ i hlt Globe.Face.sigma ε'))
    | inr heq =>
      subst heq
      exact restrictCell_bdryGlobCell n i hk ε ε'

/-- The attached cells of the boundary complex are the cells `c^k_{ε,n}` (the defining property of
`def:boundary-complex`): the attached cell of an index at position `(k, ε)` is `c^k_{ε,n}`. No node
of its own. -/
theorem bdryComplex_cellOf (n : Nat) (a : (bdryComplex E n).pres.Idx) :
    (bdryComplex E n).pres.cellOf a = ⟨(bdryComplexLabel E n a).1.val,
      bdryGlobCell E n _ (bdryComplexLabel E n a).1.isLt (bdryComplexLabel E n a).2⟩ :=
  (((bdryComplexLabel_spec E n).2.2 a).1).symm

/-- **Globe and boundary complexes are closed under faces**, the boundary complexes (blueprint
`lem:globe-complexes-face-closed` (2)). For every `n ≥ 0`, the boundary complex `∂D^n` is closed
under faces: the faces of `c^k_{ε,n}` are the cells `c^i_{ε',n}` (`lem:boundary-complex-cells` (1)),
which are attached, since every position is the position of an index. -/
theorem bdryComplex_isFaceClosed (n : Nat) : IsFaceClosed (bdryComplex E n) := by
  intro a
  have key : ∀ (c : Σ k : Nat, (bdryModel E n).val.Cell k),
      c = ⟨(bdryComplexLabel E n a).1.val,
        bdryGlobCell E n _ (bdryComplexLabel E n a).1.isLt (bdryComplexLabel E n a).2⟩ →
      ∀ (i : Nat) (hi : i < c.1) (ε : Globe.Face),
        ∃ b, (bdryComplex E n).pres.cellOf b = ⟨i, cellFace (bdryModel E n).val hi ε c.2⟩ := by
    intro c hc i hi ε
    subst hc
    refine Exists.elim ((bdryComplexLabel_spec E n).2.1
      (⟨i, Nat.lt_trans hi (bdryComplexLabel E n a).1.isLt⟩, ε)) (fun b hb => ⟨b, ?_⟩)
    refine Eq.trans (bdryComplex_cellOf n b) ?_
    rw [cellFace_bdryGlobCell n _ (bdryComplexLabel E n a).1.isLt i hi]
    rw [hb]
  exact key _ (bdryComplex_cellOf n a)

/-! ### The boundary inclusion and the hemispheres on the attached cells -/

/-- The face of the generic cell of `D^n` with label `ε` in dimension `k < n` is the morphism
`ι(ε_{k,n})`: it is the restriction of `id` along `ι(ε_{k,n})`. No node of its own. -/
theorem cellFace_globeCell (n k : Nat) (hk : k < n) (ε : Globe.Face) :
    cellFace (globeModel E n).val hk ε (globeCell E n) = E.incl.map (Globe.face k n hk ε) :=
  E.cat.id_comp _

/-- **The attached cells of the boundary complex**, the boundary inclusion (blueprint
`lem:boundary-complex-cells` (2)). For `k < n` and a label `ε`, the boundary inclusion
`b_n : ∂D^n → D^n` sends `c^k_{ε,n}` to the face of the generic cell `γ_n` with label `ε` in dimension
`k`. There is no `k < 0`; for `n = m + 1` and `k = m` this is `b_{m+1}(u_{m+1}) = ∂γ_{m+1}`
(`lem:boundary-inclusion-bdry`), and for `k < m` the cell is a face of `c^m_{σ,m+1}` (part (1)), and
`b_{m+1}` commutes with faces. -/
theorem bdryIncl_bdryGlobCell (n k : Nat) (hk : k < n) (ε : Globe.Face) :
    ((boundaryInclusionFamily E).map n).app _ (bdryGlobCell E n k hk ε)
      = cellFace (globeModel E n).val hk ε (globeCell E n) := by
  cases n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n =>
  have htop : ∀ ε' : Globe.Face,
      ((boundaryInclusionFamily E).map (n + 1)).app _ (bdryGlobCell E (n + 1) n (Nat.lt_succ_self n) ε')
        = cellFace (globeModel E (n + 1)).val (Nat.lt_succ_self n) ε' (globeCell E (n + 1)) := by
    intro ε'
    have hrefl : bdryInc E (Nat.lt_succ_self n) = (modelCat E).id (bdryModel E (n + 1)) :=
      chainUp_refl (bdryModel E) _ (n + 1)
    have hc : bdryGlobCell E (n + 1) n (Nat.lt_succ_self n) ε'
        = (bdryModelBdry E (n + 1) : (bdryModel E (n + 1)).val.PairOf n).face ε' := by
      refine Eq.trans (PresheafHom.congr_app hrefl _ _) ?_
      cases ε' with
      | sigma => rfl
      | tau => rfl
    have hb := bdryIncl_bdry (isBoundaryModel_bdryModel E (n + 1))
    have h₁ := congrArg (fun p : (globeModel E (n + 1)).val.PairOf n => p.face ε') hb
    exact Eq.trans (congrArg (((boundaryInclusionFamily E).map (n + 1)).app _) hc)
      (Eq.trans (Presheaf.PairOf.map_face _ _ ε').symm (Eq.trans h₁ (Presheaf.bdryOf_face _ _ ε')))
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
  | inl hlt =>
    exact Eq.trans (congrArg (((boundaryInclusionFamily E).map (n + 1)).app _)
        (cellFace_bdryGlobCell (n + 1) n (Nat.lt_succ_self n) k hlt Globe.Face.sigma ε).symm)
      (Eq.trans (cellFace_map _ hlt ε _)
        (Eq.trans (congrArg (cellFace (globeModel E (n + 1)).val hlt ε) (htop Globe.Face.sigma))
          (cellFace_cellFace _ hlt (Nat.lt_succ_self n) ε Globe.Face.sigma _)))
  | inr heq =>
    subst heq
    exact htop ε

variable (E) in
/-- **The hemispheres by label** (blueprint `def:hemispheres-by-label`). For `n ≥ 0` and a label `ε`,
the hemisphere `h^ε_n : D^n → ∂D^{n+1}` is the hemisphere `h^σ_{u_{n+1}}` of `def:hemisphere-maps` for
`ε = σ` and `h^τ_{u_{n+1}}` for `ε = τ`: the morphism naming the member `c^n_ε` of `u_{n+1}`. -/
noncomputable def bdryHemi (n : Nat) :
    Globe.Face → (modelCat E).Hom (globeModel E n) (bdryModel E (n + 1))
  | Globe.Face.sigma => bdryHemiSrc (bdryModelBdry E (n + 1))
  | Globe.Face.tau => bdryHemiTgt (bdryModelBdry E (n + 1))

/-- The hemispheres of `bdryHemi` are those of `def:hemisphere-maps`. No node of its own. -/
theorem bdryHemi_sigma (n : Nat) :
    bdryHemi E n Globe.Face.sigma = bdryHemiSrc (bdryModelBdry E (n + 1)) := rfl

/-- The hemispheres of `bdryHemi` are those of `def:hemisphere-maps`. No node of its own. -/
theorem bdryHemi_tau (n : Nat) :
    bdryHemi E n Globe.Face.tau = bdryHemiTgt (bdryModelBdry E (n + 1)) := rfl

/-- **The hemispheres on the cells of the globe**, at the generic cell (blueprint
`lem:hemisphere-cells`). The hemisphere `h^ε_n` sends the generic cell `γ_n` to
`c^n_{ε,n+1} = c^n_ε`. -/
theorem bdryHemi_globeCell (n : Nat) (ε : Globe.Face) :
    (bdryHemi E n ε).app _ (globeCell E n) = bdryGlobCell E (n + 1) n (Nat.lt_succ_self n) ε := by
  have hrefl : bdryInc E (Nat.lt_succ_self n) = (modelCat E).id (bdryModel E (n + 1)) :=
    chainUp_refl (bdryModel E) _ (n + 1)
  refine Eq.trans ?_ (PresheafHom.congr_app hrefl _ _).symm
  cases ε with
  | sigma => exact homOfCell_globeCell _
  | tau => exact homOfCell_globeCell _

/-- **The hemispheres on the cells of the globe**, at the faces (blueprint `lem:hemisphere-cells`). For `k < n` and labels `ε`, `ε'`, the hemisphere `h^ε_n` sends the
face of `γ_n` with label `ε'` in dimension `k` to `c^k_{ε',n+1}`: it is the face of `c^n_ε` with
label `ε'`, by `lem:boundary-complex-cells` (1). -/
theorem bdryHemi_cellFace (n k : Nat) (hk : k < n) (ε ε' : Globe.Face) :
    (bdryHemi E n ε).app _ (cellFace (globeModel E n).val hk ε' (globeCell E n))
      = bdryGlobCell E (n + 1) k (Nat.lt_trans hk (Nat.lt_succ_self n)) ε' := by
  exact Eq.trans (cellFace_map _ hk ε' _)
    (Eq.trans (congrArg (cellFace (bdryModel E (n + 1)).val hk ε') (bdryHemi_globeCell n ε))
      (cellFace_bdryGlobCell (n + 1) n (Nat.lt_succ_self n) k hk ε ε'))

/-! ### The cells of the globe complexes -/

/-- The generating cell of the cell `[L_0, y]` of the point table `⟨n⟩`, for a morphism of globes
`y : D_k → D_n`, is the morphism `ι(y)` of `D^n`. No node of its own. -/
theorem tableGen_point (n k : Nat) (y : Globe.Hom k n) :
    (tableGen E (Table.point n)).app k ((Table.point n).cell (Table.pointVert n) y) = E.incl.map y :=
  Eq.trans (congrArg (fun t => E.cat.comp t (E.incl.map y)) (E.incl.map_id n))
    (E.cat.id_comp _)

/-- **The attached cells of the globe complexes** (blueprint `lem:globe-complex-cells` (1)). The
attached cell of every index of the representable complex of the point table `⟨n⟩` is the generic
cell `γ_n` or one of its proper faces. -/
theorem globeComplex_cellOf (n : Nat) (a : (tableRepComplex E (Table.point n)).pres.Idx) :
    (tableRepComplex E (Table.point n)).pres.cellOf a = ⟨n, globeCell E n⟩ ∨
      ∃ (k : Nat) (hk : k < n) (ε : Globe.Face),
        (tableRepComplex E (Table.point n)).pres.cellOf a
          = ⟨k, cellFace (globeModel E n).val hk ε (globeCell E n)⟩ := by
  have key : ∀ (k : Nat) (y : Globe.Hom k n),
      (⟨k, E.incl.map y⟩ : Σ k : Nat, (globeModel E n).val.Cell k) = ⟨n, globeCell E n⟩ ∨
        ∃ (k' : Nat) (hk : k' < n) (ε : Globe.Face),
          (⟨k, E.incl.map y⟩ : Σ k : Nat, (globeModel E n).val.Cell k)
            = ⟨k', cellFace (globeModel E n).val hk ε (globeCell E n)⟩ := by
    intro k y
    cases Nat.lt_or_ge k n with
    | inl hlt =>
      refine Exists.elim (Globe.hom_eq_face_of_lt y hlt) (fun ε hε => Or.inr ⟨k, hlt, ε, ?_⟩)
      subst hε
      exact congrArg (Sigma.mk k) (cellFace_globeCell n k hlt ε).symm
    | inr hge =>
      have hkn : k = n := Nat.le_antisymm (Globe.le_of_hom y) hge
      subst hkn
      have hy := Globe.eq_id k y
      subst hy
      exact Or.inl (congrArg (Sigma.mk k) (E.incl.map_id k))
  refine Exists.elim (Table.point_cell n (tableRepCell E (Table.point n) a).2) (fun y hy => ?_)
  have hc : (tableRepComplex E (Table.point n)).pres.cellOf a
      = ⟨(tableRepCell E (Table.point n) a).1, E.incl.map y⟩ :=
    Eq.trans ((tableRepCell_spec E (Table.point n)).2.2 a).1
      (congrArg (Sigma.mk _) (Eq.trans (congrArg ((tableGen E (Table.point n)).app _) hy)
        (tableGen_point n _ y)))
  rw [hc]
  exact key _ y

/-- **The attached cells of the globe complexes** (blueprint `lem:globe-complex-cells` (2)). The
generic cell `γ_n` and each of its proper faces are attached cells of the representable complex of
the point table `⟨n⟩`. -/
theorem globeComplex_attached (n : Nat) :
    (∃ a, (tableRepComplex E (Table.point n)).pres.cellOf a = ⟨n, globeCell E n⟩) ∧
      ∀ (k : Nat) (hk : k < n) (ε : Globe.Face), ∃ a,
        (tableRepComplex E (Table.point n)).pres.cellOf a
          = ⟨k, cellFace (globeModel E n).val hk ε (globeCell E n)⟩ := by
  refine ⟨⟨tableRepIdx E (Table.point n) ⟨n, (Table.point n).cell (Table.pointVert n) (Globe.id n)⟩,
    ?_⟩, fun k hk ε => ⟨tableRepIdx E (Table.point n)
      ⟨k, (Table.point n).cell (Table.pointVert n) (Globe.face k n hk ε)⟩, ?_⟩⟩
  · refine Eq.trans (cellOf_tableRepIdx _ _) ?_
    exact congrArg (Sigma.mk n) (Eq.trans (tableGen_point n n _) (E.incl.map_id n))
  · refine Eq.trans (cellOf_tableRepIdx _ _) ?_
    exact congrArg (Sigma.mk k) (Eq.trans (tableGen_point n k _) (cellFace_globeCell n k hk ε).symm)

end HomotopyHypothesis.GlobeCylinders
