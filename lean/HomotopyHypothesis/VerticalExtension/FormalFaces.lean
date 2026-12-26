import HomotopyHypothesis.VerticalExtension.BelowValues

/-!
# Formal faces of representables and of relative cylinders

This file proves part (a) of `lem:formal-structure` of the section `sec:verticalext-bounds`: representable
complexes have formal faces (`hasFormalFaces_tableRep`) and the chosen relative cylinders `J_S` have formal faces
(`hasFormalFaces_relCyl`). Part (b) is in `FormalStructure.lean`, whose module docstring recalls the notions and
describes the proofs.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

open AraCoherator VerticalTable

variable {E : PresentedExt Θ}

/-- **Formal faces and formal maps**, part (a) for representables (blueprint `lem:formal-structure` (a)). Let
`Θ` be a globular completion, `𝓐` a presented extension over `Θ`, `E` a presented extension over `Θ`, `ι : 𝓐 → E` a
morphism of presented extensions and `T'` a table. The representable complex `D^{T'}` has formal faces. -/
theorem hasFormalFaces_tableRep (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (T' : Table) :
    HasFormalFaces ι (tableRepComplex E.ext T') := by
  -- An attached cell is a generating cell (`lem:representable-complex-cells`), over the formal coherences by
  -- `lem:formal-closure` (b)(1); its faces are over them by `lem:formal-closure-faces`.
  intro a i hi ε
  have hgen : IsOverFormal ι ⟨((tableRepComplex E.ext T').pres.cellOf a).1,
      ((tableRepComplex E.ext T').pres.cellOf a).2⟩ := by
    rw [((tableRepCell_spec E.ext T').2.2 a).1]
    exact isOverFormal_tableGen hΘ ι T' _
  exact isOverFormal_tableRep_face hΘ ι T' _ hgen hi ε

/-- A morphism of models `f : D^{T'} → Y` is formal as soon as it sends the generating cell of every cell of `[T']` to a
cell over the formal coherences, since the attached cells of the representable complex are the generating cells
(`lem:representable-complex-cells`). It serves for `β`, `θ`, `β_U`, `θ_U` and `λ`. -/
theorem isFormalHom_tableRep_of_gen {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {T' : Table} {Y : Mod E.ext}
    (f : (modelCat E.ext).Hom (tableRep E.ext T') Y)
    (hf : ∀ (k : Nat) (e : T'.Cells k), IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T').app k e)⟩) :
    IsFormalHom ι (tableRepComplex E.ext T') f := by
  intro a
  rw [((tableRepCell_spec E.ext T').2.2 a).1]
  exact hf _ _

/-- The cells `β e`, `θ v` and `μ_v` of the datum of `J_S` are over the formal coherences: they are attached cells of
`J_S` (`def:marking-relative-cylinder` (ii)), and an attached cell has no occurrence (`cor:subterm-over` (b)). -/
theorem isOverFormal_relCyl_cellOf (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) (c : CylinderCell S) : IsOverFormal ι ((relCyl (extensionOps χ ι) S).datum.cellOf c) := by
  obtain ⟨e, _, hsurj, hcell⟩ := (relCyl (extensionOps χ ι) S).attaches
  obtain ⟨a, ha⟩ := hsurj c
  have h₁ : (relCyl (extensionOps χ ι) S).datum.cellOf c = (relCyl (extensionOps χ ι) S).cx.pres.cellOf a := by
    rw [← ha]
    exact (hcell a).1
  rw [h₁]
  exact E.isOver_cellOf hΘ _ a (FormalGen ι)

/-- The bottom `β : D^T → J_S` of the datum of `J_S` is formal: it sends the generating cell of `e` to the attached cell
`β e`. -/
theorem isFormalHom_relCyl_bot (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) : IsFormalHom ι (tableRepComplex E.ext T) (relCyl (extensionOps χ ι) S).datum.bot :=
  isFormalHom_tableRep_of_gen ι _ (fun _ e => isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.bot e))

/-- The top `θ : D^T → J_S` of the datum of `J_S` is formal: it sends the generating cell of a mark `v` to the attached
cell `θ v`, and that of a cell `e` of `S` to `θ e = β e`, an attached cell. -/
theorem isFormalHom_relCyl_top (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) : IsFormalHom ι (tableRepComplex E.ext T) (relCyl (extensionOps χ ι) S).datum.top := by
  refine isFormalHom_tableRep_of_gen ι _ (fun k e => ?_)
  cases Classical.em (S.cells.mem k e) with
  | inl he =>
    rw [← (relCyl (extensionOps χ ι) S).datum.agree e he]
    exact isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.bot e)
  | inr he => exact isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.top e he)

/-- Let `Z` be a complex over `E`, `f : D^{T'} → Z` a formal morphism of models and `e` a `k`-cell of `[T']`. For every
`i < k` and every label `ε ∈ {σ, τ}`, the face `ε_{i,k}^* f(e)` of the image of the generating cell of `e` is over the
formal coherences: it is the image under `f` of a face of the generating cell (`lem:formal-closure-faces`,
`lem:formal-morphisms` (a)). -/
theorem isOverFormal_face_of_formalHom (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {T' :
    Table}
    {Z : CellComplex E.ext} (f : (modelCat E.ext).Hom (tableRep E.ext T') Z.model)
    (hf : IsFormalHom ι (tableRepComplex E.ext T') f) {k : Nat} (e : T'.Cells k) {i : Nat} (hi : i < k)
    (ε : Globe.Face) : IsOverFormal ι ⟨i, cellFace Z.model.val hi ε (f.app _ ((tableGen E.ext T').app k e))⟩ := by
  have h₁ := isOverFormal_tableRep_face hΘ ι T' _ (isOverFormal_tableGen hΘ ι T' e) hi ε
  have h₂ := isOverFormal_app hΘ ι (Z' := tableRepComplex E.ext T') (Z := Z) f hf _ h₁
  exact Eq.subst (motive := fun t => IsOverFormal ι ⟨i, t⟩) (Model.cellFace_map f hi ε _) h₂

/-- Let `Z` be a complex over `E` with formal faces up to dimension `m`, `W` a globular set, `A'` a sub-presheaf of `W`,
`n ≤ b ≤ m` natural numbers, `w` an `n`-cell of `W`, `x` a `b`-cell of `Z` over the formal coherences, and `mid` a
family of middle cells below `n` for `A' ⊆ W` in `Z` whose values are over the formal coherences. Then the partial
conjugate `x^{mid,w}_{<j}` (operations `𝒪^ι`) is over the formal coherences for every `j ≤ n`. This is the analogue
of `lem:below-images` (b)(2) for cells over the formal coherences, proved by the same induction on `j` with
`lem:formal-images` (b) at each step; it treats the source of `μ_v` in the proof of `hasFormalFaces_relCyl`. -/
theorem isOverFormal_conjugateUpTo_cx (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) {m : Nat} (hZ : HasFormalFacesUpTo ι Z m) (W : Presheaf Globe.category)
    (A' : SubPresheaf W) {n b : Nat} (hnb : n ≤ b) (hbm : b ≤ m) (w : W.obj n) (x : Z.model.val.Cell b)
    (mid : Model.MiddleCellsBelow W A' Z.model n)
    (hx : IsOverFormal ι ⟨b, x⟩)
    (hmid : ∀ (k : Nat) (hk : k < n) (v : W.obj k) (hv : ¬ A'.mem k v), IsOverFormal ι ⟨k + 1, mid k hk v hv⟩)
    (j : Nat) (hj : j ≤ n) :
    IsOverFormal ι ⟨b, conjugateUpTo (extensionOps χ ι) W A' Z.model hnb w x mid j hj⟩ := by
  have hops := isOverFormal_ops hΘ χ ι Z hZ
  revert hj
  induction j with
  | zero => exact fun _ => hx
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    have hjm : j + 1 ≤ m := Nat.le_trans hj (Nat.le_trans hnb hbm)
    -- Step `j` applies the left factor over `t_j(w)`, then the right factor over `s_j(w)`; each leaves its argument
    -- unchanged when its face lies in `A'`.
    exact VerticalTable.isOverFormal_dite ι _ _ _ _
      (fun _ => VerticalTable.isOverFormal_dite ι _ _ _ _ (fun _ => hprev)
        (fun hu => hops.1 _ hbm _ _ (hmid _ _ _ hu) hprev))
      (fun hv => hops.2.1 _ hbm _ _
        (VerticalTable.isOverFormal_dite ι _ _ _ _ (fun _ => hprev)
          (fun hu => hops.1 _ hbm _ _ (hmid _ _ _ hu) hprev))
        (hops.2.2.1 hjm _ (hmid _ _ _ hv)))

/-- **Formal faces and formal maps**, part (a) for relative cylinders (blueprint `lem:formal-structure` (a)).
Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ`, `χ` an admissible contraction of `𝓐`, `E` a
presented extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `T` a table and `S` a marking of `T`.
The relative cylinder `J_S` over `(E, 𝒪^ι)` has formal faces. -/
theorem hasFormalFaces_relCyl (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) : HasFormalFaces ι (relCyl (extensionOps χ ι) S).cx := by
  -- Induction on `m`: `J_S` has formal faces up to dimension `m` (`rem:formal-faces-up-to`).
  -- Step 1: the bottom and the top are formal.
  have hbot := isFormalHom_relCyl_bot hΘ χ ι S
  have htop := isFormalHom_relCyl_top hΘ χ ι S
  refine hasFormalFaces_of_upTo (fun m => ?_)
  induction m with
  | zero =>
    intro a ha i hi _
    exact absurd (Nat.lt_of_lt_of_le hi ha) (Nat.not_lt_zero i)
  | succ m ih =>
    -- Step 2: an attached cell is the cell of the datum at a cylinder cell.
    intro a ha i hi ε
    obtain ⟨e, _, _, hcell⟩ := (relCyl (extensionOps χ ι) S).attaches
    suffices key : ∀ zz : Σ k : Nat, (relCyl (extensionOps χ ι) S).cx.model.val.Cell k,
        zz = (relCyl (extensionOps χ ι) S).datum.cellOf (e a) → zz.1 ≤ m + 1 →
        ∀ (i : Nat) (hi : i < zz.1) (ε : Globe.Face), IsOverFormal ι ⟨i, cellFace _ hi ε zz.2⟩ from
      key _ (hcell a).1.symm ha i hi ε
    intro zz hzz
    subst hzz
    generalize e a = c
    cases c with
    -- Step 3: the faces of `β e` and `θ v` are images of faces of generating cells under `β` and `θ`.
    | bot e' => exact fun _ i hi ε => isOverFormal_face_of_formalHom hΘ ι _ hbot e' hi ε
    | top v _ => exact fun _ i hi ε => isOverFormal_face_of_formalHom hΘ ι _ htop v hi ε
    | @mid k v hv =>
      show k + 1 ≤ m + 1 → ∀ (i : Nat) (hi : i < k + 1) (ε : Globe.Face),
        IsOverFormal ι ⟨i, cellFace _ hi ε ((relCyl (extensionOps χ ι) S).datum.mid v hv)⟩
      intro hk i hi ε
      have hkm := Nat.le_of_succ_le_succ hk
      have hcomp := (relCyl (extensionOps χ ι) S).datum.compatible v hv
      cases Nat.lt_or_ge i _ with
      | inl hik =>
        -- Step 4: a face of `μ_v` below the dimension of `v` is a face of its target `θ v`.
        have h₁ := (cellFace_cellFace (relCyl (extensionOps χ ι) S).cx.model.val hik (Nat.lt_succ_self _) ε
          Globe.Face.tau ((relCyl (extensionOps χ ι) S).datum.mid v hv)).symm
        rw [h₁]
        have h₂ : cellFace (relCyl (extensionOps χ ι) S).cx.model.val (Nat.lt_succ_self _) Globe.Face.tau
            ((relCyl (extensionOps χ ι) S).datum.mid v hv)
            = (relCyl (extensionOps χ ι) S).datum.top.app _ ((tableGen E.ext T).app _ v) := hcomp.2
        rw [h₂]
        exact isOverFormal_face_of_formalHom hΘ ι _ htop v hik ε
      | inr hik =>
        have hie := Nat.le_antisymm (Nat.le_of_lt_succ hi) hik
        subst hie
        cases ε with
        | sigma =>
          -- Step 5: the source of `μ_v` is the conjugate of `β v` by the middle cells at the marks among the faces of
          -- `v` (`def:marking-cylinder-datum`), of dimension at most `m`, so the induction hypothesis applies.
          show IsOverFormal ι ⟨_, (relCyl (extensionOps χ ι) S).cx.model.val.src
            ((relCyl (extensionOps χ ι) S).datum.mid v hv)⟩
          rw [hcomp.1]
          exact isOverFormal_conjugateUpTo_cx hΘ χ ι _ ih T.cellSet S.cells (Nat.le_refl _) hkm v _ _
            (isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.bot v))
            (fun _ _ v' hv' => isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.mid v' hv')) _ (Nat.le_refl _)
        | tau =>
          -- Step 6: the target of `μ_v` is the attached cell `θ v`.
          show IsOverFormal ι ⟨_, (relCyl (extensionOps χ ι) S).cx.model.val.tgt
            ((relCyl (extensionOps χ ι) S).datum.mid v hv)⟩
          rw [hcomp.2]
          exact isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.top v hv)

end VerticalExt

end HomotopyHypothesis.Globular
