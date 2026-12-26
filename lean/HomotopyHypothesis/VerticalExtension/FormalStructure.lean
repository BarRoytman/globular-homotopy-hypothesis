import HomotopyHypothesis.VerticalExtension.FormalFaces
import HomotopyHypothesis.VerticalTable.VerticalHomotopy
import HomotopyHypothesis.VerticalTable.Datum
import HomotopyHypothesis.VerticalTable.Folding

/-!
# Formal faces and formal maps

This file proves `lem:formal-structure` of the section `sec:verticalext-bounds`. Throughout, `Θ` is a globular
completion, `𝓐` a presented extension over `Θ` (whose generators have the dimension property in part (b)), `χ` an
admissible contraction of `𝓐`, `E` a presented extension over `Θ` and `ι : 𝓐 → E` a morphism of presented extensions;
the blueprint writes it `υ`. Cells over the formal coherences are taken along `ι`, composites,
reversals and identity cells are those of `𝒪^ι` (`extensionOps χ ι`), and `J_S` is the chosen relative cylinder of a
marking `S` of a table `T` over `(E, 𝒪^ι)`, with datum `(β, θ, μ)`.

Part (a) is `hasFormalFaces_tableRep` (representable complexes have formal faces) and `hasFormalFaces_relCyl`
(`J_S` has formal faces), in `FormalFaces.lean`; part (b) is `isFormal_verticalMaps` (the datum of `J_S` is
formal, and so are the bottom and top of the vertical table, the unfolding and folding maps and the vertical
homotopy). These three theorems are the ones used later in the chapter; the other declarations have no blueprint
node.

The proofs are the blueprint's. In the proof for `J_S`, the faces of `β e` and of `θ v` are images of faces of
generating cells of `D^T` under the formal morphisms `β` and `θ` (`isOverFormal_face_of_formalHom`), and a face of
`μ_v` of dimension less than that of `v` is read as a face of the target `θ v`, so the faces of the source of `μ_v`
are not needed and `lem:below-faces` (a) is not used in part (a).

## Background

Recall from `Below.lean` (`def:formal-morphism`, `def:formal-faces-up-to`) that a morphism of models out of a complex
is formal (`IsFormalHom`) if it sends every attached cell to a cell over the formal coherences, that a complex has
formal faces (`HasFormalFaces`), or formal faces up to dimension `m` (`HasFormalFacesUpTo`), if every proper face of
every attached cell, or of every attached cell of dimension at most `m`, is over the formal coherences, and that a
cylinder datum is formal (`IsFormalDatum`) if its bottom and top are formal and its components are over the formal
coherences. The representable complex `tableRepComplex E.ext T'` (`def:representable-complex`) is `D^{T'}`, presented
with the generating cells as attached cells. The cylinder cells of `S` (`CylinderCell S`, `def:marking-cylinder-cells`)
are symbols `β e`, `θ v`, `μ_v`, and `datum.cellOf` sends them to the attached cells of `J_S`. The datum `δ_{J_S}` of
`J_S` read as a cylinder datum for the pair `(D^T, ⟨⟨S⟩⟩)` is `pairDatum` (`def:canonical-cells` (1)), and
`conjugateUpTo … j` is the partial conjugate `x^{h,w}_{<j}` (`def:conjugate-along`). The vertical table `U_S` is
`S.verticalTable`; `VerticalTable.bottom`, `top`, `unfold`, `fold` and `verticalHomotopy` are `β_U`, `θ_U`, `Γ`, `λ` and
`Ψ = λ ∘ Γ` (`def:vertical-bottom`, `def:vertical-top`, `def:vertical-datum`, `def:folding-map`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

open AraCoherator VerticalTable

variable {E : PresentedExt Θ}

/-- A `(p + 1)`-cell `x` transported along `p = q` is `x` as a cell with its dimension. It reads the component of
`δ_{J_S}` at an index, a middle cell `μ_v` transported in this way (`Model.RelCylinder.pairDatum`), as `μ_v`. -/
theorem sigma_cast_succ {Y : Mod E.ext} {p q : Nat} (h : p = q) (x : Y.val.Cell (p + 1)) :
    (⟨q + 1, cast (congrArg (fun k => Y.val.Cell (k + 1)) h) x⟩ : Σ k : Nat, Y.val.Cell k) = ⟨p + 1, x⟩ := by
  subst h
  rfl

/-- A morphism of models `p : J_S → Y` is formal as soon as its values at the cells `β e`, `θ v` and `μ_v` of the datum
of `J_S` are over the formal coherences, since these are the attached cells of `J_S` (`def:marking-relative-cylinder`
(ii)). -/
theorem isFormalHom_relCyl_of_cellOf {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐
    E) {T : Table}
    (S : T.Marking) {Y : Mod E.ext} (p : (modelCat E.ext).Hom (relCyl (extensionOps χ ι) S).cx.model Y)
    (hp : ∀ c : CylinderCell S, IsOverFormal ι ⟨((relCyl (extensionOps χ ι) S).datum.cellOf c).1,
      p.app _ ((relCyl (extensionOps χ ι) S).datum.cellOf c).2⟩) :
    IsFormalHom ι (relCyl (extensionOps χ ι) S).cx p := by
  intro a
  obtain ⟨e, _, _, hcell⟩ := (relCyl (extensionOps χ ι) S).attaches
  rw [← (hcell a).1]
  exact hp (e a)

/-- The unfolding map `Γ : J_S → D^{U_S}` is formal, a claim of `lem:formal-structure` (b). By
`lem:marking-relative-cylinder` (1), `Γ` sends `β e`, `θ v` and `μ_v` to `β_U(e)`, `θ_U(v)` and `γ_v`, which are over
the formal coherences by `lem:vertical-bottom-generating` with `lem:formal-closure` (b)(1), by
`lem:vertical-top-cells` (b) and by `lem:vertical-datum` (b). -/
theorem isFormalHom_unfold (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) :
    IsFormalHom ι (relCyl (extensionOps χ ι) S).cx (VerticalTable.unfold hΘ hA χ ι S) := by
  have hcar := (relCyl (extensionOps χ ι) S).lift_carries (VerticalTable.datum hΘ hA χ ι S)
  refine isFormalHom_relCyl_of_cellOf χ ι S _ (fun c => ?_)
  cases c with
  | @bot k e =>
    have h₁ := PresheafHom.congr_app hcar.1 _ ((tableGen E.ext T).app k e)
    exact Eq.subst (motive := fun t => IsOverFormal ι ⟨k, t⟩) h₁.symm
      (VerticalTable.isOverFormal_bottom_tableGen hΘ ι S e)
  | @top k v _ =>
    have h₁ := PresheafHom.congr_app hcar.2.1 _ ((tableGen E.ext T).app k v)
    have h₂ := Eq.subst (motive := fun t => IsOverFormal ι ⟨k, t⟩) (VerticalTable.top_tableGen hΘ hA χ ι S v).symm
      (VerticalTable.isOverFormal_topCell hΘ hA χ ι S k v)
    exact Eq.subst (motive := fun t => IsOverFormal ι ⟨k, t⟩) h₁.symm h₂
  | @mid k v hv =>
    exact Eq.subst (motive := fun t => IsOverFormal ι ⟨k + 1, t⟩) (hcar.2.2 v hv).symm
      (VerticalTable.isOverFormal_midCell hΘ hA χ ι S v hv)

/-- The folding map `λ : D^{U_S} → J_S` is formal, a claim of `lem:formal-structure` (b). With `d` the least dimension
of a mark of `S`, `λ` sends the main disk at an old position `j` to `x_j`, the cell `β(m_j)` or
`μ_{m_j} ∗_d 1_{β(m_j)}`, and the inserted disk at `(p, i)` to `z_{p,i} = Ξ_i` (`lem:folding-map-disks`), which is
formed from middle cells, images under `β` of extended chain paths and an identity cell `1_{β(c_0)}` by composites
and reversals (`def:folding-cells`). These cells are over the formal coherences by `lem:formal-images` (b) in `J_S`,
which has formal faces by `hasFormalFaces_relCyl`, and so are their restrictions by `lem:below-faces` (a). -/
theorem isFormalHom_fold (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) :
    IsFormalHom ι (tableRepComplex E.ext S.verticalTable) (VerticalTable.fold (extensionOps χ ι) S) := by
  have hff := hasFormalFaces_relCyl hΘ χ ι S
  have hbot := isFormalHom_relCyl_bot hΘ χ ι S
  have hcell := isOverFormal_relCyl_cellOf hΘ χ ι S
  have hops := isOverFormal_ops hΘ χ ι (relCyl (extensionOps χ ι) S).cx (hff.upTo (S.leastDim + 1))
  have hdd : S.leastDim + 1 ≤ S.leastDim + 1 := Nat.le_refl _
  have hd : S.leastDim ≤ S.leastDim + 1 := Nat.le_succ _
  -- Step 1: the images under `β` of the extended chain paths `Π_l`, cells of `D^T` over the formal coherences.
  have hpath : ∀ {p q : Nat} (R : T.IsThickRun S.leastDim p q) (l : Nat), IsOverFormal ι
      ⟨S.leastDim + 1, (relCyl (extensionOps χ ι) S).datum.bot.app _
        (VerticalTable.extendedChainPath (extensionOps χ ι) R l)⟩ := by
    intro p q R l
    have hrep := isOverFormal_tableRep_ops hΘ χ ι T
    have hchain : ∀ k i : Nat, IsOverFormal ι ⟨S.leastDim + 1, chainPath (extensionOps χ ι) R k i⟩ := by
      intro k
      induction k with
      | zero => exact fun i => isOverFormal_tableGen hΘ ι T _
      | succ k ih => exact fun i => hrep.1 _ _ _ (isOverFormal_tableGen hΘ ι T _) (ih (i + 1))
    have hext : IsOverFormal ι ⟨S.leastDim + 1, VerticalTable.extendedChainPath (extensionOps χ ι) R l⟩ := by
      cases l with
      | zero => exact hrep.2.2.2 _ (isOverFormal_tableGen hΘ ι T _)
      | succ l => exact hchain l 0
    exact isOverFormal_app hΘ ι (Z' := tableRepComplex E.ext T) _ hbot _ hext
  -- Step 2: the cells `Ξ_i` and the return paths `Λ_i` along a chain.
  have hstep : ∀ {p q : Nat} (R : T.IsThickRun S.leastDim p q) (i : Nat)
      (Λ : (relCyl (extensionOps χ ι) S).cx.model.val.Cell (S.leastDim + 1)), IsOverFormal ι ⟨_, Λ⟩ →
      IsOverFormal ι ⟨_, VerticalTable.foldStep (extensionOps χ ι) S R i Λ⟩ := by
    intro p q R i Λ hΛ
    exact VerticalTable.isOverFormal_dite ι _ _ _ _
      (fun _ => hops.1 _ hdd _ _ (hcell (CylinderCell.mid _ _))
        (hops.1 _ hdd _ _ (hops.2.2.1 hdd _ (hpath R _)) hΛ))
      (fun _ => hΛ)
  have hret : ∀ {p q : Nat} (R : T.IsThickRun S.leastDim p q) (i : Nat),
      IsOverFormal ι ⟨_, VerticalTable.foldReturn (extensionOps χ ι) S R i⟩ := by
    intro p q R i
    induction i with
    | zero => exact hops.2.2.2 hd _ (hcell (CylinderCell.bot _))
    | succ i ih => exact hops.1 _ hdd _ _ ih (hops.2.2.1 hdd _ (hstep R i _ ih))
  -- Step 3: the entries `x_j` at the old disks and `z_{p,i}` at the inserted disks.
  have hold : ∀ j, IsOverFormal ι ⟨_, VerticalTable.foldOld (extensionOps χ ι) S j⟩ := by
    intro j
    refine VerticalTable.isOverFormal_dite ι _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    · exact isOverFormal_restrict hΘ ι _ (hff.upTo _) hdd _
        (hops.1 _ hdd _ _ (hcell (CylinderCell.mid _ _)) (hops.2.2.2 hd _ (hcell (CylinderCell.bot _)))) _
    · exact isOverFormal_restrict hΘ ι _ (hff.upTo _) (Nat.le_refl _) _ (hcell (CylinderCell.bot _)) _
  have hnew : ∀ p i hi, IsOverFormal ι ⟨_, VerticalTable.foldNew (extensionOps χ ι) S p i hi⟩ :=
    fun _ i _ => hstep _ i _ (hret _ i)
  -- Step 4: every generating cell of `D^{U_S}` is a restriction of an old or an inserted disk
  -- (`lem:table-cell-main-disk`, `lem:table-insert-disks-cases`), and `λ` commutes with restrictions.
  have hlift : ∀ {n K L : Nat} (hKL : K = L) (g : Globe.Hom K L) (y : Globe.Hom n L),
      ∃ y' : Globe.Hom n K, Globe.comp g y' = y := by
    intro n K L hKL
    subst hKL
    intro g y
    refine ⟨y, ?_⟩
    rw [Globe.eq_id K g]
    exact Globe.id_comp _ _ y
  refine isFormalHom_tableRep_of_gen ι _ (fun n c => ?_)
  obtain ⟨P, y, hc⟩ := S.verticalTable.exists_long c
  subst hc
  cases S.verticalData.pos_cases P with
  | inl hP =>
    obtain ⟨j, hj⟩ := hP
    subst hj
    obtain ⟨y', hy'⟩ := hlift (S.verticalData.long_oldPos j).symm
      (Globe.sourceOrId _ _ (Nat.le_of_eq (S.verticalData.long_oldPos j).symm)) y
    subst hy'
    have e₁ : (VerticalTable.fold (extensionOps χ ι) S).app _ ((tableGen E.ext S.verticalTable).app n
        (S.verticalTable.cellSet.restrict y' (S.verticalData.oldDisk j)))
        = (globCells (relCyl (extensionOps χ ι) S).cx.model.val).restrict y'
          (VerticalTable.foldOld (extensionOps χ ι) S j) := by
      refine Eq.trans (congrArg ((VerticalTable.fold (extensionOps χ ι) S).app _)
        ((tableGen E.ext S.verticalTable).naturality y' (S.verticalData.oldDisk j))) ?_
      refine Eq.trans ((VerticalTable.fold (extensionOps χ ι) S).naturality _ _) ?_
      exact congrArg _ (VerticalTable.fold_oldDisk (extensionOps χ ι) S j)
    exact Eq.subst (motive := fun t => IsOverFormal ι ⟨n, t⟩) e₁.symm
      (isOverFormal_restrict hΘ ι _ (hff.upTo _) (Nat.le_refl _) _ (hold j) y')
  | inr hP =>
    obtain ⟨p, i, hi, hj⟩ := hP
    subst hj
    obtain ⟨y', hy'⟩ := hlift (S.verticalData.long_newPos p i hi).symm
      (Globe.sourceOrId _ _ (Nat.le_of_eq (S.verticalData.long_newPos p i hi).symm)) y
    subst hy'
    have e₁ : (VerticalTable.fold (extensionOps χ ι) S).app _ ((tableGen E.ext S.verticalTable).app n
        (S.verticalTable.cellSet.restrict y' (S.verticalData.newDisk p i hi)))
        = (globCells (relCyl (extensionOps χ ι) S).cx.model.val).restrict y'
          (VerticalTable.foldNew (extensionOps χ ι) S p i hi) := by
      refine Eq.trans (congrArg ((VerticalTable.fold (extensionOps χ ι) S).app _)
        ((tableGen E.ext S.verticalTable).naturality y' (S.verticalData.newDisk p i hi))) ?_
      refine Eq.trans ((VerticalTable.fold (extensionOps χ ι) S).naturality _ _) ?_
      exact congrArg _ (VerticalTable.fold_newDisk (extensionOps χ ι) S p i hi)
    exact Eq.subst (motive := fun t => IsOverFormal ι ⟨n, t⟩) e₁.symm
      (isOverFormal_restrict hΘ ι _ (hff.upTo _) (Nat.le_refl _) _ (hnew p i hi) y')

/-- **Formal faces and formal maps**, part (b) (blueprint `lem:formal-structure` (b)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `E` a presented extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `T` a table
and `S` a marking of `T`, and let `J_S` be the relative cylinder of `S` over `(E, 𝒪^ι)`. The datum `δ_{J_S}` of `J_S`,
a cylinder datum for the pair `(D^T, ⟨⟨S⟩⟩)`, is formal. The following morphisms of models are formal: the bottom
`β_U : D^T → D^{U_S}` and the top `θ_U : D^T → D^{U_S}` of the vertical table, the unfolding map `Γ : J_S → D^{U_S}`,
the folding map `λ : D^{U_S} → J_S` and the vertical homotopy `Ψ : J_S → J_S`; the claims appear in this order in the
conjunction. -/
theorem isFormal_verticalMaps (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) :
    IsFormalDatum ι (relCyl (extensionOps χ ι) S).pairDatum ∧
      IsFormalHom ι (tableRepComplex E.ext T) (VerticalTable.bottom E.ext S) ∧
      IsFormalHom ι (tableRepComplex E.ext T) (VerticalTable.top hΘ hA χ ι S) ∧
      IsFormalHom ι (relCyl (extensionOps χ ι) S).cx (VerticalTable.unfold hΘ hA χ ι S) ∧
      IsFormalHom ι (tableRepComplex E.ext S.verticalTable) (VerticalTable.fold (extensionOps χ ι) S) ∧
      IsFormalHom ι (relCyl (extensionOps χ ι) S).cx (VerticalTable.verticalHomotopy hΘ hA χ ι S) := by
  have hfold := isFormalHom_fold hΘ χ ι S
  have hunfold := isFormalHom_unfold hΘ hA χ ι S
  -- Step 1: the datum of `J_S`: `β`, `θ` formal, and its component at a mark `v` is the attached cell `μ_v`.
  have hdatum : IsFormalDatum ι (relCyl (extensionOps χ ι) S).pairDatum := by
    refine ⟨isFormalHom_relCyl_bot hΘ χ ι S, isFormalHom_relCyl_top hΘ χ ι S, fun a ha => ?_⟩
    have h₁ := sigma_cast_succ (Y := (relCyl (extensionOps χ ι) S).cx.model)
      (congrArg Sigma.fst ((tableRepCell_spec E.ext T).2.2 a).1).symm
      ((relCyl (extensionOps χ ι) S).datum.mid (tableRepCell E.ext T a).2 ha)
    exact Eq.subst (motive := fun z => IsOverFormal ι z) h₁.symm
      (isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.mid _ ha))
  -- Step 2: `β_U` sends generating cells to generating cells (`lem:vertical-bottom-generating`).
  have hvbot : IsFormalHom ι (tableRepComplex E.ext T) (VerticalTable.bottom E.ext S) :=
    isFormalHom_tableRep_of_gen ι _ (fun _ c => VerticalTable.isOverFormal_bottom_tableGen hΘ ι S c)
  -- Step 3: the top `θ_U` sends them to cells over the formal coherences (`lem:vertical-top-cells` (b)).
  have hvtop : IsFormalHom ι (tableRepComplex E.ext T) (VerticalTable.top hΘ hA χ ι S) :=
    isFormalHom_tableRep_of_gen ι _ (fun k c => Eq.subst (motive := fun t => IsOverFormal ι ⟨k, t⟩)
      (VerticalTable.top_tableGen hΘ hA χ ι S c).symm (VerticalTable.isOverFormal_topCell hΘ hA χ ι S k c))
  -- Step 4: `Ψ = λ ∘ Γ` is formal by `lem:formal-morphisms` (b).
  exact ⟨hdatum, hvbot, hvtop, hunfold, hfold,
    IsFormalHom.comp hΘ ι (Z'' := (relCyl (extensionOps χ ι) S).cx)
      (Z' := tableRepComplex E.ext S.verticalTable) (Z := (relCyl (extensionOps χ ι) S).cx) hfold hunfold⟩

end VerticalExt

end HomotopyHypothesis.Globular
