import HomotopyHypothesis.GlobeCylinders.Reversal
import HomotopyHypothesis.GlobeCylinders.Fillers
import HomotopyHypothesis.GlobeCylinders.BottomComplex
import HomotopyHypothesis.GlobeCylinders.ConstantExists

/-!
# Existence of families of reversal cells

This file proves `lem:reversal-cells` (1) (section "Reversal and cancellation",
`sec:globecylinders-reversal`): if moreover the globular extension of `E` has fillers and `O` has
left-inverse cells, there is a family of reversal cells (`exists_isReversalCells`). The cells are
chosen dimension by dimension by the recursion that chooses the constant cells
(`exists_family_of_step`, ConstantExists.lean, for the family of pairs `(F_k, R_k)`): the pair in
dimension `m` is a filler `F_m` from `(s(ν_{γ_m}))^{ν̄_m}` to `β_m(γ_m)` and
`R_m = F_m ∗_m ((ν_{γ_m})^{-1})^{ν̄_m}` (`exists_revStep`, `exists_revFiller`). The filler exists by
`lem:weq-relative-fillers` for the weak equivalence `β_m : D^m → C_m`
(`lem:cylinder-bottom-source-complex` (2)), `D^m` having fillers (`lem:representable-fillers`): both
cells have the boundary `β_m(∂γ_m)`, by `lem:conjugate-faces` (a) for the extension of `ν̄_m` by
identity cells, compatible at the proper faces of `γ_m` with `θ_m` and `β_m`
(`isCompatibleAt_revFamily`, from Step 1 of `lem:reversal-cells` (2)). The condition in dimension `j`
reads `F_j` and the cells `R_i`, `i ≤ j`, only (`isReversalCellAt_congr`), so later choices do not
change it.

## Background

`HasFillers` is `def:has-fillers`, `HasCellFillers` is `def:model-fillers` and
`hasCellFillers_yonedaModel` is `lem:representable-fillers`; `O.HasLeftInverseCells` is
`def:left-inverse-cells`. `PairCylinder.isWeakEquivalence_bot` is `lem:cylinder-bottom-source-complex`
(2) and `cell_of_isWeakEquivalence_of_hasCellFillers` is `lem:weq-relative-fillers`. The other
notation is that of Reversal.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### The filler in one dimension -/

/-- If `d̄_m` is compatible for every `m < k`, the extension of `ν̄_k` by identity cells (for the
bottom `θ_k`) is compatible at every proper face of `γ_k` with `θ_k` and `β_k`: Step 1 of
`lem:reversal-cells` (2) gives the compatibility of the values of `d̄_k` there, and these are the cells
of `ν̄_k` at the face and at its proper faces, all attached cells (`lem:compatible-transport` with the
identity). No node of its own. -/
theorem isCompatibleAt_revFamily (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) (k : Nat)
    (hlow : ∀ m : Nat, m < k → IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R m))
    (j : Nat) (hj : j < k) (ε : Globe.Face)
    (hv : ¬ (globeSub E.ext k).mem j
      (gsFace (globCells (globeModel E.ext k).val) hj ε (globeCell E.ext k))) :
    Model.IsCompatibleAt O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
      (fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z)
      (fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.bot.app _ z)
      (extendFamily O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
        (fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z) (revFamily hΘ Φ hΦ htot R k))
      (gsFace (globCells (globeModel E.ext k).val) hj ε (globeCell E.ext k)) hv := by
  refine Exists.elim ((isCompatibleAtFaces_revDatum_face hΘ Φ hΦ htot R k hlow j hj ε).1 hv)
    (fun _ hx => ?_)
  -- The values of `d̄_k` at a proper face of `γ_k` are the cells of `ν̄_k`.
  have hval : ∀ (i : Nat) (hi : i < k) (x : (globeModel E.ext k).val.Cell i)
      (hx : ∃ c, (tableRepComplex E.ext (Table.point k)).pres.cellOf c = ⟨i, x⟩)
      (hxv : ¬ (globeSub E.ext k).mem i x),
      (value hΘ Φ (revDatum hΘ Φ hΦ htot R k) x).getD
          (O.identity _ ((revDatum hΘ Φ hΦ htot R k).bot.app _ x))
        = extendFamily O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
          (fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z) (revFamily hΘ Φ hΦ htot R k)
          i x hxv :=
    fun i hi x hx hxv => Eq.trans (congrArg (fun o => Option.getD o _)
      (value_revDatum hΘ Φ hΦ htot R hx)) (extendFamily_of_lt O (globCells (globeModel E.ext k).val)
        (globeSub E.ext k) (fun (j : Nat) (z : (globCells (globeModel E.ext k).val).obj j) =>
          (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z) (revFamily hΘ Φ hΦ htot R k) hi x hxv).symm
  refine (Model.isCompatibleAt_transport_iff (O := O) (PresheafHom.id (globCells (globeModel E.ext k).val))
    (fun _ _ => Iff.rfl) (f₀ := fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z)
    (f₁ := fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.bot.app _ z)
    (h := extendFamily O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
      (fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z) (revFamily hΘ Φ hΦ htot R k))
    (h' := fun _ z _ => (value hΘ Φ (revDatum hΘ Φ hΦ htot R k) z).getD
      (O.identity _ ((revDatum hΘ Φ hΦ htot R k).bot.app _ z))) _ hv rfl rfl
    (hval j hj _ ((globeComplex_attached (E := E.ext) k).2 j hj ε) hv) ?_).mp hx.2
  intro i hi ε' hv'
  refine hval i (Nat.lt_trans hi hj) _ ?_ hv'
  refine Exists.elim ((globeComplex_attached (E := E.ext) k).2 i (Nat.lt_trans hi hj) ε')
    (fun c hc => ⟨c, Eq.trans hc (congrArg (Sigma.mk i) ?_)⟩)
  exact (cellFace_cellFace _ hi hj ε' ε _).symm

/-- If `d̄_m` is compatible for every `m < k`, there is a `(k+1)`-cell of `C_k` from
`(s(ν_{γ_k}))^{ν̄_k}` to `β_k(γ_k)`: both cells have the boundary `β_k(∂γ_k)` (`lem:conjugate-faces`
(a), with the faces of `s(ν_{γ_k})` those of `t(ν_{γ_k}) = θ_k(γ_k)`, `lem:generic-middle-cell`),
and `lem:weq-relative-fillers` applies to the weak equivalence `β_k`
(`lem:cylinder-bottom-source-complex` (2)) out of `D^k`, which has fillers
(`lem:representable-fillers`). The step of the proof of `lem:reversal-cells` (1); no node of its
own. -/
theorem exists_revFiller (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells)
    (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) (k : Nat)
    (hlow : ∀ m : Nat, m < k → IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R m)) :
    ∃ f : (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1),
      (globeCyl hΘ Φ hΦ htot k).cx.model.val.src f
          = Model.conjugate O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
            (globeCyl hΘ Φ hΦ htot k).cx.model (globeCell E.ext k)
            ((globeCyl hΘ Φ hΦ htot k).cx.model.val.src (globeMid hΘ Φ hΦ htot k))
            (revFamily hΘ Φ hΦ htot R k) ∧
        (globeCyl hΘ Φ hΦ htot k).cx.model.val.tgt f
          = (globeCyl hΘ Φ hΦ htot k).datum.bot.app _ (globeCell E.ext k) := by
  -- The faces of the conjugate are those of `β_k(γ_k)`.
  have hfaces : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      cellFace (globeCyl hΘ Φ hΦ htot k).cx.model.val hi ε
          (Model.conjugate O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
            (globeCyl hΘ Φ hΦ htot k).cx.model (globeCell E.ext k)
            ((globeCyl hΘ Φ hΦ htot k).cx.model.val.src (globeMid hΘ Φ hΦ htot k))
            (revFamily hΘ Φ hΦ htot R k))
        = (globeCyl hΘ Φ hΦ htot k).datum.bot.app _
          (gsFace (globCells (globeModel E.ext k).val) hi ε (globeCell E.ext k)) := by
    intro i hi ε
    have h := cellFace_conjugateUpTo_below (O := O) (globeCyl hΘ Φ hΦ htot k).cx.model
      (W := globCells (globeModel E.ext k).val) (A := globeSub E.ext k)
      (f₀ := fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z)
      (f₁ := fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.bot.app _ z)
      (h := extendFamily O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
        (fun _ z => (globeCyl hΘ Φ hΦ htot k).datum.top.app _ z) (revFamily hΘ Φ hΦ htot R k))
      (fun _ v hm => absurd hm ((tableRepComplex E.ext (Table.point k)).not_mem_emptyPair v))
      (Nat.le_refl k) (Nat.le_refl k) (globeCell E.ext k)
      (fun j hj ε' hv => isCompatibleAt_revFamily hΘ Φ hΦ htot R k hlow j hj ε' hv)
      ((globeCyl hΘ Φ hΦ htot k).cx.model.val.src (globeMid hΘ Φ hΦ htot k))
      (fun i' hi' ε' => Eq.trans (cellFace_cellFace _ hi' (Nat.lt_succ_self k) ε' Globe.Face.sigma _)
        (Eq.trans (cellFace_cellFace _ hi' (Nat.lt_succ_self k) ε' Globe.Face.tau _).symm
          (Eq.trans (congrArg (cellFace _ hi' ε') (globeMid_tgt hΘ Φ hΦ htot k))
            (cellFace_map _ hi' ε' _).symm)))
      (Nat.le_refl k) hi ε
    refine Eq.trans (congrArg (cellFace _ hi ε) ?_) h
    exact (conjugateUpTo_extendFamily (O := O) _ _ (revFamily hΘ Φ hΦ htot R k) (Nat.le_refl k)
      (Nat.le_refl k) (globeCell E.ext k) _ k (Nat.le_refl k)).symm
  -- So the two cells have the boundary `β_k(∂γ_k)`.
  have hpar : (globeCyl hΘ Φ hΦ htot k).cx.model.val.Parallel k
      (Model.conjugate O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
        (globeCyl hΘ Φ hΦ htot k).cx.model (globeCell E.ext k)
        ((globeCyl hΘ Φ hΦ htot k).cx.model.val.src (globeMid hΘ Φ hΦ htot k))
        (revFamily hΘ Φ hΦ htot R k))
      ((globeCyl hΘ Φ hΦ htot k).datum.bot.app _ (globeCell E.ext k)) := by
    cases k with
    | zero => trivial
    | succ m =>
      exact ⟨Eq.trans (hfaces m (Nat.lt_succ_self m) Globe.Face.sigma)
          (cellFace_map _ (Nat.lt_succ_self m) Globe.Face.sigma _),
        Eq.trans (hfaces m (Nat.lt_succ_self m) Globe.Face.tau)
          (cellFace_map _ (Nat.lt_succ_self m) Globe.Face.tau _)⟩
  exact cell_of_isWeakEquivalence_of_hasCellFillers O
    ((globeCyl hΘ Φ hΦ htot k).isWeakEquivalence_bot hO hΦ htot)
    (hasCellFillers_yonedaModel hfill (E.ext.incl.obj k)) ((globeModel E.ext k).val.bdryOf k
      (globeCell E.ext k)) _ _
    (Eq.trans (Presheaf.bdryOf_eq_of_parallel k _ _ hpar)
      (Presheaf.bdryOf_map (globeCyl hΘ Φ hΦ htot k).datum.bot k (globeCell E.ext k)).symm)
    (Presheaf.bdryOf_map (globeCyl hΘ Φ hΦ htot k).datum.bot k (globeCell E.ext k)).symm

/-! ### The recursion -/

/-- The condition in dimension `k` depends only on `F_k` and on the cells `R_i`, `i ≤ k`: the family
`ν̄_k` reads `R_i` for `i < k` only. No node of its own. -/
theorem isReversalCellAt_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R F' R' : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (k : Nat) (hF : F k = F' k) (hR : ∀ i : Nat, i ≤ k → R i = R' i) :
    IsReversalCellAt hΘ Φ hΦ htot F R k ↔ IsReversalCellAt hΘ Φ hΦ htot F' R' k := by
  have hfam : revFamily hΘ Φ hΦ htot R k = revFamily hΘ Φ hΦ htot R' k :=
    funext fun i => funext fun hi => funext fun _ => funext fun _ =>
      congrArg (PresheafHom.app _ _) (hR i (Nat.le_of_lt hi))
  unfold IsReversalCellAt
  rw [hF, hfam, hR k (Nat.le_refl k)]

/-- The step of the recursion (no node of its own): given families that satisfy the condition below
`m`, with `F` and `R` the two halves of a family `FR` of pairs, the family with its pair in dimension
`m` replaced by a filler `F_m` from `(s(ν_{γ_m}))^{ν̄_m}` to `β_m(γ_m)` (`exists_revFiller`, whose
hypothesis is `lem:reversal-cells` (2) below `m`) and `R_m = F_m ∗_m ((ν_{γ_m})^{-1})^{ν̄_m}` satisfies
it in dimension `m`; `ν̄_m` reads `R_i` for `i < m` only. -/
theorem exists_revStep (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells)
    (FR : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1) ×
      (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) (m : Nat)
    (hgood : ∀ j : Nat, j < m →
      IsReversalCellAt hΘ Φ hΦ htot (fun i => (FR i).1) (fun i => (FR i).2) j) :
    ∃ xy : (globeCyl hΘ Φ hΦ htot m).cx.model.val.Cell (m + 1) ×
        (globeCyl hΘ Φ hΦ htot m).cx.model.val.Cell (m + 1),
      IsReversalCellAt hΘ Φ hΦ htot (fun i => (familyUpdate FR m xy i).1)
        (fun i => (familyUpdate FR m xy i).2) m := by
  refine Exists.elim (exists_revFiller hΘ Φ hΦ htot hfill hO (fun i => (FR i).2) m
    (isCompatible_revDatum_below hΘ Φ hΦ htot (fun i => (FR i).1) (fun i => (FR i).2) m hgood))
    (fun x hx => ?_)
  -- The second member of the new pair, `R_m = F_m ∗_m ((ν_{γ_m})^{-1})^{ν̄_m}`.
  let y := O.whiskerL (globeCyl hΘ Φ hΦ htot m).cx.model (Nat.lt_succ_self m) x
    (Model.conjugateUpTo O (globCells (globeModel E.ext m).val) (globeSub E.ext m)
      (globeCyl hΘ Φ hΦ htot m).cx.model (Nat.le_succ m) (globeCell E.ext m)
      (O.reversal _ (globeMid hΘ Φ hΦ htot m)) (revFamily hΘ Φ hΦ htot (fun i => (FR i).2) m) m
      (Nat.le_refl m))
  refine ⟨(x, y), ?_⟩
  -- The two halves of the updated family of pairs are the updated halves.
  have hhalf : ∀ i : Nat, i ≤ m →
      familyUpdate (fun i => (FR i).1) m x i = (familyUpdate FR m (x, y) i).1 ∧
        familyUpdate (fun i => (FR i).2) m y i = (familyUpdate FR m (x, y) i).2 := by
    intro i hi
    cases Nat.lt_or_eq_of_le hi with
    | inl hlt =>
      exact ⟨Eq.trans (familyUpdate_ne _ _ _ (Nat.ne_of_lt hlt))
          (congrArg Prod.fst (familyUpdate_ne _ _ _ (Nat.ne_of_lt hlt))).symm,
        Eq.trans (familyUpdate_ne _ _ _ (Nat.ne_of_lt hlt))
          (congrArg Prod.snd (familyUpdate_ne _ _ _ (Nat.ne_of_lt hlt))).symm⟩
    | inr heq =>
      subst heq
      exact ⟨Eq.trans (familyUpdate_self _ _ _) (congrArg Prod.fst (familyUpdate_self FR i (x, y))).symm,
        Eq.trans (familyUpdate_self _ _ _) (congrArg Prod.snd (familyUpdate_self FR i (x, y))).symm⟩
  refine (isReversalCellAt_congr hΘ Φ hΦ htot _ _ _ _ m (hhalf m (Nat.le_refl m)).1
    (fun i hi => (hhalf i hi).2)).mp ?_
  have hfam : revFamily hΘ Φ hΦ htot (familyUpdate (fun i => (FR i).2) m y) m
      = revFamily hΘ Φ hΦ htot (fun i => (FR i).2) m :=
    funext fun i => funext fun hi => funext fun _ => funext fun _ =>
      congrArg (PresheafHom.app _ _) (familyUpdate_ne _ _ _ (Nat.ne_of_lt hi))
  unfold IsReversalCellAt
  rw [familyUpdate_self, familyUpdate_self, hfam]
  exact ⟨hx.1, hx.2, rfl⟩

/-- **Families of reversal cells**, part (1) (blueprint `lem:reversal-cells` (1)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E` defined at every marked generator, and suppose that the
globular extension of `E` has fillers and that `O` has left-inverse cells. Then there is a family of
reversal cells: the pairs `(F_k, R_k)` are chosen dimension by dimension (`exists_family_of_step`),
the condition in dimension `k` reading only `F_k` and `R_i`, `i ≤ k` (`isReversalCellAt_congr`), with
the step `exists_revStep`. -/
theorem exists_isReversalCells (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells) :
    ∃ F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1),
      IsReversalCells hΘ Φ hΦ htot F R :=
  Exists.elim (exists_family_of_step
    (X := fun k => (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1) ×
      (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (fun FR k => IsReversalCellAt hΘ Φ hΦ htot (fun i => (FR i).1) (fun i => (FR i).2) k)
    (fun k => (globeMid hΘ Φ hΦ htot k, globeMid hΘ Φ hΦ htot k))
    (fun _ _ k h hk => (isReversalCellAt_congr hΘ Φ hΦ htot _ _ _ _ k
      (congrArg Prod.fst (h k (Nat.le_refl k))) (fun i hi => congrArg Prod.snd (h i hi))).mp hk)
    (fun FR m hgood => exists_revStep hΘ Φ hΦ htot hfill hO FR m hgood))
    (fun FR hFR => ⟨fun i => (FR i).1, fun i => (FR i).2, hFR⟩)

end HomotopyHypothesis.GlobeCylinders
