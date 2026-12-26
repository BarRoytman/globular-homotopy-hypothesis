import HomotopyHypothesis.GlobeCylinders.BoundaryPushoutUniv

/-!
# Families of reversal cells

This file formalizes `def:reversal-cells`, `def:reversed-generic-datum`,
`lem:reversed-datum-compatible` and `lem:reversal-cells` (2) of the section "Reversal and
cancellation" (`sec:globecylinders-reversal`). Let `Θ` be a globular completion, `E` a presented
extension over `Θ` with composition operations `O` on its globular extension, and `Φ` a consistent
filler set on `E` defined at every marked generator; write `C_k = Cyl(D^k, ∅)`, with bottom `β_k`, top
`θ_k` and generic middle cell `ν_{γ_k}`. For families `F`, `R` of `(k+1)`-cells of `C_k`, the family
`ν̄_k` assigns to a cell `w` of `D^k` of dimension `m < k` the image `(g_w)_♯(R_m)` of `R_m` under the
map of cylinders along the morphism `g_w : D^m → D^k` naming `w` (`revFamily`). The pair `(F, R)` is a
family of reversal cells if, for every `k`, `F_k` runs from the conjugate of `s(ν_{γ_k})` along `γ_k`
by `ν̄_k` to `β_k(γ_k)`, and `R_k = F_k ∗_k ((ν_{γ_k})^{-1})^{ν̄_k}` (`IsReversalCellAt`,
`IsReversalCells`). The reversed datum `d̄_Z = (θ_Z, β_Z, x)` of a complex `Z`, for `(Z, ∅)` in
`Cyl(Z, ∅)`, has the component `(g_z)_♯(R_{dim z})` at an attached cell `z` (`revDatumOf`); the
reversed generic datum is `d̄_k = d̄_{D^k}` (`revDatum`, `def:reversed-generic-datum`). At an attached
cell `c` of `Z` whose faces are attached, `d̄_Z` is the image of `d̄_{dim c}` under `(g_c)_♯`, read
along the morphism of pairs `g_c`, so it is compatible there when `d̄_{dim c}` is
(`lem:values-pair-morphism` (b); `isCompatibleAtFaces_revDatumOf`, `lem:reversed-datum-compatible`).

`lem:reversal-cells` (2): for a family of reversal cells, every `d̄_k` is compatible
(`isCompatible_revDatum`), by strong induction on `k`. At a proper face `w` of `γ_k` this is
`lem:reversed-datum-compatible` for `Z = D^k` (`isCompatibleAtFaces_revDatum_face`). At `γ_k` the
component `R_k` runs from `(θ_k(γ_k))^{ν̄_k}` to `β_k(γ_k)` (`isCompatibleAtFaces_revDatum_top`).

## Background

`complexCylMap hΘ Φ hΦ htot f` is the map `f_♯` of cylinders of complexes (`def:complex-cylinders`),
`globeMid` the generic middle cell and `globeSub` the sub-presheaf of the cells of the subcomplex of
`(D^k, ∅)` (BoundaryConjugate.lean). `O.whiskerL Y h m x` is the composite `m ∗_k x` and
`O.reversal Y m` the reversal `m⁻¹` (`def:ops-composites`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### The definitions -/

/-- **Families of reversal cells** (blueprint `def:reversal-cells`), the family `ν̄_k`. Under the
standing hypotheses, for a family `R` of `(m+1)`-cells `R_m` of `C_m = Cyl(D^m, ∅)` and `k ≥ 0`, the
family of middle cells below `k` on the cells of `D^k` that assigns to an `m`-cell `w`, `m < k`, the
cell `(g_w)_♯(R_m)` of `C_k`, the image of `R_m` under the map of cylinders along `g_w : D^m → D^k`. -/
noncomputable def revFamily (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (k : Nat) :
    MiddleCellsBelow (globCells (globeModel E.ext k).val) (globeSub E.ext k)
      (globeCyl hΘ Φ hΦ htot k).cx.model k :=
  fun m _ w _ => (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point m))
    (Z' := tableRepComplex E.ext (Table.point k)) (homOfCell w)).app _ (R m)

/-- **Families of reversal cells** (blueprint `def:reversal-cells`), the condition in one dimension
`k`: `F_k` runs from the conjugate along `γ_k` by `ν̄_k` of the source `s(ν_{γ_k})` to `β_k(γ_k)`, and
`R_k = F_k ∗_k ((ν_{γ_k})^{-1})^{ν̄_k}`, the composite of `F_k` after the conjugate along `γ_k` by
`ν̄_k` of the reversed generic middle cell. -/
def IsReversalCellAt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (k : Nat) : Prop :=
  (globeCyl hΘ Φ hΦ htot k).cx.model.val.src (F k)
      = Model.conjugate O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
        (globeCyl hΘ Φ hΦ htot k).cx.model (globeCell E.ext k)
        ((globeCyl hΘ Φ hΦ htot k).cx.model.val.src (globeMid hΘ Φ hΦ htot k))
        (revFamily hΘ Φ hΦ htot R k) ∧
    (globeCyl hΘ Φ hΦ htot k).cx.model.val.tgt (F k)
      = (globeCyl hΘ Φ hΦ htot k).datum.bot.app _ (globeCell E.ext k) ∧
    R k = O.whiskerL (globeCyl hΘ Φ hΦ htot k).cx.model (Nat.lt_succ_self k) (F k)
      (Model.conjugateUpTo O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
        (globeCyl hΘ Φ hΦ htot k).cx.model (Nat.le_succ k) (globeCell E.ext k)
        (O.reversal _ (globeMid hΘ Φ hΦ htot k)) (revFamily hΘ Φ hΦ htot R k) k (Nat.le_refl k))

/-- **Families of reversal cells** (blueprint `def:reversal-cells`). The pair `(F, R)` of families of
`(k+1)`-cells of `C_k` is a family of reversal cells if the condition `IsReversalCellAt` holds in every
dimension `k`. -/
def IsReversalCells (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) :
    Prop :=
  ∀ k : Nat, IsReversalCellAt hΘ Φ hΦ htot F R k

/-- **The reversed datum of a complex** (blueprint `def:reversed-generic-datum`). For a family `R`
and a complex `Z`, the cylinder datum `d̄_Z = (θ_Z, β_Z, x)` for `(Z, ∅)` in `Cyl(Z, ∅)`, with the top
of the cylinder as bottom and its bottom as top, whose component at an index with attached cell `z`
of dimension `m` is `(g_z)_♯(R_m)`, for the morphism `g_z : D^m → Z` naming `z`. -/
noncomputable def revDatumOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (Z : CellComplex E.ext) :
    PairCylDatum Z.emptyPair (complexCyl hΘ Φ hΦ htot Z).cx.model where
  bot := (complexCyl hΘ Φ hΦ htot Z).datum.top
  top := (complexCyl hΘ Φ hΦ htot Z).datum.bot
  comp a _ := (complexCylMap hΘ Φ hΦ htot
    (Z := tableRepComplex E.ext (Table.point (Z.pres.cellOf a).1)) (Z' := Z)
    (homOfCell (Z.pres.cellOf a).2)).app _ (R (Z.pres.cellOf a).1)
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree _ ha := False.elim ha

/-- **The reversed datum of a complex** (blueprint `def:reversed-generic-datum`), the reversed
generic datum: for `k ≥ 0`, `d̄_k = d̄_{D^k}`, the datum for `(D^k, ∅)` in `C_k` whose component at an
index with attached cell `w` of dimension `m` is `(g_w)_♯(R_m)`. -/
noncomputable def revDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (k : Nat) :
    PairCylDatum (tableRepComplex E.ext (Table.point k)).emptyPair (globeCyl hΘ Φ hΦ htot k).cx.model :=
  revDatumOf hΘ Φ hΦ htot R (tableRepComplex E.ext (Table.point k))

/-! ### Values of the reversed datum -/

/-- The value of `d̄_Z` at an attached cell `x` of dimension `m` is `(g_x)_♯(R_m)`
(`lem:pair-values-unfold` (b)). No node of its own. -/
theorem value_revDatumOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (Z : CellComplex E.ext) {m : Nat} {x : Z.model.val.Cell m}
    (hx : ∃ c, Z.pres.cellOf c = ⟨m, x⟩) :
    value hΘ Φ (revDatumOf hΘ Φ hΦ htot R Z) x
      = some ((complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point m))
          (Z' := Z) (homOfCell x)).app _ (R m)) := by
  refine Exists.elim hx (fun c hc => ?_)
  have key : ∀ s : Σ m : Nat, Z.model.val.Cell m, s = Z.pres.cellOf c →
      value hΘ Φ (revDatumOf hΘ Φ hΦ htot R Z) s.2
        = some ((complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point s.1))
          (Z' := Z) (homOfCell s.2)).app _ (R s.1)) := by
    intro s hs
    subst hs
    exact value_cellOf hΘ Φ (revDatumOf hΘ Φ hΦ htot R Z) c (fun h => h)
  exact key ⟨m, x⟩ hc.symm

/-- The value of `d̄_k` at an attached cell `x` of dimension `m` is `(g_x)_♯(R_m)`: the case
`Z = D^k` of `value_revDatumOf`. No node of its own. -/
theorem value_revDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    {k m : Nat} {x : (globeModel E.ext k).val.Cell m}
    (hx : ∃ c, (tableRepComplex E.ext (Table.point k)).pres.cellOf c = ⟨m, x⟩) :
    value hΘ Φ (revDatum hΘ Φ hΦ htot R k) x
      = some ((complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point m))
          (Z' := tableRepComplex E.ext (Table.point k)) (homOfCell x)).app _ (R m)) :=
  value_revDatumOf hΘ Φ hΦ htot R (tableRepComplex E.ext (Table.point k)) hx

/-- The maps of cylinders along morphisms naming cells compose: `f_♯((g_x)_♯ c) = (g_{f(x)})_♯ c` for a
morphism of models `f : Z → Z'` between complexes (`lem:complex-cylinder-functor`,
`lem:globe-model-represents`). No node of its own. -/
theorem complexCylMap_homOfCell_app (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {i : Nat} {Z' Z : CellComplex E.ext}
    (f : (modelCat E.ext).Hom Z'.model Z.model) (x : Z'.model.val.Cell i)
    {l : Nat} (c : (globeCyl hΘ Φ hΦ htot i).cx.model.val.Cell l) :
    (complexCylMap hΘ Φ hΦ htot (Z := Z') (Z' := Z) f).app _
        ((complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point i))
          (Z' := Z') (homOfCell x)).app _ c)
      = (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point i)) (Z' := Z)
          (homOfCell (f.app _ x))).app _ c := by
  have h := complexCylMap_comp hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point i))
    (Z' := Z') (Z'' := Z) (homOfCell x) f
  have h' : complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point i)) (Z' := Z)
      ((modelCat E.ext).comp f (homOfCell x))
      = complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point i)) (Z' := Z)
        (homOfCell (f.app _ x)) :=
    congrArg (fun q => complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point i))
      (Z' := Z) q) (comp_homOfCell f x)
  exact PresheafHom.congr_app (Eq.trans h.symm h') _ c

/-! ### Compatibility of the reversed datum -/

/-- **The reversed datum at an attached cell** (blueprint `lem:reversed-datum-compatible`). Let `R` be
a family, `Z` a complex, `c` an attached `j`-cell of `Z` whose faces are attached cells of `Z`, and
suppose that `d̄_j` is compatible. Then `d̄_Z` is compatible at `c` and its faces: the image of `d̄_j`
under `(g_c)_♯` is compatible (`cor:compatible-image`), and along the morphism of pairs
`g_c : (D^j, ∅) → (Z, ∅)` its bottom `(g_c)_♯ ∘ θ_j = θ_Z ∘ g_c`, its top and its components
`(g_c)_♯((g_v)_♯ R) = (g_{g_c(v)})_♯ R` correspond to those of `d̄_Z` (`lem:complex-cylinder-maps`,
`lem:complex-cylinder-functor`), since `g_c(v)` is `c` or a face of `c`, an attached cell; so
`lem:values-pair-morphism` (b) applies at `g_c(γ_j) = c`. -/
theorem isCompatibleAtFaces_revDatumOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) (Z : CellComplex E.ext)
    {j : Nat} (c : Z.model.val.Cell j) (hc : ∃ a, Z.pres.cellOf a = ⟨j, c⟩)
    (hfaces : ∀ (i : Nat) (hi : i < j) (ε : Globe.Face),
      ∃ a, Z.pres.cellOf a = ⟨i, cellFace Z.model.val hi ε c⟩)
    (hj : IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R j)) :
    IsCompatibleAtFaces hΘ Φ (revDatumOf hΘ Φ hΦ htot R Z) c := by
  -- `g_c(z)` is an attached cell of `Z` for every attached cell `z` of `D^j`.
  have hatt : ∀ (s : Σ i : Nat, (globeModel E.ext j).val.Cell i),
      (s = ⟨j, globeCell E.ext j⟩ ∨ ∃ (i : Nat) (hi : i < j) (ε : Globe.Face),
        s = ⟨i, cellFace (globeModel E.ext j).val hi ε (globeCell E.ext j)⟩) →
      ∃ b, Z.pres.cellOf b = ⟨s.1, (homOfCell c).app _ s.2⟩ := by
    intro s hs
    cases hs with
    | inl h =>
      subst h
      exact Exists.elim hc (fun a ha =>
        ⟨a, Eq.trans ha (congrArg (Sigma.mk j) (homOfCell_globeCell c).symm)⟩)
    | inr h =>
      refine Exists.elim h (fun i hi => Exists.elim hi (fun hi' hε => Exists.elim hε (fun ε he => ?_)))
      subst he
      refine Exists.elim (hfaces i hi' ε) (fun b hb => ⟨b, Eq.trans hb ?_⟩)
      refine congrArg (Sigma.mk i) (Eq.trans ?_ (cellFace_map _ hi' ε _).symm)
      exact congrArg (cellFace _ hi' ε) (homOfCell_globeCell _).symm
  -- The image datum is compatible, and corresponds to `d̄_Z` along `g_c`.
  refine Exists.elim (globeComplex_attached (E := E.ext) j).1 (fun a ha => ?_)
  have hcomp := isCompatibleAtFaces_of_sigma_eq hΘ Φ _ ha.symm
    (isCompatible_map hΘ Φ _ (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point j))
      (Z' := Z) (homOfCell c)) hj a (fun h => h))
  have hmor := (isCompatibleAtFaces_pairMorphism_iff hΘ Φ
    (P := (tableRepComplex E.ext (Table.point j)).emptyPair) (P' := Z.emptyPair) (homOfCell c)
    (RelComplex.mem_emptyPair_iff (Z := tableRepComplex E.ext (Table.point j)) (Z' := Z) _)
    ((revDatum hΘ Φ hΦ htot R j).map (complexCylMap hΘ Φ hΦ htot
      (Z := tableRepComplex E.ext (Table.point j)) (Z' := Z) (homOfCell c)))
    (revDatumOf hΘ Φ hΦ htot R Z) (complexCylMap_comp_top hΘ Φ hΦ htot _).symm
    (complexCylMap_comp_bot hΘ Φ hΦ htot _).symm
    (fun b _ => Eq.trans (value_revDatumOf hΘ Φ hΦ htot R Z (hatt _ (globeComplex_cellOf j b)))
      (congrArg some (complexCylMap_homOfCell_app hΘ Φ hΦ htot
        (Z' := tableRepComplex E.ext (Table.point j)) (Z := Z) (homOfCell c) _ _).symm))
    (globeCell E.ext j)).mp hcomp
  exact Eq.subst (motive := fun y => IsCompatibleAtFaces hΘ Φ (revDatumOf hΘ Φ hΦ htot R Z) y)
    (homOfCell_globeCell _) hmor

/-- **Families of reversal cells**, the proper faces (Step 1 of the proof of `lem:reversal-cells` (2);
no node of its own). Let `R` be a family and `k ≥ 0` such that `d̄_m` is compatible for every `m < k`.
Then `d̄_k` is compatible at every proper face `w = ε_{j,k}^* γ_k` and its faces: `w` and its faces are
proper faces of `γ_k`, hence attached cells (`lem:globe-complex-cells`), and
`lem:reversed-datum-compatible` applies with `Z = D^k`. The value of `d̄_k` at `γ_k` is not read, so
`R_k` is arbitrary here. -/
theorem isCompatibleAtFaces_revDatum_face (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) (k : Nat)
    (hlow : ∀ m : Nat, m < k → IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R m))
    (j : Nat) (hj : j < k) (ε : Globe.Face) :
    IsCompatibleAtFaces hΘ Φ (revDatum hΘ Φ hΦ htot R k)
      (cellFace (globeModel E.ext k).val hj ε (globeCell E.ext k)) :=
  isCompatibleAtFaces_revDatumOf hΘ Φ hΦ htot R (tableRepComplex E.ext (Table.point k))
    (cellFace (globeModel E.ext k).val hj ε (globeCell E.ext k))
    ((globeComplex_attached (E := E.ext) k).2 j hj ε)
    (fun i hi ε' => Exists.elim ((globeComplex_attached (E := E.ext) k).2 i (Nat.lt_trans hi hj) ε')
      (fun a ha => ⟨a, Eq.trans ha (congrArg (Sigma.mk i) (cellFace_cellFace _ hi hj ε' ε _).symm)⟩))
    (hlow j hj)

/-- The value of `d̄_k` at `γ_k` is `R_k`: `g_{γ_k}` is the identity (`lem:globe-model-represents`),
and so is the map of cylinders along it (`lem:complex-cylinder-functor`). No node of its own. -/
theorem value_revDatum_globeCell (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (k : Nat) : value hΘ Φ (revDatum hΘ Φ hΦ htot R k) (globeCell E.ext k) = some (R k) := by
  refine Eq.trans (value_revDatum hΘ Φ hΦ htot R (globeComplex_attached (E := E.ext) k).1)
    (congrArg some ?_)
  have h₁ : homOfCell (globeCell E.ext k) = (modelCat E.ext).id (globeModel E.ext k) :=
    homOfCell_cellOfHom (PresheafHom.id (globeModel E.ext k).val)
  have h₂ : complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point k))
      (Z' := tableRepComplex E.ext (Table.point k)) (homOfCell (globeCell E.ext k))
      = (modelCat E.ext).id (globeCyl hΘ Φ hΦ htot k).cx.model :=
    Eq.trans (congrArg (fun q => complexCylMap hΘ Φ hΦ htot
      (Z := tableRepComplex E.ext (Table.point k)) (Z' := tableRepComplex E.ext (Table.point k)) q) h₁)
      (complexCylMap_id hΘ Φ hΦ htot _)
  exact PresheafHom.congr_app h₂ _ (R k)

/-- **Families of reversal cells**, the faces of `R_k` (blueprint `lem:reversal-cells` (2), the last
sentence). If the condition `IsReversalCellAt` holds in dimension `k`, then `R_k` runs from
`(θ_k(γ_k))^{ν̄_k}` to `β_k(γ_k)`: the cell `((ν_{γ_k})^{-1})^{ν̄_k}` runs from `(θ_k(γ_k))^{ν̄_k}`
to `(s(ν_{γ_k}))^{ν̄_k}` (`lem:conjugate-faces-above`, `lem:ops-reversal-faces`,
`lem:generic-middle-cell`), where `F_k` starts, so the composite is defined
(`lem:ops-composites-faces` (1)). -/
theorem revCell_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (k : Nat) (hk : IsReversalCellAt hΘ Φ hΦ htot F R k) :
    (globeCyl hΘ Φ hΦ htot k).cx.model.val.src (R k)
        = Model.conjugate O (globCells (globeModel E.ext k).val) (globeSub E.ext k)
          (globeCyl hΘ Φ hΦ htot k).cx.model (globeCell E.ext k)
          ((globeCyl hΘ Φ hΦ htot k).datum.top.app _ (globeCell E.ext k))
          (revFamily hΘ Φ hΦ htot R k) ∧
      (globeCyl hΘ Φ hΦ htot k).cx.model.val.tgt (R k)
        = (globeCyl hΘ Φ hΦ htot k).datum.bot.app _ (globeCell E.ext k) := by
  have hXs := cellFace_conjugateUpTo_above (O := O) (W := globCells (globeModel E.ext k).val)
    (A := globeSub E.ext k) (globeCyl hΘ Φ hΦ htot k).cx.model (Nat.le_succ k) (globeCell E.ext k)
    (O.reversal _ (globeMid hΘ Φ hΦ htot k)) (revFamily hΘ Φ hΦ htot R k) (Nat.le_refl k)
    (Nat.lt_succ_self k) Globe.Face.sigma k (Nat.le_refl k)
  have hXt := cellFace_conjugateUpTo_above (O := O) (W := globCells (globeModel E.ext k).val)
    (A := globeSub E.ext k) (globeCyl hΘ Φ hΦ htot k).cx.model (Nat.le_succ k) (globeCell E.ext k)
    (O.reversal _ (globeMid hΘ Φ hΦ htot k)) (revFamily hΘ Φ hΦ htot R k) (Nat.le_refl k)
    (Nat.lt_succ_self k) Globe.Face.tau k (Nat.le_refl k)
  have hcomp : (globeCyl hΘ Φ hΦ htot k).cx.model.val.src (F k)
      = (globeCyl hΘ Φ hΦ htot k).cx.model.val.tgt (Model.conjugateUpTo O
        (globCells (globeModel E.ext k).val) (globeSub E.ext k) (globeCyl hΘ Φ hΦ htot k).cx.model
        (Nat.le_succ k) (globeCell E.ext k) (O.reversal _ (globeMid hΘ Φ hΦ htot k))
        (revFamily hΘ Φ hΦ htot R k) k (Nat.le_refl k)) :=
    Eq.trans hk.1 (Eq.trans (congrArg (fun z => Model.conjugateUpTo O
      (globCells (globeModel E.ext k).val) (globeSub E.ext k) (globeCyl hΘ Φ hΦ htot k).cx.model
      (Nat.le_refl k) (globeCell E.ext k) z (revFamily hΘ Φ hΦ htot R k) k (Nat.le_refl k))
      (O.reversal_tgt _ _).symm) hXt.symm)
  refine ⟨?_, ?_⟩
  · refine Eq.trans (congrArg _ hk.2.2) (Eq.trans (O.whiskerL_src_base _ _ _ hcomp) (Eq.trans hXs ?_))
    exact congrArg (fun z => Model.conjugateUpTo O (globCells (globeModel E.ext k).val)
      (globeSub E.ext k) (globeCyl hΘ Φ hΦ htot k).cx.model (Nat.le_refl k) (globeCell E.ext k) z
      (revFamily hΘ Φ hΦ htot R k) k (Nat.le_refl k))
      (Eq.trans (O.reversal_src _ _) (globeMid_tgt hΘ Φ hΦ htot k))
  · exact Eq.trans (congrArg _ hk.2.2) (Eq.trans (O.whiskerL_tgt_base _ _ _ hcomp) hk.2.1)

/-- **Families of reversal cells**, the generic cell (Step 2 of the proof of `lem:reversal-cells` (2);
no node of its own). Under the hypotheses of `isCompatibleAtFaces_revDatum_face`, if moreover the
condition `IsReversalCellAt` holds in dimension `k`, then `d̄_k` is compatible at `γ_k` and its faces:
its value there is `R_k`, which runs from `(θ_k(γ_k))^{ν̄_k}` to `β_k(γ_k)` (`revCell_src_tgt`), and
the values at the proper faces of `γ_k` are the cells of `ν̄_k` (`lem:conjugate-congr`). -/
theorem isCompatibleAtFaces_revDatum_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) (k : Nat)
    (hlow : ∀ m : Nat, m < k → IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R m))
    (hk : IsReversalCellAt hΘ Φ hΦ htot F R k) :
    IsCompatibleAtFaces hΘ Φ (revDatum hΘ Φ hΦ htot R k) (globeCell E.ext k) := by
  have hval := value_revDatum_globeCell hΘ Φ hΦ htot R k
  have hR := revCell_src_tgt hΘ Φ hΦ htot F R k hk
  refine ⟨fun _ => ⟨_, hval, ?_⟩, fun i hi ε hy =>
    (isCompatibleAtFaces_revDatum_face hΘ Φ hΦ htot R k hlow i hi ε).1 hy⟩
  refine (Model.isCompatibleAt_def O _ _ _ _ _ _ _).mpr ⟨?_, ?_⟩
  · refine Eq.trans (congrArg (fun o => (globeCyl hΘ Φ hΦ htot k).cx.model.val.src (Option.getD o _))
      hval) (Eq.trans hR.1 ?_)
    exact conjugateUpTo_congr (O := O) (A := globeSub E.ext k) _ (Nat.le_refl k) (globeCell E.ext k) _
      (fun i hi ε _ => (congrArg (fun o => Option.getD o _) (value_revDatum hΘ Φ hΦ htot R
        ((globeComplex_attached (E := E.ext) k).2 i hi ε))).symm) k (Nat.le_refl k)
  · exact Eq.trans (congrArg (fun o => (globeCyl hΘ Φ hΦ htot k).cx.model.val.tgt (Option.getD o _))
      hval) hR.2

/-- `lem:reversal-cells` (2) below a bound `N`, by induction on `N`: if the condition holds in every
dimension `j < N`, then `d̄_k` is compatible for every `k < N`. At `k` the induction hypothesis
gives the compatibility of `d̄_m` for `m < k`, and Steps 1 and 2 cover the attached cells of `D^k`,
the proper faces of `γ_k` and `γ_k` (`lem:globe-complex-cells`). No node of its own. -/
theorem isCompatible_revDatum_below (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1)) :
    ∀ N : Nat, (∀ j : Nat, j < N → IsReversalCellAt hΘ Φ hΦ htot F R j) →
      ∀ k : Nat, k < N → IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R k) := by
  intro N
  induction N with
  | zero => exact fun _ k hk => absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    intro hN k hk
    have hlow := ih (fun j hj => hN j (Nat.lt_succ_of_lt hj))
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact hlow k hlt
    | inr heq =>
      subst heq
      intro a _
      cases globeComplex_cellOf k a with
      | inl h =>
        exact isCompatibleAtFaces_of_sigma_eq hΘ Φ _ h
          (isCompatibleAtFaces_revDatum_top hΘ Φ hΦ htot F R k hlow (hN k (Nat.lt_succ_self k)))
      | inr h =>
        exact Exists.elim h (fun i hi => Exists.elim hi (fun hi' hε => Exists.elim hε
          (fun ε he => isCompatibleAtFaces_of_sigma_eq hΘ Φ _ he
            (isCompatibleAtFaces_revDatum_face hΘ Φ hΦ htot R k hlow i hi' ε))))

/-- **Families of reversal cells**, part (2) (blueprint `lem:reversal-cells` (2)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E` defined at every marked generator, and `(F, R)` a family
of reversal cells. Then for every `k ≥ 0` the reversed generic datum `d̄_k` is compatible. -/
theorem isCompatible_revDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (k : Nat) :
    IsCompatible hΘ Φ (revDatum hΘ Φ hΦ htot R k) :=
  isCompatible_revDatum_below hΘ Φ hΦ htot F R (k + 1) (fun j _ => hFR j) k (Nat.lt_succ_self k)

end HomotopyHypothesis.GlobeCylinders
