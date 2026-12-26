import HomotopyHypothesis.GlobeCylinders.Reversal

/-!
# The reversal of the cylinder of a boundary

This file formalizes `def:sphere-reversal` and `lem:sphere-reversal` (section "Reversal and
cancellation", `sec:globecylinders-reversal`). Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses,
`(F, R)` a family of reversal cells and `n ≥ 0`. The datum `d̄^∂_n = (θ_∂, β_∂, x)` for `(∂D^n, ∅)` in
`Cyl(∂D^n, ∅)` is the reversed datum of the boundary complex, with the component `(g_c)_♯(R_k)` at an
attached cell `c` of dimension `k`, where `g_c : D^k → ∂D^n` names `c` (`sphereRevDatum`); it is
compatible (`isCompatible_sphereRevDatum`), by `lem:reversed-datum-compatible`, every face of an
attached cell of `∂D^n` being attached. The reversal `r^∂_n` is its lift (`sphereRev`).

`lem:sphere-reversal`: (a) `r^∂_n ∘ β = θ` and `r^∂_n ∘ θ = β` (`sphereRev_comp`), so that for every
boundary homotopy `K`, `K ∘ r^∂_n` runs from the top of `K` to its bottom (`comp_sphereRev_bot`,
`comp_sphereRev_top`); (b) the value of `K ∘ r^∂_n` at `c^k_{ε,n}` is `K((g_c)_♯ R_k)`
(`bdryConjFamily_sphereRev`); (c) the family `λ_{K_C ∘ r^∂_n}` agrees with `ν̄_n` at the proper faces of
`γ_n`, so conjugation along `γ_n` by `K_C ∘ r^∂_n` is conjugation by `ν̄_n` (`bdryConj_sphereRev`).

The notation is that of Reversal.lean; `bdryComplex_isFaceClosed` is `lem:globe-complexes-face-closed`
(2).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The reversal of the cylinder of a boundary** (blueprint `def:sphere-reversal`), the datum. For a
family `R` of `(k+1)`-cells of `C_k` and `n ≥ 0`, the reversed datum `d̄^∂_n = d̄_{∂D^n}` of the
boundary complex (`revDatumOf`, `def:reversed-generic-datum`): the datum `(θ_∂, β_∂, x)` for
`(∂D^n, ∅)` in `Cyl(∂D^n, ∅)` whose component at an index with attached cell `c` of dimension `k` is
`(g_c)_♯(R_k)`, for the morphism `g_c : D^k → ∂D^n` naming `c`. -/
noncomputable def sphereRevDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (n : Nat) :
    PairCylDatum (bdryComplex E.ext n).emptyPair (bdryCyl hΘ Φ hΦ htot n).cx.model :=
  revDatumOf hΘ Φ hΦ htot R (bdryComplex E.ext n)

/-- **The reversal of the cylinder of a boundary**, compatibility at an attached cell (the proof of
`def:sphere-reversal`; no node of its own). Let `(F, R)` be a family of reversal cells and `c = z_a` an
attached cell of `∂D^n` of dimension `k`. Its faces are attached cells
(`lem:globe-complexes-face-closed` (2)) and `d̄_k` is compatible (`lem:reversal-cells` (2)), so
`lem:reversed-datum-compatible` gives the compatibility of `d̄^∂_n` at `c` and its faces. -/
theorem isCompatibleAtFaces_sphereRevDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) (a : (bdryComplex E.ext n).pres.Idx) :
    IsCompatibleAtFaces hΘ Φ (sphereRevDatum hΘ Φ hΦ htot R n) ((bdryComplex E.ext n).pres.cellOf a).2 :=
  isCompatibleAtFaces_revDatumOf hΘ Φ hΦ htot R (bdryComplex E.ext n) _ ⟨a, rfl⟩
    (fun i hi ε => bdryComplex_isFaceClosed n a i hi ε) (isCompatible_revDatum hΘ Φ hΦ htot F R hFR _)

/-- **The reversal of the cylinder of a boundary**, compatibility (the proof of `def:sphere-reversal`;
no node of its own). For a family of reversal cells, `d̄^∂_n` is compatible. -/
theorem isCompatible_sphereRevDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    IsCompatible hΘ Φ (sphereRevDatum hΘ Φ hΦ htot R n) :=
  fun a _ => isCompatibleAtFaces_sphereRevDatum hΘ Φ hΦ htot F R hFR n a

/-- **The reversal of the cylinder of a boundary** (blueprint `def:sphere-reversal`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E` defined at every marked generator, `(F, R)` a family of
reversal cells and `n ≥ 0`. The reversal `r^∂_n : Cyl(∂D^n, ∅) → Cyl(∂D^n, ∅)` is the lift of
`d̄^∂_n`, which is compatible (`isCompatible_sphereRevDatum`). -/
noncomputable def sphereRev (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model (bdryCyl hΘ Φ hΦ htot n).cx.model :=
  (bdryCyl hΘ Φ hΦ htot n).lift (sphereRevDatum hΘ Φ hΦ htot R n)
    (isCompatible_sphereRevDatum hΘ Φ hΦ htot F R hFR n)

/-! ### The equations of the reversal -/

/-- **The reversal of the cylinder of a boundary**, part (a) (blueprint `lem:sphere-reversal` (a)).
Under the hypotheses of `sphereRev`, `r^∂_n ∘ β = θ` and `r^∂_n ∘ θ = β` for the bottom `β` and the
top `θ` of `Cyl(∂D^n, ∅)` (`lem:pair-cylinder-values` (a)). -/
theorem sphereRev_comp (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) (n : Nat) :
    (modelCat E.ext).comp (sphereRev hΘ Φ hΦ htot F R hFR n) (bdryCyl hΘ Φ hΦ htot n).datum.bot
        = (bdryCyl hΘ Φ hΦ htot n).datum.top ∧
      (modelCat E.ext).comp (sphereRev hΘ Φ hΦ htot F R hFR n) (bdryCyl hΘ Φ hΦ htot n).datum.top
        = (bdryCyl hΘ Φ hΦ htot n).datum.bot :=
  ⟨((bdryCyl hΘ Φ hΦ htot n).lift_carries _ _).1, ((bdryCyl hΘ Φ hΦ htot n).lift_carries _ _).2.1⟩

/-- Under the hypotheses of `sphereRev`, for every boundary homotopy `K : Cyl(∂D^n, ∅) → Y`,
`(K ∘ r^∂_n) ∘ β = K ∘ θ`: the bottom of `K ∘ r^∂_n` is the top of `K`. The consequence of
`lem:sphere-reversal` (a) noted after that lemma; no node of its own. -/
theorem comp_sphereRev_bot (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) :
    (modelCat E.ext).comp ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top :=
  Eq.trans ((modelCat E.ext).assoc _ _ _)
    (congrArg ((modelCat E.ext).comp K) (sphereRev_comp hΘ Φ hΦ htot F R hFR n).1)

/-- Under the hypotheses of `sphereRev`, for every boundary homotopy `K`, `(K ∘ r^∂_n) ∘ θ = K ∘ β`:
the top of `K ∘ r^∂_n` is the bottom of `K`. The consequence of `lem:sphere-reversal` (a) noted after
that lemma; no node of its own. -/
theorem comp_sphereRev_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) :
    (modelCat E.ext).comp ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n))
        (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot :=
  Eq.trans ((modelCat E.ext).assoc _ _ _)
    (congrArg ((modelCat E.ext).comp K) (sphereRev_comp hΘ Φ hΦ htot F R hFR n).2)

/-- **The reversal of the cylinder of a boundary**, part (b), the values (blueprint
`lem:sphere-reversal` (b)). Under the hypotheses of `sphereRev`, for every boundary homotopy `K`, the
value of `K ∘ r^∂_n` at `c = c^k_{ε,n}` is `K((g_c)_♯ R_k)`; it is the cell `λ_{K ∘ r^∂_n}` at the face
`ε_{k,n}^* γ_n`, whose boundary lift is `c`. The reversal sends the canonical cell at `c` to the
component `(g_c)_♯ R_k` of `d̄^∂_n` (`lem:pair-cylinder-values` (a)). -/
theorem bdryConjFamily_sphereRev (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) {k : Nat} (hk : k < n)
    (ε : Globe.Face)
    (hv : ¬ (globeSub E.ext n).mem k (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))) :
    bdryConjFamily hΘ Φ hΦ htot ((modelCat E.ext).comp K (sphereRev hΘ Φ hΦ htot F R hFR n)) k hk
        (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) hv
      = K.app _ ((complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point k))
          (Z' := bdryComplex E.ext n) (homOfCell (bdryGlobCell E.ext n k hk ε))).app _ (R k)) := by
  refine Exists.elim (exists_bdryComplex_cellOf (D := E.ext) n k hk ε) (fun a ha => ?_)
  have key : ∀ s : Σ k : Nat, (bdryModel E.ext n).val.Cell k,
      s = (bdryComplex E.ext n).pres.cellOf a →
      ∀ ν : (bdryCyl hΘ Φ hΦ htot n).cx.model.val.Cell (s.1 + 1),
      value hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum s.2 = some ν →
      (sphereRev hΘ Φ hΦ htot F R hFR n).app _ ν
        = (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point s.1))
          (Z' := bdryComplex E.ext n) (homOfCell s.2)).app _ (R s.1) := by
    intro s hs ν hν
    subst hs
    have hv' : value hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum ((bdryComplex E.ext n).pres.cellOf a).2
        = some ((bdryCyl hΘ Φ hΦ htot n).datum.comp a (fun h => h)) :=
      value_cellOf hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum a (fun h => h)
    have hνc : ν = (bdryCyl hΘ Φ hΦ htot n).datum.comp a (fun h => h) :=
      Option.some.inj (Eq.trans hν.symm hv')
    subst hνc
    exact ((bdryCyl hΘ Φ hΦ htot n).lift_carries _ _).2.2 a (fun h => h)
  refine Exists.elim (exists_value_bdryGlobCell hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum k hk ε)
    (fun ν hν => ?_)
  exact Eq.trans (bdryConjFamily_cellFace hΘ Φ hΦ htot _ hk ε hν hv)
    (congrArg (K.app _) (key _ ha.symm ν hν))

/-- **The reversal of the cylinder of a boundary**, part (c) (blueprint `lem:sphere-reversal` (c)).
Under the hypotheses of `sphereRev`, `λ_{K_C ∘ r^∂_n}` and `ν̄_n` agree at the proper faces of `γ_n`,
so for every `ℓ ≥ n` and every `ℓ`-cell `x` of `C_n`, `x^{K_C ∘ r^∂_n}` is the conjugate of `x` along
`γ_n` by `ν̄_n`. At `v = ε_{k,n}^* γ_n` with `c = b_n^♭(v) = c^k_{ε,n}`:
`K_C((g_c)_♯ R_k) = (b_n ∘ g_c)_♯ R_k = (g_v)_♯ R_k` (`lem:complex-cylinder-functor`,
`lem:globe-model-represents`, `lem:boundary-complex-cells` (2)), and `lem:conjugate-congr` applies. -/
theorem bdryConj_sphereRev (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n b : Nat} (hnb : n ≤ b)
    (x : (globeCyl hΘ Φ hΦ htot n).cx.model.val.Cell b) :
    bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp (bdryCylIncl hΘ Φ hΦ htot n)
        (sphereRev hΘ Φ hΦ htot F R hFR n)) hnb x
      = Model.conjugateUpTo O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
          (globeCyl hΘ Φ hΦ htot n).cx.model hnb (globeCell E.ext n) x (revFamily hΘ Φ hΦ htot R n)
          n (Nat.le_refl n) := by
  refine conjugateUpTo_congr (O := O) (A := globeSub E.ext n) _ hnb (globeCell E.ext n) x
    (fun k hk ε hv => ?_) n (Nat.le_refl n)
  refine Eq.trans (bdryConjFamily_sphereRev hΘ Φ hΦ htot F R hFR _ hk ε hv) ?_
  refine Eq.trans (complexCylMap_homOfCell_app hΘ Φ hΦ htot (Z' := bdryComplex E.ext n)
    (Z := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n) _ _) ?_
  exact congrArg (fun z => (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point k))
    (Z' := tableRepComplex E.ext (Table.point n)) (homOfCell z)).app _ (R k))
    (bdryIncl_bdryGlobCell n k hk ε)

end HomotopyHypothesis.GlobeCylinders
