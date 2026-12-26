import HomotopyHypothesis.VerticalTable.StraighteningHomotopy

/-!
# The components of the straightening homotopy

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, `Φ` a
filler set on `E` for the composition operations `O^υ`, `T` a table and `S` a marking of `T` with
`d = ℓ(S)`. This file computes the values of the straightening homotopy `Ω` of `S`
(`def:straightening`, constructed in StraighteningHomotopy.lean) at the attached cells `θ(v)` and
`μ_v` for a mark `v` of dimension `k > d` (`lem:straightening-components` (b)): the fourth side
`side(μ_v, M_v, x_v)` and the cancellation cell `cancel_□(μ_v, M_v, x_v)` of a square. The main
declarations are `straighteningHomotopy_value_top` and `straighteningHomotopy_value_mid`.

The proof compares the iterates `Ω_e` on the set of the indices below `m` (`RelCylinder.belowIdx`,
in `RelativeCylinder/PartialEnds.lean`, the set `I_m` of the blueprint proof), defined for every
`m ≥ 0`; for `m ≤ d` it holds only the
indices of the cells `β e`, since every mark has dimension at least `d`. The induction runs on `m`
from `0` and shows that `Ω_e` and `Ω_{e'}` have the same values on the submodel on that set whenever
`e, e' ≥ m` (`value_straighteningHomotopyUpTo_congr`). It uses `lem:conjugate-congr-below`
(`Model.conjugateUpTo_congr_below`, in `RelativeCylinder/ConjugateNatural.lean`).

## Background

The notation for the relative cylinder `J_S`, its partial ends, cylinder data and their values, the
vertical homotopy, the return paths, the cancellation cells and the squares is recalled in the module
docstring of `VerticalTable/StraighteningHomotopy.lean`. The term `conjugateUpTo O W A Y _ w x h j _`
(RelativeCylinder/ConjugateDefs.lean) is the partial conjugate `x^{h,w}_{<j}` of `x` along a cell `w`
of a globular set `W` by a family `h` of middle cells at the faces of `w` outside a sub-presheaf `A`
(`def:conjugate-along`), and `submodelOn G` is the submodel on a set `G` of indices.

-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model VerticalTable

variable {Θ : GlobularExtension}


/-- Let `R` be a relative cylinder of `S` over `E` and composition operations `O`, and `D`, `D'` cylinder
data for `(R, E^L_S)` in `R` with the same bottom and the same values relative to `Φ` on the submodel on
the indices below `m`. For every mark `v` of dimension `j ≤ m` and every `(j + 1)`-cell `y` of `R`, the
two data have the same value at `s(μ_v)` and the same conjugate of `y` along `μ_v` by their values below
`j`. These are the cells that the components of `D⁺` at `θ(v)` and `μ_v` read; the faces of `μ_v` below
`j` are faces of `s(μ_v)`, so Step 2 of the proof of `lem:straightening-components` covers them. The
equal bottoms are needed because the conjugate puts identity cells of the bottom in place of undefined
values. -/
theorem value_src_conjByValues_mid_congr (hΘ : IsCompletion Θ) {E : PresentedExt Θ} {O : CompositionOps E.ext}
    (Φ : FillerSet E O) {T : Table} {S : T.Marking} (R : RelCylinder O S) (m : Nat)
    {D D' : PairCylDatum (R.partialEndsPair (E.isCellular hΘ)) R.cx.model} (hb : D.bot = D'.bot)
    (hval : ∀ {i : Nat} {z : R.cx.model.val.Cell i}, (R.cx.pres.submodelOn (R.belowIdx m)).mem _ z →
      value hΘ Φ D z = value hΘ Φ D' z)
    {j : Nat} (v : T.Cells j) (hv : S.IsMark v) (hj : j ≤ m) (y : R.cx.model.val.Cell (j + 1)) :
    value hΘ Φ D (R.cx.model.val.src (R.datum.mid v hv)) = value hΘ Φ D' (R.cx.model.val.src (R.datum.mid v hv))
      ∧ conjByValues hΘ Φ D (Nat.le_refl _) (R.datum.mid v hv) y j (Nat.le_succ j)
        = conjByValues hΘ Φ D' (Nat.le_refl _) (R.datum.mid v hv) y j (Nat.le_succ j) := by
  refine ⟨hval (R.src_mid_mem_below v hv hj), conjugateUpTo_congr_below _ _ _ _ _ _ _ j
    (fun i hi hij ε _ => ?_) _⟩
  have h₁ : gsFace (globCells R.cx.model.val) hij ε
        (gsFace (globCells R.cx.model.val) (Nat.lt_succ_self j) Globe.Face.sigma (R.datum.mid v hv))
      = gsFace (globCells R.cx.model.val) hi ε (R.datum.mid v hv) :=
    gsFace_gsFace _ hij (Nat.lt_succ_self j) ε Globe.Face.sigma _
  have hz : (globSub (R.cx.pres.submodelOn (R.belowIdx m))).mem i
      (gsFace (globCells R.cx.model.val) hi ε (R.datum.mid v hv)) := by
    rw [← h₁]
    exact (globSub _).restrict_mem (Globe.face i j hij ε) (R.src_mid_mem_below v hv hj)
  rw [hb]
  exact congrArg (fun o => Option.getD o _) (hval hz)

section Iterates

variable (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
  (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
  (ι : PresentedExt.Hom 𝓐 E)
  (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)

/-- Every iterate `Ω_e` has bottom `Ψ` and top the identity of `J_S`, by definition; this supplies the
equal bottoms and tops that `lem:pair-datum-congr` needs in the proof of `lem:straightening-components`. -/
theorem straighteningHomotopyUpTo_bot_top (e : Nat) :
    (straighteningHomotopyUpTo hΘ hA χ ι Φ S e).bot = verticalHomotopy hΘ hA χ ι S ∧
      (straighteningHomotopyUpTo hΘ hA χ ι Φ S e).top = (modelCat E.ext).id _ := by
  cases e with
  | zero => exact ⟨rfl, rfl⟩
  | succ e => exact ⟨rfl, rfl⟩

/-- Step 3 of the proof of `lem:straightening-components`, as formalized: for every `m ≥ 0` and all
`e, e' ≥ m`, the iterates `Ω_e` and `Ω_{e'}` have the same values relative to `Φ` at every cell of the
submodel of `J_S` on the indices below `m`. The proof is by induction on `m`, through
`lem:pair-datum-congr` on the closed set of the indices below `m`. -/
theorem value_straighteningHomotopyUpTo_congr (m : Nat) : ∀ e e' : Nat, m ≤ e → m ≤ e' →
    ∀ {i : Nat} {z : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell i},
      ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.submodelOn
        ((relCyl (AraCoherator.extensionOps χ ι) S).belowIdx m)).mem _ z →
      value hΘ Φ (straighteningHomotopyUpTo hΘ hA χ ι Φ S e) z
        = value hΘ Φ (straighteningHomotopyUpTo hΘ hA χ ι Φ S e') z := by
  -- The indices below `m` form a closed set (Step 1 of the blueprint proof, by
  -- lem:relative-cylinder-closed), so lem:pair-datum-congr reduces the claim to the components there.
  have hbt := straighteningHomotopyUpTo_bot_top hΘ hA χ ι Φ S
  have key : ∀ (m e e' : Nat), (∀ a ha, (relCyl (AraCoherator.extensionOps χ ι) S).belowIdx m a →
      (straighteningHomotopyUpTo hΘ hA χ ι Φ S e).comp a ha = (straighteningHomotopyUpTo hΘ hA χ ι Φ S e').comp a ha) →
      ∀ {i : Nat} {z : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell i},
      ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.submodelOn
        ((relCyl (AraCoherator.extensionOps χ ι) S).belowIdx m)).mem _ z →
      value hΘ Φ (straighteningHomotopyUpTo hΘ hA χ ι Φ S e) z
        = value hΘ Φ (straighteningHomotopyUpTo hΘ hA χ ι Φ S e') z :=
    fun m e e' hc _ _ hz => value_congr hΘ Φ (Eq.trans (hbt e).1 (hbt e').1.symm)
      (Eq.trans (hbt e).2 (hbt e').2.symm) _ ((relCyl (AraCoherator.extensionOps χ ι) S).isClosedSet_of
        (E.isCellular hΘ) (CylinderCell.IsBelow m) (fun _ _ _ => True.intro)
        (fun _ _ h _ => ⟨fun _ => Nat.lt_of_succ_lt h, fun _ => True.intro⟩)
        (fun _ _ h => ⟨True.intro, h, fun _ hi _ _ => Nat.lt_trans hi h⟩)) hc hz
  induction m with
  | zero =>
    -- Case `m = 0`: the only cylinder cells below `0` are the cells `β e`, whose indices lie in `E^L_S`.
    refine fun e e' _ _ => key 0 e e' (fun a ha hG => Exists.elim hG (fun c hc => ?_))
    cases c with
    | bot e₀ => exact False.elim (ha ⟨CylinderCell.bot e₀, True.intro, hc.2⟩)
    | top v hv => exact absurd hc.1 (Nat.not_lt_zero _)
    | mid v hv => exact absurd hc.1 (Nat.not_lt_zero _)
  | succ m ih =>
    refine fun e e' he he' => key (m + 1) e e' (fun a ha hG => Exists.elim hG (fun c₀ hc₀ => ?_))
    cases e with
    | zero => exact absurd he (Nat.not_succ_le_zero m)
    | succ f =>
    cases e' with
    | zero => exact absurd he' (Nat.not_succ_le_zero m)
    | succ f' =>
    -- Case `m + 1`: the components of `Ω_{f+1} = (Ω_f)⁺` and `Ω_{f'+1}` at `a`, with `f, f' ≥ m`, are
    -- formed with the values of `Ω_f` and `Ω_{f'}` at the cylinder cell `c` of `a`.
    have hf := Nat.le_of_succ_le_succ he
    have hf' := Nat.le_of_succ_le_succ he'
    have hc : CylinderCell.IsBelow (m + 1)
        (Classical.choose (relCyl (AraCoherator.extensionOps χ ι) S).attaches a) := by
      rw [← hc₀.2, (relCyl (AraCoherator.extensionOps χ ι) S).choose_cellIdx c₀]
      exact hc₀.1
    refine congrArg (cast _) ?_
    generalize Classical.choose (relCyl (AraCoherator.extensionOps χ ι) S).attaches a = c at hc ⊢
    have hb := Eq.trans (hbt f).1 (hbt f').1.symm
    cases c with
    | bot e₀ => rfl
    | @top j v hv =>
      -- At `θ(v)`, `v` of dimension `j ≤ m`, the component reads the value at `s(μ_v)` and the conjugate
      -- along `μ_v` below `j`, which agree for `Ω_f` and `Ω_{f'}` by the induction hypothesis.
      have e := value_src_conjByValues_mid_congr hΘ Φ _ m hb (fun hz => ih f f' hf hf' hz) v hv
        (Nat.le_of_lt_succ hc)
        ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
      refine Or.elim (Classical.em (S.leastDim < j)) (fun h => ?_) (fun h => ?_)
      · refine Eq.trans (dite_eq_left h) (Eq.trans ?_ (dite_eq_left h).symm)
        exact congr (congrArg ((AraCoherator.extensionOps χ ι).fourthSide _ _) e.1) e.2
      · refine Eq.trans (dite_eq_right h) (Eq.trans ?_ (dite_eq_right h).symm)
        rfl
    | @mid j v hv =>
      -- At `μ_v`, in the same way.
      have e := value_src_conjByValues_mid_congr hΘ Φ _ m hb (fun hz => ih f f' hf hf' hz) v hv
        (Nat.le_of_lt_succ hc)
        ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
      refine Or.elim (Classical.em (j = S.leastDim)) (fun h => ?_) (fun h => ?_)
      · refine Eq.trans (dite_eq_left h) (Eq.trans ?_ (dite_eq_left h).symm)
        rfl
      · refine Eq.trans (dite_eq_right h) (Eq.trans ?_ (dite_eq_right h).symm)
        exact congr (congrArg (VerticalTable.squareCancellationCell χ ι _ _) e.1) e.2

end Iterates

/-- **The components of the straightening homotopy**, part (b) at the top cells (blueprint
`lem:straightening-components`). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a
presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of
globular extensions `υ`, `Φ` a filler set on `E` for `O^υ`, `T` a table and `S` a marking of `T`
with `d = ℓ(S)`; values are relative to `Φ`. Let `v` be a mark of `S` of dimension `k > d`, let
`x_v` be the conjugate of `Ψ(μ_v)` along `μ_v` by the values of `Ω` below `k`, and let `M_v` be the
value of `Ω` at `s(μ_v)`, absent when it is undefined. Then the value of `Ω` at `θ(v)` is defined
and `Ω̂(θ v) = side(μ_v, M_v, x_v)`. -/
theorem straighteningHomotopy_value_top (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) (hk : S.leastDim < k) :
    value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ ((tableGen E.ext T).app k v))
      = some ((AraCoherator.extensionOps χ ι).fourthSide _
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
          (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
            ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
              ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)))
          (conjByValues hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) (Nat.le_refl _)
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
            ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
            k (Nat.le_succ k))) := by
  -- First paragraph of the blueprint proof: the index of `θ(v)` lies outside `E^L_S` (lem:partial-ends (b)),
  -- so the value of `Ω = (Ω_{dim T})⁺` there is the fourth side formed with the values of `Ω_{dim T}`.
  have hnot := ((relCyl (AraCoherator.extensionOps χ ι) S).not_partialEndsIdx_cellIdx_iff
    (CylinderCell.top v hv)).2 (Or.inl ⟨_, v, hv, hk, rfl⟩)
  refine Eq.trans (value_straighteningStep hΘ hA χ ι Φ S _ (CylinderCell.top v hv) hnot)
    (congrArg some (Eq.trans (dite_eq_left hk) ?_))
  -- Step 4 of the blueprint proof: `k ≤ dim T` (lem:table-cell-dim), so `Ω_{dim T}` and `Ω` have the same
  -- values on the submodel on the indices below `k`, which holds `s(μ_v)` and the faces of `μ_v` below `k`.
  have hkd : k ≤ T.dim := T.le_dim_of_cell v
  have e := value_src_conjByValues_mid_congr hΘ Φ _ k (straighteningHomotopyUpTo_bot_top hΘ hA χ ι Φ S T.dim).1
    (fun hz => value_straighteningHomotopyUpTo_congr hΘ hA χ ι Φ S k T.dim (T.dim + 1) hkd (Nat.le_succ_of_le hkd) hz)
    v hv (Nat.le_refl k)
    ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
  exact congr (congrArg ((AraCoherator.extensionOps χ ι).fourthSide _ _) e.1) e.2

/-- **The components of the straightening homotopy**, part (b) at the middle cells (blueprint
`lem:straightening-components`). Let `Θ`, `E`, `ι`, `υ`, `Φ`, `T` and `S` be as in
`straighteningHomotopy_value_top`, with `d = ℓ(S)`. Let `v` be a mark of `S` of dimension `k > d`, `x_v`
the conjugate of `Ψ(μ_v)` along `μ_v` by the values of `Ω` below `k`, and `M_v` the value of `Ω` at
`s(μ_v)`, absent when it is undefined. Then the value of `Ω` at `μ_v` is defined and
`Ω̂(μ_v) = cancel_□(μ_v, M_v, x_v)`. -/
theorem straighteningHomotopy_value_mid (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) (hk : S.leastDim < k) :
    value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
      = some (VerticalTable.squareCancellationCell χ ι _
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
          (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
            ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
              ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)))
          (conjByValues hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) (Nat.le_refl _)
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
            ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
            k (Nat.le_succ k))) := by
  -- First paragraph of the blueprint proof: the index of `μ_v` lies outside `E^L_S`, and as `k ≠ d` the
  -- value of `Ω` at `μ_v` is the cancellation cell of the square formed with the values of `Ω_{dim T}`.
  have hnot := ((relCyl (AraCoherator.extensionOps χ ι) S).not_partialEndsIdx_cellIdx_iff
    (CylinderCell.mid v hv)).2 (Or.inr ⟨_, v, hv, rfl⟩)
  have hne : ¬ k = S.leastDim := fun h => Nat.lt_irrefl k (Eq.subst (motive := fun t => t < k) h.symm hk)
  refine Eq.trans (value_straighteningStep hΘ hA χ ι Φ S _ (CylinderCell.mid v hv) hnot)
    (congrArg some (Eq.trans (dite_eq_right hne) ?_))
  -- Step 4 of the blueprint proof, as in `straighteningHomotopy_value_top`.
  have hkd : k ≤ T.dim := T.le_dim_of_cell v
  have e := value_src_conjByValues_mid_congr hΘ Φ _ k (straighteningHomotopyUpTo_bot_top hΘ hA χ ι Φ S T.dim).1
    (fun hz => value_straighteningHomotopyUpTo_congr hΘ hA χ ι Φ S k T.dim (T.dim + 1) hkd (Nat.le_succ_of_le hkd) hz)
    v hv (Nat.le_refl k)
    ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
  exact congr (congrArg (VerticalTable.squareCancellationCell χ ι _ _) e.1) e.2

end HomotopyHypothesis.Globular.FillerSet
