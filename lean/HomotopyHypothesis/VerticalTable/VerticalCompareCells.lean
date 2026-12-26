import HomotopyHypothesis.VerticalTable.VerticalPair
import HomotopyHypothesis.RelativeCylinder.PersistenceFillers
import HomotopyHypothesis.RelativeCylinder.BaseChange
import HomotopyHypothesis.AraCoherator.ChosenPersist

/-!
# Images along a morphism of presented extensions: the top and the operations

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property, `χ` an admissible contraction of `𝒜`, `E` and `E'` presented extensions over
`Θ`, `ι : 𝒜 → E` a morphism of presented extensions, whose morphism of globular extensions `ι.map`
is the blueprint's `υ`, and `σ : E → E'` a morphism of presented
extensions, whose morphism of globular extensions `σ.map` and map of generators `σ.gen` are the
blueprint's `σ` and `ρ`. The constructions of the chapter over `E` are formed along `ι`, and those
over `E'` along the composite `σ ∘ ι` (`PresentedExt.Hom.comp σ ι`); primes mark the second. For a
marking `S` of a table `T`, this file proves part (a) of `lem:vertical-compare-maps`: the image
`z ↦ σ(z)` of cells of representables carries the top `θ_U` over `E` to the top `θ'_U` over `E'`
(`repCompare_top`). It also proves the steps of part (b) that concern the operations: images of
composites, reversals, identity cells and partial conjugates. Parts (b) and (c) and
`lem:vertical-compare` are in `VerticalCompare.lean`.

The proofs follow the blueprint, which records two points (`rem:vertical-compare-maps`).

1. Part (a) of `lem:vertical-compare-maps` is proved through the image `σ_! θ_U` of the top: by
   the defining equation of the image, `σ(θ_U(z)) = (σ_! θ_U)(σ(z))`, and `σ_! θ_U = θ'_U`
   (`repImage_top`) because both morphisms out of `D^T_{E'}` agree on generating cells. The
   bottom is treated in the same way (`repImage_bottom`), and this is the step of part (c) at the
   bottom.
2. Part (b) does not apply `lem:conjugate-natural` or `lem:conjugate-image`, whose compatibility
   hypotheses are not needed here. The facts it needs are proved directly for the image along `σ`:
   `repCompareCell_whisker`, `repCompareCell_reversal_identity` and `repCompareCell_conjugateUpTo`
   in this file, and `repCompare_returnPath` in `VerticalCompare.lean`. They need no composability
   and no compatibility hypothesis: the composites `m ∗_j x` and `x ∗_j m` of cells that are not
   composable are defined to be `x`, and the image along a morphism of presented extensions is
   injective on the cells of a representable, so it sends cells that are not composable to cells
   that are not composable.

## Background

A morphism of presented extensions `σ : E → E'` (`PresentedExt.Hom`, in
`PresentedComplexes/PresentedHom.lean`, `def:presented-hom`) is a morphism of globular extensions
`σ.map` with an injective map of generators `σ.gen` that keeps arity tables and dimensions and
satisfies `φ_{ρ(X)} = σ(φ_X)` (`σ.output_gen`); here `E.Gen T n` is the set of generators of `E`
of arity table `T` and dimension `n`, and `E.output X` is the output `φ_X`, an `(n + 1)`-cell of
`D^T_E`. For a morphism of globular extensions `σ`, a table `U` and a cell `z` of `D^U_E`, the image
`σ(z)` is `repCompareCell σ U z` (`PresentedComplexes/RepCellImage.lean`, `def:repcell-image`): the
cell `ζ^σ_U(z)` of `σ^* D^U_{E'}` read as a cell of `D^U_{E'}` (`Presheaf.cellOfRestrict`,
`def:cell-to-restrict`). For a morphism of models `u : D^{T'}_E → D^T_E`, the image
`σ_! u : D^{T'}_{E'} → D^T_{E'}` is `repImage σ u` (`PresentedComplexes/RepImage.lean`,
`def:representable-image`), the unique morphism with `σ^*(σ_! u) ∘ ζ^σ_{T'} = ζ^σ_T ∘ u`.

For composition operations `O` on `E` (`CompositionOps`, `def:composition-operations`) and cells of
a model `Y`, `O.whiskerL Y h m x` is the composite `m ∗_j x`, `O.whiskerR Y h x m` is `x ∗_j m`,
`O.reversal Y m` is `m⁻¹` and `O.identity Y y` is the identity cell `1_y`
(`Coherator/Composites.lean` and `IdentityCells.lean`, `def:ops-composites`,
`def:ops-identity-cells`); when `m` and `x` are not composable, both composites are `x`. The
image `σ_♯O` of the operations along `σ` is `O.image σ` (`def:ops-image`), and the operations
`O^υ = υ_♯O(χ)` of `E` along `ι` are `AraCoherator.extensionOps χ ι` (`def:extension-ops`).
For a globular set `W`, a sub-presheaf `A` of `W`, an `n`-cell `w` of `W`, a cell `x` of `Y` and a
family `h` assigning to each `k`-cell `v` of `W` outside `A`, for `k < n`, a `(k + 1)`-cell `h(v)`
of `Y`, the partial conjugate `x^{h,w}_{<j}` is `conjugateUpTo O W A Y hnb w x h j hj`
(`RelativeCylinder/ConjugateDefs.lean`, `def:conjugate-along`).

From this chapter: the bottom `β_U` (`bottom`, `Disks.lean`, `def:vertical-bottom`), the cells
`θ_U(c)` and the top `θ_U` (`topCell` and `top`, `Top.lean` and `TopMap.lean`,
`def:vertical-top-cells`, `def:vertical-top`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalTable

/-- The image of the bottom along a morphism of globular extensions `σ : E₀ → E₁` is the bottom:
`σ_! β_U = β'_U`, since both send the generating cell of a cell `c` of `[T]` to the generating cell
of `β_U(c)`. It is the step at the bottom in the proof of `lem:vertical-compare-maps` (c). -/
theorem repImage_bottom {E₀ E₁ : GlobularExtension} (σ : GlobularFunctor E₀ E₁) {T : Table}
    (S : T.Marking) : repImage σ (bottom E₀ S) = bottom E₁ S :=
  (isFreeOn_tableRep E₁ T).hom_ext _ _ (PresheafHom.ext (fun _ c => Eq.trans (repImage_tableGen σ _ c)
    (Eq.trans (congrArg (repCompareCell σ S.verticalTable) (bottom_tableGen E₀ S c))
      (Eq.trans (repCompareCell_tableGen σ S.verticalTable _) (bottom_tableGen E₁ S c).symm))))

/-- The image commutes with the bottom: `σ(β_U(z)) = β'_U(σ(z))` for every cell `z` of `D^T_{E₀}`.
It carries the bottom copies of cells in the proofs of `repCompare_returnPath` and
`repCompare_midCell`. -/
theorem repCompare_bottom {E₀ E₁ : GlobularExtension} (σ : GlobularFunctor E₀ E₁) {T : Table}
    (S : T.Marking) {k : Nat} (z : (tableRep E₀ T).val.Cell k) :
    repCompareCell σ S.verticalTable ((bottom E₀ S).app _ z) = (bottom E₁ S).app _ (repCompareCell σ T z) := by
  refine Eq.trans (repCompareCell_app σ (bottom E₀ S) z) ?_
  rw [repImage_bottom σ S]

/-- The image of the cells of the top: `σ(θ_U(c)) = θ'_U(c)` for every cell `c` of `[T]`
(`def:vertical-top-cells`). It is the induction on the dimension in the blueprint proof of
`lem:vertical-compare-maps` (a). -/
theorem repCompare_topCell (hΘ : IsCompletion Θ) {𝓐 E E' : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') {T : Table}
    (S : T.Marking) : ∀ (k : Nat) (c : T.Cells k),
      repCompareCell σ.map S.verticalTable (topCell χ ι S k c) = topCell χ (PresentedExt.Hom.comp σ ι) S k c := by
  -- Step 1: at a cell of `S` and at a lowest mark, both cells are the generating cell of the same
  -- cell of `[U_S]`.
  have hgen : ∀ (k : Nat) (c : T.Cells k), ¬ S.IsHigherMark c →
      repCompareCell σ.map S.verticalTable (topCell χ ι S k c)
        = topCell χ (PresentedExt.Hom.comp σ ι) S k c := by
    intro k c hn
    cases Classical.em (S.cells.mem k c) with
    | inl hc =>
      rw [topCell_of_mem χ ι S c hc, topCell_of_mem χ (PresentedExt.Hom.comp σ ι) S c hc]
      exact repCompareCell_tableGen σ.map S.verticalTable _
    | inr hc =>
      have h : k = S.leastDim := S.eq_leastDim_of_not_isHigherMark hc hn
      rw [topCell_of_lowest χ ι S c hc h, topCell_of_lowest χ (PresentedExt.Hom.comp σ ι) S c hc h]
      exact repCompareCell_tableGen σ.map S.verticalTable _
  intro k
  induction k with
  | zero => exact fun c => hgen 0 c (fun h => Nat.not_lt_zero _ h.2)
  | succ k ih =>
    intro c
    cases Classical.em (S.IsHigherMark c) with
    | inr hn => exact hgen (k + 1) c hn
    | inl hm =>
      -- Step 2: at a higher mark, the chosen filler persists (`lem:chosen-filler-persist`),
      -- and the induction hypothesis identifies the image pair with `(θ'_U(s c), θ'_U(t c))`.
      have hhi := top_tableGen_of_higher hΘ hA χ ι S c hm
      rw [topCell_of_higher χ ι S c hm, topCell_of_higher χ (PresentedExt.Hom.comp σ ι) S c hm]
      refine Eq.trans (AraCoherator.chosenFiller_persist hΘ hA χ ι σ S.verticalTable _ _ hhi.2.1
        hhi.2.2.1 hhi.2.2.2) ?_
      exact congr (congrArg (AraCoherator.chosenFiller χ (PresentedExt.Hom.comp σ ι) S.verticalTable)
        (ih _)) (ih _)

/-- The image of the top is the top: `σ_! θ_U = θ'_U`, since both send the generating cell of a
cell `c` of `[T]` to `θ'_U(c)` (`repCompare_topCell`). It reduces `lem:vertical-compare-maps` (a)
to generating cells. -/
theorem repImage_top (hΘ : IsCompletion Θ) {𝓐 E E' : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') {T : Table}
    (S : T.Marking) : repImage σ.map (top hΘ hA χ ι S) = top hΘ hA χ (PresentedExt.Hom.comp σ ι) S :=
  (isFreeOn_tableRep E'.ext T).hom_ext _ _ (PresheafHom.ext (fun k c => Eq.trans (repImage_tableGen σ.map _ c)
    (Eq.trans (congrArg (repCompareCell σ.map S.verticalTable) (top_tableGen hΘ hA χ ι S c))
      (Eq.trans (repCompare_topCell hΘ hA χ ι σ S k c) (top_tableGen hΘ hA χ (PresentedExt.Hom.comp σ ι) S c).symm))))

/-- **The top along a morphism of presented extensions** (blueprint `lem:vertical-compare-maps`
(a)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators
have the dimension property, `χ` an admissible contraction of `𝒜`, `E` and `E'` presented extensions
over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions,
`σ : E → E'` a morphism of presented extensions, and `S` a marking of a table `T`. For every
`k ≥ 0` and every `k`-cell `z` of `D^T_E`, `σ(θ_U(z)) = θ'_U(σ(z))`, where `θ_U` is the top of the
vertical table over `E`, formed along `ι`, and `θ'_U` the top over `E'`, formed along `σ ∘ ι`. -/
theorem repCompare_top (hΘ : IsCompletion Θ) {𝓐 E E' : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') {T : Table}
    (S : T.Marking) {k : Nat} (z : (tableRep E.ext T).val.Cell k) :
    repCompareCell σ.map S.verticalTable ((top hΘ hA χ ι S).app _ z)
      = (top hΘ hA χ (PresentedExt.Hom.comp σ ι) S).app _ (repCompareCell σ.map T z) := by
  -- By the defining equation of the image, `σ(θ_U(z)) = (σ_! θ_U)(σ(z))`; and `σ_! θ_U = θ'_U`.
  refine Eq.trans (repCompareCell_app σ.map (top hΘ hA χ ι S) z) ?_
  rw [repImage_top hΘ hA χ ι σ S]

/-- Images of composites: for `σ_♯O = O'`, `σ(m ∗_j x) = σ(m) ∗_j σ(x)` and
`σ(x ∗_j m) = σ(x) ∗_j σ(m)` for all cells of `D^U_E`, composable or not, the left sides formed with
`O` and the right sides with `O'`. For composable cells it combines `lem:ops-composites-natural`
and `lem:ops-image-composites`; otherwise both sides are `σ(x)`, by `repCompareCell_injective`. -/
theorem repCompareCell_whisker (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ} (σ : PresentedExt.Hom E E')
    (O : CompositionOps E.ext) {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') (U : Table)
    {j b : Nat} (h : j < b) :
    (∀ (m : (tableRep E.ext U).val.Cell (j + 1)) (x : (tableRep E.ext U).val.Cell b), repCompareCell σ.map U
      (O.whiskerL _ h m x) = O'.whiskerL _ h (repCompareCell σ.map U m) (repCompareCell σ.map U x)) ∧
    ∀ (x : (tableRep E.ext U).val.Cell b) (m : (tableRep E.ext U).val.Cell (j + 1)), repCompareCell σ.map U
      (O.whiskerR _ h x m) = O'.whiskerR _ h (repCompareCell σ.map U x) (repCompareCell σ.map U m) := by
  subst hO
  have hb : ∀ {a : Nat} (z : (tableRep E.ext U).val.Cell a),
      Presheaf.cellToRestrict σ.map _ (repCompareCell σ.map U z) = (repCompare σ.map U).app _ z :=
    fun _ => Presheaf.cellToRestrict_cellOfRestrict σ.map _ _
  have hface : ∀ (ε ε' : Globe.Face) (m : (tableRep E.ext U).val.Cell (j + 1)) (x : (tableRep E.ext U).val.Cell b),
      cellFace _ (Nat.lt_succ_self j) ε (repCompareCell σ.map U m) = cellFace _ h ε' (repCompareCell σ.map U x) ↔
        cellFace _ (Nat.lt_succ_self j) ε m = cellFace (tableRep E.ext U).val h ε' x := by
    intro ε ε' m x
    rw [← repCompareCell_cellFace, ← repCompareCell_cellFace]
    exact ⟨fun he => repCompareCell_injective hΘ σ U j he, congrArg _⟩
  refine ⟨fun m x => ?_, fun x m => ?_⟩
  · cases Classical.em (cellFace _ (Nat.lt_succ_self j) Globe.Face.sigma m
        = cellFace (tableRep E.ext U).val h Globe.Face.tau x) with
    | inl hc =>
      refine Eq.trans ?_ (O.image_whiskerL σ.map _ h _ _ ((hface _ _ m x).2 hc)).symm
      show Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map U).app _ (O.whiskerL _ h m x)) = _
      rw [O.whiskerL_map (repCompare σ.map U) h m x hc, hb m, hb x]
    | inr hc =>
      have h₂ : (O.image σ.map).whiskerL _ h (repCompareCell σ.map U m) (repCompareCell σ.map U x)
          = repCompareCell σ.map U x := dite_eq_right (fun he => hc ((hface _ _ m x).1 he))
      exact Eq.trans (congrArg (repCompareCell σ.map U) (dite_eq_right hc)) h₂.symm
  · cases Classical.em (cellFace (tableRep E.ext U).val h Globe.Face.sigma x
        = cellFace _ (Nat.lt_succ_self j) Globe.Face.tau m) with
    | inl hc =>
      refine Eq.trans ?_ (O.image_whiskerR σ.map _ h _ _ ((hface _ _ m x).2 hc.symm).symm).symm
      show Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map U).app _ (O.whiskerR _ h x m)) = _
      rw [O.whiskerR_map (repCompare σ.map U) h x m hc, hb m, hb x]
    | inr hc =>
      have h₂ : (O.image σ.map).whiskerR _ h (repCompareCell σ.map U x) (repCompareCell σ.map U m)
          = repCompareCell σ.map U x := dite_eq_right (fun he => hc ((hface _ _ m x).1 he.symm).symm)
      exact Eq.trans (congrArg (repCompareCell σ.map U) (dite_eq_right hc)) h₂.symm

/-- Images of reversals and identity cells: for `σ_♯O = O'`, `σ(m⁻¹) = σ(m)⁻¹` and
`σ(1_y) = 1_{σ(y)}` for cells of `D^U_{E₀}`, the left sides formed with `O` and the right sides
with `O'`. It combines `lem:ops-composites-natural` (3) and `lem:ops-identity-faces` (2) for `ζ^σ_U`
with `lem:ops-image-reversal`. -/
theorem repCompareCell_reversal_identity {E₀ E₁ : GlobularExtension} (σ : GlobularFunctor E₀ E₁)
    (O : CompositionOps E₀) {O' : CompositionOps E₁} (hO : O.image σ = O') (U : Table) (j : Nat) :
    (∀ m : (tableRep E₀ U).val.Cell (j + 1),
      repCompareCell σ U (O.reversal _ m) = O'.reversal _ (repCompareCell σ U m)) ∧
      ∀ y : (tableRep E₀ U).val.Cell j,
        repCompareCell σ U (O.identity _ y) = O'.identity _ (repCompareCell σ U y) := by
  subst hO
  have hb : ∀ {a : Nat} (z : (tableRep E₀ U).val.Cell a),
      Presheaf.cellToRestrict σ _ (repCompareCell σ U z) = (repCompare σ U).app _ z :=
    fun _ => Presheaf.cellToRestrict_cellOfRestrict σ _ _
  refine ⟨fun m => Eq.trans ?_ (O.image_reversal σ _ _).symm, fun y => Eq.trans ?_ (O.image_identity σ _ _).symm⟩
  · show Presheaf.cellOfRestrict σ _ ((repCompare σ U).app _ (O.reversal _ m)) = _
    rw [O.reversal_map (repCompare σ U) m, hb m]
  · show Presheaf.cellOfRestrict σ _ ((repCompare σ U).app _ (O.identity _ y)) = _
    rw [O.identity_map (repCompare σ U) y, hb y]

/-- Images of partial conjugates: for `σ_♯O = O'`, `σ(x^{h,w}_{<j}) = σ(x)^{σ∘h,w}_{<j}` for every
`j ≤ n`, the left side formed with `O` and the right side with `O'`, where `(σ∘h)(v) = σ(h(v))`. It
replaces `lem:conjugate-natural` and `lem:conjugate-image` (a) in the proof of
`lem:vertical-compare-maps` (b), and needs no compatibility hypothesis. -/
theorem repCompareCell_conjugateUpTo (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (O : CompositionOps E.ext) {O' : CompositionOps E'.ext}
    (hO : O.image σ.map = O') (W : Presheaf Globe.category) (A : SubPresheaf W) (U : Table) {n b : Nat}
    (hnb : n ≤ b) (w : W.obj n) (x : (tableRep E.ext U).val.Cell b)
    (h : Model.MiddleCellsBelow W A (tableRep E.ext U) n) :
    ∀ (j : Nat) (hj : j ≤ n), repCompareCell σ.map U (conjugateUpTo O W A _ hnb w x h j hj)
      = conjugateUpTo O' W A _ hnb w (repCompareCell σ.map U x)
          (fun k hk v hv => repCompareCell σ.map U (h k hk v hv)) j hj := by
  -- Step 1: the image of a left or a right factor formed with `O` is the factor formed with `O'`
  -- over the same cell by the image of the middle cell.
  have hLR : ∀ {j : Nat} (hj : j < b) (u : W.obj j) (m : ¬ A.mem j u → (tableRep E.ext U).val.Cell (j + 1))
      (y : (tableRep E.ext U).val.Cell b), repCompareCell σ.map U (conjLeft O W A _ hj u m y)
        = conjLeft O' W A _ hj u (fun hu => repCompareCell σ.map U (m hu)) (repCompareCell σ.map U y) ∧
      repCompareCell σ.map U (conjRight O W A _ hj u m y)
        = conjRight O' W A _ hj u (fun hu => repCompareCell σ.map U (m hu)) (repCompareCell σ.map U y) := by
    intro j hj u m y
    cases Classical.em (A.mem j u) with
    | inl hu =>
      rw [conjLeft_of_mem _ hj u hu, conjLeft_of_mem _ hj u hu, conjRight_of_mem _ hj u hu, conjRight_of_mem _ hj u hu]
      exact ⟨rfl, rfl⟩
    | inr hu =>
      rw [conjLeft_of_not_mem _ hj u hu, conjLeft_of_not_mem _ hj u hu, conjRight_of_not_mem _ hj u hu,
        conjRight_of_not_mem _ hj u hu, ← (repCompareCell_reversal_identity σ.map O hO U j).1 (m hu)]
      exact ⟨(repCompareCell_whisker hΘ σ O hO U hj).1 _ _, (repCompareCell_whisker hΘ σ O hO U hj).2 _ _⟩
  -- Step 2: induction on `j`, one step at a time.
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [conjugateUpTo_succ, conjugateUpTo_succ, ← ih (Nat.le_of_succ_le hj), conjStep_def, conjStep_def]
    refine Eq.trans (hLR _ _ _ _).2 ?_
    rw [(hLR _ _ _ _).1]

end VerticalTable

end HomotopyHypothesis.Globular
