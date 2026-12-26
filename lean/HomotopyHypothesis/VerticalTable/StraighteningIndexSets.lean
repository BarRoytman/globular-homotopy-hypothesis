import HomotopyHypothesis.VerticalTable.Straightening

/-!
# The index sets of the proof that the straightening homotopy is compatible

This file defines the closed sets of indices `I'_m = I_m ∪ E^L_S` of a relative cylinder of a marking `S` over
which the proof of `prop:straightening` (`StraighteningCompatible.lean`) runs its induction: the cylinder cells
`belowOrPartialEndCells S m` and the set `belowOrPartialEndsIdx R m` of their indices. Here `I_m` is the set
`RelCylinder.belowIdx R m` of the indices below `m` (`RelativeCylinder/PartialEnds.lean`), and `E^L_S` is the
set of partial ends. The file proves the facts about `I'_m` that the proof uses: `I'_m` is closed
(`isClosedSet_belowOrPartialEndsIdx`), contains the partial ends (`belowOrPartialEndsIdx_of_partialEndsIdx`) and,
for `m = dim T + 1`, every index (`belowOrPartialEndsIdx_dim_succ`); the index of `θ v` for a mark `v` of
dimension `m > ℓ(S)` lies outside `I'_m` (`not_belowOrPartialEndsIdx_top`); and the source of `μ_v` lies in the
submodel on `I'_k` for a mark `v` of dimension `k` (`src_mid_mem_belowOrPartialEndsIdx`). These are Steps 1 and 2
of the blueprint proof of `lem:straightening-components`, proved for every `m` and every mark `v`. The
declarations have no blueprint node of their own. Nothing here depends on the operations: the statements hold
for every globular extension `E'` with composition operations `O` and every relative cylinder of `S`.

## Background

A relative cylinder `R` of `S` (`RelCylinder O S`, RelativeCylinder/MarkingCylinder.lean,
`def:marking-relative-cylinder`) is a complex `R.cx` with a cylinder datum `R.datum = (β, θ, μ)` for
`S`. Its cylinder cells (`CylinderCell S`, `def:marking-cylinder-cells`) are the symbols `β e`
(`.bot e`), for the cells `e` of `[T]`, and `θ v` (`.top v hv`) and `μ_v` (`.mid v hv`), for the
marks `v`; `R.datum.cellOf c` is the cell of the datum at `c` with its dimension. The index
`⌊c⌋ = R.cellIdx c` (RelativeCylinder/Ends.lean, `def:relative-cylinder-cells`) has that cell as
attached cell. For a set `J` of indices, `R.cx.pres.submodelOn J` is the submodel `R_J` on `J`
(`def:submodel-on`), and `R.cx.pres.IsClosedSet J` says that `J` is closed
(`def:closed-index-set`). The partial ends `E^L_S = R.partialEndsIdx` (RelativeCylinder/PartialEnds.lean,
`def:partial-ends`) are the indices `⌊β e⌋` and `⌊θ u⌋`, for the cells `e` of `[T]` and the lowest
marks `u`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model VerticalTable

/-- The cylinder cells of `S` whose indices form the set `I'_m`: every symbol `β e`, the symbol `θ u` of every
lowest mark `u`, and the symbols `θ v` and `μ_v` of every mark `v` of dimension less than `m`. -/
def belowOrPartialEndCells {T : Table} (S : T.Marking) (m : Nat) : CylinderCell S → Prop
  | CylinderCell.bot _ => True
  | CylinderCell.top (k := k) _ _ => k < m ∨ k = S.leastDim
  | CylinderCell.mid (k := k) _ _ => k < m

/-- The set `I'_m = {⌊c⌋ | c ∈ belowOrPartialEndCells S m}` of indices of the presentation of a relative cylinder
`R` of `S`: the union of the set `I_m` of the indices below `m` (`RelCylinder.belowIdx`) and the partial ends
`E^L_S`, as in the blueprint proof of `prop:straightening`. For `m ≤ ℓ(S)` it is the set of partial ends, and for
`m ≥ ℓ(S) + 1` it is `I_m`. -/
def belowOrPartialEndsIdx {E' : GlobularExtension} {O : CompositionOps E'} {T : Table} {S : T.Marking}
    (R : RelCylinder O S) (m : Nat) : R.cx.pres.Idx → Prop :=
  fun a => ∃ c, belowOrPartialEndCells S m c ∧ R.cellIdx c = a

/-- Let `E'` be a cellular globular extension with composition operations `O`, `S` a marking of a table `T`, and
`R` a relative cylinder of `S` over `E'` and `O`. For every `m ≥ 0`, the set `I'_m` is a closed set of indices of
the presentation of `R`. The blueprint proof of `prop:straightening` derives this from
`lem:relative-cylinder-closed`, as in Step 1 of the proof of `lem:straightening-components`. -/
theorem isClosedSet_belowOrPartialEndsIdx {E' : GlobularExtension} (hE : IsCellular E') {O : CompositionOps E'}
    {T : Table} {S : T.Marking} (R : RelCylinder O S) (m : Nat) : R.cx.pres.IsClosedSet (belowOrPartialEndsIdx R m) := by
  -- The three properties of `lem:relative-cylinder-closed`; (1): every symbol `β e` belongs to the set.
  refine R.isClosedSet_of hE (belowOrPartialEndCells S m) (fun _ _ _ => True.intro) ?_ ?_
  · -- (2): let `v` be a mark of dimension `k + 1` with `θ v` in the set. Every symbol `β c` belongs to it. A
    -- face of `v` that is a mark has dimension `k`, so `v` is not lowest (`lem:marking-least-dim` (b)); hence
    -- `k + 1 < m`, and `k < m`.
    intro k v hv hI ε
    refine ⟨fun hm => ?_, fun _ => True.intro⟩
    cases hI with
    | inl hlt => exact Or.inl (Nat.lt_trans (Nat.lt_succ_self k) hlt)
    | inr hl =>
      have hle : S.leastDim ≤ k := S.leastDim_le_of_isMark hm
      rw [← hl] at hle
      exact absurd hle (Nat.not_succ_le_self k)
  · -- (3): for a mark `v` of dimension `k < m`, the symbols `β v` and `θ v` belong to the set, and so does
    -- `μ_c` for every proper face `c` of `v` that is a mark, of dimension less than `k`.
    intro k v hv hI
    exact ⟨True.intro, Or.inl hI, fun i hi _ _ => Nat.lt_trans hi hI⟩

/-- For every relative cylinder `R` of `S` and every `m ≥ 0`, the partial ends `E^L_S` lie in `I'_m`. -/
theorem belowOrPartialEndsIdx_of_partialEndsIdx {E' : GlobularExtension} {O : CompositionOps E'} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) (m : Nat) (a : R.cx.pres.Idx) (ha : R.partialEndsIdx a) :
    belowOrPartialEndsIdx R m a := by
  refine Exists.elim ha (fun c hc => ⟨c, ?_, hc.2⟩)
  have hp : c.IsPartialEnd := hc.1
  cases c with
  | bot e => exact True.intro
  | top v hv => exact Or.inr hp.2
  | mid v hv => exact False.elim hp

/-- For every relative cylinder `R` of a marking `S` of a table `T`, every index of the presentation of `R` lies
in `I'_{dim T + 1}`, because every cell of `[T]` has dimension at most `dim T` (`lem:table-cell-dim`). -/
theorem belowOrPartialEndsIdx_dim_succ {E' : GlobularExtension} {O : CompositionOps E'} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) (a : R.cx.pres.Idx) : belowOrPartialEndsIdx R (T.dim + 1) a := by
  refine Exists.elim (R.cellIdx_bijective.right a) (fun c hc => ⟨c, ?_, hc⟩)
  cases c with
  | bot e => exact True.intro
  | top v hv => exact Or.inl (Nat.lt_succ_of_le (T.le_dim_of_cell v))
  | mid v hv => exact Nat.lt_succ_of_le (T.le_dim_of_cell v)

/-- For every relative cylinder `R` of `S` and every mark `v` of `S` of dimension `k > ℓ(S)`, the index `⌊θ v⌋`
does not lie in `I'_k`. The proof uses the injectivity of `c ↦ ⌊c⌋` (`lem:relative-cylinder-cells` (2)). -/
theorem not_belowOrPartialEndsIdx_top {E' : GlobularExtension} {O : CompositionOps E'} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) {k : Nat} (v : T.Cells k) (hv : S.IsMark v)
    (hk : S.leastDim < k) : ¬ belowOrPartialEndsIdx R k (R.cellIdx (CylinderCell.top v hv)) := by
  intro h
  refine Exists.elim h (fun c hc => ?_)
  have he : c = CylinderCell.top v hv := R.cellIdx_bijective.left hc.2
  subst he
  cases hc.1 with
  | inl hlt => exact Nat.lt_irrefl k hlt
  | inr hl =>
    rw [hl] at hk
    exact Nat.lt_irrefl _ hk

/-- Let `E'` be a globular extension with composition operations `O`, `S` a marking of a table `T`, `R` a
relative cylinder of `S` over `E'` and `O` with datum `(β, θ, μ)`, and `v` a mark of `S` of dimension `k`. Then
the source `s(μ_v)` lies in the submodel `R_{I'_k}` on `I'_k`. This is Step 2 of the blueprint proof of
`lem:straightening-components`, there for `k > ℓ(S)`. -/
theorem src_mid_mem_belowOrPartialEndsIdx {E' : GlobularExtension} {O : CompositionOps E'} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) {k : Nat} (v : T.Cells k) (hv : S.IsMark v) :
    (R.cx.pres.submodelOn (belowOrPartialEndsIdx R k)).mem _ (R.cx.model.val.src (R.datum.mid v hv)) := by
  have hs : R.cx.model.val.src (R.datum.mid v hv)
      = conjugate O T.cellSet S.cells R.cx.model v (R.datum.bot.app _ ((tableGen E' T).app k v))
          (fun k' _ v' hv' => R.datum.mid v' hv') := (R.datum.compatible v hv).1
  -- By the compatibility of the datum at `v` (`def:marking-cylinder-datum`), `s(μ_v)` is the conjugate of
  -- `β(v)` along `v` by the middle cells at the proper faces of `v` that are marks.
  rw [hs]
  -- Step 1: `β(v)` lies in the submodel.
  have hb : (R.cx.pres.submodelOn (belowOrPartialEndsIdx R k)).mem _ (R.datum.bot.app _ ((tableGen E' T).app k v)) :=
    R.mem_submodelOn_of_cellOf_eq (a := R.cellIdx (CylinderCell.bot v))
      ⟨CylinderCell.bot v, True.intro, rfl⟩ (R.cellOf_cellIdx (CylinderCell.bot v))
  -- Step 2: the middle cells `μ_c` at the proper faces `c` of `v` that are marks lie in it, since `c` has
  -- dimension less than `k`; so does the conjugate (`lem:conjugates-in-submodel`).
  refine conjugateUpTo_mem O T.cellSet S.cells
    (R.cx.pres.isClosedUnderAmalgamation_submodelOn _) (Nat.le_refl k) v hb _ ?_ k (Nat.le_refl k)
  intro i hi ε hm
  exact R.mem_submodelOn_of_cellOf_eq (a := R.cellIdx (CylinderCell.mid _ hm))
    ⟨CylinderCell.mid _ hm, hi, rfl⟩ (R.cellOf_cellIdx (CylinderCell.mid _ hm))

end HomotopyHypothesis.Globular.FillerSet
