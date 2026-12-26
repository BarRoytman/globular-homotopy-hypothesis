import HomotopyHypothesis.Coherator.CompositeFaces
import HomotopyHypothesis.Coherator.IdentityCells
import HomotopyHypothesis.Models.LongLegs

/-!
# Total composites: faces above the composition dimension, and membership in submodels

Let `E` be a globular extension, `O` composition operations on `E` and `Y` a model of `E`. In the
formalization the composites `m ∗_j x` and `x ∗_j m` of `O` are total functions, with the value `x`
when the two cells are not composable (`rem:ops-composites-encoding`). This file proves two facts
about them that hold whether or not the cells are composable.

First, for `j < a < b` and a label `ε`, the face `ε_{a,b}^*` of `m ∗_j x` is `m ∗_j ε_{a,b}^* x`, and
the face of `x ∗_j m` is `(ε_{a,b}^* x) ∗_j m` (`CompositionOps.whiskerL_cellFace_above_total`,
`CompositionOps.whiskerR_cellFace_above_total`). For composable cells these are
`lem:ops-composites-all-faces` (1) and `lem:ops-composites-all-faces-right` (1); for cells that are
not composable both sides are `ε_{a,b}^* x`. They have no blueprint node of their own: they are
case (2) of the proof of `lem:conjugate-step-faces-above` in the chapter "Relative cylinders".

Second, a submodel `P` of `Y` contains the composites of two of its cells
(`lem:composites-in-submodel`: `CompositionOps.whiskerL_mem`, `CompositionOps.whiskerR_mem`), and
every sub-presheaf of `Y` contains the reversals and the identity cells of its cells
(`lem:reversals-in-sub-presheaf`: `CompositionOps.reversal_mem`, `CompositionOps.identity_mem`).
Since the composites are total, `whiskerL_mem` and `whiskerR_mem` have no composability hypothesis:
their proofs split on composability, and when the cells are not composable the value `x` lies in
`P` by hypothesis (`rem:composites-in-submodel-encoding`).

## Background

For `a < b`, a label `ε` (`Globe.Face.sigma` for `σ`, `Globe.Face.tau` for `τ`) and a `b`-cell `x`
of `Y`, `cellFace Y.val h ε x` (in `Coherator/FacesAndElements.lean`, `def:iterated-face`) is the
face `ε_{a,b}^* x`; `s_a(x) = σ_{a,b}^* x` and `t_a(x) = τ_{a,b}^* x`, and `Y.val.src m`,
`Y.val.tgt m` are the source and the target of a cell `m`. For `j < b`, a `(j+1)`-cell `m` and a
`b`-cell `x` of `Y`, the composite `m ∗_j x` (`CompositionOps.whiskerL`, in
`Coherator/Composites.lean`, `def:ops-composites`) is the restriction along the whiskering operation
`w^L_{j,b}` of the element `⟨m, x⟩` of `Y(D_{j+1} ⨿_j D_b)` with components `m` and `x`; it is
defined when `s(m) = t_j(x)`. The composite `x ∗_j m` (`CompositionOps.whiskerR`) is the
restriction of `⟨x, m⟩ ∈ Y(D_b ⨿_j D_{j+1})` along `w^R_{j,b}`, defined when `s_j(x) = t(m)`. The
reversal `m⁻¹` (`CompositionOps.reversal`) is the restriction of `m` along the reversal operation
`r_j`, and the identity cell `1_y` of a `j`-cell `y` (`CompositionOps.identity`, in
`Coherator/IdentityCells.lean`, `def:ops-identity-cells`) is the restriction of `y` along the
identity operation `e_j`.

A sub-presheaf `P` of `Y` (`SubPresheaf`, in `Prerequisites/SubPresheaf.lean`, `def:sub-presheaf`)
is a family of subsets of the sets `Y(a)` closed under restriction; `P.mem a y` says that `y ∈ Y(a)`
lies in `P`. The sub-presheaf `P` is closed under amalgamation in `Y`
(`IsClosedUnderAmalgamation Y.val P`, in `Models/Submodel.lean`, `def:submodel`) if, for every table
`T`, every colimit cocone `c` under `ι ∘ Δ_T` with vertex `Z` and every `z ∈ Y(Z)`, the element `z`
lies in `P` as soon as its restrictions along all the legs of `c` do. A submodel of `Y` is a
sub-presheaf of `Y` closed under amalgamation in `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}

/-! ### Faces of total composites -/

/-- The faces above dimension `j` of a composite `m ∗_j x`, for total composites and with no
composability hypothesis: for `j < a < b` and a label `ε`, `ε_{a,b}^*(m ∗_j x) = m ∗_j ε_{a,b}^* x`.
It is the left-factor case of the proof of `lem:conjugate-step-faces-above`. -/
theorem CompositionOps.whiskerL_cellFace_above_total
    (O : CompositionOps E) (Y : Mod E) {j a b : Nat} (hja : j < a) (hab : a < b)
    (e : Globe.Face) (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    cellFace Y.val hab e (O.whiskerL Y (Nat.lt_trans hja hab) m x)
      = O.whiskerL Y hja m (cellFace Y.val hab e x) := by
  -- `t_j(ε_{a,b}^* x) = t_j(x)` (`lem:iterated-face-face` (1)), so `m` is composable with `x`
  -- exactly when it is composable with `ε_{a,b}^* x`. If it is, this is
  -- `lem:ops-composites-all-faces` (1); if not, both sides are `ε_{a,b}^* x`.
  have hface : cellFace Y.val hja Globe.Face.tau (cellFace Y.val hab e x)
      = cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.tau x :=
    cellFace_cellFace Y.val hja hab Globe.Face.tau e x
  by_cases hc : Y.val.src m = cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.tau x
  · exact O.whiskerL_cellFace_above Y hja hab e m x hc
  · have hc' : ¬ Y.val.src m = cellFace Y.val hja Globe.Face.tau (cellFace Y.val hab e x) :=
      fun h' => hc (Eq.trans h' hface)
    rw [O.whiskerL_of_not_comp Y (Nat.lt_trans hja hab) m x hc,
      O.whiskerL_of_not_comp Y hja m (cellFace Y.val hab e x) hc']

/-- The faces above dimension `j` of a composite `x ∗_j m`, for total composites and with no
composability hypothesis: for `j < a < b` and a label `ε`,
`ε_{a,b}^*(x ∗_j m) = (ε_{a,b}^* x) ∗_j m`. It is the right-factor case of the proof of
`lem:conjugate-step-faces-above`. -/
theorem CompositionOps.whiskerR_cellFace_above_total
    (O : CompositionOps E) (Y : Mod E) {j a b : Nat} (hja : j < a) (hab : a < b)
    (e : Globe.Face) (x : Y.val.Cell b) (m : Y.val.Cell (j + 1)) :
    cellFace Y.val hab e (O.whiskerR Y (Nat.lt_trans hja hab) x m)
      = O.whiskerR Y hja (cellFace Y.val hab e x) m := by
  -- `s_j(ε_{a,b}^* x) = s_j(x)` (`lem:iterated-face-face` (1)), so `x` is composable with `m`
  -- exactly when `ε_{a,b}^* x` is. If it is, this is `lem:ops-composites-all-faces-right` (1);
  -- if not, both sides are `ε_{a,b}^* x`.
  have hface : cellFace Y.val hja Globe.Face.sigma (cellFace Y.val hab e x)
      = cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.sigma x :=
    cellFace_cellFace Y.val hja hab Globe.Face.sigma e x
  by_cases hc : cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.sigma x = Y.val.tgt m
  · exact O.whiskerR_cellFace_above Y hja hab e x m hc
  · have hc' : ¬ cellFace Y.val hja Globe.Face.sigma (cellFace Y.val hab e x) = Y.val.tgt m :=
      fun h' => hc (Eq.trans hface.symm h')
    rw [O.whiskerR_of_not_comp Y (Nat.lt_trans hja hab) x m hc,
      O.whiskerR_of_not_comp Y hja (cellFace Y.val hab e x) m hc']

/-! ### Composites, reversals and identity cells of cells of a submodel -/

/-- Composites of cells of a submodel, first form (blueprint `lem:composites-in-submodel` (1)). Let
`O` be composition operations on `E`, `Y` a model of `E` and `P` a submodel of `Y`. Let `j < b`,
and let `m` be a `(j+1)`-cell and `x` a `b`-cell of `Y` that lie in `P`. Then the composite
`m ∗_j x` lies in `P`. The blueprint assumes `s(m) = t_j(x)`; the Lean statement does not, since
otherwise the composite has the value `x` (`rem:composites-in-submodel-encoding`). -/
theorem CompositionOps.whiskerL_mem (O : CompositionOps E)
    {Y : Mod E} {P : SubPresheaf Y.val} (hP : IsClosedUnderAmalgamation Y.val P) {j b : Nat}
    (h : j < b) {m : Y.val.Cell (j + 1)} {x : Y.val.Cell b} (hm : P.mem _ m) (hx : P.mem _ x) :
    P.mem _ (O.whiskerL Y h m x) := by
  by_cases hc : cellFace Y.val (Nat.lt_succ_self j) Globe.Face.sigma m
      = cellFace Y.val h Globe.Face.tau x
  · -- Composable cells: `m ∗_j x` is a restriction of `⟨m, x⟩`, which lies in `P` because the
    -- chosen cocone of the pair table is a colimit (`lem:chosen-cocone-colimit`) and the
    -- restrictions of `⟨m, x⟩` along its two long legs are `m` and `x`
    -- (`lem:pair-element-components`, `lem:amalgamation-closed-long`).
    rw [O.whiskerL_of_comp Y h m x hc]
    refine P.restrict_mem _ ?_
    refine hP.mem_of_long (chosenCocone_isColimit E (Table.pair (j + 1) j b (Nat.lt_succ_self j) h))
      _ (fun i => ?_)
    match i with
    | ⟨0, _⟩ => exact Eq.mpr (congrArg (fun t => P.mem _ t)
        (pairElt_leg0 Y (Nat.lt_succ_self j) h m x hc)) hm
    | ⟨1, _⟩ => exact Eq.mpr (congrArg (fun t => P.mem _ t)
        (pairElt_leg1 Y (Nat.lt_succ_self j) h m x hc)) hx
    -- The pair table has width one, so it has no further long vertex.
    | ⟨k + 2, hk⟩ =>
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero k)
  · -- Cells that are not composable: the value is `x`.
    exact Eq.mpr (congrArg (fun t => P.mem _ t) (dite_eq_right hc)) hx

/-- Composites of cells of a submodel, second form (blueprint `lem:composites-in-submodel` (2)).
Let `O` be composition operations on `E`, `Y` a model of `E` and `P` a submodel of `Y`. Let `j < b`,
and let `x` be a `b`-cell and `m` a `(j+1)`-cell of `Y` that lie in `P`. Then the composite
`x ∗_j m` lies in `P`. The blueprint assumes `s_j(x) = t(m)`; the Lean statement does not, since
otherwise the composite has the value `x` (`rem:composites-in-submodel-encoding`). -/
theorem CompositionOps.whiskerR_mem (O : CompositionOps E)
    {Y : Mod E} {P : SubPresheaf Y.val} (hP : IsClosedUnderAmalgamation Y.val P) {j b : Nat}
    (h : j < b) {x : Y.val.Cell b} {m : Y.val.Cell (j + 1)} (hx : P.mem _ x) (hm : P.mem _ m) :
    P.mem _ (O.whiskerR Y h x m) := by
  by_cases hc : cellFace Y.val h Globe.Face.sigma x
      = cellFace Y.val (Nat.lt_succ_self j) Globe.Face.tau m
  · -- Composable cells: the argument of `whiskerL_mem`, for the element `⟨x, m⟩`.
    rw [O.whiskerR_of_comp Y h x m hc]
    refine P.restrict_mem _ ?_
    refine hP.mem_of_long (chosenCocone_isColimit E (Table.pair b j (j + 1) h (Nat.lt_succ_self j)))
      _ (fun i => ?_)
    match i with
    | ⟨0, _⟩ => exact Eq.mpr (congrArg (fun t => P.mem _ t)
        (pairElt_leg0 Y h (Nat.lt_succ_self j) x m hc)) hx
    | ⟨1, _⟩ => exact Eq.mpr (congrArg (fun t => P.mem _ t)
        (pairElt_leg1 Y h (Nat.lt_succ_self j) x m hc)) hm
    | ⟨k + 2, hk⟩ =>
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero k)
  · -- Cells that are not composable: the value is `x`.
    exact Eq.mpr (congrArg (fun t => P.mem _ t) (dite_eq_right hc)) hx

/-- Reversals of cells of a sub-presheaf (blueprint `lem:reversals-in-sub-presheaf` (1)). Let `O`
be composition operations on `E`, `Y` a model of `E`, `P` a sub-presheaf of `Y` and `m` a
`(j+1)`-cell of `Y` that lies in `P`. Then the reversal `m⁻¹` lies in `P`. The sub-presheaf `P`
need not be closed under amalgamation. -/
theorem CompositionOps.reversal_mem (O : CompositionOps E)
    {Y : Mod E} {P : SubPresheaf Y.val} {j : Nat} {m : Y.val.Cell (j + 1)} (hm : P.mem _ m) :
    P.mem _ (O.reversal Y m) :=
  P.restrict_mem _ hm

/-- Identity cells of cells of a sub-presheaf (blueprint `lem:reversals-in-sub-presheaf` (2)). Let
`O` be composition operations on `E`, `Y` a model of `E`, `P` a sub-presheaf of `Y` and `y` a
`j`-cell of `Y` that lies in `P`. Then the identity cell `1_y` lies in `P`. -/
theorem CompositionOps.identity_mem (O : CompositionOps E)
    {Y : Mod E} {P : SubPresheaf Y.val} {j : Nat} {y : Y.val.Cell j} (hy : P.mem _ y) :
    P.mem _ (O.identity Y y) :=
  P.restrict_mem _ hy

end HomotopyHypothesis.Globular
