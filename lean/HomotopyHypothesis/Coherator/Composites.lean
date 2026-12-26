import HomotopyHypothesis.Coherator.CompositionOps
import HomotopyHypothesis.Coherator.FacesAndElements

/-!
# Composites and reversals of cells for composition operations

Let `E` be a globular extension, `O` composition operations on `E` and `Y` a model of `E`. This
file defines the composites and reversals of the cells of `Y` computed with `O` (blueprint
`def:ops-composites`, in the section "Composites, reversals and identity cells",
`sec:aracoherators-composites`). For `j < b`, a `(j+1)`-cell `m` and a `b`-cell `x`, the composite
`m ∗_j x` is the restriction of the element `⟨m, x⟩` of `Y(D_{j+1} ⨿_j D_b)` along the left
whiskering operation `w^L_{j,b}` of `O`, and the composite `x ∗_j m` is the restriction of
`⟨x, m⟩ ∈ Y(D_b ⨿_j D_{j+1})` along the right whiskering operation `w^R_{j,b}`. The reversal `m⁻¹`
of a `(j+1)`-cell `m` is its restriction along the reversal operation `r_j`.

The file then proves the faces of composites in codimension one (`lem:ops-composites-faces`,
`lem:ops-composites-faces-right`), the source and target of reversals (`lem:ops-reversal-faces`
(1)) and the preservation of composites and reversals by morphisms of models
(`lem:ops-composites-natural`). The identity cells (`def:ops-identity-cells`, `lem:ops-identity-faces`) and part (2) of
`lem:ops-reversal-faces` are in `IdentityCells.lean`; the faces of composites in every dimension
are in `CompositeFaces.lean`.

The proofs use only the equations stating that each operation fills its pair, which composition
operations carry as fields.

The formalization departs from the blueprint in three places (blueprint
`rem:ops-composites-encoding`). The composites are total functions of the two cells: when the cells
are not composable, the value is the cell `x`; every statement assumes the cells composable, so this
value appears in no statement, and the defining equations under composability are the separate
lemmas `CompositionOps.whiskerL_of_comp` and `CompositionOps.whiskerR_of_comp`. Where the blueprint
statement asserts that a composite on its right side is defined (`lem:ops-composites-faces` (2),
`lem:ops-composites-faces-right` (2), `lem:ops-composites-natural` (1) and (2)), the Lean statement
omits that assertion, and its proof establishes it first. The inequality `j < b` is an argument of
the composites, and their values do not depend on its proof; `Nat.lt_succ_self j` is the proof of
`j < j + 1`, and `Nat.lt_succ_of_lt h` the proof of `j < b + 1` obtained from `h : j < b`.

The main declarations are `CompositionOps.whiskerL`, `CompositionOps.whiskerR` and
`CompositionOps.reversal`, and the lemmas that compute their faces and their images under morphisms
of models.

## Background

*Composition operations* on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`,
blueprint `def:composition-operations`) consist of left and right whiskering operations
`w^L_{j,b} : ι(D_b) → D_{j+1} ⨿_j D_b` and `w^R_{j,b} : ι(D_b) → D_b ⨿_j D_{j+1}` for `j < b`
(fields `whiskerOpL`, `whiskerOpR`), reversal operations `r_j : ι(D_{j+1}) → ι(D_{j+1})`
(`reversalOp`) and identity operations `e_j : ι(D_{j+1}) → ι(D_j)` (`identityOp`), together with
equations giving the source and the target of each. For instance `w^L_{j,j+1}` has source
`ℓ₁ ∘ ι(σ_{j,j+1})` and target `ℓ₀ ∘ ι(τ_{j,j+1})`, where `ℓ₀` and `ℓ₁` are the legs of the binary
sum; the `ε`-face of `w^L_{j,b+1}` is `ext₁(ε) ∘ w^L_{j,b}`, where `ext₁(ε)` replaces the globe at
position 1 by its `ε`-face; and `r_j` has source `ι(τ_{j,j+1})` and target `ι(σ_{j,j+1})`. No
equation relates two operations.

For a `b`-cell `x` of a presheaf on `E`, `a < b` and a label `ε ∈ {σ, τ}`, the face
`ε_{a,b}^* x` of `x` in dimension `a` is `cellFace X h ε x` (in `Coherator/FacesAndElements.lean`,
blueprint `def:iterated-face`), the restriction of `x` along `ι(ε_{a,b})`. In codimension one it is
`restrictCell ε x`, and the source and target are `s x = σ_{j,j+1}^* x` and `t x = τ_{j,j+1}^* x`.
For a `p`-cell `u` and a `q`-cell `v` of a model `Y` with `σ_{j,p}^* u = τ_{j,q}^* v`, the element
`⟨u, v⟩ ∈ Y(D_p ⨿_j D_q)` with components `u` and `v` is `pairElt Y hp hq u v h` (in the same file,
blueprint `def:pair-element`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}


open Classical in
/-- The composite `m ∗_j x` of a `(j+1)`-cell `m` after a `b`-cell `x` of a model `Y`, for `j < b`
and `s m = τ_{j,b}^* x`, computed with the composition operations `O` (blueprint
`def:ops-composites` (1)): the restriction `(w^L_{j,b})^*⟨m, x⟩` of the element `⟨m, x⟩` of
`Y(D_{j+1} ⨿_j D_b)` along the left whiskering operation of `O`. When `s m ≠ τ_{j,b}^* x` the value
is `x`, which no statement uses. -/
noncomputable def CompositionOps.whiskerL (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (m : Y.val.Cell (j + 1))
    (x : Y.val.Cell b) : Y.val.Cell b :=
  if hc : cellFace Y.val (Nat.lt_succ_self j) Globe.Face.sigma m
      = cellFace Y.val h Globe.Face.tau x then
    Y.val.restrict (O.whiskerOpL j b h) (pairElt Y (Nat.lt_succ_self j) h m x hc)
  else x

open Classical in
/-- The composite `x ∗_j m` of a `b`-cell `x` after a `(j+1)`-cell `m` of a model `Y`, for `j < b`
and `σ_{j,b}^* x = t m`, computed with the composition operations `O` (blueprint
`def:ops-composites` (2)): the restriction `(w^R_{j,b})^*⟨x, m⟩` of the element `⟨x, m⟩` of
`Y(D_b ⨿_j D_{j+1})` along the right whiskering operation of `O`. When `σ_{j,b}^* x ≠ t m` the value
is `x`, which no statement uses. -/
noncomputable def CompositionOps.whiskerR (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (x : Y.val.Cell b)
    (m : Y.val.Cell (j + 1)) : Y.val.Cell b :=
  if hc : cellFace Y.val h Globe.Face.sigma x
      = cellFace Y.val (Nat.lt_succ_self j) Globe.Face.tau m then
    Y.val.restrict (O.whiskerOpR j b h) (pairElt Y h (Nat.lt_succ_self j) x m hc)
  else x

/-- The defining equation `m ∗_j x = (w^L_{j,b})^*⟨m, x⟩` of `def:ops-composites` (1), for cells
with `s m = τ_{j,b}^* x`. -/
theorem CompositionOps.whiskerL_of_comp (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (m : Y.val.Cell (j + 1))
    (x : Y.val.Cell b)
    (hc : cellFace Y.val (Nat.lt_succ_self j) Globe.Face.sigma m
      = cellFace Y.val h Globe.Face.tau x) :
    O.whiskerL Y h m x
      = Y.val.restrict (O.whiskerOpL j b h) (pairElt Y (Nat.lt_succ_self j) h m x hc) :=
  dite_eq_left hc

/-- The defining equation `x ∗_j m = (w^R_{j,b})^*⟨x, m⟩` of `def:ops-composites` (2), for cells
with `σ_{j,b}^* x = t m`. -/
theorem CompositionOps.whiskerR_of_comp (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (x : Y.val.Cell b)
    (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val h Globe.Face.sigma x
      = cellFace Y.val (Nat.lt_succ_self j) Globe.Face.tau m) :
    O.whiskerR Y h x m
      = Y.val.restrict (O.whiskerOpR j b h) (pairElt Y h (Nat.lt_succ_self j) x m hc) :=
  dite_eq_left hc

/-- The value `x` of the total composite `m ∗_j x` at cells that are not composable, that is, with
`s m ≠ τ_{j,b}^* x` (blueprint `rem:ops-composites-encoding`). It serves the case of cells that are
not composable in `whiskerL_cellFace_above_total` (`Coherator/CompositesSubmodels.lean`). -/
theorem CompositionOps.whiskerL_of_not_comp (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b)
    (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ¬ Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    O.whiskerL Y h m x = x :=
  dite_eq_right hc

/-- The value `x` of the total composite `x ∗_j m` at cells that are not composable, that is, with
`σ_{j,b}^* x ≠ t m` (blueprint `rem:ops-composites-encoding`). It serves the case of cells that are
not composable in `whiskerR_cellFace_above_total` (`Coherator/CompositesSubmodels.lean`). -/
theorem CompositionOps.whiskerR_of_not_comp (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b)
    (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
    (hc : ¬ cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m) :
    O.whiskerR Y h x m = x :=
  dite_eq_right hc

/-- The reversal `m⁻¹ = r_j^* m` of a `(j+1)`-cell `m` of a model `Y`, computed with the composition
operations `O` (blueprint `def:ops-composites` (3)): the restriction of `m` along the reversal
operation `r_j` of `O`. -/
noncomputable def CompositionOps.reversal (O : CompositionOps E) (Y : Mod E) {j : Nat} (m : Y.val.Cell (j + 1)) : Y.val.Cell (j + 1) :=
  Y.val.restrict (O.reversalOp j) m

/-- Source of a composite of two `(j+1)`-cells (blueprint `lem:ops-composites-faces` (1)). Let `Y`
be a model of `E` and let `m` and `x` be `(j+1)`-cells of `Y` with `s m = t x`. Then
`s(m ∗_j x) = s x`. -/
theorem CompositionOps.whiskerL_src_base (O : CompositionOps E) (Y : Mod E) {j : Nat} (m x : Y.val.Cell (j + 1))
    (hc : Y.val.src m = Y.val.tgt x) :
    Y.val.src (O.whiskerL Y (Nat.lt_succ_self j) m x) = Y.val.src x := by
  calc Y.val.src (O.whiskerL Y (Nat.lt_succ_self j) m x)
      = Y.val.restrict (E.src (O.whiskerOpL j (j + 1) (Nat.lt_succ_self j)))
          (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) m x hc) :=
        Eq.trans (congrArg (fun t => Y.val.src t)
            (O.whiskerL_of_comp Y (Nat.lt_succ_self j) m x hc))
          (Y.val.restrict_comp _ _ _).symm
    _ = Y.val.src x :=
        Eq.trans (congrArg (fun f => Y.val.restrict f
            (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) m x hc))
            (O.whiskerOpL_src_base j))
          (Eq.trans (Y.val.restrict_comp _ _ _) (congrArg (fun t => Y.val.src t)
            (pairElt_leg1 Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) m x hc)))

/-- Target of a composite of two `(j+1)`-cells (blueprint `lem:ops-composites-faces` (1)). Let `Y`
be a model of `E` and let `m` and `x` be `(j+1)`-cells of `Y` with `s m = t x`. Then
`t(m ∗_j x) = t m`. -/
theorem CompositionOps.whiskerL_tgt_base (O : CompositionOps E) (Y : Mod E) {j : Nat} (m x : Y.val.Cell (j + 1))
    (hc : Y.val.src m = Y.val.tgt x) :
    Y.val.tgt (O.whiskerL Y (Nat.lt_succ_self j) m x) = Y.val.tgt m := by
  calc Y.val.tgt (O.whiskerL Y (Nat.lt_succ_self j) m x)
      = Y.val.restrict (E.tgt (O.whiskerOpL j (j + 1) (Nat.lt_succ_self j)))
          (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) m x hc) :=
        Eq.trans (congrArg (fun t => Y.val.tgt t)
            (O.whiskerL_of_comp Y (Nat.lt_succ_self j) m x hc))
          (Y.val.restrict_comp _ _ _).symm
    _ = Y.val.tgt m :=
        Eq.trans (congrArg (fun f => Y.val.restrict f
            (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) m x hc))
            (O.whiskerOpL_tgt_base j))
          (Eq.trans (Y.val.restrict_comp _ _ _) (congrArg (fun t => Y.val.tgt t)
            (pairElt_leg0 Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) m x hc)))

/-- Faces of a composite `m ∗_j x` in codimension one (blueprint `lem:ops-composites-faces` (2)).
Let `Y` be a model of `E`, `j < b`, `ε ∈ {σ, τ}` a label, `m` a `(j+1)`-cell and `x` a `(b+1)`-cell
of `Y` with `s m = τ_{j,b+1}^* x`. Then `ε_{b,b+1}^*(m ∗_j x) = m ∗_j ε_{b,b+1}^* x`. The blueprint
statement also asserts `s m = τ_{j,b}^*(ε_{b,b+1}^* x)`, so that the composite on the right is
defined; here it is the first step of the proof. -/
theorem CompositionOps.whiskerL_restrictCell_succ (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (e : Globe.Face)
    (m : Y.val.Cell (j + 1)) (x : Y.val.Cell (b + 1))
    (hc : Y.val.src m = cellFace Y.val (Nat.lt_succ_of_lt h) Globe.Face.tau x) :
    Y.val.restrictCell e (O.whiskerL Y (Nat.lt_succ_of_lt h) m x)
      = O.whiskerL Y h m (Y.val.restrictCell e x) := by
  -- The composite on the right is defined: `τ_{j,b}^*(ε_{b,b+1}^* x) = τ_{j,b+1}^* x = s m`.
  have hc' : cellFace Y.val (Nat.lt_succ_self j) Globe.Face.sigma m
      = cellFace Y.val h Globe.Face.tau (Y.val.restrictCell e x) :=
    Eq.trans hc (cellFace_cellFace Y.val h (Nat.lt_succ_self b) Globe.Face.tau e x).symm
  -- The `ε`-face of `w^L_{j,b+1}` is `ext₁(ε) ∘ w^L_{j,b}`, by the equations of `O`.
  have hop : E.restrict (O.whiskerOpL j (b + 1) (Nat.lt_succ_of_lt h)) e
      = E.cat.comp (pairExt1 E (j + 1) j b (Nat.lt_succ_self j) h e) (O.whiskerOpL j b h) := by
    cases e with
    | sigma => exact O.whiskerOpL_src_succ j b h
    | tau => exact O.whiskerOpL_tgt_succ j b h
  calc Y.val.restrictCell e (O.whiskerL Y (Nat.lt_succ_of_lt h) m x)
      = Y.val.restrict (E.restrict (O.whiskerOpL j (b + 1) (Nat.lt_succ_of_lt h)) e)
          (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_of_lt h) m x hc) :=
        Eq.trans (congrArg (Y.val.restrictCell e)
            (O.whiskerL_of_comp Y (Nat.lt_succ_of_lt h) m x hc))
          (Y.val.restrict_comp _ _ _).symm
    _ = Y.val.restrict (O.whiskerOpL j b h)
          (Y.val.restrict (pairExt1 E (j + 1) j b (Nat.lt_succ_self j) h e)
            (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_of_lt h) m x hc)) :=
        Eq.trans (congrArg (fun f => Y.val.restrict f
            (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_of_lt h) m x hc)) hop)
          (Y.val.restrict_comp _ _ _)
    _ = Y.val.restrict (O.whiskerOpL j b h)
          (pairElt Y (Nat.lt_succ_self j) h m (Y.val.restrictCell e x) hc') :=
        congrArg (Y.val.restrict (O.whiskerOpL j b h))
          (pairElt_restrict_ext1 Y (Nat.lt_succ_self j) h e m x hc)
    _ = O.whiskerL Y h m (Y.val.restrictCell e x) :=
        (O.whiskerL_of_comp Y h m (Y.val.restrictCell e x) hc').symm

/-- Source of a composite of two `(j+1)`-cells (blueprint `lem:ops-composites-faces-right` (1)). Let
`Y` be a model of `E` and let `x` and `m` be `(j+1)`-cells of `Y` with `s x = t m`. Then
`s(x ∗_j m) = s m`. -/
theorem CompositionOps.whiskerR_src_base (O : CompositionOps E) (Y : Mod E) {j : Nat} (x m : Y.val.Cell (j + 1))
    (hc : Y.val.src x = Y.val.tgt m) :
    Y.val.src (O.whiskerR Y (Nat.lt_succ_self j) x m) = Y.val.src m := by
  calc Y.val.src (O.whiskerR Y (Nat.lt_succ_self j) x m)
      = Y.val.restrict (E.src (O.whiskerOpR j (j + 1) (Nat.lt_succ_self j)))
          (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) x m hc) :=
        Eq.trans (congrArg (fun t => Y.val.src t)
            (O.whiskerR_of_comp Y (Nat.lt_succ_self j) x m hc))
          (Y.val.restrict_comp _ _ _).symm
    _ = Y.val.src m :=
        Eq.trans (congrArg (fun f => Y.val.restrict f
            (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) x m hc))
            (O.whiskerOpR_src_base j))
          (Eq.trans (Y.val.restrict_comp _ _ _) (congrArg (fun t => Y.val.src t)
            (pairElt_leg1 Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) x m hc)))

/-- Target of a composite of two `(j+1)`-cells (blueprint `lem:ops-composites-faces-right` (1)). Let
`Y` be a model of `E` and let `x` and `m` be `(j+1)`-cells of `Y` with `s x = t m`. Then
`t(x ∗_j m) = t x`. -/
theorem CompositionOps.whiskerR_tgt_base (O : CompositionOps E) (Y : Mod E) {j : Nat} (x m : Y.val.Cell (j + 1))
    (hc : Y.val.src x = Y.val.tgt m) :
    Y.val.tgt (O.whiskerR Y (Nat.lt_succ_self j) x m) = Y.val.tgt x := by
  calc Y.val.tgt (O.whiskerR Y (Nat.lt_succ_self j) x m)
      = Y.val.restrict (E.tgt (O.whiskerOpR j (j + 1) (Nat.lt_succ_self j)))
          (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) x m hc) :=
        Eq.trans (congrArg (fun t => Y.val.tgt t)
            (O.whiskerR_of_comp Y (Nat.lt_succ_self j) x m hc))
          (Y.val.restrict_comp _ _ _).symm
    _ = Y.val.tgt x :=
        Eq.trans (congrArg (fun f => Y.val.restrict f
            (pairElt Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) x m hc))
            (O.whiskerOpR_tgt_base j))
          (Eq.trans (Y.val.restrict_comp _ _ _) (congrArg (fun t => Y.val.tgt t)
            (pairElt_leg0 Y (Nat.lt_succ_self j) (Nat.lt_succ_self j) x m hc)))

/-- Faces of a composite `x ∗_j m` in codimension one (blueprint `lem:ops-composites-faces-right`
(2)). Let `Y` be a model of `E`, `j < b`, `ε ∈ {σ, τ}` a label, `x` a `(b+1)`-cell and `m` a
`(j+1)`-cell of `Y` with `σ_{j,b+1}^* x = t m`. Then `ε_{b,b+1}^*(x ∗_j m) = (ε_{b,b+1}^* x) ∗_j m`.
The blueprint statement also asserts `σ_{j,b}^*(ε_{b,b+1}^* x) = t m`, so that the composite on the
right is defined; here it is the first step of the proof. -/
theorem CompositionOps.whiskerR_restrictCell_succ (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (e : Globe.Face)
    (x : Y.val.Cell (b + 1)) (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val (Nat.lt_succ_of_lt h) Globe.Face.sigma x = Y.val.tgt m) :
    Y.val.restrictCell e (O.whiskerR Y (Nat.lt_succ_of_lt h) x m)
      = O.whiskerR Y h (Y.val.restrictCell e x) m := by
  -- The composite on the right is defined: `σ_{j,b}^*(ε_{b,b+1}^* x) = σ_{j,b+1}^* x = t m`.
  have hc' : cellFace Y.val h Globe.Face.sigma (Y.val.restrictCell e x)
      = cellFace Y.val (Nat.lt_succ_self j) Globe.Face.tau m :=
    Eq.trans (cellFace_cellFace Y.val h (Nat.lt_succ_self b) Globe.Face.sigma e x) hc
  -- The `ε`-face of `w^R_{j,b+1}` is `ext₀(ε) ∘ w^R_{j,b}`, by the equations of `O`.
  have hop : E.restrict (O.whiskerOpR j (b + 1) (Nat.lt_succ_of_lt h)) e
      = E.cat.comp (pairExt0 E b j (j + 1) h (Nat.lt_succ_self j) e) (O.whiskerOpR j b h) := by
    cases e with
    | sigma => exact O.whiskerOpR_src_succ j b h
    | tau => exact O.whiskerOpR_tgt_succ j b h
  calc Y.val.restrictCell e (O.whiskerR Y (Nat.lt_succ_of_lt h) x m)
      = Y.val.restrict (E.restrict (O.whiskerOpR j (b + 1) (Nat.lt_succ_of_lt h)) e)
          (pairElt Y (Nat.lt_succ_of_lt h) (Nat.lt_succ_self j) x m hc) :=
        Eq.trans (congrArg (Y.val.restrictCell e)
            (O.whiskerR_of_comp Y (Nat.lt_succ_of_lt h) x m hc))
          (Y.val.restrict_comp _ _ _).symm
    _ = Y.val.restrict (O.whiskerOpR j b h)
          (Y.val.restrict (pairExt0 E b j (j + 1) h (Nat.lt_succ_self j) e)
            (pairElt Y (Nat.lt_succ_of_lt h) (Nat.lt_succ_self j) x m hc)) :=
        Eq.trans (congrArg (fun f => Y.val.restrict f
            (pairElt Y (Nat.lt_succ_of_lt h) (Nat.lt_succ_self j) x m hc)) hop)
          (Y.val.restrict_comp _ _ _)
    _ = Y.val.restrict (O.whiskerOpR j b h)
          (pairElt Y h (Nat.lt_succ_self j) (Y.val.restrictCell e x) m hc') :=
        congrArg (Y.val.restrict (O.whiskerOpR j b h))
          (pairElt_restrict_ext0 Y h (Nat.lt_succ_self j) e x m hc)
    _ = O.whiskerR Y h (Y.val.restrictCell e x) m :=
        (O.whiskerR_of_comp Y h (Y.val.restrictCell e x) m hc').symm

/-- Source of a reversal (blueprint `lem:ops-reversal-faces` (1)). For a `(j+1)`-cell `m` of a model
`Y` of `E`, `s(m⁻¹) = t m`. -/
theorem CompositionOps.reversal_src (O : CompositionOps E) (Y : Mod E) {j : Nat} (m : Y.val.Cell (j + 1)) :
    Y.val.src (O.reversal Y m) = Y.val.tgt m :=
  Eq.trans (Y.val.restrict_comp (O.reversalOp j) (E.globeFace j Globe.Face.sigma) m).symm
    (congrArg (fun f => Y.val.restrict f m) (O.reversalOp_src j))

/-- Target of a reversal (blueprint `lem:ops-reversal-faces` (1)). For a `(j+1)`-cell `m` of a model
`Y` of `E`, `t(m⁻¹) = s m`. -/
theorem CompositionOps.reversal_tgt (O : CompositionOps E) (Y : Mod E) {j : Nat} (m : Y.val.Cell (j + 1)) :
    Y.val.tgt (O.reversal Y m) = Y.val.src m :=
  Eq.trans (Y.val.restrict_comp (O.reversalOp j) (E.globeFace j Globe.Face.tau) m).symm
    (congrArg (fun f => Y.val.restrict f m) (O.reversalOp_tgt j))

/-- Morphisms of models preserve composites `m ∗_j x` (blueprint `lem:ops-composites-natural` (1)).
Let `g : Y → Y'` be a morphism of models of `E`, `j < b`, `m` a `(j+1)`-cell and `x` a `b`-cell of
`Y` with `s m = τ_{j,b}^* x`. Then `g(m ∗_j x) = g(m) ∗_j g(x)`, the right side computed in `Y'`.
Here `g.app _ x` is the value `g(x)`. The blueprint statement also asserts
`s(g(m)) = τ_{j,b}^*(g(x))`, so that the composite on the right is defined; here it is the first
step of the proof. -/
theorem CompositionOps.whiskerL_map {Y Y' : Mod E} (O : CompositionOps E) (g : (modelCat E).Hom Y Y') {j b : Nat} (h : j < b)
    (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    g.app _ (O.whiskerL Y h m x) = O.whiskerL Y' h (g.app _ m) (g.app _ x) := by
  -- The composite of the images is defined, since `g` commutes with faces.
  have hc' : cellFace Y'.val (Nat.lt_succ_self j) Globe.Face.sigma (g.app _ m)
      = cellFace Y'.val h Globe.Face.tau (g.app _ x) :=
    Eq.trans (cellFace_map g (Nat.lt_succ_self j) Globe.Face.sigma m).symm
      (Eq.trans (congrArg (g.app _) hc) (cellFace_map g h Globe.Face.tau x))
  calc g.app _ (O.whiskerL Y h m x)
      = Y'.val.restrict (O.whiskerOpL j b h)
          (g.app _ (pairElt Y (Nat.lt_succ_self j) h m x hc)) :=
        Eq.trans (congrArg (g.app _) (O.whiskerL_of_comp Y h m x hc)) (g.naturality _ _)
    _ = Y'.val.restrict (O.whiskerOpL j b h)
          (pairElt Y' (Nat.lt_succ_self j) h (g.app _ m) (g.app _ x) hc') :=
        congrArg (Y'.val.restrict (O.whiskerOpL j b h))
          (pairElt_map g (Nat.lt_succ_self j) h m x hc)
    _ = O.whiskerL Y' h (g.app _ m) (g.app _ x) :=
        (O.whiskerL_of_comp Y' h (g.app _ m) (g.app _ x) hc').symm

/-- Morphisms of models preserve composites `x ∗_j m` (blueprint `lem:ops-composites-natural` (2)).
Let `g : Y → Y'` be a morphism of models of `E`, `j < b`, `x` a `b`-cell and `m` a `(j+1)`-cell of
`Y` with `σ_{j,b}^* x = t m`. Then `g(x ∗_j m) = g(x) ∗_j g(m)`, the right side computed in `Y'`.
The blueprint statement also asserts `σ_{j,b}^*(g(x)) = t(g(m))`, so that the composite on the right
is defined; here it is the first step of the proof. -/
theorem CompositionOps.whiskerR_map {Y Y' : Mod E} (O : CompositionOps E) (g : (modelCat E).Hom Y Y') {j b : Nat} (h : j < b)
    (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m) :
    g.app _ (O.whiskerR Y h x m) = O.whiskerR Y' h (g.app _ x) (g.app _ m) := by
  -- The composite of the images is defined, since `g` commutes with faces.
  have hc' : cellFace Y'.val h Globe.Face.sigma (g.app _ x)
      = cellFace Y'.val (Nat.lt_succ_self j) Globe.Face.tau (g.app _ m) :=
    Eq.trans (cellFace_map g h Globe.Face.sigma x).symm
      (Eq.trans (congrArg (g.app _) hc) (cellFace_map g (Nat.lt_succ_self j) Globe.Face.tau m))
  calc g.app _ (O.whiskerR Y h x m)
      = Y'.val.restrict (O.whiskerOpR j b h)
          (g.app _ (pairElt Y h (Nat.lt_succ_self j) x m hc)) :=
        Eq.trans (congrArg (g.app _) (O.whiskerR_of_comp Y h x m hc)) (g.naturality _ _)
    _ = Y'.val.restrict (O.whiskerOpR j b h)
          (pairElt Y' h (Nat.lt_succ_self j) (g.app _ x) (g.app _ m) hc') :=
        congrArg (Y'.val.restrict (O.whiskerOpR j b h))
          (pairElt_map g h (Nat.lt_succ_self j) x m hc)
    _ = O.whiskerR Y' h (g.app _ x) (g.app _ m) :=
        (O.whiskerR_of_comp Y' h (g.app _ x) (g.app _ m) hc').symm

/-- Morphisms of models preserve reversals (blueprint `lem:ops-composites-natural` (3)). For a
morphism of models `g : Y → Y'` of `E` and a `(j+1)`-cell `m` of `Y`, `g(m⁻¹) = g(m)⁻¹`. -/
theorem CompositionOps.reversal_map {Y Y' : Mod E} (O : CompositionOps E) (g : (modelCat E).Hom Y Y') {j : Nat}
    (m : Y.val.Cell (j + 1)) : g.app _ (O.reversal Y m) = O.reversal Y' (g.app _ m) :=
  g.naturality _ m


end HomotopyHypothesis.Globular
