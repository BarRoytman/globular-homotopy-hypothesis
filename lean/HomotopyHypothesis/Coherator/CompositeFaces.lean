import HomotopyHypothesis.Coherator.Composites

/-!
# Faces of composites in every dimension

Let `E` be a globular extension, `O` composition operations on `E`, `Y` a model of `E`, `j < b`
natural numbers and `ε ∈ {σ, τ}` a label. This file computes the faces `ε_{a,b}^*`, in every
dimension `a < b`, of the composites `m ∗_j x` and `x ∗_j m` of a `(j+1)`-cell `m` and a `b`-cell
`x` of `Y`, computed with `O`. Above dimension `j` the face of a composite is a composite with the
face of `x`; below dimension `j` it is the face of `x`. The eight theorems of the file are all
named in the blueprint section `sec:aracoherators-composites`: those for `m ∗_j x` are
`CompositionOps.whiskerL_cellFace_above`, `_src`, `_tgt` (`lem:ops-composites-all-faces`) and
`_below` (`cor:ops-composites-faces-below`, part (1)), and those for `x ∗_j m` are the same with
`whiskerR` (`lem:ops-composites-all-faces-right` and part (2) of the corollary).

The proofs follow the blueprint. The faces above and in dimension `j` are proved by induction on
`b`, for all `x`, from the faces in codimension one (`lem:ops-composites-faces` and
`lem:ops-composites-faces-right`) and from `lem:iterated-face-face` (1) (`cellFace_cellFace`); the
faces below dimension `j` factor through a face in dimension `j`. In part (1) of each lemma
the blueprint also asserts that the composite on the right side is formed from composable cells;
the Lean statements omit that clause, since composites are total (`rem:ops-composites-encoding`).

## Background

*Composition operations* `O` on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`)
consist of, for all `j < b`, a left whiskering operation `w^L_{j,b}`, a `b`-cell of `E` at the
binary globular sum `D_{j+1} ⨿_j D_b`, and a right whiskering operation `w^R_{j,b}`, a `b`-cell at
`D_b ⨿_j D_{j+1}`, together with reversal and identity operations and equations prescribing the
source and the target of each operation. The composite `m ∗_j x` (`CompositionOps.whiskerL`, in
`Coherator/Composites.lean`) is the restriction along `w^L_{j,b}` of the element `⟨m, x⟩`
of `Y(D_{j+1} ⨿_j D_b)` named by `m` and `x`, defined when `s(m) = τ_{j,b}^* x`; `x ∗_j m`
(`CompositionOps.whiskerR`) is the restriction of `⟨x, m⟩` along `w^R_{j,b}`, defined when
`σ_{j,b}^* x = t(m)` (`def:ops-composites`). In the formalization both take the value `x` on cells
that are not composable, a value no statement of this file reaches. For `h : a < b` and a label
`ε` (`Globe.Face.sigma` or `Globe.Face.tau`), `cellFace X h ε x` (in `Coherator/FacesAndElements.lean`)
is the face `ε_{a,b}^* x` of a `b`-cell `x` of a presheaf `X`, its restriction along `ι(ε_{a,b})`
(`def:iterated-face`). Here `Y.val` is the underlying presheaf of `Y` and `Y.val.Cell b` the set
`Y(ι(D_b))` of its `b`-cells.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}


/-- Faces of a composite `m ∗_j x` above dimension `j` (blueprint `lem:ops-composites-all-faces`,
part (1)). Let `O` be composition operations on a globular extension `E`, `Y` a model of `E`,
`j < a < b` natural numbers, `ε ∈ {σ, τ}` a label, and `m` a `(j+1)`-cell and `x` a `b`-cell of
`Y` with `s(m) = τ_{j,b}^* x`. Then `ε_{a,b}^* (m ∗_j x) = m ∗_j (ε_{a,b}^* x)`, the composites
computed with `O`. The blueprint's clause `s(m) = τ_{j,a}^* (ε_{a,b}^* x)` is omitted here. -/
theorem CompositionOps.whiskerL_cellFace_above (O : CompositionOps E) (Y : Mod E) {j a b : Nat} (hja : j < a) (hab : a < b)
    (e : Globe.Face) (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : Y.val.src m = cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.tau x) :
    cellFace Y.val hab e (O.whiskerL Y (Nat.lt_trans hja hab) m x)
      = O.whiskerL Y hja m (cellFace Y.val hab e x) := by
  -- Induction on `b` for all `x`; the case `b = a + 1` is `lem:ops-composites-faces` (2).
  revert hc x hab
  induction b with
  | zero =>
    intro hab x hc
    exact absurd hab (Nat.not_lt_zero a)
  | succ n ih =>
    intro hab x hc
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with
    | inl han =>
      subst han
      exact O.whiskerL_restrictCell_succ Y hja e m x hc
    | inr han =>
      -- Case `a < n`: with `y = σ_{n,n+1}^* x`, `ε_{a,n+1}^* (m ∗_j x) = ε_{a,n}^* (m ∗_j y)`
      -- (`h₁`, `h₂`); the induction hypothesis applies to `y`, as `τ_{j,n}^* y = s(m)`.
      have hjn : j < n := Nat.lt_trans hja han
      have hx : cellFace Y.val hjn Globe.Face.tau (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.tau x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.tau Globe.Face.sigma x
      have h₁ : cellFace Y.val hab e (O.whiskerL Y (Nat.lt_trans hja hab) m x)
          = cellFace Y.val han e
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y (Nat.lt_trans hja hab) m x)) :=
        (cellFace_cellFace Y.val han (Nat.lt_succ_self n) e Globe.Face.sigma
          (O.whiskerL Y (Nat.lt_trans hja hab) m x)).symm
      have h₂ : Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y (Nat.lt_trans hja hab) m x)
          = O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x) :=
        O.whiskerL_restrictCell_succ Y hjn Globe.Face.sigma m x hc
      have h₃ : cellFace Y.val han e (O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x))
          = O.whiskerL Y hja m (cellFace Y.val han e (Y.val.restrictCell Globe.Face.sigma x)) :=
        ih han (Y.val.restrictCell Globe.Face.sigma x) (Eq.trans hc hx.symm)
      have h₄ : cellFace Y.val han e (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val hab e x :=
        cellFace_cellFace Y.val han (Nat.lt_succ_self n) e Globe.Face.sigma x
      calc cellFace Y.val hab e (O.whiskerL Y (Nat.lt_trans hja hab) m x)
          = cellFace Y.val han e
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y (Nat.lt_trans hja hab) m x)) := h₁
        _ = cellFace Y.val han e (O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x)) :=
            congrArg (cellFace Y.val han e) h₂
        _ = O.whiskerL Y hja m (cellFace Y.val han e (Y.val.restrictCell Globe.Face.sigma x)) := h₃
        _ = O.whiskerL Y hja m (cellFace Y.val hab e x) := congrArg (O.whiskerL Y hja m) h₄

/-- Source in dimension `j` of a composite `m ∗_j x` (blueprint `lem:ops-composites-all-faces`,
part (2)). Let `O` be composition operations on a globular extension `E`, `Y` a model of `E`,
`j < b` natural numbers, and `m` a `(j+1)`-cell and `x` a `b`-cell of `Y` with
`s(m) = τ_{j,b}^* x`. Then `σ_{j,b}^* (m ∗_j x) = σ_{j,b}^* x`, the composite computed with `O`. -/
theorem CompositionOps.whiskerL_cellFace_src (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (m : Y.val.Cell (j + 1))
    (x : Y.val.Cell b) (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    cellFace Y.val h Globe.Face.sigma (O.whiskerL Y h m x)
      = cellFace Y.val h Globe.Face.sigma x := by
  -- Induction on `b` for all `x`; the case `b = j + 1` is `lem:ops-composites-faces` (1).
  revert hc x h
  induction b with
  | zero =>
    intro h x hc
    exact absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    intro h x hc
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl hjn =>
      subst hjn
      exact O.whiskerL_src_base Y m x hc
    | inr hjn =>
      -- Case `j < n`: with `y = σ_{n,n+1}^* x`, `σ_{j,n+1}^* (m ∗_j x) = σ_{j,n}^* (m ∗_j y)`
      -- (`h₁`, `h₂`); the induction hypothesis applies to `y`, as `τ_{j,n}^* y = s(m)`.
      have hx : cellFace Y.val hjn Globe.Face.tau (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val h Globe.Face.tau x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.tau Globe.Face.sigma x
      have h₁ : cellFace Y.val h Globe.Face.sigma (O.whiskerL Y h m x)
          = cellFace Y.val hjn Globe.Face.sigma
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y h m x)) :=
        (cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.sigma Globe.Face.sigma
          (O.whiskerL Y h m x)).symm
      have h₂ : Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y h m x)
          = O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x) :=
        O.whiskerL_restrictCell_succ Y hjn Globe.Face.sigma m x hc
      have h₃ : cellFace Y.val hjn Globe.Face.sigma
            (O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x))
          = cellFace Y.val hjn Globe.Face.sigma (Y.val.restrictCell Globe.Face.sigma x) :=
        ih hjn (Y.val.restrictCell Globe.Face.sigma x) (Eq.trans hc hx.symm)
      have h₄ : cellFace Y.val hjn Globe.Face.sigma (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val h Globe.Face.sigma x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.sigma Globe.Face.sigma x
      calc cellFace Y.val h Globe.Face.sigma (O.whiskerL Y h m x)
          = cellFace Y.val hjn Globe.Face.sigma
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y h m x)) := h₁
        _ = cellFace Y.val hjn Globe.Face.sigma
              (O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x)) :=
            congrArg (cellFace Y.val hjn Globe.Face.sigma) h₂
        _ = cellFace Y.val hjn Globe.Face.sigma (Y.val.restrictCell Globe.Face.sigma x) := h₃
        _ = cellFace Y.val h Globe.Face.sigma x := h₄

/-- Target in dimension `j` of a composite `m ∗_j x` (blueprint `lem:ops-composites-all-faces`,
part (2)). Let `O` be composition operations on a globular extension `E`, `Y` a model of `E`,
`j < b` natural numbers, and `m` a `(j+1)`-cell and `x` a `b`-cell of `Y` with
`s(m) = τ_{j,b}^* x`. Then `τ_{j,b}^* (m ∗_j x) = t(m)`, the composite computed with `O`. -/
theorem CompositionOps.whiskerL_cellFace_tgt (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (m : Y.val.Cell (j + 1))
    (x : Y.val.Cell b) (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    cellFace Y.val h Globe.Face.tau (O.whiskerL Y h m x) = Y.val.tgt m := by
  -- Induction on `b` for all `x`; the case `b = j + 1` is `lem:ops-composites-faces` (1).
  revert hc x h
  induction b with
  | zero =>
    intro h x hc
    exact absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    intro h x hc
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl hjn =>
      subst hjn
      exact O.whiskerL_tgt_base Y m x hc
    | inr hjn =>
      -- Case `j < n`: with `y = σ_{n,n+1}^* x`, `τ_{j,n+1}^* (m ∗_j x) = τ_{j,n}^* (m ∗_j y)`
      -- (`h₁`, `h₂`); the induction hypothesis applies to `y`, as `τ_{j,n}^* y = s(m)`.
      have hx : cellFace Y.val hjn Globe.Face.tau (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val h Globe.Face.tau x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.tau Globe.Face.sigma x
      have h₁ : cellFace Y.val h Globe.Face.tau (O.whiskerL Y h m x)
          = cellFace Y.val hjn Globe.Face.tau
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y h m x)) :=
        (cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.tau Globe.Face.sigma
          (O.whiskerL Y h m x)).symm
      have h₂ : Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y h m x)
          = O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x) :=
        O.whiskerL_restrictCell_succ Y hjn Globe.Face.sigma m x hc
      have h₃ : cellFace Y.val hjn Globe.Face.tau
            (O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x))
          = Y.val.tgt m :=
        ih hjn (Y.val.restrictCell Globe.Face.sigma x) (Eq.trans hc hx.symm)
      calc cellFace Y.val h Globe.Face.tau (O.whiskerL Y h m x)
          = cellFace Y.val hjn Globe.Face.tau
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerL Y h m x)) := h₁
        _ = cellFace Y.val hjn Globe.Face.tau
              (O.whiskerL Y hjn m (Y.val.restrictCell Globe.Face.sigma x)) :=
            congrArg (cellFace Y.val hjn Globe.Face.tau) h₂
        _ = Y.val.tgt m := h₃

/-- Faces of a composite `m ∗_j x` below dimension `j` (blueprint `cor:ops-composites-faces-below`,
part (1)). Let `O` be composition operations on a globular extension `E`, `Y` a model of `E`,
`a < j < b` natural numbers, `ε ∈ {σ, τ}` a label, and `m` a `(j+1)`-cell and `x` a `b`-cell of
`Y` with `s(m) = τ_{j,b}^* x`. Then `ε_{a,b}^* (m ∗_j x) = ε_{a,b}^* x`, computed with `O`. -/
theorem CompositionOps.whiskerL_cellFace_below (O : CompositionOps E) (Y : Mod E) {a j b : Nat} (haj : a < j) (h : j < b)
    (e : Globe.Face) (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    cellFace Y.val (Nat.lt_trans haj h) e (O.whiskerL Y h m x)
      = cellFace Y.val (Nat.lt_trans haj h) e x := by
  -- No induction: the face factors through `σ_{j,b}^*` (`lem:iterated-face-face` (1)), and
  -- `σ_{j,b}^* (m ∗_j x) = σ_{j,b}^* x` by part (2) of `lem:ops-composites-all-faces`.
  have h₁ : cellFace Y.val (Nat.lt_trans haj h) e (O.whiskerL Y h m x)
      = cellFace Y.val haj e (cellFace Y.val h Globe.Face.sigma (O.whiskerL Y h m x)) :=
    (cellFace_cellFace Y.val haj h e Globe.Face.sigma (O.whiskerL Y h m x)).symm
  have h₂ : cellFace Y.val h Globe.Face.sigma (O.whiskerL Y h m x)
      = cellFace Y.val h Globe.Face.sigma x :=
    O.whiskerL_cellFace_src Y h m x hc
  have h₃ : cellFace Y.val haj e (cellFace Y.val h Globe.Face.sigma x)
      = cellFace Y.val (Nat.lt_trans haj h) e x :=
    cellFace_cellFace Y.val haj h e Globe.Face.sigma x
  calc cellFace Y.val (Nat.lt_trans haj h) e (O.whiskerL Y h m x)
      = cellFace Y.val haj e (cellFace Y.val h Globe.Face.sigma (O.whiskerL Y h m x)) := h₁
    _ = cellFace Y.val haj e (cellFace Y.val h Globe.Face.sigma x) :=
        congrArg (cellFace Y.val haj e) h₂
    _ = cellFace Y.val (Nat.lt_trans haj h) e x := h₃

/-- Faces of a composite `x ∗_j m` above dimension `j` (blueprint
`lem:ops-composites-all-faces-right`, part (1)). Let `O` be composition operations on a globular
extension `E`, `Y` a model of `E`, `j < a < b` natural numbers, `ε ∈ {σ, τ}` a label, and `x` a
`b`-cell and `m` a `(j+1)`-cell of `Y` with `σ_{j,b}^* x = t(m)`. Then
`ε_{a,b}^* (x ∗_j m) = (ε_{a,b}^* x) ∗_j m`, the composites computed with `O`. The blueprint's
clause `σ_{j,a}^* (ε_{a,b}^* x) = t(m)` is omitted here. -/
theorem CompositionOps.whiskerR_cellFace_above (O : CompositionOps E) (Y : Mod E) {j a b : Nat} (hja : j < a) (hab : a < b)
    (e : Globe.Face) (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.sigma x = Y.val.tgt m) :
    cellFace Y.val hab e (O.whiskerR Y (Nat.lt_trans hja hab) x m)
      = O.whiskerR Y hja (cellFace Y.val hab e x) m := by
  -- Induction on `b` for all `x`; the case `b = a + 1` is `lem:ops-composites-faces-right` (2).
  revert hc x hab
  induction b with
  | zero =>
    intro hab x hc
    exact absurd hab (Nat.not_lt_zero a)
  | succ n ih =>
    intro hab x hc
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with
    | inl han =>
      subst han
      exact O.whiskerR_restrictCell_succ Y hja e x m hc
    | inr han =>
      -- Case `a < n`: with `y = σ_{n,n+1}^* x`, `ε_{a,n+1}^* (x ∗_j m) = ε_{a,n}^* (y ∗_j m)`
      -- (`h₁`, `h₂`); the induction hypothesis applies to `y`, as `σ_{j,n}^* y = t(m)`.
      have hjn : j < n := Nat.lt_trans hja han
      have hx : cellFace Y.val hjn Globe.Face.sigma (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val (Nat.lt_trans hja hab) Globe.Face.sigma x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.sigma Globe.Face.sigma x
      have h₁ : cellFace Y.val hab e (O.whiskerR Y (Nat.lt_trans hja hab) x m)
          = cellFace Y.val han e
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y (Nat.lt_trans hja hab) x m)) :=
        (cellFace_cellFace Y.val han (Nat.lt_succ_self n) e Globe.Face.sigma
          (O.whiskerR Y (Nat.lt_trans hja hab) x m)).symm
      have h₂ : Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y (Nat.lt_trans hja hab) x m)
          = O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m :=
        O.whiskerR_restrictCell_succ Y hjn Globe.Face.sigma x m hc
      have h₃ : cellFace Y.val han e (O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m)
          = O.whiskerR Y hja (cellFace Y.val han e (Y.val.restrictCell Globe.Face.sigma x)) m :=
        ih han (Y.val.restrictCell Globe.Face.sigma x) (Eq.trans hx hc)
      have h₄ : cellFace Y.val han e (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val hab e x :=
        cellFace_cellFace Y.val han (Nat.lt_succ_self n) e Globe.Face.sigma x
      calc cellFace Y.val hab e (O.whiskerR Y (Nat.lt_trans hja hab) x m)
          = cellFace Y.val han e
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y (Nat.lt_trans hja hab) x m)) := h₁
        _ = cellFace Y.val han e (O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m) :=
            congrArg (cellFace Y.val han e) h₂
        _ = O.whiskerR Y hja (cellFace Y.val han e (Y.val.restrictCell Globe.Face.sigma x)) m := h₃
        _ = O.whiskerR Y hja (cellFace Y.val hab e x) m :=
            congrArg (fun y => O.whiskerR Y hja y m) h₄

/-- Source in dimension `j` of a composite `x ∗_j m` (blueprint
`lem:ops-composites-all-faces-right`, part (2)). Let `O` be composition operations on a globular
extension `E`, `Y` a model of `E`, `j < b` natural numbers, and `x` a `b`-cell and `m` a
`(j+1)`-cell of `Y` with `σ_{j,b}^* x = t(m)`. Then `σ_{j,b}^* (x ∗_j m) = s(m)`, computed with
`O`. -/
theorem CompositionOps.whiskerR_cellFace_src (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (x : Y.val.Cell b)
    (m : Y.val.Cell (j + 1)) (hc : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m) :
    cellFace Y.val h Globe.Face.sigma (O.whiskerR Y h x m) = Y.val.src m := by
  -- Induction on `b` for all `x`; the case `b = j + 1` is `lem:ops-composites-faces-right` (1).
  revert hc x h
  induction b with
  | zero =>
    intro h x hc
    exact absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    intro h x hc
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl hjn =>
      subst hjn
      exact O.whiskerR_src_base Y x m hc
    | inr hjn =>
      -- Case `j < n`: with `y = σ_{n,n+1}^* x`, `σ_{j,n+1}^* (x ∗_j m) = σ_{j,n}^* (y ∗_j m)`
      -- (`h₁`, `h₂`); the induction hypothesis applies to `y`, as `σ_{j,n}^* y = t(m)`.
      have hx : cellFace Y.val hjn Globe.Face.sigma (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val h Globe.Face.sigma x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.sigma Globe.Face.sigma x
      have h₁ : cellFace Y.val h Globe.Face.sigma (O.whiskerR Y h x m)
          = cellFace Y.val hjn Globe.Face.sigma
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y h x m)) :=
        (cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.sigma Globe.Face.sigma
          (O.whiskerR Y h x m)).symm
      have h₂ : Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y h x m)
          = O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m :=
        O.whiskerR_restrictCell_succ Y hjn Globe.Face.sigma x m hc
      have h₃ : cellFace Y.val hjn Globe.Face.sigma
            (O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m)
          = Y.val.src m :=
        ih hjn (Y.val.restrictCell Globe.Face.sigma x) (Eq.trans hx hc)
      calc cellFace Y.val h Globe.Face.sigma (O.whiskerR Y h x m)
          = cellFace Y.val hjn Globe.Face.sigma
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y h x m)) := h₁
        _ = cellFace Y.val hjn Globe.Face.sigma
              (O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m) :=
            congrArg (cellFace Y.val hjn Globe.Face.sigma) h₂
        _ = Y.val.src m := h₃

/-- Target in dimension `j` of a composite `x ∗_j m` (blueprint
`lem:ops-composites-all-faces-right`, part (2)). Let `O` be composition operations on a globular
extension `E`, `Y` a model of `E`, `j < b` natural numbers, and `x` a `b`-cell and `m` a
`(j+1)`-cell of `Y` with `σ_{j,b}^* x = t(m)`. Then `τ_{j,b}^* (x ∗_j m) = τ_{j,b}^* x`, computed
with `O`. -/
theorem CompositionOps.whiskerR_cellFace_tgt (O : CompositionOps E) (Y : Mod E) {j b : Nat} (h : j < b) (x : Y.val.Cell b)
    (m : Y.val.Cell (j + 1)) (hc : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m) :
    cellFace Y.val h Globe.Face.tau (O.whiskerR Y h x m) = cellFace Y.val h Globe.Face.tau x := by
  -- Induction on `b` for all `x`; the case `b = j + 1` is `lem:ops-composites-faces-right` (1).
  revert hc x h
  induction b with
  | zero =>
    intro h x hc
    exact absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    intro h x hc
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl hjn =>
      subst hjn
      exact O.whiskerR_tgt_base Y x m hc
    | inr hjn =>
      -- Case `j < n`: with `y = σ_{n,n+1}^* x`, `τ_{j,n+1}^* (x ∗_j m) = τ_{j,n}^* (y ∗_j m)`
      -- (`h₁`, `h₂`); the induction hypothesis applies to `y`, as `σ_{j,n}^* y = t(m)`.
      have hx : cellFace Y.val hjn Globe.Face.sigma (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val h Globe.Face.sigma x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.sigma Globe.Face.sigma x
      have h₁ : cellFace Y.val h Globe.Face.tau (O.whiskerR Y h x m)
          = cellFace Y.val hjn Globe.Face.tau
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y h x m)) :=
        (cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.tau Globe.Face.sigma
          (O.whiskerR Y h x m)).symm
      have h₂ : Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y h x m)
          = O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m :=
        O.whiskerR_restrictCell_succ Y hjn Globe.Face.sigma x m hc
      have h₃ : cellFace Y.val hjn Globe.Face.tau
            (O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m)
          = cellFace Y.val hjn Globe.Face.tau (Y.val.restrictCell Globe.Face.sigma x) :=
        ih hjn (Y.val.restrictCell Globe.Face.sigma x) (Eq.trans hx hc)
      have h₄ : cellFace Y.val hjn Globe.Face.tau (Y.val.restrictCell Globe.Face.sigma x)
          = cellFace Y.val h Globe.Face.tau x :=
        cellFace_cellFace Y.val hjn (Nat.lt_succ_self n) Globe.Face.tau Globe.Face.sigma x
      calc cellFace Y.val h Globe.Face.tau (O.whiskerR Y h x m)
          = cellFace Y.val hjn Globe.Face.tau
              (Y.val.restrictCell Globe.Face.sigma (O.whiskerR Y h x m)) := h₁
        _ = cellFace Y.val hjn Globe.Face.tau
              (O.whiskerR Y hjn (Y.val.restrictCell Globe.Face.sigma x) m) :=
            congrArg (cellFace Y.val hjn Globe.Face.tau) h₂
        _ = cellFace Y.val hjn Globe.Face.tau (Y.val.restrictCell Globe.Face.sigma x) := h₃
        _ = cellFace Y.val h Globe.Face.tau x := h₄

/-- Faces of a composite `x ∗_j m` below dimension `j` (blueprint `cor:ops-composites-faces-below`,
part (2)). Let `O` be composition operations on a globular extension `E`, `Y` a model of `E`,
`a < j < b` natural numbers, `ε ∈ {σ, τ}` a label, and `x` a `b`-cell and `m` a `(j+1)`-cell of
`Y` with `σ_{j,b}^* x = t(m)`. Then `ε_{a,b}^* (x ∗_j m) = ε_{a,b}^* x`, computed with `O`. -/
theorem CompositionOps.whiskerR_cellFace_below (O : CompositionOps E) (Y : Mod E) {a j b : Nat} (haj : a < j) (h : j < b)
    (e : Globe.Face) (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m) :
    cellFace Y.val (Nat.lt_trans haj h) e (O.whiskerR Y h x m)
      = cellFace Y.val (Nat.lt_trans haj h) e x := by
  -- No induction: the face factors through `τ_{j,b}^*` (`lem:iterated-face-face` (1)), and
  -- `τ_{j,b}^* (x ∗_j m) = τ_{j,b}^* x` by part (2) of `lem:ops-composites-all-faces-right`.
  have h₁ : cellFace Y.val (Nat.lt_trans haj h) e (O.whiskerR Y h x m)
      = cellFace Y.val haj e (cellFace Y.val h Globe.Face.tau (O.whiskerR Y h x m)) :=
    (cellFace_cellFace Y.val haj h e Globe.Face.tau (O.whiskerR Y h x m)).symm
  have h₂ : cellFace Y.val h Globe.Face.tau (O.whiskerR Y h x m)
      = cellFace Y.val h Globe.Face.tau x :=
    O.whiskerR_cellFace_tgt Y h x m hc
  have h₃ : cellFace Y.val haj e (cellFace Y.val h Globe.Face.tau x)
      = cellFace Y.val (Nat.lt_trans haj h) e x :=
    cellFace_cellFace Y.val haj h e Globe.Face.tau x
  calc cellFace Y.val (Nat.lt_trans haj h) e (O.whiskerR Y h x m)
      = cellFace Y.val haj e (cellFace Y.val h Globe.Face.tau (O.whiskerR Y h x m)) := h₁
    _ = cellFace Y.val haj e (cellFace Y.val h Globe.Face.tau x) :=
        congrArg (cellFace Y.val haj e) h₂
    _ = cellFace Y.val (Nat.lt_trans haj h) e x := h₃


end HomotopyHypothesis.Globular
