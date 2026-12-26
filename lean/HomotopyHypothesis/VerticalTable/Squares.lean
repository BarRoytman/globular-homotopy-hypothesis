import HomotopyHypothesis.VerticalTable.Cancellation
import HomotopyHypothesis.Coherator.CompositeFaces
import HomotopyHypothesis.Coherator.IdentityCells

/-!
# Squares of cells

This file formalizes the definition of the fourth side of a square (blueprint `def:square`) and the
lemma on squares of cells (`lem:square`), in the section "Squares of cells"
(`sec:verticaltable-squares`) of the chapter "Fillers through the vertical table".

Let `Y` be a model of a globular extension `E` with composition operations `O`, and let
`a : A ⇒ B` and `c : P ⇒ Q` be `(n+1)`-cells of `Y`. Let either `b : A ⇒ P` be an `(n+1)`-cell of
`Y`, or `b` be absent and `A = P`. The fourth side of the square is
`side(c, b, a) = (c ∗_n b) ∗_n a⁻¹`, and `side(c, b, a) = c ∗_n a⁻¹` if `b` is absent
(`CompositionOps.fourthSide`). It runs from `B` to `Q`, and its faces below dimension `n` are those
of `a` (`CompositionOps.fourthSide_src_tgt`, `CompositionOps.cellFace_fourthSide_below`). When `E`
is a presented extension over a globular completion and `O` are the operations along a morphism
`ι : 𝒜 → E` out of a presented extension `𝒜` with an admissible contraction `χ`, and the generators
of `𝒜` have the dimension property, the cancellation cell of the square
(`VerticalTable.squareCancellationCell`) runs from `(side(c, b, a) ∗_n a) ∗_n b⁻¹`, the last
composite a right composite, to `c`, and from `side(c, b, a) ∗_n a` to `c` if `b` is absent
(`VerticalTable.squareCancellationCell_src_tgt`).

The proofs are those of the blueprint, with a case split on whether `b` is present. The
formalization departs from the blueprint in three points of encoding. The blueprint's index `j` is
`n` here. The side `b` is an optional cell, `none` when it is absent and `some b'` when it is the
cell `b'`. The fourth side and the cancellation cell of the square are defined for every triple
`(c, b, a)`, with no hypothesis, since the composites in them are total functions
(`rem:ops-composites-encoding`); the hypotheses of `def:square` are the two hypotheses `hb` and `hn`
of each part of `lem:square` (`rem:square-design`), and the composability checks of the proof of
`def:square` are steps of the proofs of `CompositionOps.fourthSide_src_tgt` and
`VerticalTable.squareCancellationCell_src_tgt`.

Later files use the two definitions and the two endpoint lemmas: `Expansion.lean` for the
elementary expansion of the straightening homotopy (`lem:expansion`), `Straightening.lean`,
`Completing.lean` and `FillerThrough.lean` in this folder, and `VerticalExtension/BelowOps.lean`
and `VerticalExtension/Bounds.lean`.

## Background

*Composition operations* `O` on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`,
`def:composition-operations`) give, in every model `Y` of `E` and for `j < b`, the composite
`m ∗_j x` of a `(j+1)`-cell `m` after a `b`-cell `x` (`O.whiskerL Y h m x`, `def:ops-composites`
(1)), the right composite `x ∗_j m` (`O.whiskerR Y h x m`, `def:ops-composites` (2)), and the
reversal `m⁻¹` (`O.reversal Y m`), all in `Coherator/Composites.lean`. When the faces of
`m` and `x` do not match, both composites are defined to be `x`; no statement uses that value. For
`i < b`, a label `ε ∈ {σ, τ}` and a `b`-cell `x`, `cellFace Y.val h ε x` (in
`Coherator/FacesAndElements.lean`, `def:iterated-face`) is the face `ε_{i,b}^* x`, that is, `s_i(x)`
for `ε = σ` and `t_i(x)` for `ε = τ`.

The second half of the file has a globular completion `Θ` (`IsCompletion Θ`, `def:completion`), a
presented extension `E` over `Θ` (`PresentedExt Θ`, `def:presented-extension`) with underlying
globular extension `E.ext`, a presented extension `𝒜` over `Θ` whose generators have the dimension
property (`def:generator-dimension-property`) with an admissible contraction `χ`
(`def:admissible-contraction`), and a morphism of presented extensions `ι : 𝒜 → E`
(`PresentedExt.Hom`, `def:presented-hom`).
Its morphism of globular extensions `ι.map` is the blueprint's `υ`, and its composition operations
are `O^υ = extensionOps χ ι` (in `AraCoherator/FormalOps.lean`, `def:extension-ops`). The
double reversal filler `ω_x : x ⇒ (x⁻¹)⁻¹` of a `(j+1)`-cell `x` is `doubleReversalFiller χ ι Y x`
(in `AraCoherator/DoubleReversal.lean`, `def:double-reversal-filler`). The cancellation cells
`cancel(c, g) : (c ∗_j g) ∗_j g⁻¹ ⇒ c` and
`cancel(c, b, a) : ((((c ∗_j b) ∗_j a) ∗_j a⁻¹) ∗_j b⁻¹) ⇒ c`, the last composite a right composite,
are `cancellationCell` and `cancellationCellThree` (in `VerticalTable/Cancellation.lean`,
`def:cancellation-cells`, `lem:cancellation-cells`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}

/-- **The fourth side of a square** (blueprint `def:square` (1)). Let `E` be a globular extension,
`O` composition operations on `E`, `Y` a model of `E` and `n ≥ 0`. Let `a` and `c` be `(n+1)`-cells
of `Y`, and `b` either an `(n+1)`-cell of `Y` or absent. The fourth side of `(c, b, a)` is the
`(n+1)`-cell `side(c, b, a) = (c ∗_n b) ∗_n a⁻¹`, and `side(c, b, a) = c ∗_n a⁻¹` if `b` is absent,
formed with `O`.

The optional side is `b = none` when it is absent and `b = some b'` when it is the cell `b'`. The
definition takes none of the hypotheses `a : A ⇒ B`, `b : A ⇒ P`, `c : P ⇒ Q` of the blueprint;
under them the composites are defined (`fourthSide_src_tgt`). -/
noncomputable def CompositionOps.fourthSide (O : CompositionOps E) (Y : Mod E) {n : Nat}
    (c : Y.val.Cell (n + 1)) (b : Option (Y.val.Cell (n + 1))) (a : Y.val.Cell (n + 1)) :
    Y.val.Cell (n + 1) :=
  O.whiskerL Y (Nat.lt_succ_self n) (b.elim c (fun b' => O.whiskerL Y (Nat.lt_succ_self n) c b'))
    (O.reversal Y a)

/-- The unfolding equation of the fourth side when `b` is absent: `side(c, b, a) = c ∗_n a⁻¹`. -/
theorem CompositionOps.fourthSide_none (O : CompositionOps E) (Y : Mod E) {n : Nat}
    (c a : Y.val.Cell (n + 1)) :
    O.fourthSide Y c none a = O.whiskerL Y (Nat.lt_succ_self n) c (O.reversal Y a) := rfl

/-- The unfolding equation of the fourth side when `b` is the cell `b'`:
`side(c, b, a) = (c ∗_n b') ∗_n a⁻¹`. -/
theorem CompositionOps.fourthSide_some (O : CompositionOps E) (Y : Mod E) {n : Nat}
    (c b a : Y.val.Cell (n + 1)) :
    O.fourthSide Y c (some b) a
      = O.whiskerL Y (Nat.lt_succ_self n) (O.whiskerL Y (Nat.lt_succ_self n) c b) (O.reversal Y a) :=
  rfl

/-- **Squares of cells**, part (a), the endpoints of the fourth side (blueprint `lem:square` (a)).
Let `E` be a globular extension, `O` composition operations on `E`, `Y` a model of `E` and `n ≥ 0`.
Let `a : A ⇒ B` and `c : P ⇒ Q` be `(n+1)`-cells of `Y`, and let either `b : A ⇒ P` be an
`(n+1)`-cell of `Y`, or `b` be absent and `A = P`. Then the fourth side `side(c, b, a)`, formed with
`O`, runs from `B` to `Q`.

The hypothesis `hb` says that a present side `b'` runs from `s(a)` to `s(c)`, and `hn` that
`s(a) = s(c)` when `b` is absent. -/
theorem CompositionOps.fourthSide_src_tgt (O : CompositionOps E) (Y : Mod E) {n : Nat}
    {c a : Y.val.Cell (n + 1)} {b : Option (Y.val.Cell (n + 1))}
    (hb : ∀ b' : Y.val.Cell (n + 1), b = some b' → Y.val.src b' = Y.val.src a ∧ Y.val.tgt b' = Y.val.src c)
    (hn : b = none → Y.val.src a = Y.val.src c) :
    Y.val.src (O.fourthSide Y c b a) = Y.val.tgt a ∧ Y.val.tgt (O.fourthSide Y c b a) = Y.val.tgt c := by
  cases b with
  | none =>
    -- `b` absent: `s(c) = A = t(a⁻¹)`, so `c ∗_n a⁻¹` runs from `s(a⁻¹) = B` to `t(c) = Q`
    -- (`lem:ops-composites-faces` (1), `lem:ops-reversal-faces` (1)).
    have hs : Y.val.src c = Y.val.tgt (O.reversal Y a) :=
      Eq.trans (hn rfl).symm (O.reversal_tgt Y a).symm
    rw [O.fourthSide_none]
    exact ⟨Eq.trans (O.whiskerL_src_base Y _ _ hs) (O.reversal_src Y a), O.whiskerL_tgt_base Y _ _ hs⟩
  | some b' =>
    -- `b` present: `c ∗_n b'` is defined since `s(c) = P = t(b')`, and its source `A` is the target
    -- of `a⁻¹`; the outer composite then runs from `s(a⁻¹) = B` to `t(c ∗_n b') = t(c) = Q`.
    have hb' := hb b' rfl
    have hs₁ : Y.val.src c = Y.val.tgt b' := hb'.right.symm
    have hs₂ : Y.val.src (O.whiskerL Y (Nat.lt_succ_self n) c b') = Y.val.tgt (O.reversal Y a) :=
      Eq.trans (O.whiskerL_src_base Y _ _ hs₁) (Eq.trans hb'.left (O.reversal_tgt Y a).symm)
    rw [O.fourthSide_some]
    refine ⟨Eq.trans (O.whiskerL_src_base Y _ _ hs₂) (O.reversal_src Y a), ?_⟩
    exact Eq.trans (O.whiskerL_tgt_base Y _ _ hs₂) (O.whiskerL_tgt_base Y _ _ hs₁)

/-- **Squares of cells**, part (a), the faces of the fourth side below dimension `n` (blueprint
`lem:square` (a)). Let `E` be a globular extension, `O` composition operations on `E`, `Y` a model
of `E` and `n ≥ 0`. Let `a : A ⇒ B` and `c : P ⇒ Q` be `(n+1)`-cells of `Y`, and let either
`b : A ⇒ P` be an `(n+1)`-cell of `Y`, or `b` be absent and `A = P`. Then for every `i < n` and
every label `ε ∈ {σ, τ}`, `ε_{i,n+1}^* side(c, b, a) = ε_{i,n+1}^* a`: the fourth side has the
same faces `s_i` and `t_i` as `a`.

The hypotheses `hb` and `hn` encode the square as in `fourthSide_src_tgt`. -/
theorem CompositionOps.cellFace_fourthSide_below (O : CompositionOps E) (Y : Mod E) {n : Nat}
    {c a : Y.val.Cell (n + 1)} {b : Option (Y.val.Cell (n + 1))}
    (hb : ∀ b' : Y.val.Cell (n + 1), b = some b' → Y.val.src b' = Y.val.src a ∧ Y.val.tgt b' = Y.val.src c)
    (hn : b = none → Y.val.src a = Y.val.src c) {i : Nat} (hi : i < n) (ε : Globe.Face) :
    cellFace Y.val (Nat.lt_trans hi (Nat.lt_succ_self n)) ε (O.fourthSide Y c b a)
      = cellFace Y.val (Nat.lt_trans hi (Nat.lt_succ_self n)) ε a := by
  -- Write the fourth side as `f ∗_n a⁻¹`, with `f = c` or `f = c ∗_n b'`; the source of `f` is
  -- `A = t(a⁻¹)`.
  have hfront : Y.val.src (b.elim c (fun b' => O.whiskerL Y (Nat.lt_succ_self n) c b'))
      = Y.val.tgt (O.reversal Y a) := by
    cases b with
    | none => exact Eq.trans (hn rfl).symm (O.reversal_tgt Y a).symm
    | some b' =>
      have hb' := hb b' rfl
      exact Eq.trans (O.whiskerL_src_base Y _ _ hb'.right.symm)
        (Eq.trans hb'.left (O.reversal_tgt Y a).symm)
  -- Below `n`, `f ∗_n a⁻¹` has the faces of `a⁻¹` (`cor:ops-composites-faces-below` (1)), and `a⁻¹`
  -- those of `a` (`lem:ops-reversal-faces` (2)).
  exact Eq.trans (O.whiskerL_cellFace_below Y hi (Nat.lt_succ_self n) ε _ _ hfront)
    (O.reversal_cellFace_below Y hi ε a)

namespace VerticalTable

open AraCoherator

variable {Θ : GlobularExtension}

/-- **The cancellation cell of a square** (blueprint `def:square` (2)). Let `Θ` be a globular
extension, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of `𝒜`, `E` a
presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of
globular extensions `υ`, `Y` a model of `E` and `n ≥ 0`; composites and reversals are those of
`O^υ`. Let `a` and `c` be `(n+1)`-cells of `Y`, and `b` either an `(n+1)`-cell of `Y` or absent. Put
`k = side(c, b, a)`, and let `ω_a : a ⇒ (a⁻¹)⁻¹` be the double reversal filler of `a`. The
cancellation cell of the square is the `(n+2)`-cell
`cancel_□(c, b, a) = cancel(c, b, a⁻¹) ∗_{n+1} ((k ∗_n ω_a) ∗_n b⁻¹)`, where the composite with
`b⁻¹` is a right composite, and `cancel_□(c, b, a) = cancel(c, a⁻¹) ∗_{n+1} (k ∗_n ω_a)` if `b` is
absent.

As for the fourth side, the definition takes no hypothesis on `a`, `b` and `c`; under those of
`squareCancellationCell_src_tgt` the composites are defined. -/
noncomputable def squareCancellationCell {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {n : Nat} (c : Y.val.Cell (n + 1))
    (b : Option (Y.val.Cell (n + 1))) (a : Y.val.Cell (n + 1)) : Y.val.Cell (n + 2) :=
  b.elim
    ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self (n + 1))
      (cancellationCell χ ι Y c ((extensionOps χ ι).reversal Y a))
      ((extensionOps χ ι).whiskerL Y (j := n) (b := n + 2) (Nat.lt_trans (Nat.lt_succ_self n)
          (Nat.lt_succ_self (n + 1)))
        ((extensionOps χ ι).fourthSide Y c b a) (doubleReversalFiller χ ι Y a)))
    (fun b' => (extensionOps χ ι).whiskerL Y (Nat.lt_succ_self (n + 1))
      (cancellationCellThree χ ι Y c b' ((extensionOps χ ι).reversal Y a))
      ((extensionOps χ ι).whiskerR Y (j := n) (b := n + 2)
        (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)))
        ((extensionOps χ ι).whiskerL Y (j := n) (b := n + 2)
          (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)))
          ((extensionOps χ ι).fourthSide Y c b a) (doubleReversalFiller χ ι Y a))
        ((extensionOps χ ι).reversal Y b')))

/-- **Squares of cells**, part (b), the endpoints of the cancellation cell of a square
(blueprint `lem:square` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular
extensions `υ`, `Y` a model of `E` and `n ≥ 0`; composites and reversals are those of `O^υ`. Let
`a : A ⇒ B` and `c : P ⇒ Q` be `(n+1)`-cells of `Y`, and let either `b : A ⇒ P` be an `(n+1)`-cell
of `Y`, or `b` be absent and `A = P`. Put `k = side(c, b, a)`. Then
`cancel_□(c, b, a) : (k ∗_n a) ∗_n b⁻¹ ⇒ c`, where the last composite is a right composite, and
`cancel_□(c, b, a) : k ∗_n a ⇒ c` if `b` is absent.

The hypotheses `hb` and `hn` encode the square as in `CompositionOps.fourthSide_src_tgt`. The
source is written `b.elim u f`, which is `u` when `b` is absent and `f b'` when `b` is the cell
`b'`. -/
theorem squareCancellationCell_src_tgt (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {n : Nat}
    {c a : Y.val.Cell (n + 1)} {b : Option (Y.val.Cell (n + 1))}
    (hb : ∀ b' : Y.val.Cell (n + 1), b = some b' → Y.val.src b' = Y.val.src a ∧ Y.val.tgt b' = Y.val.src c)
    (hn : b = none → Y.val.src a = Y.val.src c) :
    Y.val.src (squareCancellationCell χ ι Y c b a)
        = b.elim ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
              ((extensionOps χ ι).fourthSide Y c b a) a)
            (fun b' => (extensionOps χ ι).whiskerR Y (Nat.lt_succ_self n)
              ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
                ((extensionOps χ ι).fourthSide Y c b a) a)
              ((extensionOps χ ι).reversal Y b')) ∧
      Y.val.tgt (squareCancellationCell χ ι Y c b a) = c := by
  have hK := (extensionOps χ ι).fourthSide_src_tgt Y hb hn
  have hδs := doubleReversalFiller_src hΘ hA χ ι Y a
  have hδt := doubleReversalFiller_tgt hΘ hA χ ι Y a
  -- The composite `k ∗_n ω_a`: `t_n(ω_a) = t(a) = B = s(k)` (`lem:double-reversal-filler` (a),
  -- `lem:iterated-face-face`), so it is defined and runs from `k ∗_n a` to `k ∗_n (a⁻¹)⁻¹`
  -- (`lem:ops-composites-faces` (2)).
  have hcW : Y.val.src ((extensionOps χ ι).fourthSide Y c b a)
      = cellFace Y.val (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) Globe.Face.tau
          (doubleReversalFiller χ ι Y a) :=
    Eq.trans hK.left (Eq.trans (congrArg Y.val.tgt hδs.symm)
      (cellFace_cellFace Y.val (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)) Globe.Face.tau
        Globe.Face.sigma (doubleReversalFiller χ ι Y a)))
  have srcW := Eq.trans ((extensionOps χ ι).whiskerL_restrictCell_succ Y (Nat.lt_succ_self n)
    Globe.Face.sigma _ _ hcW) (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
      ((extensionOps χ ι).fourthSide Y c b a)) hδs)
  have tgtW := Eq.trans ((extensionOps χ ι).whiskerL_restrictCell_succ Y (Nat.lt_succ_self n)
    Globe.Face.tau _ _ hcW) (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
      ((extensionOps χ ι).fourthSide Y c b a)) hδt)
  cases b with
  | none =>
    -- `b` absent: `cancel(c, a⁻¹)` runs from `(c ∗_n a⁻¹) ∗_n (a⁻¹)⁻¹ = k ∗_n (a⁻¹)⁻¹`, the target
    -- of `k ∗_n ω_a`, to `c` (`lem:cancellation-cells` (a)); the outer composite runs from the
    -- source `k ∗_n a` of its second factor to `c` (`lem:ops-composites-faces` (1)).
    have hs : Y.val.src c = Y.val.tgt ((extensionOps χ ι).reversal Y a) :=
      Eq.trans (hn rfl).symm ((extensionOps χ ι).reversal_tgt Y a).symm
    have hcan := cancellationCell_src_tgt hΘ hA χ ι Y c ((extensionOps χ ι).reversal Y a) hs
    have hcomposable := Eq.trans hcan.left tgtW.symm
    exact ⟨Eq.trans ((extensionOps χ ι).whiskerL_src_base Y _ _ hcomposable) srcW,
      Eq.trans ((extensionOps χ ι).whiskerL_tgt_base Y _ _ hcomposable) hcan.right⟩
  | some b' =>
    -- `b` present: `s_n(k ∗_n ω_a) = s(k ∗_n a) = s(a) = A = t(b'⁻¹)`, so the right composite with
    -- `b'⁻¹` is defined and runs from `(k ∗_n a) ∗_n b'⁻¹` to `(k ∗_n (a⁻¹)⁻¹) ∗_n b'⁻¹`
    -- (`lem:ops-composites-faces-right` (2)).
    have hb' := hb b' rfl
    have hcR : cellFace Y.val (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) Globe.Face.sigma
          ((extensionOps χ ι).whiskerL Y (j := n) (b := n + 2)
            (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)))
            ((extensionOps χ ι).fourthSide Y c (some b') a) (doubleReversalFiller χ ι Y a))
        = Y.val.tgt ((extensionOps χ ι).reversal Y b') := by
      refine Eq.trans (cellFace_cellFace Y.val (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1))
        Globe.Face.sigma Globe.Face.sigma _).symm ?_
      refine Eq.trans (congrArg Y.val.src srcW) ?_
      refine Eq.trans ((extensionOps χ ι).whiskerL_src_base Y _ _ hK.left) ?_
      exact Eq.trans hb'.left.symm ((extensionOps χ ι).reversal_tgt Y b').symm
    have srcR := Eq.trans ((extensionOps χ ι).whiskerR_restrictCell_succ Y (Nat.lt_succ_self n)
      Globe.Face.sigma _ _ hcR) (congrArg (fun t => (extensionOps χ ι).whiskerR Y (Nat.lt_succ_self n) t
        ((extensionOps χ ι).reversal Y b')) srcW)
    have tgtR := Eq.trans ((extensionOps χ ι).whiskerR_restrictCell_succ Y (Nat.lt_succ_self n)
      Globe.Face.tau _ _ hcR) (congrArg (fun t => (extensionOps χ ι).whiskerR Y (Nat.lt_succ_self n) t
        ((extensionOps χ ι).reversal Y b')) tgtW)
    -- `cancel(c, b', a⁻¹)` runs from `((((c ∗_n b') ∗_n a⁻¹) ∗_n (a⁻¹)⁻¹) ∗_n b'⁻¹`, which is
    -- `(k ∗_n (a⁻¹)⁻¹) ∗_n b'⁻¹`, to `c` (`lem:cancellation-cells` (b)); the outer composite follows.
    have hcan := cancellationCellThree_src_tgt hΘ hA χ ι Y c b' ((extensionOps χ ι).reversal Y a)
      hb'.right.symm (Eq.trans hb'.left ((extensionOps χ ι).reversal_tgt Y a).symm)
    have hcomposable := Eq.trans hcan.left tgtR.symm
    exact ⟨Eq.trans ((extensionOps χ ι).whiskerL_src_base Y _ _ hcomposable) srcR,
      Eq.trans ((extensionOps χ ι).whiskerL_tgt_base Y _ _ hcomposable) hcan.right⟩

end VerticalTable

end HomotopyHypothesis.Globular
