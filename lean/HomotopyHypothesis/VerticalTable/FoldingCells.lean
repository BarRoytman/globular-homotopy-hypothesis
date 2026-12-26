import HomotopyHypothesis.VerticalTable.ReturnPaths
import HomotopyHypothesis.VerticalTable.TopMap
import HomotopyHypothesis.VerticalTable.MidLowest
import HomotopyHypothesis.RelativeCylinder.MarkingCylinderExists

/-!
# The cells of the folding map along a chain

Throughout, `E` is a globular extension with composition operations `O`, `S` a marking of a table
`T` of width `k`, `d = ℓ(S)`, and `J_S` the relative cylinder of `S` over `E` and `O`, with datum
`(β, θ, μ)`; composites, reversals and identity cells are those of `O`. This file constructs the
cells of `J_S` that the folding map `λ : D^{U_S} → J_S` (`Folding.lean`) assigns to the inserted
disks of the vertical table `U_S`, and computes their faces. For a thick `d`-run `[p, q]` of `T` with
chain cells `c_0, …, c_r`, and with `N` and `l_1, l_2, …` the number and the indices of the lowest
marks of its chain, the cells `Ξ_i` of the folding map along the chain are defined with the return
paths `Λ_i` by recursion on `i` (`def:folding-cells`): `Λ_0 = 1_{β(c_0)}`,
`Ξ_i = μ_{c_{l_{i+1}}} ∗_d (β(Π_{l_{i+1}})⁻¹ ∗_d Λ_i)` and `Λ_{i+1} = Λ_i ∗_d Ξ_i⁻¹`, where `Π_l` is
the extended chain path of `c_l`. The entries of the folding map at all main disks of `U_S`, and the
equations of faces that make them a family over `U_S`, are in `FoldingEntries.lean`.

The blueprint names `foldStep`, `foldReturn`, `foldDisk` (`def:folding-cells`), `foldStep_src_tgt`,
`foldReturn_tgt` and `foldReturn_src_succ` (`lem:folding-cells`).

The formalization departs from the blueprint in one place: `Λ_i` and `Ξ_i` are defined for every
natural number `i`. The recursion step `foldStep` takes the previous return path as its argument and
returns it unchanged when `i ≥ N` (`rem:folding-map`); the statements of this file concern only
`i ≤ N`.

## Background

In `O.whiskerL Y h m x`, the composite `m ∗_j x` of a `(j + 1)`-cell after a `b`-cell, the value is
`x` when `s(m) ≠ t_j(x)`; `O.reversal Y m` is `m⁻¹` and `O.identity Y y` is `1_y`
(`def:ops-composites`, `def:ops-identity-cells`). The relative cylinder `J_S` is `relCyl O S`
(`def:chosen-relative-cylinder`), with model `cx.model`, bottom and top `β, θ : D^T → J_S` given by
`datum.bot` and `datum.top`, and middle cell `μ_v = datum.mid v hv` at a mark `v`, where `hv`
proves that `v` is a mark. A cell `e` of `[T]` is read in `D^T` as its generating cell
`(tableGen E T).app _ e` (`def:table-cell-hom`). A proof `R : T.IsThickRun d p q` says that
`[p, q]` is a thick `d`-run (`def:table-thick-run`), with chain cells `c_l = R.chainCell l`; then
`N = S.chainLowCount R` and `l_{i+1} = S.chainLowIndex R i` (`def:marking-chain-lowest`), and
`Π_l = extendedChainPath O R l : c_l ⇒ c_0` (`ReturnPaths.lean`, `def:return-path` (1)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {E : GlobularExtension}

/-- **The recursion step of the cells of the folding map** (blueprint `def:folding-cells`). Let
`[p, q]` be a thick `d`-run of `T` with chain cells `c_0, …, c_r`, and `N` and `l_1, l_2, …` the
number and the indices of the lowest marks of its chain. For a natural number `i < N` and a
`(d + 1)`-cell `y` of `J_S`, the value is `μ_{c_{l_{i+1}}} ∗_d (β(Π_{l_{i+1}})⁻¹ ∗_d y)`; for
`i ≥ N` it is `y`. At `y = Λ_i` it is `Ξ_i` (`foldDisk`). The middle cell is taken at
`c_{l_{i+1}}`, a lowest mark by `lem:marking-chain-lowest` (a) (`chainLowIndex_spec`). -/
noncomputable def foldStep (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (i : Nat)
    (Λ : (relCyl O S).cx.model.val.Cell (S.leastDim + 1)) :
    (relCyl O S).cx.model.val.Cell (S.leastDim + 1) :=
  @dite _ (i < S.chainLowCount R) (Classical.propDecidable _)
    (fun hi => O.whiskerL _ (Nat.lt_succ_self _)
      ((relCyl O S).datum.mid (R.chainCell (S.chainLowIndex R i)) (S.chainLowIndex_spec R hi).right.left)
      (O.whiskerL _ (Nat.lt_succ_self _)
        (O.reversal _ ((relCyl O S).datum.bot.app _ (extendedChainPath O R (S.chainLowIndex R i)))) Λ))
    (fun _ => Λ)

/-- The value of `foldStep` for `i < N`, as an equation for rewriting. -/
theorem foldStep_of_lt (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) {i : Nat} (hi : i < S.chainLowCount R)
    (Λ : (relCyl O S).cx.model.val.Cell (S.leastDim + 1)) :
    foldStep O S R i Λ = O.whiskerL _ (Nat.lt_succ_self _)
      ((relCyl O S).datum.mid (R.chainCell (S.chainLowIndex R i)) (S.chainLowIndex_spec R hi).right.left)
      (O.whiskerL _ (Nat.lt_succ_self _)
        (O.reversal _ ((relCyl O S).datum.bot.app _ (extendedChainPath O R (S.chainLowIndex R i)))) Λ) :=
  dite_eq_left hi

/-- **The return paths along the chain in the relative cylinder** (blueprint `def:folding-cells`).
Let `[p, q]` be a thick `d`-run of `T` with chain cells `c_0, …, c_r`. The `(d + 1)`-cells `Λ_i` of
`J_S` are defined by recursion on `i` by `Λ_0 = 1_{β(c_0)}` and `Λ_{i+1} = Λ_i ∗_d Ξ_i⁻¹`, where
`Ξ_i` is the value of `foldStep` at `i` and `Λ_i`. The blueprint defines `Λ_i` for `i ≤ N` only,
`N` being the number of lowest marks of the chain (`rem:folding-map`). -/
noncomputable def foldReturn (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) : Nat → (relCyl O S).cx.model.val.Cell (S.leastDim + 1)
  | 0 => O.identity _ ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (R.chainCell 0)))
  | i + 1 => O.whiskerL _ (Nat.lt_succ_self _) (foldReturn O S R i)
      (O.reversal _ (foldStep O S R i (foldReturn O S R i)))

/-- The equation `Λ_0 = 1_{β(c_0)}` of the recursion of `foldReturn`. -/
theorem foldReturn_zero (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) :
    foldReturn O S R 0
      = O.identity _ ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (R.chainCell 0))) := rfl

/-- The equation `Λ_{i+1} = Λ_i ∗_d Ξ_i⁻¹` of the recursion of `foldReturn`. -/
theorem foldReturn_succ (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (i : Nat) :
    foldReturn O S R (i + 1) = O.whiskerL _ (Nat.lt_succ_self _) (foldReturn O S R i)
      (O.reversal _ (foldStep O S R i (foldReturn O S R i))) := rfl

/-- **The cells of the folding map along a chain** (blueprint `def:folding-cells`). Let `[p, q]`
be a thick `d`-run of `T` with chain cells `c_0, …, c_r`, and `N` and `l_1, l_2, …` the number and
the indices of the lowest marks of its chain. For a natural number `i < N`, the value is the
`(d + 1)`-cell `Ξ_i = μ_{c_{l_{i+1}}} ∗_d (β(Π_{l_{i+1}})⁻¹ ∗_d Λ_i)` of `J_S`; when
`q = end_d(p)`, the folding map assigns it to the inserted disk `m̃_{p,i}` of the vertical table
(`foldNew`). For `i ≥ N` the value is `Λ_i`. -/
noncomputable def foldDisk (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (i : Nat) : (relCyl O S).cx.model.val.Cell (S.leastDim + 1) :=
  foldStep O S R i (foldReturn O S R i)

/-- The definition of `foldDisk` as an equation, for rewriting. -/
theorem foldDisk_def (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (i : Nat) :
    foldDisk O S R i = foldStep O S R i (foldReturn O S R i) := rfl

/-- **Sources and targets of the cells of the folding map**, first part (blueprint
`lem:folding-cells` (a)). Let `[p, q]` be a thick `d`-run of `T` with chain cells `c_0, …, c_r`,
and `N` and `l_1, l_2, …` the number and the indices of the lowest marks of its chain. Let `i < N`,
and let `y` be a `(d + 1)`-cell of `J_S` with `t(y) = β(c_0)`. Then
`μ_{c_{l_{i+1}}} ∗_d (β(Π_{l_{i+1}})⁻¹ ∗_d y) : s(y) ⇒ θ(c_{l_{i+1}})`. The proof shows that both
composites are composable, so neither is the value `O.whiskerL` takes on a pair that is not. -/
theorem foldStep_src_tgt (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) {i : Nat} (hi : i < S.chainLowCount R)
    (Λ : (relCyl O S).cx.model.val.Cell (S.leastDim + 1))
    (hΛ : (relCyl O S).cx.model.val.tgt Λ
      = (relCyl O S).datum.bot.app _ ((tableGen E T).app _ (R.chainCell 0))) :
    (relCyl O S).cx.model.val.src (foldStep O S R i Λ) = (relCyl O S).cx.model.val.src Λ ∧
      (relCyl O S).cx.model.val.tgt (foldStep O S R i Λ)
        = (relCyl O S).datum.top.app _ ((tableGen E T).app _ (R.chainCell (S.chainLowIndex R i))) := by
  rw [foldStep_of_lt O S R hi]
  -- With `l = l_{i+1}` and `u = c_l` a lowest mark (lem:marking-chain-lowest (a)), we have
  -- `β(Π_l) : β(u) ⇒ β(c_0)` (lem:return-path), and `μ_u : β(u) ⇒ θ(u)` (lem:middle-cell-lowest).
  have hspec := S.chainLowIndex_spec R hi
  have hPi := extendedChainPath_src_tgt O R hspec.left
  have hmid := (relCyl O S).mid_lowest_src_tgt (R.chainCell (S.chainLowIndex R i)) hspec.right.left
  have hβs : (relCyl O S).cx.model.val.src ((relCyl O S).datum.bot.app _
        (extendedChainPath O R (S.chainLowIndex R i)))
      = (relCyl O S).datum.bot.app _ ((tableGen E T).app _ (R.chainCell (S.chainLowIndex R i))) :=
    Eq.trans ((relCyl O S).datum.bot.naturality _ _).symm (congrArg ((relCyl O S).datum.bot.app _) hPi.left)
  have hβt : (relCyl O S).cx.model.val.tgt ((relCyl O S).datum.bot.app _
        (extendedChainPath O R (S.chainLowIndex R i)))
      = (relCyl O S).datum.bot.app _ ((tableGen E T).app _ (R.chainCell 0)) :=
    Eq.trans ((relCyl O S).datum.bot.naturality _ _).symm (congrArg ((relCyl O S).datum.bot.app _) hPi.right)
  -- The inner composite is composable: `β(Π_l)⁻¹` starts at `β(c_0) = t(y)`.
  have hs₁ := Eq.trans (Eq.trans (O.reversal_src _ _) hβt) hΛ.symm
  -- The outer composite is composable: the inner one ends at `β(u) = s(μ_u)`.
  have hs₂ := Eq.trans hmid.left (Eq.trans hβs.symm
    (Eq.trans (O.reversal_tgt _ _).symm (O.whiskerL_tgt_base _ _ _ hs₁).symm))
  exact ⟨Eq.trans (O.whiskerL_src_base _ _ _ hs₂) (O.whiskerL_src_base _ _ _ hs₁),
    Eq.trans (O.whiskerL_tgt_base _ _ _ hs₂) hmid.right⟩

/-- **Sources and targets of the cells of the folding map**, second part (blueprint
`lem:folding-cells` (b)). Let `[p, q]` be a thick `d`-run of `T` with chain cells `c_0, …, c_r`, and
`N` the number of lowest marks of its chain. For every natural number `i ≤ N`, `t(Λ_i) = β(c_0)`. -/
theorem foldReturn_tgt (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) :
    ∀ i : Nat, i ≤ S.chainLowCount R → (relCyl O S).cx.model.val.tgt (foldReturn O S R i)
      = (relCyl O S).datum.bot.app _ ((tableGen E T).app _ (R.chainCell 0)) := by
  intro i
  -- Induction on `i`; at `0`, the target of the identity cell `1_{β(c_0)}` is `β(c_0)`.
  induction i with
  | zero => intro _; exact (O.identity_src_tgt _ _).right
  | succ i ih =>
    intro hi
    -- By part (a) with `y = Λ_i`, the cell `Ξ_i⁻¹` ends at `s(Λ_i)`, so `Λ_i ∗_d Ξ_i⁻¹` is
    -- composable and ends at `t(Λ_i) = β(c_0)`.
    have hL := foldStep_src_tgt O S R hi (foldReturn O S R i) (ih (Nat.le_of_lt hi))
    have hcomposable : (relCyl O S).cx.model.val.src (foldReturn O S R i)
        = (relCyl O S).cx.model.val.tgt (O.reversal _ (foldStep O S R i (foldReturn O S R i))) :=
      Eq.trans hL.left.symm (O.reversal_tgt _ _).symm
    exact Eq.trans (O.whiskerL_tgt_base _ _ _ hcomposable) (ih (Nat.le_of_lt hi))

/-- **Sources and targets of the cells of the folding map**, third part (blueprint
`lem:folding-cells` (c)). Let `[p, q]` be a thick `d`-run of `T` with chain cells `c_0, …, c_r`,
and `N` and `l_1, l_2, …` the number and the indices of the lowest marks of its chain. For every
natural number `i < N`, `s(Λ_{i+1}) = θ(c_{l_{i+1}})`. -/
theorem foldReturn_src_succ (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) {i : Nat} (hi : i < S.chainLowCount R) :
    (relCyl O S).cx.model.val.src (foldReturn O S R (i + 1))
      = (relCyl O S).datum.top.app _ ((tableGen E T).app _ (R.chainCell (S.chainLowIndex R i))) := by
  -- By parts (a) and (b), `Ξ_i⁻¹` starts at `θ(c_{l_{i+1}})`, and so does `Λ_i ∗_d Ξ_i⁻¹`.
  have hL := foldStep_src_tgt O S R hi (foldReturn O S R i) (foldReturn_tgt O S R i (Nat.le_of_lt hi))
  have hcomposable : (relCyl O S).cx.model.val.src (foldReturn O S R i)
      = (relCyl O S).cx.model.val.tgt (O.reversal _ (foldStep O S R i (foldReturn O S R i))) :=
    Eq.trans hL.left.symm (O.reversal_tgt _ _).symm
  exact Eq.trans (O.whiskerL_src_base _ _ _ hcomposable) (Eq.trans (O.reversal_src _ _) hL.right)

end VerticalTable

end HomotopyHypothesis.Globular
