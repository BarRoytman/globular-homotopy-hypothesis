import HomotopyHypothesis.GlobeCylinders.BallCylinders
import HomotopyHypothesis.GlobeCylinders.CancellationTop
import HomotopyHypothesis.GlobeCylinders.ReversalExists
import HomotopyHypothesis.GlobeCylinders.Fillers
import HomotopyHypothesis.GlobeCylinders.BottomComplex
import HomotopyHypothesis.BallLifting.SphereChains

/-!
# Fillers in the target of a weak equivalence

This file formalizes `lem:weq-target-fillers` and `cor:globe-cylinder-fillers` (section "The ball
cylinders of models", `sec:globecylinders-ballcylinders`). Let `Θ` be a globular completion, `E` a
presented extension over `Θ` with composition operations `O` on its globular extension, such that
the globular extension has fillers and `O` has left-inverse cells, and `Φ` a consistent filler set
on `E` defined at every marked generator. If `i : A → Y` is a weak equivalence of models and `A`
has fillers, then `Y` has fillers (`hasCellFillers_of_isWeakEquivalence`). In particular every
cylinder `Cyl(D^n, ∅)` of a globe has fillers (`hasCellFillers_globeCyl`), since its bottom is a
weak equivalence out of `D^n`.

The proof follows the blueprint. For two parallel `n`-cells `c`, `c'` of `Y`, let `u = g_c ∘ b_n`
be their common boundary. The cylinders of models (`modelBallCylinders`, with constant cells chosen
by `lem:constant-homotopy-cells` (1)) connect `u` by a finite sequence of boundary homotopies, the
sphere homotopies of these cylinders, to a morphism `i ∘ u'` (`lem:sphere-chain-of-ball-lifting`,
for `i`, which lies in `W^→(S)` by `lem:ball-lifting-halves`). Over `i ∘ u'` two cells are joined by
a cell (`lem:weq-relative-fillers`). One step back along a boundary homotopy `K`, two
cells `y`, `y'` whose boundary is the bottom of `K` have conjugates `y^K`, `y'^K` whose boundary is
the top of `K` (`lem:boundary-conjugate` (a)); a cell between the conjugates is carried back to a
cell from `y` to `y'` (`lem:backward-transport-cells`, with reversal cells chosen by
`lem:reversal-cells` (1)). The induction runs along the relation of `def:sphere-chain`
(`exists_cell_of_isConnected`); there is no induction on the dimension.

## Background

`HasCellFillers Y` (`PresentedComplexes/SumCompare.lean`, `def:model-fillers`) says that for every
parallel pair of cells `c`, `c'` of `Y` there is a cell from `c` to `c'`. `IsWeakEquivalence i`
(`def:weak-equivalence`) is the lifting criterion. `BallCylinders.IsConnected Cy u v`
(`BallLifting/SphereChains.lean`, `def:sphere-chain`) says that `u` is connected to `v` by sphere
homotopies for the cylinders `Cy`: `u = v`, or there is a finite sequence of morphisms
`K_j : Cyl(S^n) → Y` from `u` to `v`, each starting where the previous one ends. A morphism of
models `homOfCell y : D^n → Y` names the cell `y` (`def:globe-model-maps`), and `g_y ∘ b_n` is the
morphism out of `∂D^n` that carries the universal boundary datum to the boundary of `y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular FillerSet GlobeCylinders

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- One step back along a boundary homotopy (the step of the proof of `lem:weq-target-fillers`; no
node of its own). Under the standing hypotheses, let `(F, R)` be a family of reversal cells and
`K : Cyl(∂D^n, ∅) → Y`. If any two `n`-cells of `Y` whose boundary is the top of `K` are joined by a
cell, then so are any two `n`-cells `y`, `y'` whose boundary is the bottom of `K`: their conjugates
by `K` have the top of `K` as boundary (`lem:boundary-conjugate` (a)), and the backward transport
along `K` of a cell from `y^K` to `y'^K` runs from `y` to `y'` (`lem:backward-transport-cells`). -/
theorem exists_cell_of_bdryConj (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : ∀ z z' : Y.val.Cell n,
      (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n)
          = (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top →
        (modelCat E.ext).comp (homOfCell z') ((boundaryInclusionFamily E.ext).map n)
            = (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top →
          ∃ h : Y.val.Cell (n + 1), Y.val.src h = z ∧ Y.val.tgt h = z')
    (y y' : Y.val.Cell n)
    (hy : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell y) ((boundaryInclusionFamily E.ext).map n))
    (hy' : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell y') ((boundaryInclusionFamily E.ext).map n)) :
    ∃ h : Y.val.Cell (n + 1), Y.val.src h = y ∧ Y.val.tgt h = y' := by
  -- The conjugates by `K` have the top of `K` as boundary, so a cell joins them.
  have hφ : ∃ φ : Y.val.Cell (n + 1), Y.val.src φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) y ∧
      Y.val.tgt φ = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) y' :=
    hK _ _ (bdryConj_bdry hΘ Φ hΦ htot K y hy) (bdryConj_bdry hΘ Φ hΦ htot K y' hy')
  -- Its backward transport along `K` runs from `y` to `y'`.
  refine Exists.elim hφ (fun φ hφ' => ?_)
  exact ⟨backTransport hΘ Φ hΦ htot F R hFR K y y' hy hy' φ,
    backTransport_src_tgt hΘ Φ hΦ htot F R hFR K y y' hy hy' φ hφ'.1 hφ'.2⟩

/-- Fillers carried back along boundary homotopies (the descending induction of the
proof of `lem:weq-target-fillers`; no node of its own). Under the hypotheses of
`exists_cell_of_bdryConj`, let `χ` be a family of constant cells and `u`, `v : ∂D^n → Y` with `u`
connected to `v` by sphere homotopies for the cylinders of models. If any two `n`-cells of `Y` with
boundary `v` are joined by a cell, then so are any two `n`-cells with boundary `u`. Induction on the
relation: for `v = u` it is the hypothesis, and a last step by `K` is `exists_cell_of_bdryConj`. -/
theorem exists_cell_of_isConnected (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    (F R : (k : Nat) → (globeCyl hΘ Φ hΦ htot k).cx.model.val.Cell (k + 1))
    (hFR : IsReversalCells hΘ Φ hΦ htot F R) {n : Nat} {Y : Mod E.ext}
    {u v : (modelCat E.ext).Hom ((modelBallShapes E.ext).sphere n) Y}
    (h : (modelBallCylinders hΘ Φ hΦ htot χ hχ).IsConnected u v)
    (hv : ∀ z z' : Y.val.Cell n,
      (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n) = v →
        (modelCat E.ext).comp (homOfCell z') ((boundaryInclusionFamily E.ext).map n) = v →
          ∃ h : Y.val.Cell (n + 1), Y.val.src h = z ∧ Y.val.tgt h = z') :
    ∀ z z' : Y.val.Cell n,
      (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n) = u →
        (modelCat E.ext).comp (homOfCell z') ((boundaryInclusionFamily E.ext).map n) = u →
          ∃ h : Y.val.Cell (n + 1), Y.val.src h = z ∧ Y.val.tgt h = z' := by
  revert hv
  induction h with
  | refl => exact fun hv => hv
  | step _ K hK ih =>
    intro hv
    -- Over the bottom `u'` of the last step `K`, cells are joined by carrying them back along `K`.
    refine ih (fun z z' hz hz' => ?_)
    exact exists_cell_of_bdryConj hΘ Φ hΦ htot F R hFR K hv z z' (Eq.trans hK hz.symm)
      (Eq.trans hK hz'.symm)

/-- **Fillers in the target of a weak equivalence** (blueprint `lem:weq-target-fillers`). Let `Θ` be
a globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, such that the globular extension has fillers (`hfill`) and `O` has left-inverse
cells (`hO`), and `Φ` a consistent filler set on `E` defined at every marked generator. Let
`i : A → Y` be a weak equivalence of models of `E` such that `A` has fillers. Then `Y` has fillers.
The filler set `Φ` enters only the proof, through the cylinders. -/
theorem hasCellFillers_of_isWeakEquivalence (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) (hfill : HasFillers E.ext)
    (hO : O.HasLeftInverseCells) {A Y : Mod E.ext} {i : (modelCat E.ext).Hom A Y}
    (hi : IsWeakEquivalence i) (hA : HasCellFillers A) : HasCellFillers Y := by
  intro n c c' hcc'
  refine Exists.elim (exists_isConstantCells (E := E.ext) (O := O) hfill) (fun χ hχ => ?_)
  refine Exists.elim (exists_isReversalCells hΘ Φ hΦ htot hfill hO) (fun F hF => ?_)
  refine Exists.elim hF (fun R hFR => ?_)
  -- Step 1: the boundary `u = g_c ∘ b_n` is connected to a morphism `i ∘ u'`.
  have hW : (modelBallShapes E.ext).HasBallLifting i := (isWeakEquivalence_iff_hasBallLifting i).mp hi
  refine Exists.elim (BallCylinders.exists_isConnected_of_hasBallLifting
    (modelBallCylinders hΘ Φ hΦ htot χ hχ) hW.toImage n
    ((modelCat E.ext).comp (homOfCell c) ((boundaryInclusionFamily E.ext).map n)))
    (fun u' hu' => ?_)
  -- Step 2: over `i ∘ u'`, two cells are joined by a cell (`lem:weq-relative-fillers`, at the
  -- boundary datum `u'(u_n)` of `A`).
  have hend : ∀ z z' : Y.val.Cell n,
      (modelCat E.ext).comp (homOfCell z) ((boundaryInclusionFamily E.ext).map n)
          = (modelCat E.ext).comp i u' →
        (modelCat E.ext).comp (homOfCell z') ((boundaryInclusionFamily E.ext).map n)
            = (modelCat E.ext).comp i u' →
          ∃ h : Y.val.Cell (n + 1), Y.val.src h = z ∧ Y.val.tgt h = z' := fun z z' hz hz' =>
    cell_of_isWeakEquivalence_of_hasCellFillers O hi hA
      (Presheaf.Bdry.map u' n (bdryModelBdry E.ext n)) z z'
      ((homOfCell_comp_bdryIncl_eq_iff z i u').mp hz) ((homOfCell_comp_bdryIncl_eq_iff z' i u').mp hz')
  -- Step 3: the cell `c'` has the boundary `u` of `c`.
  have hb : Y.val.bdryOf n c = Presheaf.Bdry.map
      ((modelCat E.ext).comp (homOfCell c) ((boundaryInclusionFamily E.ext).map n)) n
        (bdryModelBdry E.ext n) := (homOfCell_comp_bdry_eq_iff c _).mp rfl
  have hc' : (modelCat E.ext).comp (homOfCell c') ((boundaryInclusionFamily E.ext).map n)
      = (modelCat E.ext).comp (homOfCell c) ((boundaryInclusionFamily E.ext).map n) :=
    (homOfCell_comp_bdry_eq_iff c' _).mpr
      (Eq.trans (Presheaf.bdryOf_eq_of_parallel n c c' hcc').symm hb)
  -- Step 4: back along the boundary homotopies to `u`.
  exact exists_cell_of_isConnected hΘ Φ hΦ htot χ hχ F R hFR hu' hend c c' rfl hc'

end HomotopyHypothesis.Model

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The cylinder of a globe has fillers** (blueprint `cor:globe-cylinder-fillers`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, such that the globular extension has fillers and `O` has left-inverse cells, and
`Φ` a consistent filler set on `E` defined at every marked generator. For every `n ≥ 0` the
cylinder `Cyl(D^n, ∅)` has fillers: its bottom `D^n → Cyl(D^n, ∅)` is a weak equivalence
(`lem:cylinder-bottom-source-complex` (2)) and `D^n` has fillers (`lem:representable-fillers`). -/
theorem hasCellFillers_globeCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (hfill : HasFillers E.ext) (hO : O.HasLeftInverseCells) (n : Nat) :
    HasCellFillers (globeCyl hΘ Φ hΦ htot n).cx.model :=
  hasCellFillers_of_isWeakEquivalence hΘ Φ hΦ htot hfill hO
    ((globeCyl hΘ Φ hΦ htot n).isWeakEquivalence_bot hO hΦ htot)
    (hasCellFillers_yonedaModel hfill (E.ext.incl.obj n))

end HomotopyHypothesis.GlobeCylinders
