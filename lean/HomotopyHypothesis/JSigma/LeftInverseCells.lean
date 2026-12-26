import HomotopyHypothesis.Coherator.Coherator
import HomotopyHypothesis.Coherator.IdentityCells
import HomotopyHypothesis.Models.Boundary
import HomotopyHypothesis.PresentedComplexes.SumCompare

/-!
# Left-inverse cells

This file formalizes the section "Left-inverse cells" (`sec:jsigma-left-inverse-cells`) of the blueprint
chapter "Relative J_σ-cell complexes are weak equivalences" (`ch:jsigma`). Composition operations
`O` on a globular extension `E` have left-inverse cells (`CompositionOps.HasLeftInverseCells`,
`def:left-inverse-cells`) if every `(n+1)`-cell `c` of every model of `E` has a left-inverse cell, an
`(n+2)`-cell from the composite `c⁻¹ ∗_n c` to the identity cell `1_{src c}`. If every parallel pair
of cells of `E` has a filler, every family of composition operations on `E` has left-inverse cells
(`CompositionOps.hasLeftInverseCells_of_hasFillers`, `lem:fillers-left-inverse-cells`, restated in
`Main.lean`).

The formalization follows the blueprint. The composite `c⁻¹ ∗_n c` of two `(n+1)`-cells along
dimension `n` is the case `j = n`, `b = n + 1` of the composite `m ∗_j x` of
`def:ops-composites` (1), written `O.whiskerL Y (Nat.lt_succ_self n) m x`; the proof `n < n + 1`
is the hypothesis `j < b` of that definition.

## Background

Composition operations `O : CompositionOps E` (`Coherator/CompositionOps.lean`,
`def:composition-operations`) are cells of `E` that compute, in every model `Y` of `E`, the
composites `O.whiskerL Y h m x = m ∗_j x` (`def:ops-composites` (1)), the reversals
`O.reversal Y m = m⁻¹` (`def:ops-composites` (3)) and the identity cells `O.identity Y y = 1_y`
(`Coherator/IdentityCells.lean`, `def:ops-identity-cells`). For a model `Y : Mod E`,
`Y.val.Cell n` is the set of `n`-cells of `Y` and `Y.val.src`, `Y.val.tgt` are the source and the
target (`def:presheaf-cell`). `HasFillers E` (`Globular/Cell.lean`, `def:has-fillers`) says that
every parallel pair of cells of `E` (`def:parallel-pair`) has a filler; then every representable
model, in particular the globe model `D^{n+1}`, has fillers in the sense of `def:model-fillers`
(`hasCellFillers_yonedaModel`, `PresentedComplexes/SumCompare.lean`, `lem:representable-fillers`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}

/-- **Left-inverse cells** (blueprint `def:left-inverse-cells`). Let `E` be a globular extension and
`O` composition operations on `E`. The operations `O` have left-inverse cells if for every model `Y`
of `E`, every `n ≥ 0` and every `(n+1)`-cell `c` of `Y` there is an `(n+2)`-cell `u` of `Y`, a
left-inverse cell of `c`, with `src(u) = c⁻¹ ∗_n c` and `tgt(u) = 1_{src(c)}`, the composite, the
reversal and the identity cell computed with `O`. -/
def CompositionOps.HasLeftInverseCells (O : CompositionOps E) : Prop :=
  ∀ (Y : Mod E) (n : Nat) (c : Y.val.Cell (n + 1)), ∃ u : Y.val.Cell (n + 2),
    Y.val.src u = O.whiskerL Y (Nat.lt_succ_self n) (O.reversal Y c) c ∧
      Y.val.tgt u = O.identity Y (Y.val.src c)

/-- **Fillers give left-inverse cells** (blueprint `lem:fillers-left-inverse-cells`; restated in
`Main.lean`). Let `E` be a globular
extension in which every parallel pair of cells has a filler (`hE`). Then every family `O` of
composition operations on `E` has left-inverse cells. -/
theorem CompositionOps.hasLeftInverseCells_of_hasFillers (hE : HasFillers E) (O : CompositionOps E) :
    O.HasLeftInverseCells := by
  intro Y n c
  -- Step 1: in the globe model `D^{n+1}`, the generic cell `ι` gives the cells `ι⁻¹ ∗_n ι` and
  -- `1_{src(ι)}`, both from `src(ι)` to `src(ι)` (`lem:ops-composites-faces` (1),
  -- `lem:ops-reversal-faces` (1), `lem:ops-identity-faces` (1)).
  have hc : (globeModel E (n + 1)).val.src (O.reversal (globeModel E (n + 1)) (globeCell E (n + 1)))
      = (globeModel E (n + 1)).val.tgt (globeCell E (n + 1)) :=
    O.reversal_src (globeModel E (n + 1)) (globeCell E (n + 1))
  have hs : (globeModel E (n + 1)).val.src (O.whiskerL (globeModel E (n + 1)) (Nat.lt_succ_self n)
        (O.reversal (globeModel E (n + 1)) (globeCell E (n + 1))) (globeCell E (n + 1)))
      = (globeModel E (n + 1)).val.src (globeCell E (n + 1)) :=
    O.whiskerL_src_base (globeModel E (n + 1)) _ _ hc
  have ht : (globeModel E (n + 1)).val.tgt (O.whiskerL (globeModel E (n + 1)) (Nat.lt_succ_self n)
        (O.reversal (globeModel E (n + 1)) (globeCell E (n + 1))) (globeCell E (n + 1)))
      = (globeModel E (n + 1)).val.src (globeCell E (n + 1)) :=
    Eq.trans (O.whiskerL_tgt_base (globeModel E (n + 1)) _ _ hc)
      (O.reversal_tgt (globeModel E (n + 1)) (globeCell E (n + 1)))
  have hid := O.identity_src_tgt (globeModel E (n + 1))
    ((globeModel E (n + 1)).val.src (globeCell E (n + 1)))
  -- Step 2: the two cells are parallel, and the globe model `D^{n+1}` is the representable model on
  -- `ι(D_{n+1})`, which has fillers (`lem:representable-fillers`); so they have a filler `φ`.
  have hpar : (globeModel E (n + 1)).val.Parallel (n + 1)
      (O.whiskerL (globeModel E (n + 1)) (Nat.lt_succ_self n)
        (O.reversal (globeModel E (n + 1)) (globeCell E (n + 1))) (globeCell E (n + 1)))
      (O.identity (globeModel E (n + 1)) ((globeModel E (n + 1)).val.src (globeCell E (n + 1)))) :=
    ⟨Eq.trans hs hid.1.symm, Eq.trans ht hid.2.symm⟩
  refine Exists.elim (hasCellFillers_yonedaModel hE (E.incl.obj (n + 1)) (n + 1) _ _ hpar)
    (fun φ hφ => ?_)
  -- Step 3: the morphism of models `⟨c⟩ : D^{n+1} → Y` naming `c` sends `ι` to `c`
  -- (`lem:globe-model-represents`) and commutes with sources and targets
  -- (`lem:presheaf-map-src-tgt`), composites and reversals (`lem:ops-composites-natural`) and
  -- identity cells (`lem:ops-identity-faces` (2)); so it carries the filler to a left-inverse cell
  -- of `c`.
  have hι : (homOfCell (X := Y.val) c).app _ (globeCell E (n + 1)) = c := homOfCell_globeCell c
  refine ⟨(homOfCell (X := Y.val) c).app _ φ, ?_, ?_⟩
  · refine Eq.trans (Presheaf.map_src (homOfCell (X := Y.val) c) φ).symm ?_
    refine Eq.trans (congrArg ((homOfCell (X := Y.val) c).app _) hφ.1) ?_
    refine Eq.trans (O.whiskerL_map (homOfCell (X := Y.val) c) (Nat.lt_succ_self n) _ _ hc) ?_
    rw [O.reversal_map (homOfCell (X := Y.val) c), hι]
  · refine Eq.trans (Presheaf.map_tgt (homOfCell (X := Y.val) c) φ).symm ?_
    refine Eq.trans (congrArg ((homOfCell (X := Y.val) c).app _) hφ.2) ?_
    refine Eq.trans (O.identity_map (homOfCell (X := Y.val) c) _) ?_
    rw [Presheaf.map_src (homOfCell (X := Y.val) c), hι]

end HomotopyHypothesis.Globular
