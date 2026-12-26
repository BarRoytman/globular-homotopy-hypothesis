import HomotopyHypothesis.WeakEquivalences.Definition
import HomotopyHypothesis.PresentedComplexes.SumCompare

/-!
# Fillers relative to a weak equivalence

This file formalizes the section "Fillers relative to a weak equivalence"
(`sec:globecylinders-fillers`) of the blueprint chapter "Cylinders of globes and boundaries"
(`ch:globecylinders`): Lemma `lem:weq-relative-fillers`
(`cell_of_isWeakEquivalence_of_hasCellFillers`). Let `E` be a globular extension with composition
operations `O`, and `i : X → Y` a weak equivalence of models of `E` whose source `X` has fillers.
Two `n`-cells `c`, `c'` of `Y` whose boundaries are both the image `i(δ)` of one boundary datum `δ`
of `X` are joined by an `(n+1)`-cell of `Y` from `c` to `c'`.

The formalization follows the blueprint: the lifting criterion for `i` at `(δ, c)` gives `a` and a
cell `u` from `c` to `i(a)`, and at `(δ, c')` it gives `a'` and a cell `v` from `i(a')` to `c'`; the
cells `a` and `a'` have the same boundary `δ`, so they are parallel and `X` has a cell `k` from `a`
to `a'`; the wanted cell is the composite `v ∗_n (i(k) ∗_n u)` along dimension `n`.

## Background

`IsWeakEquivalence i` (`WeakEquivalences/Definition.lean`, `def:weak-equivalence`) is the lifting
criterion: for every `n`, every boundary datum `β ∈ ∂_n X` and every `n`-cell `b` of `Y` with
`∂b = i(β)` there are an `n`-cell `a` of `X` with `∂a = β` and `(n+1)`-cells of `Y` from `b` to
`i(a)` and from `i(a)` to `b`. `HasCellFillers X` (`PresentedComplexes/SumCompare.lean`,
`def:model-fillers`) says that every parallel pair of cells of `X` has a filler. For composition
operations `O` (`def:composition-operations`), `O.whiskerL Y (Nat.lt_succ_self n) m x` is the
composite `m ∗_n x` of two `(n+1)`-cells of `Y` along dimension `n` (`def:ops-composites` (1)),
which runs from `src x` to `tgt m` when `src m = tgt x` (`lem:ops-composites-faces` (1)).
`Presheaf.Bdry.map i n δ` is the image `i(δ)` of a boundary datum, and `Y.val.bdryOf n c` the
boundary `∂c` of a cell.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Fillers relative to a weak equivalence** (blueprint `lem:weq-relative-fillers`). Let `E` be a
globular extension with composition operations `O`, `X` and `Y` models of `E`, and `i : X → Y` a
weak equivalence (`hi`) such that `X` has fillers (`hX`). For every `n ≥ 0`, every boundary datum
`δ ∈ ∂_n X` and all `n`-cells `c`, `c'` of `Y` with `∂c = i(δ)` (`hc`) and `∂c' = i(δ)` (`hc'`),
there is an `(n+1)`-cell `h` of `Y` with `src(h) = c` and `tgt(h) = c'`. -/
theorem cell_of_isWeakEquivalence_of_hasCellFillers (O : CompositionOps E) {X Y : Mod E}
    {i : (modelCat E).Hom X Y} (hi : IsWeakEquivalence i) (hX : HasCellFillers X) {n : Nat}
    (δ : X.val.Bdry n) (c c' : Y.val.Cell n) (hc : Y.val.bdryOf n c = Presheaf.Bdry.map i n δ)
    (hc' : Y.val.bdryOf n c' = Presheaf.Bdry.map i n δ) :
    ∃ h : Y.val.Cell (n + 1), Y.val.src h = c ∧ Y.val.tgt h = c' := by
  -- Step 1: the lifting criterion at `(δ, c)` gives `a` with `∂a = δ` and a cell `u` from `c` to
  -- `i(a)`; at `(δ, c')` it gives `a'` with `∂a' = δ` and a cell `v` from `i(a')` to `c'`.
  refine Exists.elim (hi n δ c hc) (fun a ha => Exists.elim ha.2.1 (fun u hu => ?_))
  refine Exists.elim (hi n δ c' hc') (fun a' ha' => Exists.elim ha'.2.2 (fun v hv => ?_))
  -- Step 2: `a` and `a'` have the boundary `δ`, so they are parallel (`lem:presheaf-parallel-bdry`),
  -- and `X` has a cell `k` from `a` to `a'`; its image `i(k)` runs from `i(a)` to `i(a')`
  -- (`lem:presheaf-map-src-tgt`).
  have hpar : X.val.Parallel n a a' :=
    Presheaf.parallel_of_bdryOf_eq n a a' (Eq.trans ha.1 ha'.1.symm)
  refine Exists.elim (hX n a a' hpar) (fun k hk => ?_)
  have hks : Y.val.src (i.app _ k) = i.app _ a :=
    Eq.trans (Presheaf.map_src i k).symm (congrArg (i.app _) hk.1)
  have hkt : Y.val.tgt (i.app _ k) = i.app _ a' :=
    Eq.trans (Presheaf.map_tgt i k).symm (congrArg (i.app _) hk.2)
  -- Step 3: the composite `w = i(k) ∗_n u` runs from `c` to `i(a')`, and `v ∗_n w` from `c` to
  -- `c'` (`lem:ops-composites-faces` (1)).
  have h₁ : Y.val.src (i.app _ k) = Y.val.tgt u := Eq.trans hks hu.2.symm
  have hws : Y.val.src (O.whiskerL Y (Nat.lt_succ_self n) (i.app _ k) u) = c :=
    Eq.trans (O.whiskerL_src_base Y _ _ h₁) hu.1
  have hwt : Y.val.tgt (O.whiskerL Y (Nat.lt_succ_self n) (i.app _ k) u) = i.app _ a' :=
    Eq.trans (O.whiskerL_tgt_base Y _ _ h₁) hkt
  have h₂ : Y.val.src v = Y.val.tgt (O.whiskerL Y (Nat.lt_succ_self n) (i.app _ k) u) :=
    Eq.trans hv.1 hwt.symm
  exact ⟨O.whiskerL Y (Nat.lt_succ_self n) v (O.whiskerL Y (Nat.lt_succ_self n) (i.app _ k) u),
    Eq.trans (O.whiskerL_src_base Y _ _ h₂) hws, Eq.trans (O.whiskerL_tgt_base Y _ _ h₂) hv.2⟩

end HomotopyHypothesis.Model
