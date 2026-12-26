import HomotopyHypothesis.Tables.Chains

/-!
# The run from a position, and the run of a cell

Let `T` be a table of width `k`, with long labels `a_i` for `i ≤ k` and short labels `b_j` for
`j < k`, and let `n` be a natural number. This file formalizes the subsections "The run starting
at a position" and "The run of a cell" of the blueprint section "Runs and chains"
(`sec:tablecells-runs`) of the chapter "Tables and their cells".

The end of the `n`-run from a natural number `p`, written `end_n(p)`, is the least `j` with
`p ≤ j < k` and `b_j < n`, and it is `k` if there is no such `j` (`Table.runEnd`,
`def:table-run-end`). If `p ≤ k`, `a_p ≥ n`, and `b_{p-1} < n` when `p > 0`, then `[p, end_n(p)]`
is an `n`-run (`Table.isRun_runEnd`); and every `n`-run `[p, q]` satisfies `q = end_n(p)`
(`Table.IsRun.eq_runEnd`). These are the parts (a) and (b) of `lem:table-run-end`.

For an `n`-cell `x` of `[T]`, the run of `x` is the unique `n`-run whose `n`-chain contains `x`
(`lem:table-run-cells`), and its first position is written `start(x)` (`Table.runStart`,
`def:table-cell-run`). The run of `x` is `[start(x), end_n(start(x))]`: this interval is an
`n`-run (`Table.isRun_runStart`) and its `n`-chain contains `x` (`Table.inChain_runStart`), the
two assertions of part (a) of `lem:table-cell-run`. Part (b), that `start(x) = p` for every
`n`-run `[p, q]` whose `n`-chain contains `x`, is `Table.runStart_eq_of_inChain`.

The formalization departs from the blueprint in three places.
* `end_n(p)` is the search `firstFrom` of `Prerequisites/ElementaryNat.lean` over the short labels read
  at every natural number, and the statement of `Table.isRun_runEnd` reads `a_p` and `b_{p-1}` in
  the same way (`rem:table-run-end`). Its hypothesis on `b_{p-1}` is stated for every natural
  number `h` with `h + 1 = p`.
* The blueprint proof of `lem:table-run-end` shows that `e = end_n(p)` is, for `p ≤ k`, the only
  natural number with the three properties (i) `p ≤ e ≤ k`, (ii) `b_j ≥ n` for every `j` with
  `p ≤ j < e`, and (iii) `b_e < n` if `e < k`. In the formalization the three properties are the
  specification `firstFrom_spec` of the search, and the uniqueness is its characterization
  `firstFrom_eq_of`; both are proved in `Prerequisites/ElementaryNat.lean` for every property of natural
  numbers.
* `start(x)` is extracted by the axiom of choice from the existence statement
  `Table.exists_run_of_cell` (`lem:table-run-cells` (a)). Only the first position of the run is
  extracted; the last one is `end_n(start(x))`. Every `n`-run whose `n`-chain contains `x` has the
  same first position (`lem:table-run-cells` (b)), so the value does not depend on the extraction
  (`rem:table-cell-run-choice`).

The unfolding equation `Table.runEnd_def` and the property `Table.runStart_spec` from which
`start(x)` is extracted have no blueprint node.

## Background

The long and short labels of `T` at a natural number `i` (`Table.longAt` and `Table.shortAt`, in
`Globular/TableLabels.lean`, `def:table-labels-at`) are `a_i` and `b_i` when `i ≤ k`, respectively
`i < k`, and `0` otherwise. For a property `P` of natural numbers and natural numbers `b` and
`l`, the search `firstFrom P b l` (in `Prerequisites/ElementaryNat.lean`) is the least `j` with
`l ≤ j < b` and `P j`, and it is `b` if there is no such `j`. An interval `[p, q]` is `n`-linked
(`Table.IsLinked`, in `Tables/Runs.lean`, `def:table-run`) if `p ≤ q ≤ k`, `a_i ≥ n` for
`p ≤ i ≤ q`, and `b_i ≥ n` for `p ≤ i < q`; it is an `n`-run (`Table.IsRun`) if it is moreover
maximal under inclusion among the `n`-linked intervals. The `n`-cells of `[T]` form the type
`T.Cells n` (`Globular/TableSet.lean`), and `T.InChain n p q x` (in `Tables/Chains.lean`,
`def:table-run-chain`) says that `x` lies in the `n`-chain `chain_n[p, q]`: that `x = [L_i, y]`
for a position `i` with `p ≤ i ≤ q` and a morphism of globes `y : D_n → D_{a_i}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The end `end_n(p)` of the `n`-run from `p` (blueprint `def:table-run-end`). For a table `T`
of width `k` and natural numbers `n` and `p`, it is the least `j` with `p ≤ j < k` and `b_j < n`,
and it is `k` if there is no such `j`, in particular if `p ≥ k`. The short label `b_j` is read by
`Table.shortAt`, which agrees with `T(S_j)` at the numbers `j < k` that the search inspects. -/
noncomputable def Table.runEnd (T : Table) (n p : Nat) : Nat :=
  firstFrom (fun j => T.shortAt j < n) T.width p

/-- The unfolding equation of `end_n(p)` as the search `firstFrom`, through which proofs apply
the specification and the characterization of the search. -/
theorem Table.runEnd_def (T : Table) (n p : Nat) :
    T.runEnd n p = firstFrom (fun j => T.shortAt j < n) T.width p := rfl

/-- The run starting at a position (blueprint `lem:table-run-end` (a)). Let `T` be a table of
width `k`, let `n` be a natural number, and let `p ≤ k` be a position with `a_p ≥ n` and with
`b_{p-1} < n` if `p > 0`. Then `[p, end_n(p)]` is an `n`-run. The hypothesis `hp` is `p ≤ k`,
written `p < k + 1`; the labels `a_p` and `b_{p-1}` are read by `Table.longAt` and
`Table.shortAt` (`rem:table-run-end`), and the hypothesis `hs` on `b_{p-1}` is stated for every
`j` with `j + 1 = p`. -/
theorem Table.isRun_runEnd (T : Table) {n p : Nat} (hp : p < T.width + 1) (hn : n ≤ T.longAt p)
    (hs : ∀ j : Nat, j + 1 = p → T.shortAt j < n) : T.IsRun n p (T.runEnd n p) := by
  -- Write `e = end_n(p)`. The specification of the search gives the properties (i)–(iii) of the
  -- blueprint proof: `p ≤ e ≤ k`, `b_j ≥ n` for `p ≤ j < e`, and `b_e < n` if `e < k`.
  have hsp := firstFrom_spec (fun j => T.shortAt j < n) (Nat.le_of_lt_succ hp)
  -- First, `[p, e]` is `n`-linked.
  have hlinked : T.IsLinked n p (T.runEnd n p) := by
    refine ⟨hsp.left, Nat.lt_succ_of_le hsp.right.left, ?_, ?_⟩
    · -- The long label `a_p` is at least `n` by hypothesis; a long label `a_i` with `p < i ≤ e`
      -- exceeds the short label `b_{i-1}`, which is at least `n` by (ii).
      intro i hi h1 h2
      cases Nat.eq_or_lt_of_le h1 with
      | inl he =>
        subst he
        rw [T.longAt_of_lt hi] at hn
        exact hn
      | inr hl =>
        refine Exists.elim (Nat.exists_eq_add_of_lt hl) (fun m hm => ?_)
        subst hm
        have hmw : p + m < T.width := Nat.lt_of_succ_lt_succ hi
        have hge : n ≤ T.shortAt (p + m) := Nat.le_of_not_lt
          (hsp.right.right.left (p + m) (Nat.le_add_right p m) (Nat.lt_of_succ_le h2))
        have hlt : T.shortAt (p + m) < T.longAt (p + m + 1) := T.shortAt_lt_longAt_succ hmw
        rw [T.longAt_of_lt hi] at hlt
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt hge hlt)
    · intro i hi h1 h2
      have hge : n ≤ T.shortAt i := Nat.le_of_not_lt (hsp.right.right.left i h1 h2)
      rw [T.shortAt_of_lt hi] at hge
      exact hge
  -- Finally, the hypothesis on `b_{p-1}` and property (iii) are the remaining hypotheses of
  -- `lem:table-run-ends` (a).
  refine Table.IsRun.of_ends hlinked (fun i hi he => ?_) (fun hq => ?_)
  · have h := hs i he
    rw [T.shortAt_of_lt hi] at h
    exact h
  · have h : T.shortAt (T.runEnd n p) < n := hsp.right.right.right hq
    rw [T.shortAt_of_lt hq] at h
    exact h

/-- The run starting at a position (blueprint `lem:table-run-end` (b)). Let `T` be a table, and
let `n`, `p` and `q` be natural numbers such that `[p, q]` is an `n`-run. Then `q = end_n(p)`. -/
theorem Table.IsRun.eq_runEnd {T : Table} {n p q : Nat} (R : T.IsRun n p q) :
    q = T.runEnd n p := by
  -- The number `q` has the properties (i)–(iii) of the blueprint proof, and the characterization
  -- of the search gives `end_n(p) = q`. Property (i) holds because `p ≤ q ≤ k`, property (ii)
  -- because `[p, q]` is `n`-linked, and property (iii) by `lem:table-run-ends` (b).
  refine (firstFrom_eq_of (fun j => T.shortAt j < n) R.linked.le
    (Nat.le_of_lt_succ R.linked.lt_width) ?_ ?_).symm
  · intro i h1 h2 hlt
    have hiw : i < T.width :=
      Nat.lt_of_lt_of_le h2 (Nat.le_of_lt_succ R.linked.lt_width)
    have hge : n ≤ T.label (Sum.inr ⟨i, hiw⟩) := R.linked.short i hiw h1 h2
    rw [T.shortAt_of_lt hiw] at hlt
    exact Nat.not_le_of_gt hlt hge
  · intro hq
    show T.shortAt q < n
    rw [T.shortAt_of_lt hq]
    exact R.short_lt_end hq

/-- The first position `start(x)` of the run of an `n`-cell `x` (blueprint `def:table-cell-run`).
For a table `T`, a natural number `n` and `x ∈ [T]_n`, the run of `x` is the unique `n`-run
`[p, q]` with `x ∈ chain_n[p, q]` (`lem:table-run-cells` (c)), and `start(x)` is its first
position `p`. The number `p` is extracted by the axiom of choice from the existence statement
`Table.exists_run_of_cell` (`lem:table-run-cells` (a)); `Table.runStart_eq_of_inChain` shows that
it is the first position of every `n`-run whose `n`-chain contains `x`
(`rem:table-cell-run-choice`). -/
noncomputable def Table.runStart (T : Table) {n : Nat} (x : T.Cells n) : Nat :=
  Classical.choose (T.exists_run_of_cell x)

/-- The property from which `start(x)` is extracted: for some natural number `q`, the interval
`[start(x), q]` is an `n`-run whose `n`-chain contains `x`. The proofs of `lem:table-cell-run`
start from it. -/
theorem Table.runStart_spec (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ q : Nat, T.IsRun n (T.runStart x) q ∧ T.InChain n (T.runStart x) q x :=
  Classical.choose_spec (T.exists_run_of_cell x)

/-- The run of a cell, characterized (blueprint `lem:table-cell-run` (b)). Let `T` be a table, let
`n`, `p` and `q` be natural numbers such that `[p, q]` is an `n`-run, and let `x ∈ [T]_n` with
`x ∈ chain_n[p, q]`. Then `start(x) = p`. -/
theorem Table.runStart_eq_of_inChain {T : Table} {n p q : Nat} {x : T.Cells n}
    (R : T.IsRun n p q) (hx : T.InChain n p q x) : T.runStart x = p :=
  -- `lem:table-run-cells` (b), applied to the run `[start(x), q_0]` extracted for `x` and to the
  -- run `[p, q]`.
  Exists.elim (T.runStart_spec x) (fun _ h0 => (h0.left.eq_of_inChain R h0.right hx).left)

/-- The run of a cell, characterized (blueprint `lem:table-cell-run` (a), first assertion). Let
`T` be a table, let `n` be a natural number, and let `x ∈ [T]_n`. Then the interval
`[start(x), end_n(start(x))]` is an `n`-run. -/
theorem Table.isRun_runStart (T : Table) {n : Nat} (x : T.Cells n) :
    T.IsRun n (T.runStart x) (T.runEnd n (T.runStart x)) :=
  -- The run `[start(x), q_0]` extracted for `x` has `q_0 = end_n(start(x))` by
  -- `lem:table-run-end` (b).
  Exists.elim (T.runStart_spec x) (fun q0 h0 => by
    rw [← h0.left.eq_runEnd]
    exact h0.left)

/-- The run of a cell, characterized (blueprint `lem:table-cell-run` (a), second assertion). Let
`T` be a table, let `n` be a natural number, and let `x ∈ [T]_n`. Then
`x ∈ chain_n[start(x), end_n(start(x))]`. -/
theorem Table.inChain_runStart (T : Table) {n : Nat} (x : T.Cells n) :
    T.InChain n (T.runStart x) (T.runEnd n (T.runStart x)) x :=
  -- As for `Table.isRun_runStart`: the extracted run `[start(x), q_0]` has
  -- `q_0 = end_n(start(x))` by `lem:table-run-end` (b).
  Exists.elim (T.runStart_spec x) (fun q0 h0 => by
    rw [← h0.left.eq_runEnd]
    exact h0.right)

end HomotopyHypothesis.Globular
