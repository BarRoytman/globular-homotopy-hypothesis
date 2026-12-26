import HomotopyHypothesis.Tables.ChainList
import HomotopyHypothesis.PresentedComplexes.Representables
import HomotopyHypothesis.Coherator.Composites

/-!
# Chain paths

Let `E` be a globular extension with composition operations `O`, let `T` be a table, `n` a
natural number and `[p, q]` a thick `n`-run of `T` with chain length `r`, chain cells
`c_0, …, c_r` and links `e_1, …, e_r`, read in the representable `D^T` of `T` over `E` as
generating cells. For `i < l ≤ r`, the chain path from `c_l` to `c_i` is the `(n+1)`-cell

  `Π_{l,i} = e_{i+1} ∗_n (e_{i+2} ∗_n (⋯ ∗_n e_l))`

of `D^T`, with the composites bracketed from the right and computed with `O`. This file defines
the chain paths and proves `Π_{l,i} : c_l ⇒ c_i`.

It formalizes the blueprint section "Chain paths" (`sec:relcylinders-chainpaths`): the definition
`def:chain-path` (`chainPath`, with its two defining equations `chainPath_zero` and
`chainPath_succ`) and part (b) of the lemma `lem:chain-path` (`chainPath_src`, `chainPath_tgt`).
The proof is the one of the blueprint: a single induction on `l - i`, for all `i` at once, proves
both equations of part (b) together (`chainPath_src_tgt`). The faces of a link in `D^T` come from
`lem:table-chain-links` through the generating cells (`tableGen_src`, `tableGen_tgt`), and the
faces of a composite from `lem:ops-composites-faces` (1).

The formalization departs from the blueprint as recorded in `rem:chain-path-encoding`. Chain paths
are indexed by pairs `(k, i)` of natural numbers with `l = i + k + 1`, so `chainPath O R k i` is
`Π_{i+k+1, i}`, and they are defined by structural recursion on `k`. They are defined at every
pair `(k, i)`, with no bound by the chain length, because the links are defined at every natural
number and the composites are total functions; the values with `i + k + 1 > r` occur in no
statement. The hypothesis `i < l ≤ r` of `lem:chain-path` becomes `i + k + 1 ≤ r`. Part (a) of
`lem:chain-path`, the equation `s(e_{i+1}) = t(Π_{l,i+1})` that makes the composite
`e_{i+1} ∗_n Π_{l,i+1}` defined, is not stated separately: the inductive step of
`chainPath_src_tgt` proves it before applying `lem:ops-composites-faces` (1).

The main declarations are `chainPath`, `chainPath_src` and `chainPath_tgt`. The files of
`VerticalTable/` also use `chainPath_src_tgt`, `tableGen_src` and `tableGen_tgt`.

## Background

A thick `n`-run `[p, q]` of `T` (`Table.IsThickRun n p q`, in `Tables/SubBlocks.lean`,
`def:table-thick-run`) is an `n`-run with `a_i > n` for every position `i` with `p ≤ i ≤ q`; the
statements of this file take a proof `R` of it. The chain length `r = T.chainLength n p q` (same
file, `def:table-sub-blocks`) is the number of sub-blocks of `[p, q]` at level `n`. The chain
cells `c_i = R.chainCell i` and the links `e_i = R.chainLink i` (`Tables/ChainList.lean`,
`def:table-chain-cells`) are `n`-cells and `(n+1)`-cells of `[T]`, defined at every natural number
`i` (`rem:table-chain-cells-total`), with `e_i : c_i ⇒ c_{i-1}` for `1 ≤ i ≤ r`
(`lem:table-chain-links`). For a cell `e` of `[T]` of dimension `m + 1` and a label `ε`,
`gsFace T.cellSet (Nat.lt_succ_self m) ε e` (`Globular/GlobeFace.lean`, `def:gs-faces`) is the face
`ε_{m,m+1}^* e`: the source `s(e)` for `ε = σ` and the target `t(e)` for `ε = τ`.

The representable `D^T = tableRep E T` of `T` over `E` (`PresentedComplexes/Representables.lean`,
`def:table-representable`) is the representable model on the vertex of the chosen cocone of `T`,
and `tableGen E T : [T] → D^T` is the morphism of globular sets whose values are the generating
cells of `D^T`. For composition operations `O` on `E` (`Globular.CompositionOps`, in
`Coherator/CompositionOps.lean`, `def:composition-operations`) and `(n+1)`-cells `m` and `x`
of a model `Y` with `s(m) = t(x)`, `O.whiskerL Y (Nat.lt_succ_self n) m x`
(`Coherator/Composites.lean`, `def:ops-composites` (1)) is the composite `m ∗_n x`; it is
a total function, with the value `x` when `s(m) ≠ t(x)` (`rem:ops-composites-encoding`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Chain paths** (blueprint `def:chain-path`). Let `E` be a globular extension with composition
operations `O`, `T` a table, `n` a natural number and `[p, q]` a thick `n`-run of `T` with links
`e_1, e_2, …`, read in `D^T` as generating cells. For natural numbers `k` and `i`,
`chainPath O R k i` is the chain path `Π_{i+k+1, i}` from `c_{i+k+1}` to `c_i`, the `(n+1)`-cell of
`D^T` defined by recursion on `k` by

  `Π_{i+1, i} = e_{i+1}`,  `Π_{i+k+2, i} = e_{i+1} ∗_n Π_{i+k+2, i+1}`,

the composite being computed with `O`. The blueprint defines `Π_{l,i}` only for `i < l ≤ r`, with
`r` the chain length; here it is defined at every pair `(k, i)`, and the values with
`i + k + 1 > r` occur in no statement (`rem:chain-path-encoding`). -/
noncomputable def chainPath (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) : Nat → Nat → (tableRep E T).val.Cell (n + 1)
  | 0, i => (tableGen E T).app (n + 1) (R.chainLink (i + 1))
  | k + 1, i => O.whiskerL (tableRep E T) (Nat.lt_succ_self n)
      ((tableGen E T).app (n + 1) (R.chainLink (i + 1))) (chainPath O R k (i + 1))

/-- The first defining equation of the chain paths (blueprint `def:chain-path`). Let `E` be a
globular extension with composition operations `O`, `T` a table, `n` a natural number, `[p, q]` a
thick `n`-run of `T` and `i` a natural number. Then `Π_{i+1, i} = e_{i+1}` in `D^T`. -/
theorem chainPath_zero (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) (i : Nat) :
    chainPath O R 0 i = (tableGen E T).app (n + 1) (R.chainLink (i + 1)) := rfl

/-- The second defining equation of the chain paths (blueprint `def:chain-path`). Let `E` be a
globular extension with composition operations `O`, `T` a table, `n` a natural number, `[p, q]` a
thick `n`-run of `T` and `k`, `i` natural numbers. Then
`Π_{i+k+2, i} = e_{i+1} ∗_n Π_{i+k+2, i+1}` in `D^T`, the composite computed with `O`. -/
theorem chainPath_succ (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) (k i : Nat) :
    chainPath O R (k + 1) i = O.whiskerL (tableRep E T) (Nat.lt_succ_self n)
      ((tableGen E T).app (n + 1) (R.chainLink (i + 1))) (chainPath O R k (i + 1)) := rfl

/-- The source in `D^T` of the generating cell of an `(m+1)`-cell `e` of `[T]` is the generating
cell of the source `s(e)`. It is the naturality of `tableGen E T` at the face `σ_{m,m+1}`, used in
the first step of the proof of `lem:chain-path`. -/
theorem tableGen_src (T : Table) {m : Nat} (e : T.Cells (m + 1)) :
    (tableRep E T).val.src ((tableGen E T).app (m + 1) e)
      = (tableGen E T).app m (gsFace T.cellSet (Nat.lt_succ_self m) Globe.Face.sigma e) :=
  ((tableGen E T).naturality (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) e).symm

/-- The target in `D^T` of the generating cell of an `(m+1)`-cell `e` of `[T]` is the generating
cell of the target `t(e)`. It is the naturality of `tableGen E T` at the face `τ_{m,m+1}`, used in
the first step of the proof of `lem:chain-path`. -/
theorem tableGen_tgt (T : Table) {m : Nat} (e : T.Cells (m + 1)) :
    (tableRep E T).val.tgt ((tableGen E T).app (m + 1) e)
      = (tableGen E T).app m (gsFace T.cellSet (Nat.lt_succ_self m) Globe.Face.tau e) :=
  ((tableGen E T).naturality (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) e).symm

/-- The two equations of part (b) of `lem:chain-path` together: for `i + k + 1 ≤ r`, the chain
path `Π_{i+k+1, i}` has source `c_{i+k+1}` and target `c_i` in `D^T`. It carries the induction of
the blueprint proof, on `k` for all `i` at once; `chainPath_src` and `chainPath_tgt` are its two
halves. -/
theorem chainPath_src_tgt (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) (k : Nat) :
    ∀ (i : Nat), i + k + 1 ≤ T.chainLength n p q →
      (tableRep E T).val.src (chainPath O R k i) = (tableGen E T).app n (R.chainCell (i + k + 1)) ∧
      (tableRep E T).val.tgt (chainPath O R k i) = (tableGen E T).app n (R.chainCell i) := by
  induction k with
  | zero =>
    -- Base case, `l = i + 1`: `Π_{i+1,i} = e_{i+1}`, whose faces in `D^T` are the generating
    -- cells of the faces of `e_{i+1}` in `[T]`, given by `lem:table-chain-links` since `i + 1 ≤ r`.
    intro i h
    have h1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    constructor
    · refine Eq.trans (tableGen_src T (R.chainLink (i + 1))) ?_
      exact congrArg ((tableGen E T).app n) (R.chainLink_source h1 h)
    · refine Eq.trans (tableGen_tgt T (R.chainLink (i + 1))) ?_
      exact congrArg ((tableGen E T).app n) (R.chainLink_target h1 h)
  | succ k ih =>
    -- Inductive step, `l = i + k + 2`: the induction hypothesis at `i + 1` gives
    -- `Π_{l,i+1} : c_l ⇒ c_{i+1}`.
    intro i h
    have hk : i + 1 + k + 1 ≤ T.chainLength n p q := by
      rw [Nat.succ_add i k]
      exact h
    have hlink : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hi1 : i + 1 ≤ T.chainLength n p q :=
      Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right i (k + 1))) h
    have hprev := ih (i + 1) hk
    -- Part (a) of `lem:chain-path`: `s(e_{i+1}) = c_{i+1} = t(Π_{l,i+1})`.
    have hcomposable : (tableRep E T).val.src ((tableGen E T).app (n + 1) (R.chainLink (i + 1)))
        = (tableRep E T).val.tgt (chainPath O R k (i + 1)) :=
      Eq.trans (tableGen_src T (R.chainLink (i + 1)))
        (Eq.trans (congrArg ((tableGen E T).app n) (R.chainLink_source hlink hi1)) hprev.2.symm)
    -- Part (b), by `lem:ops-composites-faces` (1): `s(Π_{l,i}) = s(Π_{l,i+1}) = c_l` and
    -- `t(Π_{l,i}) = t(e_{i+1}) = c_i`.
    constructor
    · refine Eq.trans (O.whiskerL_src_base (tableRep E T) _ _ hcomposable) ?_
      refine Eq.trans hprev.1 ?_
      exact congrArg (fun t => (tableGen E T).app n (R.chainCell (t + 1))) (Nat.succ_add i k)
    · refine Eq.trans (O.whiskerL_tgt_base (tableRep E T) _ _ hcomposable) ?_
      refine Eq.trans (tableGen_tgt T (R.chainLink (i + 1))) ?_
      exact congrArg ((tableGen E T).app n) (R.chainLink_target hlink hi1)

/-- **Source of a chain path** (blueprint `lem:chain-path` (b), first equation). Let `E` be a
globular extension with composition operations `O`, `T` a table, `n` a natural number, `[p, q]` a
thick `n`-run of `T` with chain length `r` and chain cells `c_0, …, c_r`, and `k`, `i` natural
numbers with `i + k + 1 ≤ r`. Then the source in `D^T` of the chain path `Π_{i+k+1, i}` is the
chain cell `c_{i+k+1}`, read as a generating cell. -/
theorem chainPath_src (O : CompositionOps E) {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {k i : Nat} (h : i + k + 1 ≤ T.chainLength n p q) :
    (tableRep E T).val.src (chainPath O R k i) = (tableGen E T).app n (R.chainCell (i + k + 1)) :=
  (chainPath_src_tgt O R k i h).1

/-- **Target of a chain path** (blueprint `lem:chain-path` (b), second equation). Let `E` be a
globular extension with composition operations `O`, `T` a table, `n` a natural number, `[p, q]` a
thick `n`-run of `T` with chain length `r` and chain cells `c_0, …, c_r`, and `k`, `i` natural
numbers with `i + k + 1 ≤ r`. Then the target in `D^T` of the chain path `Π_{i+k+1, i}` is the
chain cell `c_i`, read as a generating cell. -/
theorem chainPath_tgt (O : CompositionOps E) {T : Table} {n p q : Nat} (R : T.IsThickRun n p q)
    {k i : Nat} (h : i + k + 1 ≤ T.chainLength n p q) :
    (tableRep E T).val.tgt (chainPath O R k i) = (tableGen E T).app n (R.chainCell i) :=
  (chainPath_src_tgt O R k i h).2

end HomotopyHypothesis.Model
