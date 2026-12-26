import HomotopyHypothesis.Tables.RunOfCell
import HomotopyHypothesis.Tables.MarkingChains
import HomotopyHypothesis.Tables.TruncationLow
import HomotopyHypothesis.Tables.Raise
import HomotopyHypothesis.Tables.InsertFamily

/-!
# Tables and their cells

This is the front file of the chapter "Tables and their cells" (blueprint chapter
`ch:tablecells`). The chapter sorts the cells of the globular set `[T]` of a table `T` by runs and
chains, truncates tables, raises their labels, inserts disks into them, and studies their markings;
no globular extension and no model occurs in it. The labels and the dimension of a table, the main
disks, the families and the slots of the cells of `[T]`, on which it builds, belong to the chapter
"Globular extensions" (Globular/TableLabels.lean to Globular/TableSlotsEqual.lean, sections
`sec:tablecells-labels`, `sec:tablecells-disks` and `sec:tablecells-slots`), and the counting and
searching of natural numbers to the Prerequisites chapter (Prerequisites/ElementaryNat.lean,
`sec:tablecells-counting`). The file imports the whole
chapter and restates its main results: the run of a cell (part (c) of `lem:table-run-cells`), the
listing of the chain of a thick run (parts (b) and (c) of `lem:table-chain-list`), the truncation
map (`thm:table-trunc-map`), families over a table with inserted disks (the first assertion of
`thm:table-insert-disks-family`) and the marks of the enlarged marking
(`lem:marking-enlarged-proper`).

Each restatement lies in the namespace `HomotopyHypothesis.TableCells` and is proved by the
declaration of the same name in the namespace `HomotopyHypothesis.Globular`, its working form;
for instance `TableCells.truncMap_injective` is proved by `Globular.Table.truncMap_injective`. The
blueprint `\lean{}` tag of each environment listed above names the restatements of this file, not
their working forms; the working forms are recorded in the blueprint ledger. The parts of these
environments that this file does not restate are tagged by the declarations of
`HomotopyHypothesis.Globular` that state them: parts (a) and (b) of `lem:table-run-cells`, part (a)
of `lem:table-chain-list`, and the second assertion of `thm:table-insert-disks-family`. Where a
formal proof departs from the blueprint proof, the file that proves the working form records the
departure.

The sections of the chapter are formalized in the following files. "Runs and chains"
(`sec:tablecells-runs`) is Tables/Runs.lean, Tables/Chains.lean and Tables/RunOfCell.lean. "The
chain of a thick run" (`sec:tablecells-chains`) is Tables/SubBlocks.lean and Tables/ChainList.lean.
"Source truncation" (`sec:tablecells-truncation`) is Tables/Truncation.lean,
Tables/TruncationMap.lean and Tables/TruncationLow.lean. "Raising positions and inserting disks"
(`sec:tablecells-operations`) is Tables/Raise.lean, Tables/InsertDisks.lean,
Tables/InsertDisksPositions.lean, Tables/InsertDisksFamily.lean and Tables/InsertFamily.lean. "Markings" (`sec:tablecells-markings`)
is Tables/Markings.lean and Tables/MarkingChains.lean.

## Background

Throughout, `T` is a table of width `k` with long labels `a_0, …, a_k` and short labels
`b_0, …, b_{k-1}`, and `W_n` is the set of `n`-cells of a globular set `W`. The notions below
appear in the statements of this file; the first three are defined in the chapter "Globular
extensions".

The faces of a cell (`gsFace`, in Globular/GlobeFace.lean, `def:gs-faces`): for natural numbers
`c < b`, a label `ε` and a `b`-cell `w` of `W`, `gsFace W h ε w` is the restriction `ε_{c,b}^* w`,
written `s_c(w)` for `ε = σ` (`Globe.Face.sigma`) and `t_c(w)` for `ε = τ` (`Globe.Face.tau`);
the argument `h` is the proof that `c < b`.

The main disk of `T` at a position `i ≤ k` (`Table.disk`, in Globular/TableDisks.lean,
`def:table-main-disk`) is the `a_i`-cell `m_i = [L_i, id_{a_i}]` of `[T]`. A family over `T` in `W`
(`Table.IsFamily`, in Globular/TableFamilies.lean, `def:table-family`) is a tuple `x = (x_0, …, x_k)` of
cells `x_i ∈ W_{a_i}` with `σ_{b_j,a_j}^* x_j = τ_{b_j,a_{j+1}}^* x_{j+1}` for every `j < k`; it
names the morphism of globular sets `⌈x⌉ : [T] → W` (`Table.familyHom`, `def:table-family-map`)
determined by `⌈x⌉[L_i, y] = y^* x_i`.

The slot of an `n`-cell `x` of `[T]` (`Table.cellSlot`, in Globular/TableSlots.lean,
`def:table-cell-slot`) is the natural number `slot(x) = slot_n(i) + bit(y)` read from a
representative `(L_i, y)` of `x`, where `slot_n(i)` adds, over the short labels `b_j` with
`j < i`, the weight `0` if `b_j > n`, `1` if `b_j = n` and `2` if `b_j < n`, and `bit(y)` is `1`
if `y` is a source face and `0` otherwise.

An interval `[p, q]` with `p ≤ q ≤ k` is an `n`-run of `T` (`Table.IsRun`, in Tables/Runs.lean,
`def:table-run`) if `a_i ≥ n` for `p ≤ i ≤ q` and `b_i ≥ n` for `p ≤ i < q`, and no other interval
`[p', q']` with `p' ≤ p` and `q ≤ q' ≤ k` has these two properties. Its `n`-chain `chain_n[p, q]`
(`Table.InChain`, in Tables/Chains.lean, `def:table-run-chain`) is the set of the `n`-cells
`[L_i, y]` of `[T]` with `p ≤ i ≤ q`. An `n`-run is thick (`Table.IsThickRun`, in
Tables/SubBlocks.lean, `def:table-thick-run`) if `a_i > n` for every `i` in it. The chain length of
a thick `n`-run `[p, q]` (`Table.chainLength`, `def:table-sub-blocks`) is `r = cuts(q) + 1`, where
`cuts(q)` is the number of `j` with `p ≤ j < q` and `b_j = n`. Its chain cells
(`Table.IsThickRun.chainCell`, in Tables/ChainList.lean, `def:table-chain-cells`) are the `n`-cells
`c_i = t_n(m_{first(i+1)})` for `i < r` and `c_r = s_n(m_q)`, where `first(i)` is the first position
of the `i`-th sub-block of `[p, q]`; the Lean function is defined at every natural number and takes
the value `s_n(m_q)` from `r` on. The chain index of an `n`-cell `x` (`Table.chainIndex`) is
`index(x) = slot(x) - slot_n(p)`, a truncated subtraction.

The source truncation `U_{≤q}` of a table `U` at a natural number `q` (`Table.truncate`, in
Tables/Truncation.lean, `def:table-truncate`) keeps the positions `p_0 < p_1 < ⋯ < p_h = k` of `U`
at which the short label is less than `q`, together with the last position, and has the long
labels `min(a_{p_e}, q)` and the short labels `b_{p_e}`. The truncation map
`ϱ_q : [U_{≤q}] → [U]` (`Table.truncMap`, in Tables/TruncationMap.lean,
`def:table-trunc-family`) is the morphism of globular sets named by the family
`x_e = [L_{p_e}, σ^=]` of faces of main disks, with `σ^=` the source face in dimension
`min(a_{p_e}, q)` when `a_{p_e} > q` and the identity otherwise.

Insertion data `D` for `T` (`Table.InsertDisksData`, in Tables/InsertDisks.lean,
`def:table-insert-data`) consist of a level `d` (`D.level`) and a natural number `N(p)`
(`D.count p`) for every natural number `p`, such that every position `p ≤ k` with `N(p) > 0`
satisfies `d < a_p` (`D.long_gt`) and, if `p ≥ 1`, `b_{p-1} < d` (`D.short_lt`). The table
`insert(T; D)` (`Table.insertDisks`) places `N(p)` pairs of labels `d + 1`, `d` in front of each
position `p` of `T`. For a tuple `x` over `T` and cells `z_{p,i} ∈ W_{d+1}`, `p ≤ k`, `i < N(p)`,
the combined family `x'` (`Table.InsertDisksData.insertFamily`, in Tables/InsertFamily.lean,
`def:table-insert-family`) is the tuple over `insert(T; D)` with `x_j` at the old position of `j`
and `z_{p,i}` at the inserted position `(p, i)`.

A marking of `T` (`Table.Marking`, in Tables/Markings.lean, `def:table-marking`) is a sub-presheaf
`S` of `[T]` that is not all of `[T]`; its marks (`Table.Marking.IsMark`) are the cells of `[T]` not
in `S`. The least mark dimension `ℓ(S)` (`Table.Marking.leastDim`, `def:marking-least-dim`) is the
least `n ≤ dim T` such that some `n`-cell is a mark, and `dim T + 1` if there is none. When some
mark has dimension greater than `ℓ(S)`, the enlarged marking `B_S` (`Table.Marking.enlargedMarking`,
`def:marking-enlarged-marking`) is the union of `S` and the marks of dimension `ℓ(S)`, regarded as a
marking; the proof of that hypothesis is an argument of the definition.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.TableCells

open CategoryTheory
open HomotopyHypothesis.Globular

/-- **Every cell lies in the chain of exactly one run** (blueprint `lem:table-run-cells` (c)).
Let `T` be a table, `n` a natural number and `x` an `n`-cell of `[T]`. Then there is exactly one
`n`-run `[p, q]` of `T` with `x ∈ chain_n[p, q]`. Uniqueness is written out: every `n`-run
`[p', q']` with `x ∈ chain_n[p', q']` has `p' = p` and `q' = q`. -/
theorem existsUnique_run_of_cell (T : Table) {n : Nat} (x : T.Cells n) :
    ∃ p q : Nat, (T.IsRun n p q ∧ T.InChain n p q x) ∧
      ∀ p' q' : Nat, T.IsRun n p' q' → T.InChain n p' q' x → p' = p ∧ q' = q :=
  T.existsUnique_run_of_cell x

/-- **The chain of a thick run, listed**, first half (blueprint `lem:table-chain-list` (b)). Let
`T` be a table, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and
chain cells `c_0, …, c_r`. Then every cell `x ∈ chain_n[p, q]` satisfies `index(x) ≤ r` and
`c_{index(x)} = x`. The argument `R` is the proof that `[p, q]` is a thick `n`-run, on which the
chain cells `R.chainCell i` depend. -/
theorem chainCell_chainIndex {T : Table} {n p q : Nat} (R : T.IsThickRun n p q) {x : T.Cells n}
    (hx : T.InChain n p q x) :
    T.chainIndex n p x ≤ T.chainLength n p q ∧ R.chainCell (T.chainIndex n p x) = x :=
  R.chainCell_chainIndex hx

/-- **The chain of a thick run, listed**, second half (blueprint `lem:table-chain-list` (c)). Let
`T` be a table, `n` a natural number and `[p, q]` a thick `n`-run of `T` with chain length `r` and
chain cells `c_0, …, c_r`. Then `index(c_i) = i` for every `i ≤ r`, so the chain cells are
pairwise distinct. -/
theorem chainIndex_chainCell {T : Table} {n p q : Nat} (R : T.IsThickRun n p q) {i : Nat}
    (hi : i ≤ T.chainLength n p q) : T.chainIndex n p (R.chainCell i) = i :=
  R.chainIndex_chainCell hi

/-- **The truncation map is injective** (blueprint `thm:table-trunc-map` (a)). Let `U` be a table
and `q` and `m` natural numbers. Then the map `ϱ_q : [U_{≤q}]_m → [U]_m` is injective. The
function `(U.truncMap q).app m` is the component of `ϱ_q` in dimension `m`. -/
theorem truncMap_injective (U : Table) (q m : Nat) :
    Function.Injective ((U.truncMap q).app m) :=
  U.truncMap_injective q m

/-- **The truncation map is surjective below the truncation level** (blueprint
`thm:table-trunc-map` (b)). Let `U` be a table, `q` and `m` natural numbers with `m < q`, and `x`
an `m`-cell of `[U]`. Then there is an `m`-cell `y` of `[U_{≤q}]` with `ϱ_q(y) = x`. -/
theorem truncMap_surjective_of_lt (U : Table) (q : Nat) {m : Nat} (hm : m < q) (x : U.Cells m) :
    ∃ y : (U.truncate q).Cells m, (U.truncMap q).app m y = x :=
  U.truncMap_surjective_of_lt q hm x

/-- **Families over a table with inserted disks** (blueprint `thm:table-insert-disks-family`, its
first assertion). Let `T` be a table of width `k`, `D` insertion data for `T` with level `d` and
numbers `N(p)`, `W` a globular set and `x` a family over `T` in `W`. Let `z_{p,i} ∈ W_{d+1}` be
cells, for the positions `p ≤ k` and the natural numbers `i < N(p)`, such that
`s_d(z_{p,0}) = t_d(x_p)` for every position `p ≤ k` with `N(p) > 0`, and
`s_d(z_{p,i+1}) = t_d(z_{p,i})` for every position `p ≤ k` and every `i` with `i + 1 < N(p)`. Then
the combined family `x'` of `x` and the cells `z_{p,i}` is a family over `insert(T; D)` in `W`.

The cell `z p i hi` is `z_{p,i}`, where `hi` is the proof that `i < N(p)`. The face `t_d(x_p)` in
`h0` is taken along `d < a_p`, which the insertion data give when `N(p) > 0` (`D.long_gt`). The
second assertion of the theorem, on the values of `⌈x'⌉` at the old and the inserted disks, is
`Globular.Table.InsertDisksData.familyHom_insertFamily_old` and
`Globular.Table.InsertDisksData.familyHom_insertFamily_new`. -/
theorem isFamily_insertFamily {T : Table} (D : T.InsertDisksData) (W : Presheaf Globe.category)
    {x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i))} (hx : T.IsFamily W x)
    (z : (p : Fin (T.width + 1)) → (i : Nat) → i < D.count p.val → W.obj (D.level + 1))
    (h0 : ∀ (p : Fin (T.width + 1)) (hp : 0 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p 0 hp)
        = gsFace W (D.long_gt p.val p.isLt hp) Globe.Face.tau (x p))
    (h1 : ∀ (p : Fin (T.width + 1)) (i : Nat) (hi : i + 1 < D.count p.val),
      gsFace W (Nat.lt_succ_self _) Globe.Face.sigma (z p (i + 1) hi)
        = gsFace W (Nat.lt_succ_self _) Globe.Face.tau (z p i (Nat.lt_of_succ_lt hi))) :
    (T.insertDisks D).IsFamily W (D.insertFamily W x z) :=
  D.isFamily_insertFamily W hx z h0 h1

/-- **The marks of the enlarged marking** (blueprint `lem:marking-enlarged-proper` (a)). Let `S`
be a marking of a table `T` such that some mark of `S` has dimension greater than `ℓ(S)`; the
hypothesis `h` states this, and the enlarged marking `B_S` takes it as an argument. Let `n` be a
natural number and `x` an `n`-cell of `[T]`. Then `x` is a mark of `B_S` if and only if `x` is a
mark of `S` and `n > ℓ(S)`. -/
theorem isMark_enlargedMarking_iff {T : Table} (S : T.Marking)
    (h : ∃ (n : Nat) (x : T.Cells n), S.IsMark x ∧ S.leastDim < n) {n : Nat} (x : T.Cells n) :
    (S.enlargedMarking h).IsMark x ↔ S.IsMark x ∧ S.leastDim < n :=
  S.isMark_enlargedMarking_iff h x

/-- **The least mark dimension increases under enlargement** (blueprint
`lem:marking-enlarged-proper` (b)). Let `S` be a marking of a table `T` such that some mark of `S`
has dimension greater than `ℓ(S)`, the hypothesis `h`. Then the enlarged marking `B_S` satisfies
`ℓ(S) + 1 ≤ ℓ(B_S)`. -/
theorem leastDim_lt_leastDim_enlarged {T : Table} (S : T.Marking)
    (h : ∃ (n : Nat) (x : T.Cells n), S.IsMark x ∧ S.leastDim < n) :
    S.leastDim + 1 ≤ (S.enlargedMarking h).leastDim :=
  S.leastDim_lt_leastDim_enlarged h

end HomotopyHypothesis.TableCells
