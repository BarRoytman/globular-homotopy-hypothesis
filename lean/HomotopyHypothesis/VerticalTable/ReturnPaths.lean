import HomotopyHypothesis.VerticalTable.VerticalDiskFaces
import HomotopyHypothesis.RelativeCylinder.ChainPaths
import HomotopyHypothesis.Coherator.CompositeFaces
import HomotopyHypothesis.Coherator.IdentityCells

/-!
# Return paths

Let `E` be a globular extension with composition operations `O`, let `S` be a marking of a table
`T`, and let `d = ℓ(S)` be its least mark dimension. Composites, reversals and identity cells are
those of `O`, and cells of `[T]` and `[U_S]` are read as generating cells of `D^T` and `D^{U_S}`.
For every lowest mark `u` of `S`, this file constructs the return path `Ĝ_u`, a `(d+1)`-cell of
`D^{U_S}`, and proves `Ĝ_u : s(û) ⇒ β_U(u)`, where `û` is the vertical disk of `u` and `β_U` the
bottom of the vertical table.

Let `p = start(u)`. If `p` starts a thick `d`-run, with chain cells `c_0, …, c_r`, the return path
is built from two families of cells. The extended chain path of `c_l` is the `(d+1)`-cell `Π_l` of
`D^T` with `Π_0 = 1_{c_0}` and `Π_l = Π_{l,0}` for `1 ≤ l ≤ r`. The disk of the chain at `i` is
the `(d+1)`-cell `D̂_i` of `D^{U_S}` equal to the inserted disk `m̃_{p,i}` if `i < N_S(p)` and to
`1_{β_U(c_0)}` otherwise, and the return paths along the chain are the `(d+1)`-cells of `D^{U_S}`
defined by

  `Λ̂_0 = 1_{β_U(c_0)}`,  `Λ̂_{i+1} = Λ̂_i ∗_d D̂_i⁻¹`.

Then `Ĝ_u = β_U(Π_l)⁻¹ ∗_d Λ̂_i`, where `l = index(u)` and `i` is the number of indices `l' < l`
such that `c_{l'}` is a lowest mark of `S`. If `p` does not start a thick `d`-run, then
`Ĝ_u = 1_{β_U(u)}`.

The file formalizes the subsection "Return paths" of the blueprint section
`sec:verticaltable-folding`: the definition `def:return-path` (`extendedChainPath`, `chainDisk`,
`chainReturn`, `returnPath`) and the lemma `lem:return-path` (`extendedChainPath_src_tgt`,
`chainReturn_src_tgt`, `returnPath_src_tgt`). The proofs are those of the blueprint. The proof of
`lem:return-path` (b) obtains `s(m̃_{p,0}) = β_U(c_0)` (`newDisk_source_zero_eq_bottom`) from part
(a) of `lem:table-raise-lower`, which gives `t_d(β_U(m_p)) = t_d(m̄_p)` whether or not `p` lies in
`low(S)`.

The definitions depart from the blueprint as recorded in `rem:return-path`. The composites are
total functions (`rem:ops-composites-encoding`), so the definitions carry no composability
hypotheses, and `lem:return-path` proves the composability. The cells `Π_l` are defined at every
natural number: `Π_l` for `l > r` is a chain path with indices beyond the chain length. As in the
blueprint, `D̂_i` and `Λ̂_i` are defined at every natural number `i`; the values `D̂_i` with
`i ≥ N_S(p)` and `Λ̂_i` with `i > N_S(p)` occur in no statement. The case distinction of `returnPath`
is decided by classical logic.

The main declarations are `returnPath` and `returnPath_src_tgt`, which the folding map, the
vertical datum, the vertical homotopy and the straightening homotopy use. The files `Folding.lean`
and `VerticalCompare.lean` also compute with `chainDisk_of_lt`, `returnPath_of_isChainStart` and
`returnPath_of_not_isChainStart`, and the folding map uses `extendedChainPath_src_tgt` and
`chainReturn_src_tgt`.

## Background

A marking `S` of `T` (`Table.Marking`, in `Tables/Markings.lean`, `def:table-marking`) has the
least mark dimension `d = S.leastDim` (`def:marking-least-dim`), and a mark of `S` is a cell of
`[T]` not in `S` (`S.IsMark`). A lowest mark is a mark of dimension `d`; the statements of this
file take it as a `d`-cell `u` of `[T]` with a proof `hu` of `S.IsMark u`.

A thick `n`-run `[p, q]` of `T` (`Table.IsThickRun n p q`, in `Tables/SubBlocks.lean`,
`def:table-thick-run`) is an `n`-run with `a_i > n` for every position `i` with `p ≤ i ≤ q`; the
statements take a proof `R` of it. Its chain length `r = T.chainLength n p q`
(`def:table-sub-blocks`) is the number of its sub-blocks at level `n`, and its chain cells
`c_i = R.chainCell i` (`Tables/ChainList.lean`, `def:table-chain-cells`) are `n`-cells of `[T]`,
defined at every natural number `i`. For an `n`-cell `x` of `[T]`, `start(x)` is
`T.runStart x`, the first position of the run of `x` (`def:table-cell-run`), and `index(x)` is the
chain index `T.chainIndex n (T.runStart x) x`. The proposition `S.IsChainStart p`
(`VerticalTable/Table.lean`, `def:vertical-table-data` (3)) says that `p` starts a thick `d`-run,
that is, that `[p, end_d(p)]` is a thick `d`-run; a proof `h` of it is such a run, with chain
cells `h.chainCell l`.

The vertical table `U_S = S.verticalTable` (`def:vertical-table`) is the table obtained from `T`
by raising the long label at every position of the set `low(S)` of positions `j` whose main disk
`m_j` is a lowest mark, and then inserting `N_S(p) = S.verticalData.count p` pairs of labels in
front of every position `p`; the number `N_S(p)` is `0` unless `p` starts a thick `d`-run. Its
inserted disks `m̃_{p,i}` for `i < N_S(p)` (`S.verticalData.newDisk`) are `(d+1)`-cells of
`[U_S]`, and its old disks `m̄_j` are `S.verticalData.oldDisk j` (`def:table-old-new-disks`). The
bottom `β_U` (`def:vertical-bottom`, in `VerticalTable/Disks.lean`) is the morphism of globular
sets `S.bottomMap : [T] → [U_S]` and the morphism of models `bottom E S : D^T → D^{U_S}` that it
names; `bottom_tableGen` says that the second sends the generating cell of `e` to the generating
cell of `β_U(e)`. The vertical disk `û = S.verticalDisk u hu` (`def:vertical-disk`) is the
inserted disk `m̃_{p,i}` with `p = start(u)` and `i = S.lowIndex u` when `p` starts a thick
`d`-run, and the old disk `m̄_p` otherwise.

The representable `D^T = tableRep E T` (`def:table-representable`) has the generating cells
`(tableGen E T).app n e` for the `n`-cells `e` of `[T]`. For an `(m+1)`-cell `e` of a globular set,
`gsFace _ (Nat.lt_succ_self m) Globe.Face.sigma e` is its source `s(e)` and the face at
`Globe.Face.tau` its target `t(e)`. For `(j+1)`-cells `m` and `x` of a model `Y` of `E`,
`O.whiskerL Y (Nat.lt_succ_self j) m x` is the composite `m ∗_j x` (`def:ops-composites` (1)), with
the value `x` when `s(m) ≠ t(x)`; `O.reversal Y m` is the reversal `m⁻¹` (`def:ops-composites`), and
`O.identity Y y` is the identity cell `1_y` of a `j`-cell `y` (`def:ops-identity-cells`). The chain
path `chainPath O R k i` (`RelativeCylinder/ChainPaths.lean`, `def:chain-path`) is the chain path
`Π_{i+k+1,i}` from `c_{i+k+1}` to `c_i`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {E : GlobularExtension}

/-- **Extended chain paths** (blueprint `def:return-path` (1)). Let `E` be a globular extension with
composition operations `O`, `T` a table, `n` a natural number and `[p, q]` a thick `n`-run of `T`
with chain cells `c_0, c_1, …`. For a natural number `l`, `extendedChainPath O R l` is the
extended chain path `Π_l` of `c_l`, the `(n+1)`-cell of `D^T` given by

  `Π_0 = 1_{c_0}`,  `Π_{l+1} = Π_{l+1,0}`,

where `chainPath O R l 0` is the chain path `Π_{l+1,0}` from `c_{l+1}` to `c_0`. The blueprint
defines `Π_l` only for `l ≤ r`, with `r` the chain length; the values with `l > r` occur in no
statement. -/
noncomputable def extendedChainPath (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) : Nat → (tableRep E T).val.Cell (n + 1)
  | 0 => O.identity _ ((tableGen E T).app n (R.chainCell 0))
  | l + 1 => chainPath O R l 0

/-- The first defining equation of the extended chain paths (blueprint `def:return-path` (1)):
`Π_0 = 1_{c_0}` in `D^T`. -/
theorem extendedChainPath_zero (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) :
    extendedChainPath O R 0 = O.identity _ ((tableGen E T).app n (R.chainCell 0)) := rfl

/-- The second defining equation of the extended chain paths (blueprint `def:return-path` (1)):
`Π_{l+1}` is the chain path `Π_{l+1,0}` for every natural number `l`. -/
theorem extendedChainPath_succ (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) (l : Nat) : extendedChainPath O R (l + 1) = chainPath O R l 0 := rfl

/-- **The disk of a chain** (blueprint `def:return-path` (2)). Let `E` be a globular extension with
composition operations `O`, `S` a marking of a table `T`, `d = ℓ(S)`, and `[p, q]` a thick `d`-run
of `T` with chain cells `c_0, c_1, …`. For a natural number `i`, the disk of the chain at `i` is the
`(d+1)`-cell `D̂_i` of `D^{U_S}`: the generating cell of the inserted disk `m̃_{p,i}` of `U_S` if
`i < N_S(p)`, and the identity cell `1_{β_U(c_0)}` otherwise. It is the factor of the recursion
that defines the return paths along the chain (`chainReturn`). The case distinction is decided by
classical logic. -/
noncomputable def chainDisk (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (i : Nat) : (tableRep E S.verticalTable).val.Cell (S.leastDim + 1) :=
  @dite _ (i < S.verticalData.count p) (Classical.propDecidable _)
    (fun hi => (tableGen E S.verticalTable).app _
      (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi))
    (fun _ => O.identity _ ((bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))))

/-- For `i < N_S(p)`, the factor `chainDisk O S R i` is the generating cell of the inserted disk
`m̃_{p,i}`. It is the form in which this file and the folding map read the factor. -/
theorem chainDisk_of_lt (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) {i : Nat} (hi : i < S.verticalData.count p) :
    chainDisk O S R i = (tableGen E S.verticalTable).app _
      (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi) :=
  dite_eq_left hi

/-- **Return paths along a chain** (blueprint `def:return-path` (2)). Let `E` be a globular
extension with composition operations `O`, `S` a marking of a table `T`, `d = ℓ(S)`, and `[p, q]` a
thick `d`-run of `T` with chain cells `c_0, c_1, …`. Then `chainReturn O S R i` is the
`(d+1)`-cell `Λ̂_i` of `D^{U_S}` defined by recursion on `i`:

  `Λ̂_0 = 1_{β_U(c_0)}`,  `Λ̂_{i+1} = Λ̂_i ∗_d D̂_i⁻¹`,

where `D̂_i = chainDisk O S R i` is the disk of the chain at `i`. -/
noncomputable def chainReturn (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) : Nat → (tableRep E S.verticalTable).val.Cell (S.leastDim + 1)
  | 0 => O.identity _ ((bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0)))
  | i + 1 => O.whiskerL _ (Nat.lt_succ_self _) (chainReturn O S R i)
      (O.reversal _ (chainDisk O S R i))

/-- The first defining equation of the return paths along a chain (blueprint `def:return-path` (2)):
`Λ̂_0 = 1_{β_U(c_0)}`. -/
theorem chainReturn_zero (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) :
    chainReturn O S R 0 = O.identity _ ((bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))) :=
  rfl

/-- The second defining equation of the return paths along a chain (blueprint `def:return-path`
(2)): `Λ̂_{i+1}` is the composite of `Λ̂_i` after the reversal of the disk of the chain `D̂_i`. -/
theorem chainReturn_succ (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (i : Nat) :
    chainReturn O S R (i + 1) = O.whiskerL _ (Nat.lt_succ_self _) (chainReturn O S R i)
      (O.reversal _ (chainDisk O S R i)) := rfl

/-- **Return paths** (blueprint `def:return-path` (3)). Let `E` be a globular extension with
composition operations `O`, `S` a marking of a table `T`, `d = ℓ(S)`, `u` a `d`-cell of `[T]`, and
`p = start(u)`. The return path of `u` is the `(d+1)`-cell of `D^{U_S}`

  `Ĝ_u = β_U(Π_l)⁻¹ ∗_d Λ̂_i`  if `p` starts a thick `d`-run,
  `Ĝ_u = 1_{β_U(u)}`  otherwise,

where, in the first case, `Π_l` and `Λ̂_i` are formed for the thick `d`-run `[p, end_d(p)]`,
`l = index(u)`, and `i = S.lowIndex u` is the number of indices `l' < l` such that `c_{l'}` is a
lowest mark of `S`. The case distinction is decided by classical logic. The blueprint defines `Ĝ_u`
for a lowest mark `u`, that is, a `d`-cell that is a mark; the definition does not use that `u` is a
mark, so it takes every `d`-cell, and the lemmas on return paths assume `u` a mark where their
proofs use it. -/
noncomputable def returnPath (O : CompositionOps E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) :
    (tableRep E S.verticalTable).val.Cell (S.leastDim + 1) :=
  @dite _ (S.IsChainStart (T.runStart u)) (Classical.propDecidable _)
    (fun h => O.whiskerL _ (Nat.lt_succ_self _)
      (O.reversal _ ((bottom E S).app _
        (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))))
      (chainReturn O S h (S.lowIndex u)))
    (fun _ => O.identity _ ((bottom E S).app _ ((tableGen E T).app _ u)))

/-- The first case of `def:return-path` (3) as an equation: if `start(u)` starts a thick `d`-run,
then `Ĝ_u = β_U(Π_l)⁻¹ ∗_d Λ̂_i` with `l = index(u)` and `i = S.lowIndex u`. -/
theorem returnPath_of_isChainStart (O : CompositionOps E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (h : S.IsChainStart (T.runStart u)) :
    returnPath O S u = O.whiskerL _ (Nat.lt_succ_self _)
      (O.reversal _ ((bottom E S).app _
        (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))))
      (chainReturn O S h (S.lowIndex u)) :=
  dite_eq_left h

/-- The second case of `def:return-path` (3) as an equation: if `start(u)` does not start a thick
`d`-run, then `Ĝ_u = 1_{β_U(u)}`. -/
theorem returnPath_of_not_isChainStart (O : CompositionOps E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (h : ¬ S.IsChainStart (T.runStart u)) :
    returnPath O S u = O.identity _ ((bottom E S).app _ ((tableGen E T).app _ u)) :=
  dite_eq_right h

/-- **Return paths run back to the bottom**, part (a) (blueprint `lem:return-path` (a)). Let `E` be
a globular extension with composition operations `O`, `T` a table, `n` a natural number, and
`[p, q]` a thick `n`-run of `T` with chain length `r` and chain cells `c_0, …, c_r`. For every
`l ≤ r`, the extended chain path satisfies `Π_l : c_l ⇒ c_0` in `D^T`, that is, `s(Π_l) = c_l` and
`t(Π_l) = c_0`. -/
theorem extendedChainPath_src_tgt (O : CompositionOps E) {T : Table} {n p q : Nat}
    (R : T.IsThickRun n p q) {l : Nat} (hl : l ≤ T.chainLength n p q) :
    (tableRep E T).val.src (extendedChainPath O R l) = (tableGen E T).app n (R.chainCell l) ∧
      (tableRep E T).val.tgt (extendedChainPath O R l) = (tableGen E T).app n (R.chainCell 0) := by
  cases l with
  -- The identity cell `Π_0 = 1_{c_0}` runs from `c_0` to `c_0` (`lem:ops-identity-faces` (1)).
  | zero => exact O.identity_src_tgt _ _
  -- The chain path `Π_{l+1,0}` runs from `c_{l+1}` to `c_0` (`lem:chain-path` (b) with `i = 0`).
  | succ l =>
    have h' : 0 + l + 1 ≤ T.chainLength n p q := by
      rw [Nat.zero_add]
      exact hl
    have hc := chainPath_src_tgt O R l 0 h'
    refine ⟨Eq.trans hc.left ?_, hc.right⟩
    rw [Nat.zero_add]

/-- The first inserted disk of a chain starts at the image of the first chain cell under the
bottom. Let `S` be a marking of a table `T`, `d = ℓ(S)`, and `[p, q]` a thick `d`-run of `T` with
chain cells `c_0, c_1, …` such that `N_S(p) > 0`. Then `s(m̃_{p,0}) = β_U(c_0)` in `[U_S]`. It is
the computation that opens the blueprint proof of `lem:return-path` (b), and the base case of
`chainReturn_src_tgt`. -/
theorem newDisk_source_zero_eq_bottom {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) (h0 : 0 < S.verticalData.count p) :
    gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.sigma
        (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ 0 h0)
      = S.bottomMap.app _ (R.chainCell 0) := by
  -- The chain of equations `β_U(c_0) = β_U(t_d(m_p)) = t_d(β_U(m_p)) = t_d(m̄_p) = s(m̃_{p,0})`,
  -- by `lem:table-chain-ends`, the naturality of `β_U`, `lem:table-family-hom` (a) with
  -- `lem:table-raise-lower` (a) (which needs only `d < a_p`), and
  -- `lem:table-insert-disks-glue` (b).
  have h1 := S.verticalData.newDisk_source_zero ⟨p, R.run.linked.start_lt⟩ h0
  have h2 := R.chainCell_zero
  have hlt : S.leastDim < T.label (Sum.inl ⟨p, R.run.linked.start_lt⟩) :=
    R.long_gt p R.run.linked.start_lt (Nat.le_refl p) R.run.linked.le
  have h3 : S.bottomMap.app _ (gsFace T.cellSet hlt Globe.Face.tau (T.disk ⟨p, R.run.linked.start_lt⟩))
      = gsFace S.verticalTable.cellSet hlt Globe.Face.tau
          (S.bottomMap.app _ (T.disk ⟨p, R.run.linked.start_lt⟩)) :=
    S.bottomMap.naturality _ _
  have h4 := S.bottomMap_disk ⟨p, R.run.linked.start_lt⟩
  have h5 := @Table.gsFace_lowerFamily T S.lowestPositions (fun _ => Classical.propDecidable _) S.verticalTable.cellSet
    S.verticalData.oldDisk ⟨p, R.run.linked.start_lt⟩ _ hlt Globe.Face.tau
  rw [h2, h3, h4, h5]
  exact h1

/-- **Return paths run back to the bottom**, part (b) (blueprint `lem:return-path` (b)). Let `E` be
a globular extension with composition operations `O`, `S` a marking of a table `T`, `d = ℓ(S)`, and
`[p, q]` a thick `d`-run of `T` with chain cells `c_0, c_1, …`. For every `i < N_S(p)`, in
`D^{U_S}`,

  `Λ̂_i : s(m̃_{p,i}) ⇒ β_U(c_0)`  and  `Λ̂_{i+1} : t(m̃_{p,i}) ⇒ β_U(c_0)`.

The inserted disk `m̃_{p,i}` is read as its generating cell. -/
theorem chainReturn_src_tgt (O : CompositionOps E) {T : Table} (S : T.Marking) {p q : Nat}
    (R : T.IsThickRun S.leastDim p q) :
    ∀ (i : Nat) (hi : i < S.verticalData.count p),
      ((tableRep E S.verticalTable).val.src (chainReturn O S R i)
          = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
              Globe.Face.sigma (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi)) ∧
        (tableRep E S.verticalTable).val.tgt (chainReturn O S R i)
          = (bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))) ∧
      ((tableRep E S.verticalTable).val.src (chainReturn O S R (i + 1))
          = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
              Globe.Face.tau (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi)) ∧
        (tableRep E S.verticalTable).val.tgt (chainReturn O S R (i + 1))
          = (bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))) := by
  -- The inductive step of the blueprint proof: if `Λ̂_i : s(m̃_{p,i}) ⇒ β_U(c_0)`, then
  -- `m̃_{p,i}⁻¹ : t(m̃_{p,i}) ⇒ s(m̃_{p,i})` (`lem:ops-reversal-faces` (1)), so the composite
  -- `Λ̂_i ∗_d m̃_{p,i}⁻¹` is composable and runs from `t(m̃_{p,i})` to `β_U(c_0)`
  -- (`lem:ops-composites-faces` (1)).
  have hstep : ∀ (i : Nat) (hi : i < S.verticalData.count p),
      ((tableRep E S.verticalTable).val.src (chainReturn O S R i)
          = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
              Globe.Face.sigma (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi)) ∧
        (tableRep E S.verticalTable).val.tgt (chainReturn O S R i)
          = (bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))) →
      ((tableRep E S.verticalTable).val.src (chainReturn O S R (i + 1))
          = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
              Globe.Face.tau (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi)) ∧
        (tableRep E S.verticalTable).val.tgt (chainReturn O S R (i + 1))
          = (bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))) := by
    intro i hi hprev
    have hd : chainDisk O S R i = (tableGen E S.verticalTable).app _
        (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi) := chainDisk_of_lt O S R hi
    have hcomposable : (tableRep E S.verticalTable).val.src (chainReturn O S R i)
        = (tableRep E S.verticalTable).val.tgt (O.reversal _ (chainDisk O S R i)) := by
      refine Eq.trans hprev.left ?_
      rw [O.reversal_tgt, hd]
      exact (tableGen_src _ _).symm
    refine ⟨?_, ?_⟩
    · refine Eq.trans (O.whiskerL_src_base _ _ _ hcomposable) ?_
      rw [O.reversal_src, hd]
      exact tableGen_tgt _ _
    · exact Eq.trans (O.whiskerL_tgt_base _ _ _ hcomposable) hprev.right
  -- Induction on `i`, proving both statements at `i`.
  intro i
  induction i with
  | zero =>
    -- Base case: the identity cell `Λ̂_0 = 1_{β_U(c_0)}` runs from `β_U(c_0)` to `β_U(c_0)`
    -- (`lem:ops-identity-faces` (1)), and `s(m̃_{p,0}) = β_U(c_0)`
    -- (`newDisk_source_zero_eq_bottom`).
    intro hi
    have h0 : ((tableRep E S.verticalTable).val.src (chainReturn O S R 0)
          = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
              Globe.Face.sigma (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ 0 hi)) ∧
        (tableRep E S.verticalTable).val.tgt (chainReturn O S R 0)
          = (bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0))) := by
      have hid := O.identity_src_tgt (tableRep E S.verticalTable)
        ((bottom E S).app _ ((tableGen E T).app _ (R.chainCell 0)))
      refine ⟨Eq.trans hid.left ?_, hid.right⟩
      rw [bottom_tableGen, newDisk_source_zero_eq_bottom S R hi]
      rfl
    exact ⟨h0, hstep 0 hi h0⟩
  | succ i ih =>
    -- The second statement at `i` gives the first at `i + 1`, since
    -- `t(m̃_{p,i}) = s(m̃_{p,i+1})` (`lem:table-insert-disks-glue` (c)).
    intro hi
    have hprev := (ih (Nat.lt_of_succ_lt hi)).right
    have hsrc : (tableRep E S.verticalTable).val.src (chainReturn O S R (i + 1))
        = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
            Globe.Face.sigma (S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ (i + 1) hi)) := by
      exact Eq.trans hprev.left (congrArg ((tableGen E S.verticalTable).app _)
        (S.verticalData.newDisk_source_succ ⟨p, R.run.linked.start_lt⟩ i hi).symm)
    exact ⟨⟨hsrc, hprev.right⟩, hstep (i + 1) hi ⟨hsrc, hprev.right⟩⟩

/-- **Return paths run back to the bottom**, part (c) (blueprint `lem:return-path` (c)). Let `E` be
a globular extension with composition operations `O`, `S` a marking of a table `T`, and `d = ℓ(S)`.
For every lowest mark `u` of `S`, the return path satisfies `Ĝ_u : s(û) ⇒ β_U(u)` in `D^{U_S}`, the
source of the vertical disk `û` being read as its generating cell. -/
theorem returnPath_src_tgt (O : CompositionOps E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    (tableRep E S.verticalTable).val.src (returnPath O S u)
        = (tableGen E S.verticalTable).app _ (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _)
            Globe.Face.sigma (S.verticalDisk u hu)) ∧
      (tableRep E S.verticalTable).val.tgt (returnPath O S u)
        = (bottom E S).app _ ((tableGen E T).app _ u) := by
  by_cases h : S.IsChainStart (T.runStart u)
  -- Case 1: `p = start(u)` starts a thick `d`-run, `û = m̃_{p,i}` and `u = c_l`. By part (a) and
  -- the naturality of `β_U`, `β_U(Π_l)⁻¹ : β_U(c_0) ⇒ β_U(u)`; by part (b),
  -- `Λ̂_i : s(û) ⇒ β_U(c_0)`; so the composite is composable, and `lem:ops-composites-faces` (1)
  -- gives its source and target.
  · rw [returnPath_of_isChainStart O S u h, S.verticalDisk_of_isChainStart u hu h]
    have hi := S.lowIndex_lt u hu h
    have hc := (chainReturn_src_tgt O S h (S.lowIndex u) hi).left
    have hcell := S.chainCell_chainIndex_self u h
    have hpath := extendedChainPath_src_tgt O h hcell.left
    have hcomposable : (tableRep E S.verticalTable).val.src (O.reversal _ ((bottom E S).app _
          (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))))
        = (tableRep E S.verticalTable).val.tgt (chainReturn O S h (S.lowIndex u)) := by
      rw [O.reversal_src]
      refine Eq.trans ((bottom E S).naturality _ _).symm ?_
      refine Eq.trans (congrArg ((bottom E S).app _) hpath.right) ?_
      exact hc.right.symm
    refine ⟨Eq.trans (O.whiskerL_src_base _ _ _ hcomposable) hc.left, ?_⟩
    refine Eq.trans (O.whiskerL_tgt_base _ _ _ hcomposable) ?_
    rw [O.reversal_tgt]
    refine Eq.trans ((bottom E S).naturality _ _).symm ?_
    refine Eq.trans (congrArg ((bottom E S).app _) hpath.left) ?_
    rw [hcell.right]
  -- Case 2: `Ĝ_u = 1_{β_U(u)}`, and `s(û) = β_U(u)` by the form of `lem:vertical-disk` (b) for a
  -- lowest mark whose run is not thick (`verticalDisk_source_of_not_isChainStart`).
  · rw [returnPath_of_not_isChainStart O S u h]
    have hid := O.identity_src_tgt (tableRep E S.verticalTable)
      ((bottom E S).app _ ((tableGen E T).app _ u))
    refine ⟨Eq.trans hid.left ?_, hid.right⟩
    rw [bottom_tableGen, S.verticalDisk_source_of_not_isChainStart u hu h]

end VerticalTable

end HomotopyHypothesis.Globular
