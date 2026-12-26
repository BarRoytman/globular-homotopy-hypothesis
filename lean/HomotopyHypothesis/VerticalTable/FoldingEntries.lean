import HomotopyHypothesis.VerticalTable.FoldingCells

/-!
# The entries of the folding map

Throughout, `E` is a globular extension with composition operations `O`, `S` a marking of a table
`T` of width `k`, `d = ℓ(S)`, and `J_S` the relative cylinder of `S` over `E` and `O`, with datum
`(β, θ, μ)`; composites, reversals and identity cells are those of `O`. This file constructs the
entries of the folding map `λ : D^{U_S} → J_S` (`def:folding-map`, `Folding.lean`) at the main disks
of the vertical table `U_S`, and proves the equations of faces which make them a family over `U_S`.
The entries are `x_j = β(m_j)` at a position `j ∉ low(S)`, `x_j = μ_{m_j} ∗_d 1_{β(m_j)}` at
`j ∈ low(S)` (`foldOld`, with `foldRaisedCell` at `j ∈ low(S)`), and `z_{p,i} = Ξ_i`, for the run
`[p, end_d(p)]`, at the inserted position `(p, i)` (`foldNew`), where `Ξ_i` are the cells of
`FoldingCells.lean` (`def:folding-cells`). The theorems `isFamily_foldOld`, `foldNew_source_zero` and
`foldNew_source_succ` are the second and third steps of the proof of `def:folding-map`.

The formalization departs from the blueprint in two places. First, the dimension of a cell is part
of its type, so a cell whose dimension equals `â_j` only by a proof is read as an `â_j`-cell by
restriction along an identity `σ^=_{â_j, a}` of globes, and the main disk `m_j` at `j ∈ low(S)`, of
dimension `a_j = d`, is read as a `d`-cell; the four lemmas on the labels at the start of the file
serve these readings. Second, the claim of the second step of the proof of `def:folding-map`, on
the faces of `x_j` below `a_j`, is the separate theorem `gsFace_foldOld`.

## Background

The composites, reversals and identity cells of `O`, the relative cylinder `J_S = relCyl O S` with
its bottom, top and middle cells, thick runs and the lowest marks of their chains are recalled in
`FoldingCells.lean`; `foldDisk O S R i` is the cell `Ξ_i`. In `VerticalTable/Table.lean`
(`def:vertical-table-data`, `def:vertical-table`), `S.lowestPositions` is the set `low(S)` of
positions whose main disk is a lowest mark, `S.raisedTable` the raised table `T^{↑low(S)}` with long
labels `â_j`, and `S.verticalData` the insertion data `ν_S`, of level `d` and numbers `N_S(p)`. In a
globular set `W`, `gsFace W h ε w` is the face `s_c(w)` for `ε = σ` and `t_c(w)` for `ε = τ`, where
`h : c < dim w`; `globCells Y` is the underlying globular set of a model `Y`. The morphism
`Globe.sourceOrId m a h : D_m → D_a` is the source face for `m < a` and the identity for `m = a`
(`def:globe-source-or-id`), and `S.lowestPoint c h` (`Top.lean`) reads a `k`-cell `c` of `[T]`
with `k = d` along it as a `d`-cell. A family over a table (`Table.IsFamily`, `def:table-family`)
is a tuple of cells at the main disks whose faces agree as the short labels prescribe.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace Table.Marking

variable {T : Table}

/-- At a position `j ∈ low(S)`, the long label `â_j` of the raised table is `d + 1`. It is used to
read the entry `x_j` at a raised position, a `(d + 1)`-cell, as an `â_j`-cell. -/
theorem raisedTable_label_of_lowest (S : T.Marking) (j : Fin (T.width + 1))
    (h : S.lowestPositions j.val) : S.raisedTable.label (Sum.inl j) = S.leastDim + 1 := by
  show T.label (Sum.inl j) + @ite Nat (S.lowestPositions j.val) (Classical.propDecidable _) 1 0 = _
  rw [ite_eq_left h]
  refine Exists.elim h (fun _ hl => ?_)
  exact congrArg (· + 1) hl.right

/-- At a position `j ∉ low(S)`, the long label `â_j` of the raised table is the long label `a_j` of
`T`. -/
theorem raisedTable_label_of_not_lowest (S : T.Marking) (j : Fin (T.width + 1))
    (h : ¬ S.lowestPositions j.val) : S.raisedTable.label (Sum.inl j) = T.label (Sum.inl j) := by
  show T.label (Sum.inl j) + @ite Nat (S.lowestPositions j.val) (Classical.propDecidable _) 1 0 = _
  rw [ite_eq_right h]
  rfl

/-- At a position `j ∈ low(S)`, the long label `a_j` of `T`, which is the dimension of the main disk
`m_j`, is `d`. -/
theorem label_of_lowest (S : T.Marking) (j : Fin (T.width + 1)) (h : S.lowestPositions j.val) :
    T.label (Sum.inl j) = S.leastDim :=
  Exists.elim h (fun _ hl => hl.right)

/-- At a position `j ∈ low(S)`, the main disk `m_j` is a mark of `S`. -/
theorem isMark_disk_of_lowest (S : T.Marking) (j : Fin (T.width + 1))
    (h : S.lowestPositions j.val) : S.IsMark (T.disk j) :=
  Exists.elim h (fun _ hl => hl.left)

end Table.Marking

namespace VerticalTable

variable {E : GlobularExtension}

/-- **The entries of the folding map at the raised positions** (blueprint `def:folding-map` (1)).
The entry `x_j = μ_{m_j} ∗_d 1_{β(m_j)}` of the folding map at a position `j ∈ low(S)`, a
`(d + 1)`-cell of `J_S`. The main disk `m_j`, of dimension `a_j = d`,
is read as a `d`-cell by `lowestPoint`. -/
noncomputable def foldRaisedCell (O : CompositionOps E) {T : Table} (S : T.Marking)
    (j : Fin (T.width + 1)) (h : S.lowestPositions j.val) :
    (relCyl O S).cx.model.val.Cell (S.leastDim + 1) :=
  O.whiskerL _ (Nat.lt_succ_self _)
    ((relCyl O S).datum.mid (S.lowestPoint (T.disk j) (S.label_of_lowest j h))
      (S.isMark_lowestPoint _ (S.isMark_disk_of_lowest j h) (S.label_of_lowest j h)))
    (O.identity _ ((relCyl O S).datum.bot.app _
      ((tableGen E T).app _ (S.lowestPoint (T.disk j) (S.label_of_lowest j h)))))

/-- **The entries of the folding map at the old positions** (blueprint `def:folding-map` (1)).
Let `â_j` be the long label of the raised table `T^{↑low(S)}` at a position `j ≤ k`. For every
position `j ≤ k`, the value is the `â_j`-cell of `J_S` given by `x_j = β(m_j)` if `j ∉ low(S)` and
`x_j = μ_{m_j} ∗_d 1_{β(m_j)}` if `j ∈ low(S)`. The first cell has dimension `a_j` and the second
`d + 1`; each is read as an `â_j`-cell by restriction along the identity `σ^=_{â_j, a_j}`,
respectively `σ^=_{â_j, d+1}`, of globes. -/
noncomputable def foldOld (O : CompositionOps E) {T : Table} (S : T.Marking)
    (j : Fin (S.raisedTable.width + 1)) :
    (globCells (relCyl O S).cx.model.val).obj (S.raisedTable.label (Sum.inl j)) :=
  @dite _ (S.lowestPositions j.val) (Classical.propDecidable _)
    (fun h => (globCells (relCyl O S).cx.model.val).restrict
      (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_lowest j h)))
      (foldRaisedCell O S j h))
    (fun h => (globCells (relCyl O S).cx.model.val).restrict
      (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_not_lowest j h)))
      ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk j))))

/-- **The entries of the folding map at the inserted positions** (blueprint `def:folding-map` (2)).
Let `p ≤ k` be a position and `i < N_S(p)` a natural number; then `N_S(p) > 0`, so `[p, end_d(p)]`
is a thick `d`-run (`def:vertical-table-data` (4)). The value is the `(d + 1)`-cell `z_{p,i} = Ξ_i` of
`J_S` of that thick `d`-run (`foldDisk`). -/
noncomputable def foldNew (O : CompositionOps E) {T : Table} (S : T.Marking)
    (p : Fin (S.raisedTable.width + 1)) (i : Nat) (hi : i < S.verticalData.count p.val) :
    (globCells (relCyl O S).cx.model.val).obj (S.verticalData.level + 1) :=
  foldDisk O S (S.isChainStart_of_verticalCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) i

/-- The faces of the entry `x_j` below the long label `a_j` of `T` are those of `β(m_j)`: for a
position `j ≤ k` and a natural number `c < a_j`, `s_c(x_j) = s_c(β(m_j))` and
`t_c(x_j) = t_c(β(m_j))`. This is the claim in the second step of the proof of `def:folding-map`;
`isFamily_foldOld` uses it. -/
theorem gsFace_foldOld (O : CompositionOps E) {T : Table} (S : T.Marking) (j : Fin (T.width + 1))
    {c : Nat} (hc : c < T.label (Sum.inl j)) (ε : Globe.Face) :
    gsFace (globCells (relCyl O S).cx.model.val)
        (Nat.lt_of_lt_of_le hc (@Table.label_le_raise T S.lowestPositions (fun _ => Classical.propDecidable _) j)) ε
        (foldOld O S j)
      = gsFace (globCells (relCyl O S).cx.model.val) hc ε
          ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk j))) := by
  -- Case `j ∈ low(S)`: then `a_j = d`, so `c < d`, and `x_j = μ_{m_j} ∗_d 1_{β(m_j)}`.
  by_cases h : S.lowestPositions j.val
  · have hold : foldOld O S j = (globCells (relCyl O S).cx.model.val).restrict
        (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_lowest j h)))
        (foldRaisedCell O S j h) := dite_eq_left h
    rw [hold]
    have hlab := S.label_of_lowest j h
    have hcd : c < S.leastDim := Eq.subst (motive := fun t => c < t) hlab hc
    refine Eq.trans (gsFace_restrict_sourceOrId _ _ _ ε _) ?_
    have hmid := (relCyl O S).mid_lowest_src_tgt (S.lowestPoint (T.disk j) hlab)
      (S.isMark_lowestPoint _ (S.isMark_disk_of_lowest j h) hlab)
    have hid := O.identity_src_tgt (relCyl O S).cx.model
      ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (S.lowestPoint (T.disk j) hlab)))
    have hcomposable := Eq.trans hmid.left hid.right.symm
    -- Below `d`, the faces of `μ_{m_j} ∗_d 1_{β(m_j)}` are those of `1_{β(m_j)}`
    -- (cor:ops-composites-faces-below (1)), hence those of its source `β(m_j)`.
    refine Eq.trans (O.whiskerL_cellFace_below _ hcd (Nat.lt_succ_self _) ε _ _ hcomposable) ?_
    refine Eq.trans (cellFace_cellFace _ hcd (Nat.lt_succ_self _) ε Globe.Face.sigma _).symm ?_
    refine Eq.trans (congrArg (cellFace _ hcd ε) hid.left) ?_
    -- Naturality of `β` and of the generating cells undoes the reading of `m_j` as a `d`-cell.
    refine Eq.trans ((relCyl O S).datum.bot.naturality _ _).symm ?_
    refine Eq.trans (congrArg ((relCyl O S).datum.bot.app _) ((tableGen E T).naturality _ _).symm) ?_
    refine Eq.trans ?_ ((relCyl O S).datum.bot.naturality _ _)
    refine congrArg ((relCyl O S).datum.bot.app _) (Eq.trans ?_ ((tableGen E T).naturality _ _))
    exact congrArg ((tableGen E T).app _)
      (gsFace_restrict_sourceOrId T.cellSet (Nat.le_of_eq hlab.symm) hcd ε (T.disk j))
  -- Case `j ∉ low(S)`: `x_j` is `β(m_j)` read along an identity of globes.
  · have hold : foldOld O S j = (globCells (relCyl O S).cx.model.val).restrict
        (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_not_lowest j h)))
        ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk j))) := dite_eq_right h
    rw [hold]
    exact gsFace_restrict_sourceOrId _ _ _ ε _

/-- The entries `x_j` form a family over the raised table `T^{↑low(S)}` in the underlying globular
set of `J_S`: the second step of the proof of `def:folding-map`. The file `Folding.lean` passes
it to `thm:table-insert-disks-family`. -/
theorem isFamily_foldOld (O : CompositionOps E) {T : Table} (S : T.Marking) :
    S.raisedTable.IsFamily (globCells (relCyl O S).cx.model.val) (foldOld O S) := by
  intro j
  -- The short label `b_j` is less than `a_j` and `a_{j+1}`, so by `gsFace_foldOld` the gluing
  -- equation of `x` at `j` is that of `β(m_j)` and `β(m_{j+1})`, which holds because the main
  -- disks satisfy it (lem:table-main-disk-glue) and `β` commutes with restriction.
  have h₁ := gsFace_foldOld O S j.castSucc (T.edge_lt (Zigzag.Edge.left j)) Globe.Face.sigma
  have h₂ := gsFace_foldOld O S j.succ (T.edge_lt (Zigzag.Edge.right j)) Globe.Face.tau
  refine Eq.trans h₁ (Eq.trans ?_ h₂.symm)
  refine Eq.trans ((relCyl O S).datum.bot.naturality _ _).symm ?_
  refine Eq.trans (congrArg ((relCyl O S).datum.bot.app _) ((tableGen E T).naturality _ _).symm) ?_
  refine Eq.trans ?_ ((relCyl O S).datum.bot.naturality _ _)
  refine congrArg ((relCyl O S).datum.bot.app _) (Eq.trans ?_ ((tableGen E T).naturality _ _))
  exact congrArg ((tableGen E T).app _) (T.disk_glue j)

/-- The first hypothesis of `thm:table-insert-disks-family` for the folding map, in the third step
of the proof of `def:folding-map`: for a position `p ≤ k` with `N_S(p) > 0`,
`s(z_{p,0}) = t_d(x_p)`. Both sides are `β(c_0)`, where `c_0 = t_d(m_p)` is the first chain cell
of the thick `d`-run `[p, end_d(p)]`. -/
theorem foldNew_source_zero (O : CompositionOps E) {T : Table} (S : T.Marking)
    (p : Fin (S.raisedTable.width + 1)) (hp : 0 < S.verticalData.count p.val) :
    gsFace (globCells (relCyl O S).cx.model.val) (Nat.lt_succ_self _) Globe.Face.sigma
        (foldNew O S p 0 hp)
      = gsFace (globCells (relCyl O S).cx.model.val) (S.verticalData.long_gt p.val p.isLt hp)
          Globe.Face.tau (foldOld O S p) := by
  have R := S.isChainStart_of_verticalCount_pos hp
  have hN : S.verticalData.count p.val = S.chainLowCount R := S.verticalCount_of_isChainStart R
  have h0 : 0 < S.chainLowCount R := by
    rw [← hN]
    exact hp
  -- By lem:folding-cells (a) with `y = Λ_0 = 1_{β(c_0)}`, the cell `Ξ_0` starts at `β(c_0)`.
  have h₁ := foldStep_src_tgt O S R h0 (foldReturn O S R 0) (foldReturn_tgt O S R 0 (Nat.zero_le _))
  refine Eq.trans h₁.left (Eq.trans (O.identity_src_tgt _ _).left ?_)
  -- Since `a_p > d`, the position `p` is not in `low(S)`, and `x_p = β(m_p)`.
  have hlt : S.leastDim < T.label (Sum.inl p) :=
    R.long_gt p.val p.isLt (Nat.le_refl _) R.run.linked.le
  have hnot : ¬ S.lowestPositions p.val := fun hl =>
    Nat.lt_irrefl _ (Eq.subst (motive := fun t => S.leastDim < t) (S.label_of_lowest p hl) hlt)
  have hold : foldOld O S p = (globCells (relCyl O S).cx.model.val).restrict
      (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_not_lowest p hnot)))
      ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk p))) := dite_eq_right hnot
  -- With `c_0 = t_d(m_p)` (lem:table-chain-ends), `β(c_0) = t_d(β(m_p))`.
  rw [hold, R.chainCell_zero]
  refine Eq.trans (congrArg ((relCyl O S).datum.bot.app _) ((tableGen E T).naturality _ _)) ?_
  refine Eq.trans ((relCyl O S).datum.bot.naturality _ _) ?_
  refine Eq.trans ?_ ((globCells (relCyl O S).cx.model.val).restrict_comp _ _ _)
  exact congrArg (fun f => (globCells (relCyl O S).cx.model.val).restrict f
      ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk p))))
    (Globe.comp_face _ _ _ _ _ hlt Globe.Face.tau).symm

/-- The second hypothesis of `thm:table-insert-disks-family` for the folding map, in the third step
of the proof of `def:folding-map`: for a position `p ≤ k` and a natural number `i` with
`i + 1 < N_S(p)`, `s(z_{p,i+1}) = t(z_{p,i})`. Both sides are `θ(c_{l_{i+1}})` for the chain of the
thick `d`-run `[p, end_d(p)]`. -/
theorem foldNew_source_succ (O : CompositionOps E) {T : Table} (S : T.Marking)
    (p : Fin (S.raisedTable.width + 1)) (i : Nat) (hi : i + 1 < S.verticalData.count p.val) :
    gsFace (globCells (relCyl O S).cx.model.val) (Nat.lt_succ_self _) Globe.Face.sigma
        (foldNew O S p (i + 1) hi)
      = gsFace (globCells (relCyl O S).cx.model.val) (Nat.lt_succ_self _) Globe.Face.tau
          (foldNew O S p i (Nat.lt_of_succ_lt hi)) := by
  have R := S.isChainStart_of_verticalCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le (i + 1)) hi)
  have hN : S.verticalData.count p.val = S.chainLowCount R := S.verticalCount_of_isChainStart R
  have hi' : i + 1 < S.chainLowCount R := by
    rw [← hN]
    exact hi
  -- By lem:folding-cells (a) with `y = Λ_{i+1}`, (c), and (a) with `y = Λ_i`, we have
  -- `s(Ξ_{i+1}) = s(Λ_{i+1}) = θ(c_{l_{i+1}}) = t(Ξ_i)`; part (b) gives the hypotheses on `y`.
  have h₁ := foldStep_src_tgt O S R hi' (foldReturn O S R (i + 1)) (foldReturn_tgt O S R (i + 1) (Nat.le_of_lt hi'))
  have h₂ := foldReturn_src_succ O S R (Nat.lt_of_succ_lt hi')
  have h₃ := foldStep_src_tgt O S R (Nat.lt_of_succ_lt hi') (foldReturn O S R i)
    (foldReturn_tgt O S R i (Nat.le_of_lt (Nat.lt_of_succ_lt hi')))
  exact Eq.trans h₁.left (Eq.trans h₂ h₃.right.symm)

end VerticalTable

end HomotopyHypothesis.Globular
