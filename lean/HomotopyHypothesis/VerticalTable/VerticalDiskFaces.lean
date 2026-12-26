import HomotopyHypothesis.VerticalTable.Disks

/-!
# The faces of the vertical disks

For a marking `S` of a table `T` with `d = ℓ(S)`, this file proves what the faces of the vertical
disk `û` of a lowest mark `u` are, in the section `sec:verticaltable-table`: the source of `û` is
`β_U(u)` when `start(u)` does not start a thick `d`-run (`lem:vertical-disk-source`,
`verticalDisk_source_of_not_isChainStart`); the faces of `û` below dimension `d` are the images
under the bottom `β_U` of the faces of `u` (`lem:vertical-disk` (a), `gsFace_verticalDisk_below`);
the source of `û` is `β_U(u)` when `u` is a main disk (`lem:vertical-disk` (b),
`verticalDisk_source_of_disk`); and the vertical disks of the lowest marks of the chain of a thick
`d`-run `[p, q]` are the inserted disks `m̃_{p,0}, m̃_{p,1}, …` (`lem:vertical-disk` (c),
`verticalDisk_chain`). The vertical disks and the bottom are defined in `Disks.lean`; the other
declarations of this file are steps of the blueprint proofs.

A lowest mark is passed as a `d`-cell `u : T.Cells S.leastDim` with a proof `hu` that `u` is a
mark. The departures from the blueprint (`rem:vertical-disk-encoding`) are the equation of pairs in
part (b) of `lem:vertical-disk`, which comes from `verticalDisk_source_of_not_isChainStart`, and the
numbering of the inserted disks from `0` in its part (c).

## Background

From `VerticalTable/Disks.lean`: `S.verticalDisk u hu` is the vertical disk `û`
(`def:vertical-disk`), a `(d + 1)`-cell of `[U_S]` for the vertical table `U_S = S.verticalTable`,
and `S.bottomMap : [T] → [U_S]` is the bottom `β_U` (`def:vertical-bottom`). From
`VerticalTable/Table.lean`: `S.IsChainStart p` says that `[p, end_d(p)]` is a thick `d`-run, and
`S.verticalData` is the insertion data `ν_S` of `U_S`, whose inserted disks `m̃_{p,i}` are
`S.verticalData.newDisk p i` (`def:table-old-new-disks`). The file also uses the first position
`start(x)` of the run of a cell (`Table.runStart`, `def:table-cell-run`), the chain cells `c_l` of a
thick run (`def:table-chain-cells`), the number `N` and the indices `l_{i+1}` of the lowest marks of
a chain (`chainLowCount`, `chainLowIndex`, `def:marking-chain-lowest`), the face `ε_{a,b}^* w` of a
cell (`gsFace`, `def:gs-faces`), and the morphism `σ^=_{m,a}` of `def:globe-source-or-id`
(`Globe.sourceOrId`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

namespace Table.Marking

variable {T : Table}

/-- Case (2) of the proof of `def:vertical-disk`, for a `d`-cell `u`: if `p = start(u)` does not
start a thick `d`-run, then `a_p = d` and `u = [L_p, y]` for a morphism `y : D_d → D_{a_p}`
(`lem:table-run-thick-or-disk`). -/
theorem exists_cell_of_not_isChainStart (S : T.Marking) (u : T.Cells S.leastDim)
    (h : ¬ S.IsChainStart (T.runStart u)) :
    ∃ (hi : T.runStart u < T.width + 1) (y : Globe.Hom S.leastDim (T.label (Sum.inl ⟨T.runStart u, hi⟩))),
      u = T.cell (Sum.inl ⟨T.runStart u, hi⟩) y ∧ T.label (Sum.inl ⟨T.runStart u, hi⟩) = S.leastDim := by
  have R := T.isRun_runStart u
  have hC := T.inChain_runStart u
  cases R.isThickRun_or with
  | inl hth => exact absurd hth h
  | inr hpq =>
    refine Exists.elim hC (fun i hi1 => Exists.elim hi1 (fun hi hi2 => ?_))
    have hip : i = T.runStart u :=
      Nat.le_antisymm (Eq.subst (motive := fun t => i ≤ t) hpq.left.symm hi2.right.left) hi2.left
    subst hip
    refine Exists.elim hi2.right.right (fun y hy => ⟨hi, y, hy, ?_⟩)
    exact Eq.trans (T.longAt_of_lt hi).symm hpq.right

/-- If `L = d`, `y : D_d → D_L`, `L ≤ a` and `d + 1 ≤ a`, then `σ^=_{L,a} ∘ y` and
`σ^=_{d+1,a} ∘ σ_{d,d+1}` are both the source face `σ_{d,a}`. -/
theorem sourceOrId_comp_of_eq {d L a : Nat} (hL : L = d) (y : Globe.Hom d L) (h₁ : L ≤ a)
    (h₂ : d + 1 ≤ a) :
    Globe.comp (Globe.sourceOrId L a h₁) y
      = Globe.comp (Globe.sourceOrId (d + 1) a h₂)
          (Globe.face d (d + 1) (Nat.lt_succ_self d) Globe.Face.sigma) := by
  subst hL
  rw [Globe.eq_id _ y, Globe.comp_id, Globe.comp_face _ _ _ _ _ (Nat.lt_of_succ_le h₂),
    Globe.sourceOrId_of_lt _ _ h₁ (Nat.lt_of_succ_le h₂)]

/-- **Vertical disks and the bottom**, part (a) (blueprint `lem:vertical-disk` (a)). Let `S` be a
marking of a table `T`, let `d = ℓ(S)`, and let `u` be a lowest mark of `S`. For every natural
number `k < d` and every label `ε ∈ {σ, τ}`, `ε_{k,d+1}^* û = β_U(ε_{k,d}^* u)`. -/
theorem gsFace_verticalDisk_below (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u)
    {k : Nat} (hk : k < S.leastDim) (ε : Globe.Face) :
    gsFace S.verticalTable.cellSet (Nat.lt_succ_of_lt hk) ε (S.verticalDisk u hu)
      = S.bottomMap.app k (gsFace T.cellSet hk ε u) := by
  by_cases h : S.IsChainStart (T.runStart u)
  · -- Case (1): below `d`, `m̃_{p,i}`, `m̄_p`, `β_U(m_p)` and `β_U(u)` have the same faces.
    rw [S.verticalDisk_of_isChainStart u hu h]
    refine Eq.trans (S.verticalData.gsFace_newDisk_lower ⟨T.runStart u, runStart_lt u⟩ hk (S.lowIndex u)
      (S.lowIndex_lt u hu h) ε) ?_
    have hdisk := (T.isRun_runStart u).linked.gsFace_inChain_eq_disk (T.inChain_runStart u) hk ε
    refine Eq.trans ?_ (congrArg (S.bottomMap.app k) hdisk).symm
    refine Eq.trans ?_ (S.bottomMap.naturality _ _).symm
    refine Eq.trans ?_ (congrArg (gsFace S.verticalTable.cellSet _ ε)
      (S.bottomMap_disk ⟨T.runStart u, runStart_lt u⟩).symm)
    exact (@Table.gsFace_lowerFamily T S.lowestPositions (fun _ => Classical.propDecidable _) S.verticalTable.cellSet
      S.verticalData.oldDisk ⟨T.runStart u, runStart_lt u⟩ _ _ ε).symm
  · -- Case (2): both sides restrict `m̄_p` along `ε_{k,â_p}` (`lem:globe-comp-face`).
    rw [S.verticalDisk_of_not_isChainStart u hu h]
    refine Exists.elim (S.exists_cell_of_not_isChainStart u h) (fun hi h' =>
      Exists.elim h' (fun y hy => ?_))
    have hc : gsFace T.cellSet hk ε u = T.cell (Sum.inl ⟨T.runStart u, hi⟩)
        (Globe.face k _ (Nat.lt_of_lt_of_le hk (Globe.le_of_hom y)) ε) :=
      Eq.trans (congrArg (gsFace T.cellSet hk ε) hy.left) (T.gsFace_cell _ y hk ε)
    rw [hc]
    show _ = S.verticalTable.cellSet.restrict _ (S.verticalTable.cellSet.restrict _
      (S.verticalData.oldDisk ⟨T.runStart u, hi⟩))
    have hlt : k < S.raisedTable.label (Sum.inl ⟨T.runStart u, runStart_lt u⟩) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hk) (S.succ_leastDim_le_raised u hu h)
    refine Eq.trans (S.verticalTable.cellSet.restrict_comp _ _ _).symm ?_
    refine Eq.trans ?_ (S.verticalTable.cellSet.restrict_comp _ _ _)
    exact congrArg (fun f => S.verticalTable.cellSet.restrict f
        (S.verticalData.oldDisk ⟨T.runStart u, hi⟩))
      (Eq.trans (Globe.comp_face _ _ _ _ _ hlt ε) (Globe.comp_face _ _ _ _ _ hlt ε).symm)

/-- **The source of a vertical disk outside a thick run** (blueprint `lem:vertical-disk-source`): for a
lowest mark `u` of a marking `S` such that `start(u)` does not start a thick `ℓ(S)`-run, `s(û) = β_U(u)`.
Part (b) of `lem:vertical-disk` is deduced from it, and `lem:return-path` (c) uses it directly. -/
theorem verticalDisk_source_of_not_isChainStart (S : T.Marking) (u : T.Cells S.leastDim)
    (hu : S.IsMark u) (h : ¬ S.IsChainStart (T.runStart u)) :
    gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.sigma (S.verticalDisk u hu)
      = S.bottomMap.app _ u := by
  rw [S.verticalDisk_of_not_isChainStart u hu h]
  refine Exists.elim (S.exists_cell_of_not_isChainStart u h) (fun hi h' =>
    Exists.elim h' (fun y hy => ?_))
  -- With `u = [L_p, y]`, both sides restrict `m̄_p` along `σ_{d,â_p}` (`sourceOrId_comp_of_eq`).
  have hR : S.bottomMap.app _ u = S.verticalTable.cellSet.restrict y
      (S.verticalTable.cellSet.restrict
        (Globe.sourceOrId _ _ (@Table.label_le_raise T S.lowestPositions (fun _ => Classical.propDecidable _)
          ⟨T.runStart u, hi⟩))
        (S.verticalData.oldDisk ⟨T.runStart u, hi⟩)) :=
    congrArg (S.bottomMap.app _) hy.left
  rw [hR]
  refine Eq.trans (S.verticalTable.cellSet.restrict_comp _ _ _).symm ?_
  refine Eq.trans ?_ (S.verticalTable.cellSet.restrict_comp _ _ _)
  exact congrArg (fun f => S.verticalTable.cellSet.restrict f
      (S.verticalData.oldDisk ⟨T.runStart u, hi⟩))
    (sourceOrId_comp_of_eq hy.right y _ _).symm

/-- A position `p` with `a_p = n` forms the `n`-run `[p, p]` (`lem:table-run-ends` (a)). -/
theorem isRun_self_of_label_eq (T : Table) {n p : Nat} (hp : p < T.width + 1)
    (hn : T.label (Sum.inl ⟨p, hp⟩) = n) : T.IsRun n p p := by
  subst hn
  -- The interval `[p, p]` is `a_p`-linked.
  have L : T.IsLinked (T.label (Sum.inl ⟨p, hp⟩)) p p := by
    refine ⟨Nat.le_refl p, hp, ?_, ?_⟩
    · intro i hi h1 h2
      have hip : i = p := Nat.le_antisymm h2 h1
      subst hip
      exact Nat.le_refl _
    · intro i _ h1 h2
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl p)
  -- The ends: `b_{p-1} < a_p` and `b_p < a_p`, by the edge conditions of a table.
  refine Table.IsRun.of_ends L ?_ ?_
  · intro i hi hip
    subst hip
    exact T.edge_lt (Zigzag.Edge.right ⟨i, hi⟩)
  · intro hq
    exact T.edge_lt (Zigzag.Edge.left ⟨p, hq⟩)

/-- If a cell `x` is the main disk `m_j`, stated as an equation of pairs, then `start(x) = j`
(`lem:table-cell-run` (b) for the run `[j, j]`, `lem:table-disk-chain`). -/
theorem runStart_eq_of_eq_disk (T : Table) (j : Fin (T.width + 1)) {n : Nat} (x : T.Cells n)
    (hx : (⟨_, x⟩ : Σ n, T.Cells n) = ⟨_, T.disk j⟩) : T.runStart x = j.val := by
  have hinj := Sigma.mk.inj hx
  have hn : n = T.label (Sum.inl j) := hinj.left
  subst hn
  have hxj : x = T.disk j := eq_of_heq hinj.right
  subst hxj
  have R : T.IsRun (T.label (Sum.inl j)) j.val j.val := isRun_self_of_label_eq T j.isLt rfl
  exact T.runStart_eq_of_inChain R (T.disk_inChain j.isLt)

/-- **Vertical disks and the bottom**, part (b) (blueprint `lem:vertical-disk` (b)). Let `S` be a
marking of a table `T`, let `d = ℓ(S)`, let `u` be a lowest mark of `S`, and let `j` be a position
of `T` such that `u` is the main disk `m_j`. Then `s(û) = β_U(u)`. Since `u` is a `d`-cell and
`m_j` an `a_j`-cell, the hypothesis `hju` is an equation of pairs (`rem:vertical-disk-encoding`). -/
theorem verticalDisk_source_of_disk (S : T.Marking) (j : Fin (T.width + 1))
    (u : T.Cells S.leastDim) (hu : S.IsMark u)
    (hju : (⟨_, u⟩ : Σ n, T.Cells n) = ⟨_, T.disk j⟩) :
    gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.sigma (S.verticalDisk u hu)
      = S.bottomMap.app _ u := by
  -- `d = a_j`, and the run of `u` starts at `j`.
  have hd : S.leastDim = T.label (Sum.inl j) := congrArg Sigma.fst hju
  have hs : T.runStart u = j.val := runStart_eq_of_eq_disk T j u hju
  -- The run of `u` is not thick, since it contains `j` and `a_j = d`.
  have hnot : ¬ S.IsChainStart (T.runStart u) := by
    intro hc
    have hc' : S.IsChainStart j.val := Eq.subst (motive := fun t => S.IsChainStart t) hs hc
    have hlt : S.leastDim < T.label (Sum.inl ⟨j.val, j.isLt⟩) :=
      hc'.long_gt j.val j.isLt (Nat.le_refl _) hc'.run.linked.le
    have hlt' : S.leastDim < S.leastDim := Eq.subst (motive := fun t => S.leastDim < t) hd.symm hlt
    exact Nat.lt_irrefl _ hlt'
  exact S.verticalDisk_source_of_not_isChainStart u hu hnot

/-- **Vertical disks and the bottom**, part (c) (blueprint `lem:vertical-disk` (c)). Let `S` be a
marking of a table `T`, let `d = ℓ(S)`, and let `[p, q]` be a thick `d`-run of `T` whose chain has
`N` lowest marks, with indices `l_1 < ⋯ < l_N`. For every `i < N`, the number `p` is a position of
`T`, `i < N_S(p)`, and `ĉ_{l_{i+1}} = m̃_{p,i}`. The lowest marks are numbered from `0`
(`S.chainLowIndex R i` is `l_{i+1}`), and `c_{l_{i+1}}` is a mark by `lem:marking-chain-lowest`
(a) (`rem:vertical-disk-encoding`). -/
theorem verticalDisk_chain (S : T.Marking) {p q : Nat} (R : T.IsThickRun S.leastDim p q) {i : Nat}
    (hi : i < S.chainLowCount R) :
    ∃ (hp : p < T.width + 1) (hi' : i < S.verticalData.count p),
      S.verticalDisk (R.chainCell (S.chainLowIndex R i)) (S.chainLowIndex_spec R hi).right.left
        = S.verticalData.newDisk ⟨p, hp⟩ i hi' := by
  -- `q = end_d(p)` (`lem:table-run-end` (b)), so `p` starts a thick `d`-run and `N_S(p) = N`.
  have hq : q = T.runEnd S.leastDim p := R.run.eq_runEnd
  subst hq
  have hcount : S.verticalCount p = S.chainLowCount R := S.verticalCount_of_isChainStart R
  have hi' : i < S.verticalData.count p := by
    rw [S.verticalData_count, hcount]
    exact hi
  refine ⟨R.run.linked.start_lt, hi', ?_⟩
  -- The run of `c_{l_{i+1}}` starts at `p` and its chain index is `l_{i+1}` (`lem:table-chain-list`
  -- (c)), so case (1) of `def:vertical-disk` applies, with `i` lowest marks below `l_{i+1}`.
  have hl := (S.chainLowIndex_spec R hi).left
  have hinC := R.chainCell_inChain (S.chainLowIndex R i)
  have hstart : T.runStart (R.chainCell (S.chainLowIndex R i)) = p :=
    T.runStart_eq_of_inChain R.run hinC
  have key : ∀ (a : Nat) (ha : a < T.width + 1) (j : Nat) (hj : j < S.verticalData.count a),
      a = p → j = i → S.verticalData.newDisk ⟨a, ha⟩ j hj
        = S.verticalData.newDisk ⟨p, R.run.linked.start_lt⟩ i hi' := by
    intro a ha j hj h₁ h₂
    subst h₁
    subst h₂
    rfl
  have hlow : ∀ (a : Nat) (ha : a = p) (hcs : S.IsChainStart a),
      countBelow (fun l => S.IsLowest (hcs.chainCell l))
        (T.chainIndex S.leastDim a (R.chainCell (S.chainLowIndex R i))) = i := by
    intro a ha hcs
    subst ha
    rw [R.chainIndex_chainCell hl]
    exact countBelow_nthBelow _ _ i (Nat.le_of_lt hi)
  have hcs : S.IsChainStart (T.runStart (R.chainCell (S.chainLowIndex R i))) := by
    rw [hstart]
    exact R
  rw [S.verticalDisk_of_isChainStart _ _ hcs]
  refine key _ _ _ _ hstart ?_
  rw [S.lowIndex_of_isChainStart _ hcs]
  exact hlow _ hstart hcs

end Table.Marking

end HomotopyHypothesis.Globular
