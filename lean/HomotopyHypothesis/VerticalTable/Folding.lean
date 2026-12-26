import HomotopyHypothesis.VerticalTable.FoldingEntries

/-!
# The folding map

This file formalizes the last part of the section "The top and the folding map" of the chapter
"Fillers through the vertical table" (blueprint `sec:verticaltable-folding`). Let `E` be a
globular extension with composition operations `O`, let `S` be a marking of a table `T` of width
`k`, let `d = ℓ(S)` be its least mark dimension, and let `J_S` be the relative cylinder of `S` over
`E` and `O`, with datum `(β, θ, μ)`. The folding map `λ : D^{U_S}_E → J_S` (`def:folding-map`) is the
morphism of models named by a family over the vertical table `U_S`: its entries are the cells `x_j`
at the old positions and the cells `z_{p,i} = Ξ_i` at the inserted positions, which are defined,
together with the proof that they form a family, in VerticalTable/FoldingCells.lean and
VerticalTable/FoldingEntries.lean.

The file proves that `λ(m̄_j) = x_j` and `λ(m̃_{p,i}) = z_{p,i}` (`lem:folding-map-disks`), and the
three parts of `lem:folding-map`: `λ ∘ β_U = β`, `λ(û) = μ_u ∗_d G_u` with `G_u = λ(Ĝ_u)`, and
`λ(t(û)) = θ(u)`, for every lowest mark `u` of `S`. The main declarations are `fold` and the three
parts `fold_comp_bottom`, `fold_verticalDisk` and `fold_target_verticalDisk` of `lem:folding-map`.

The proofs follow the blueprint proofs. Two points are particular to the formalization. Step 1 of
the proof of `lem:folding-map`, the equation `λ(Λ̂_i) = Λ_i` for the return paths along a chain, is
the separate lemma `fold_chainReturn`. And the formalization reads some cells in a dimension that
equals their own only by a proof, by restriction along the identity morphism `σ^=_{m,m}` of globes
(`def:globe-source-or-id`): the main disk `m_j` at a position `j ∈ low(S)` is read as a `d`-cell, and
the entry `x_j` at such a position as a cell of the dimension `â_j = d + 1` of the raised table.
The lemma `gsFace_sigma_of_src_eq`, and the identifications of a chain cell or of a main disk with
the lowest mark `u` in the proof of `fold_verticalDisk`, deal with these readings; they have no
counterpart in the blueprint.

## Background

The relative cylinder `J_S` is `relCyl O S` (RelativeCylinder/MarkingCylinderExists.lean,
`def:chosen-relative-cylinder`), a relative cylinder of `S` over `E` and `O` chosen by the axiom of
choice. Its model is `(relCyl O S).cx.model`; its datum `(relCyl O S).datum` consists of the bottom
`β = datum.bot` and the top `θ = datum.top`, morphisms of models `D^T_E → J_S`, and of the middle
cells `μ_v = datum.mid v hv` at the marks `v` of `S` (`def:marking-cylinder-datum`). A lowest mark
of `S` is a mark of dimension `d` (`def:marking-least-dim`); in the statements it is a cell
`u : T.Cells S.leastDim` with the proof `hu : S.IsMark u` that it is a mark.

The vertical table `U_S = S.verticalTable` (VerticalTable/Table.lean, `def:vertical-table`) is
obtained from the raised table `S.raisedTable`, which is `T` with the long label raised by one at
every position of `low(S)`, by inserting `N_S(p)` disks of dimension `d + 1` after every position `p`.
Here `low(S)` is the set of positions `j` whose main disk `m_j` is a lowest mark, and `N_S(p)` is the
number of lowest marks of the chain of the thick `d`-run `[p, end_d(p)]` if `p` starts a thick
`d`-run, which is the proposition `S.IsChainStart p`, and `0` otherwise. The insertion data are
`S.verticalData`, with `N_S(p) = S.verticalData.count p`, and the positions of the raised table are
those of `T`. The old disk `m̄_j` is `S.verticalData.oldDisk j` and the inserted disk `m̃_{p,i}` is
`S.verticalData.newDisk p i hi` (Tables/InsertDisksPositions.lean, `def:table-old-new-disks`).
The bottom `β_U : D^T_E → D^{U_S}_E` is `bottom E S`, and the vertical disk `û` of a lowest mark
`u`, a `(d + 1)`-cell of `[U_S]`, is `S.verticalDisk u hu` (VerticalTable/Disks.lean,
`def:vertical-bottom` and `def:vertical-disk`).

The return path `Ĝ_u` of a lowest mark `u` and the return paths `Λ̂_i` along a chain, cells of
`D^{U_S}_E`, are `returnPath O S u` and `chainReturn O S R i` (VerticalTable/ReturnPaths.lean,
`def:return-path`), where `R` is the proof that `p` starts a thick `d`-run. The return paths `Λ_i`
along a chain in `J_S` are `foldReturn O S R i` (VerticalTable/FoldingCells.lean,
`def:folding-cells`), and the entries `x_j` and `z_{p,i}` of the folding map are `foldOld O S j` and
`foldNew O S p i hi` (VerticalTable/FoldingEntries.lean, `def:folding-map`).

The representable `D^T_E` is `tableRep E T`, and the generating cell of a cell `e` of `[T]` is
`(tableGen E T).app _ e` (PresentedComplexes/Representables.lean, `def:table-representable`); the
blueprint writes it `e`, and so do the docstrings below. The composite `m ∗_j x` of a
`(j + 1)`-cell `m` after a cell `x` is `O.whiskerL Y h m x` (Coherator/Composites.lean,
`def:ops-composites` (1)); it is a total operation, with the value `x` when `m` and `x` are not
composable. For a `b`-cell `w` of a globular set `W` and `a < b`, `gsFace W h ε w` is the face
`ε_{a,b}^* w` (Globular/GlobeFace.lean), and `Globe.Face.sigma`, `Globe.Face.tau` are the labels
`σ`, `τ` of the source and the target.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {E : GlobularExtension}

/-- **The folding map** (blueprint `def:folding-map`). Let `E` be a globular extension with
composition operations `O`, `S` a marking of a table `T`, and `J_S` the relative cylinder of `S` over
`E` and `O`. The folding map `λ : D^{U_S}_E → J_S` is the morphism of models `⟨x'⟩` named by the
combined family `x'` over the vertical table `U_S` (`def:table-insert-family`, `def:family-morphism`)
of the cells `x_j` at the old positions and `z_{p,i}` at the inserted positions. The proof that `x'`
is a family is `thm:table-insert-disks-family` (`isFamily_insertFamily`), applied to the facts
`isFamily_foldOld`, `foldNew_source_zero` and `foldNew_source_succ` of FoldingEntries.lean. -/
noncomputable def fold (O : CompositionOps E) {T : Table} (S : T.Marking) :
    (modelCat E).Hom (tableRep E S.verticalTable) (relCyl O S).cx.model :=
  familyMap (chosenCocone_isColimit E S.verticalTable) (relCyl O S).cx.model
    (S.verticalData.insertFamily (globCells (relCyl O S).cx.model.val) (foldOld O S) (foldNew O S))
    (S.verticalData.isFamily_insertFamily _ (isFamily_foldOld O S) (foldNew O S)
      (foldNew_source_zero O S) (foldNew_source_succ O S))

/-- **The folding map on the inserted disks** (blueprint `lem:folding-map-disks` (b)). Let `E` be a
globular extension with composition operations `O`, `S` a marking of a table `T` of width `k`, and
`λ` the folding map. For every position `p ≤ k` and every `i < N_S(p)`, `λ(m̃_{p,i}) = z_{p,i}`. -/
theorem fold_newDisk (O : CompositionOps E) {T : Table} (S : T.Marking)
    (p : Fin (S.raisedTable.width + 1)) (i : Nat) (hi : i < S.verticalData.count p.val) :
    (fold O S).app _ ((tableGen E S.verticalTable).app _ (S.verticalData.newDisk p i hi))
      = foldNew O S p i hi :=
  Eq.trans (familyMap_tableCell (chosenCocone_isColimit E S.verticalTable) (relCyl O S).cx.model _ _
      (S.verticalData.newDisk p i hi))
    (S.verticalData.familyHom_insertFamily_new _ (isFamily_foldOld O S) (foldNew O S)
      (foldNew_source_zero O S) (foldNew_source_succ O S) p i hi)

/-- **The folding map on the old disks** (blueprint `lem:folding-map-disks` (a)). Let `E` be a
globular extension with composition operations `O`, `S` a marking of a table `T` of width `k`, and
`λ` the folding map. For every position `j ≤ k`, `λ(m̄_j) = x_j`. -/
theorem fold_oldDisk (O : CompositionOps E) {T : Table} (S : T.Marking)
    (j : Fin (S.raisedTable.width + 1)) :
    (fold O S).app _ ((tableGen E S.verticalTable).app _ (S.verticalData.oldDisk j)) = foldOld O S j :=
  Eq.trans (familyMap_tableCell (chosenCocone_isColimit E S.verticalTable) (relCyl O S).cx.model _ _
      (S.verticalData.oldDisk j))
    (S.verticalData.familyHom_insertFamily_old _ (isFamily_foldOld O S) (foldNew O S)
      (foldNew_source_zero O S) (foldNew_source_succ O S) j)

/-- A step of the proof of `fold_comp_bottom`, with no blueprint counterpart. Let `x` be a
`(d + 1)`-cell and `y` an `L`-cell of a model `Y`, where `L = d`. If `s(x)` is `y` read as a
`d`-cell, by restriction along the identity morphism `σ^=_{d,L}` of globes, then the source face
`σ_{L,d+1}^* x` of `x` in dimension `L` is `y`. -/
theorem gsFace_sigma_of_src_eq {E' : GlobularExtension} {Y : Mod E'} {L d : Nat} (hL : L = d)
    (hlt : L < d + 1) (x : Y.val.Cell (d + 1)) (y : Y.val.Cell L)
    (h : Y.val.src x = (globCells Y.val).restrict (Globe.sourceOrId d L (Nat.le_of_eq hL.symm)) y) :
    gsFace (globCells Y.val) hlt Globe.Face.sigma x = y := by
  subst hL
  rw [Globe.sourceOrId_self] at h
  exact Eq.trans h ((globCells Y.val).restrict_id _ y)

/-- **The folding map after the bottom** (blueprint `lem:folding-map` (a)). Let `E` be a globular
extension with composition operations `O`, `S` a marking of a table `T`, `J_S` the relative
cylinder of `S` over `E` and `O`, with bottom `β`, and `λ` the folding map. Then
`λ ∘ β_U = β : D^T_E → J_S`. -/
theorem fold_comp_bottom (O : CompositionOps E) {T : Table} (S : T.Marking) :
    (modelCat E).comp (fold O S) (bottom E S) = (relCyl O S).datum.bot := by
  -- Both sides are morphisms out of `D^T_E`, which is free on `[T]`: compare them on the main
  -- disks `m_j`. First, `β_U(m_j) = σ^=_{a_j,â_j}^* m̄_j`, so `λ(β_U(m_j)) = σ^=_{a_j,â_j}^* x_j`.
  refine (isFreeOn_tableRep E T).hom_ext _ _ (T.hom_ext_disk _ _ (fun j => ?_))
  show (fold O S).app _ ((bottom E S).app _ ((tableGen E T).app _ (T.disk j)))
    = (relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk j))
  rw [bottom_tableGen, S.bottomMap_disk]
  have hle := @Table.label_le_raise T S.lowestPositions (fun _ => Classical.propDecidable _) j
  have h₁ : (tableGen E S.verticalTable).app _
      (@Table.lowerFamily T S.lowestPositions (fun _ => Classical.propDecidable _) S.verticalTable.cellSet
        S.verticalData.oldDisk j)
      = (tableRep E S.verticalTable).val.restrict (E.incl.map (Globe.sourceOrId _ _ hle))
        ((tableGen E S.verticalTable).app _ (S.verticalData.oldDisk j)) :=
    (tableGen E S.verticalTable).naturality _ _
  refine Eq.trans (congrArg ((fold O S).app _) h₁) ?_
  refine Eq.trans ((fold O S).naturality _ _) ?_
  refine Eq.trans (congrArg ((globCells (relCyl O S).cx.model.val).restrict (Globe.sourceOrId _ _ hle))
    (fold_oldDisk O S j)) ?_
  by_cases h : S.lowestPositions j.val
  · -- Case `j ∈ low(S)`: the value is the source of `x_j = μ_{m_j} ∗_d 1_{β(m_j)}`, which is the
    -- source `β(m_j)` of the identity cell.
    have hold : foldOld O S j = (globCells (relCyl O S).cx.model.val).restrict
        (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_lowest j h)))
        (foldRaisedCell O S j h) := dite_eq_left h
    rw [hold]
    have hlab := S.label_of_lowest j h
    have hlt : T.label (Sum.inl j) < S.leastDim + 1 :=
      Nat.lt_succ_of_le (Nat.le_of_eq hlab)
    refine Eq.trans ((globCells (relCyl O S).cx.model.val).restrict_comp _ _ _).symm ?_
    have hface : Globe.comp (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_lowest j h)))
        (Globe.sourceOrId _ _ hle) = Globe.face _ (S.leastDim + 1) hlt Globe.Face.sigma := by
      exact Eq.trans (congrArg (Globe.comp _) (Globe.sourceOrId_of_lt _ _ hle (Nat.lt_of_lt_of_le hlt
        (Nat.le_of_eq (S.raisedTable_label_of_lowest j h).symm)))) (Globe.comp_face _ _ _ _ _ _ _)
    refine Eq.trans (congrArg (fun f => (globCells (relCyl O S).cx.model.val).restrict f
      (foldRaisedCell O S j h)) hface) ?_
    have hmid := (relCyl O S).mid_lowest_src_tgt (S.lowestPoint (T.disk j) hlab)
      (S.isMark_lowestPoint _ (S.isMark_disk_of_lowest j h) hlab)
    have hid := O.identity_src_tgt (relCyl O S).cx.model
      ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (S.lowestPoint (T.disk j) hlab)))
    refine gsFace_sigma_of_src_eq hlab hlt _ _ ?_
    refine Eq.trans (O.whiskerL_src_base _ _ _ (Eq.trans hmid.left hid.right.symm)) ?_
    refine Eq.trans hid.left ?_
    refine Eq.trans (congrArg ((relCyl O S).datum.bot.app _) ((tableGen E T).naturality _ _)) ?_
    exact (relCyl O S).datum.bot.naturality _ _
  · -- Case `j ∉ low(S)`: `x_j = β(m_j)`, and both restrictions are along identity morphisms.
    have hold : foldOld O S j = (globCells (relCyl O S).cx.model.val).restrict
        (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_not_lowest j h)))
        ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk j))) := dite_eq_right h
    rw [hold]
    refine Eq.trans ((globCells (relCyl O S).cx.model.val).restrict_comp _ _ _).symm ?_
    exact Eq.trans (congrArg (fun f => (globCells (relCyl O S).cx.model.val).restrict f
        ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ (T.disk j)))) (Globe.eq_id _ _))
      ((globCells (relCyl O S).cx.model.val).restrict_id _ _)

/-- Step 1 of the proof of `lem:folding-map`, a separate lemma of the formalization. Let `E` be a
globular extension with composition operations `O`, `S` a marking of a table `T`, `λ` the folding
map, and `p` a position that starts a thick `ℓ(S)`-run (`R`). For every `i ≤ N_S(p)`, the folding
map sends the return path `Λ̂_i` along the chain of that run to the return path `Λ_i` along the
chain in `J_S`: `λ(Λ̂_i) = Λ_i`. The proof is by induction on `i`. -/
theorem fold_chainReturn (O : CompositionOps E) {T : Table} (S : T.Marking) {p : Nat}
    (R : S.IsChainStart p) {i : Nat} (hi : i ≤ S.verticalData.count p) :
    (fold O S).app _ (chainReturn O S R i) = foldReturn O S R i := by
  revert hi
  induction i with
  | zero =>
    -- `λ(1_{β_U(c_0)}) = 1_{λ(β_U(c_0))} = 1_{β(c_0)}`, by `fold_comp_bottom`.
    intro _
    exact Eq.trans (O.identity_map (fold O S) _)
      (congrArg (O.identity _) (PresheafHom.congr_app (fold_comp_bottom O S) _ _))
  | succ i ih =>
    -- `Λ̂_i` and `(m̃_{p,i})⁻¹` are composable, so `λ` preserves their composite and the reversal;
    -- then the induction hypothesis and `fold_newDisk`.
    intro hi
    have hlt : i < S.verticalData.count p := Nat.lt_of_succ_le hi
    have hsrc := (chainReturn_src_tgt O S R i hlt).left.left
    have hd := chainDisk_of_lt O S R hlt
    have hcomposable : (tableRep E S.verticalTable).val.src (chainReturn O S R i)
        = cellFace (tableRep E S.verticalTable).val (Nat.lt_succ_self _) Globe.Face.tau
          (O.reversal _ (chainDisk O S R i)) := by
      refine Eq.trans hsrc ?_
      refine Eq.trans ?_ (O.reversal_tgt _ _).symm
      rw [hd]
      exact (tableGen_src _ _).symm
    refine Eq.trans (O.whiskerL_map (fold O S) _ _ _ hcomposable) ?_
    refine congr (congrArg (O.whiskerL _ _) (ih (Nat.le_of_lt hlt))) ?_
    refine Eq.trans (O.reversal_map (fold O S) _) (congrArg (O.reversal _) ?_)
    rw [hd]
    exact fold_newDisk O S ⟨p, R.run.linked.start_lt⟩ i hlt

/-- **The folding map on the vertical disks** (blueprint `lem:folding-map` (b)). Let `E` be a
globular extension with composition operations `O`, `S` a marking of a table `T`, `d = ℓ(S)`,
`J_S` the relative cylinder of `S` over `E` and `O`, with middle cells `μ`, and `λ` the folding map.
For every lowest mark `u` of `S`, `λ(û) = μ_u ∗_d G_u`, where `G_u = λ(Ĝ_u)` is the image of the
return path of `u`. As in the blueprint, the statement does not assert that `μ_u` and `G_u` are
composable; the proof of `fold_target_verticalDisk` establishes it. -/
theorem fold_verticalDisk (O : CompositionOps E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    (fold O S).app _ ((tableGen E S.verticalTable).app _ (S.verticalDisk u hu))
      = O.whiskerL _ (Nat.lt_succ_self _) ((relCyl O S).datum.mid u hu)
          ((fold O S).app _ (returnPath O S u)) := by
  have hmid : ∀ (c : T.Cells S.leastDim) (hc : S.IsMark c), c = u →
      (relCyl O S).datum.mid c hc = (relCyl O S).datum.mid u hu := by
    intro c hc he
    subst he
    rfl
  by_cases h : S.IsChainStart (T.runStart u)
  · -- Case 1: `p = start(u)` starts a thick `d`-run, `u = c_l` and `û = m̃_{p,i}`, so
    -- `λ(û) = Ξ_i = μ_u ∗_d ((β(Π_l))⁻¹ ∗_d Λ_i)`; the image of `Ĝ_u = (β_U(Π_l))⁻¹ ∗_d Λ̂_i` is the
    -- inner composite, by `fold_chainReturn` and `fold_comp_bottom`.
    rw [S.verticalDisk_of_isChainStart u hu h]
    refine Eq.trans (fold_newDisk O S _ _ _) ?_
    have hcell := S.chainCell_chainIndex_self u h
    have hlow : S.IsLowest (h.chainCell (T.chainIndex S.leastDim (T.runStart u) u)) := by
      rw [hcell.right]
      exact ⟨hu, rfl⟩
    have hci := S.chainLowIndex_of_isLowest h hcell.left hlow
    have hidx : S.lowIndex u = countBelow (fun l => S.IsLowest (h.chainCell l))
        (T.chainIndex S.leastDim (T.runStart u) u) := S.lowIndex_of_isChainStart u h
    have hN : S.lowIndex u < S.chainLowCount h := by
      rw [hidx]
      exact hci.left
    have hcl : S.chainLowIndex h (S.lowIndex u) = T.chainIndex S.leastDim (T.runStart u) u := by
      rw [hidx]
      exact hci.right
    show foldStep O S h (S.lowIndex u) (foldReturn O S h (S.lowIndex u)) = _
    rw [foldStep_of_lt O S h hN, returnPath_of_isChainStart O S u h]
    have hrp := returnPath_src_tgt O S u hu
    have hpath := extendedChainPath_src_tgt O h hcell.left
    have hcr := (chainReturn_src_tgt O S h (S.lowIndex u) (S.lowIndex_lt u hu h)).left
    have hcomposable : (tableRep E S.verticalTable).val.src (O.reversal _ ((bottom E S).app _
          (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))))
        = cellFace (tableRep E S.verticalTable).val (Nat.lt_succ_self _) Globe.Face.tau
          (chainReturn O S h (S.lowIndex u)) := by
      refine Eq.trans (O.reversal_src _ _) ?_
      refine Eq.trans ((bottom E S).naturality _ _).symm ?_
      exact Eq.trans (congrArg ((bottom E S).app _) hpath.right) hcr.right.symm
    refine Eq.trans ?_ (congrArg (O.whiskerL _ _ _) (O.whiskerL_map (fold O S) _ _ _ hcomposable).symm)
    refine Eq.trans ?_ (congrArg (O.whiskerL _ _ _) (congr (congrArg (O.whiskerL _ _)
      (O.reversal_map (fold O S) _).symm) (fold_chainReturn O S h (Nat.le_of_lt (S.lowIndex_lt u hu h))).symm))
    have hb : (relCyl O S).datum.bot.app _ (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))
        = (fold O S).app _ ((bottom E S).app _ (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))) :=
      (PresheafHom.congr_app (fold_comp_bottom O S) _ _).symm
    rw [← hb]
    -- The middle cell at the chain cell `c_{l_{i+1}}` is `μ_u`, since `l_{i+1} = l` and `c_l = u`.
    have key : ∀ (m : Nat) (hm : m = T.chainIndex S.leastDim (T.runStart u) u)
        (hmk : S.IsMark (h.chainCell m)),
        O.whiskerL _ (Nat.lt_succ_self _) ((relCyl O S).datum.mid (h.chainCell m) hmk)
          (O.whiskerL _ (Nat.lt_succ_self _)
            (O.reversal _ ((relCyl O S).datum.bot.app _ (extendedChainPath O h m)))
            (foldReturn O S h (S.lowIndex u)))
        = O.whiskerL _ (Nat.lt_succ_self _) ((relCyl O S).datum.mid u hu)
          (O.whiskerL _ (Nat.lt_succ_self _)
            (O.reversal _ ((relCyl O S).datum.bot.app _
              (extendedChainPath O h (T.chainIndex S.leastDim (T.runStart u) u))))
            (foldReturn O S h (S.lowIndex u))) := by
      intro m hm hmk
      subst hm
      rw [hmid _ hmk hcell.right]
    exact key _ hcl _
  · -- Case 2: `u` is the main disk `m_p` at `p = start(u) ∈ low(S)` and `û = m̄_p`, so
    -- `λ(û) = x_p = μ_u ∗_d 1_{β(u)}`, and `λ(Ĝ_u) = λ(1_{β_U(u)}) = 1_{β(u)}` by `fold_comp_bottom`.
    rw [S.verticalDisk_of_not_isChainStart u hu h, returnPath_of_not_isChainStart O S u h]
    have hl := S.lowestPositions_runStart u hu h
    have hgen := (tableGen E S.verticalTable).naturality
      (Globe.sourceOrId _ _ (S.succ_leastDim_le_raised u hu h))
      (S.verticalData.oldDisk ⟨T.runStart u, Table.Marking.runStart_lt u⟩)
    refine Eq.trans (congrArg ((fold O S).app _) hgen) ?_
    refine Eq.trans ((fold O S).naturality _ _) ?_
    refine Eq.trans (congrArg ((globCells (relCyl O S).cx.model.val).restrict _)
      (fold_oldDisk O S ⟨T.runStart u, Table.Marking.runStart_lt u⟩)) ?_
    have hold : foldOld O S ⟨T.runStart u, Table.Marking.runStart_lt u⟩ = (globCells (relCyl O S).cx.model.val).restrict
        (Globe.sourceOrId _ _ (Nat.le_of_eq (S.raisedTable_label_of_lowest ⟨T.runStart u, Table.Marking.runStart_lt u⟩ hl)))
        (foldRaisedCell O S ⟨T.runStart u, Table.Marking.runStart_lt u⟩ hl) := dite_eq_left hl
    rw [hold]
    refine Eq.trans ((globCells (relCyl O S).cx.model.val).restrict_comp _ _ _).symm ?_
    refine Eq.trans (congrArg (fun f => (globCells (relCyl O S).cx.model.val).restrict f
      (foldRaisedCell O S ⟨T.runStart u, Table.Marking.runStart_lt u⟩ hl)) (Globe.eq_id _ _)) ?_
    refine Eq.trans ((globCells (relCyl O S).cx.model.val).restrict_id _ _) ?_
    refine Eq.trans ?_ (congrArg (O.whiskerL _ _ _) (O.identity_map (fold O S) _).symm)
    refine Eq.trans ?_ (congrArg (fun t => O.whiskerL _ (Nat.lt_succ_self _) ((relCyl O S).datum.mid u hu)
      (O.identity _ t)) (PresheafHom.congr_app (fold_comp_bottom O S) _ _).symm)
    -- The main disk `m_p`, read as a `d`-cell, is `u`.
    have hcellu : S.lowestPoint (T.disk ⟨T.runStart u, Table.Marking.runStart_lt u⟩)
        (S.label_of_lowest ⟨T.runStart u, Table.Marking.runStart_lt u⟩ hl) = u := by
      refine Exists.elim (S.exists_cell_of_not_isChainStart u h) (fun hi h' =>
        Exists.elim h' (fun y hy => ?_))
      refine Eq.trans ?_ (Eq.trans (T.cell_eq_restrict_disk _ y).symm hy.left.symm)
      exact congrArg (fun g => T.cellSet.restrict g (T.disk ⟨T.runStart u, hi⟩))
        (Globe.hom_eq_of_dim_eq hy.right.symm _ _)
    have key : ∀ (c : T.Cells S.leastDim) (hc : S.IsMark c), c = u →
        O.whiskerL _ (Nat.lt_succ_self _) ((relCyl O S).datum.mid c hc)
          (O.identity _ ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ c)))
        = O.whiskerL _ (Nat.lt_succ_self _) ((relCyl O S).datum.mid u hu)
          (O.identity _ ((relCyl O S).datum.bot.app _ ((tableGen E T).app _ u))) := by
      intro c hc he
      subst he
      rfl
    exact key _ _ hcellu

/-- **The folding map on the targets of the vertical disks** (blueprint `lem:folding-map` (c)). Let
`E` be a globular extension with composition operations `O`, `S` a marking of a table `T`, `J_S`
the relative cylinder of `S` over `E` and `O`, with top `θ`, and `λ` the folding map. For every
lowest mark `u` of `S`, `λ(t(û)) = θ(u)`. Here `t(û)` is written as the face `τ_{d,d+1}^* û`
of the `(d + 1)`-cell `û` of `[U_S]`, where `d = ℓ(S)`. -/
theorem fold_target_verticalDisk (O : CompositionOps E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    (fold O S).app _ ((tableGen E S.verticalTable).app _
        (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.tau (S.verticalDisk u hu)))
      = (relCyl O S).datum.top.app _ ((tableGen E T).app _ u) := by
  have hmid := (relCyl O S).mid_lowest_src_tgt u hu
  have hrp := returnPath_src_tgt O S u hu
  have hG : (relCyl O S).cx.model.val.tgt ((fold O S).app _ (returnPath O S u))
      = (relCyl O S).datum.bot.app _ ((tableGen E T).app _ u) :=
    Eq.trans ((fold O S).naturality _ _).symm (Eq.trans (congrArg ((fold O S).app _) hrp.right)
      (PresheafHom.congr_app (fold_comp_bottom O S) _ _))
  -- `λ` commutes with targets, and `λ(û) = μ_u ∗_d G_u` with `s(μ_u) = β(u) = t(G_u)`, so the
  -- value is `t(μ_u) = θ(u)`.
  refine Eq.trans (congrArg ((fold O S).app _) (tableGen_tgt _ _).symm) ?_
  refine Eq.trans ((fold O S).naturality _ _) ?_
  refine Eq.trans (congrArg (relCyl O S).cx.model.val.tgt (fold_verticalDisk O S u hu)) ?_
  exact Eq.trans (O.whiskerL_tgt_base _ _ _ (Eq.trans hmid.left hG.symm)) hmid.right

end VerticalTable

end HomotopyHypothesis.Globular
