import HomotopyHypothesis.VerticalTable.VerticalDiskFaces
import HomotopyHypothesis.VerticalTable.FormalCells
import HomotopyHypothesis.FreeModels.FreeSystem
import HomotopyHypothesis.PresentedComplexes.Membership

/-!
# The cells of the top of the vertical table

Let `Θ` be a globular extension, `𝒜` and `E` presented extensions over `Θ`, `χ` an admissible
contraction of `𝒜`, and `ι : 𝒜 → E` a morphism of presented extensions, whose morphism of globular
extensions `ι.map` is the blueprint's `υ`. Let `S` be a marking of a table `T`, let
`d = ℓ(S)`, and let `U_S` be the vertical table of `S`. This file defines the cells `θ_U(c)` of the
top of the vertical table (blueprint `def:vertical-top-cells`, `topCell`). For an `n`-cell `c` of
`[T]`, the `n`-cell `θ_U(c)` of `D^{U_S}_E` is defined by recursion on `n`: it is the generating
cell of `β_U(c)` if `c ∈ S`, the generating cell of the target `t(ĉ)` of the vertical disk if `c`
is a lowest mark, and the chosen filler `fill_{U_S}(θ_U(s c), θ_U(t c))` if `c` is a higher mark.
The file also proves part (b) of `lem:vertical-top-cells`: if `Θ` is a globular completion and
the generators of `𝒜` have the dimension property, every cell `θ_U(c)` is over the formal
coherences (`isOverFormal_topCell`).
Part (a) of that lemma, the top `θ_U : D^T_E → D^{U_S}_E` as a morphism of models
(`def:vertical-top`), `lem:vertical-top` and `lem:vertical-top-higher` are in `TopMap.lean`.

The formalization departs from the blueprint in the points recorded in `rem:vertical-top-cells`.
The recursion runs over the case split `topCase`, whose cases are "`c ∈ S`", "`c` is a higher mark"
and "otherwise", where `c` is a lowest mark (`Table.Marking.eq_leastDim_of_not_isHigherMark`). In
dimension `0` no mark is higher, and the value given to the second case there is the generating
cell of `β_U(c)`. The vertical disk `ĉ` is defined for `d`-cells, and `n = d` is an equation
rather than a definitional equality; so at a lowest mark `c` of dimension `n`, the cell `c` is read
as a `d`-cell along `σ^=_{d,n}` (`lowestPoint`), and `t(ĉ)` is read back as an `n`-cell along
`σ^=_{n,d}` (`lowestTarget`); these are the readings of `def:lowest-readings`. Both morphisms are
identities of globes. Because the chosen filler is
defined at every pair of cells, the recursion needs no hypothesis; the three cases of the blueprint
definition are recovered afterwards as the equations `topCell_of_mem`, `topCell_of_lowest` and
`topCell_of_higher`, and later files use these rather than the recursion. Part (b) of
`lem:vertical-top-cells` is proved here, before part (a), because the case of a higher mark in the
proof of (a) uses (b), while the proof of (b) does not use (a).

The main declarations are `topCell` and `isOverFormal_topCell`. The lemma `gsFace_lowestTarget` is
the step of the proof of `lem:vertical-top-cells` (a) at a lowest mark. The readings `lowestPoint`
and `lowestTarget` are the two parts of `def:lowest-readings`; the remaining declarations about
them are their unfolding equations and have no blueprint label.

## Background

A marking `S : T.Marking` is a sub-presheaf `S.cells` of the globular set `[T]` together with the
statement that some cell lies outside it; `S.IsMark c` says that `c ∉ S`, and `S.leastDim` is
`ℓ(S)`, the least dimension of a mark (`Tables/Markings.lean`, `def:table-marking`,
`def:marking-least-dim`). A lowest mark is a mark of dimension `ℓ(S)`, and a higher mark
(`S.IsHigherMark c`) is a mark of greater dimension (`def:higher-mark`). The vertical table `U_S` is
`S.verticalTable` (`VerticalTable/Table.lean`, `def:vertical-table`). In
`VerticalTable/Disks.lean`, for a `d`-cell `u` of `[T]` that is a mark, `S.verticalDisk u hu` is its
vertical disk `û`, a `(d + 1)`-cell of `[U_S]` (`def:vertical-disk`), and `S.bottomMap` is the
bottom `β_U : [T] → [U_S]`, a morphism of globular sets (`def:vertical-bottom`). For natural numbers
`m ≤ a`, `Globe.sourceOrId m a h` is the morphism `σ^=_{m,a} : D_m → D_a` of the globe category,
which is the source face if `m < a` and the identity if `m = a` (`Globular/GlobeCases.lean`,
`lem:globe-source-or-id`). For `a < b`, `gsFace W h ε w` is the face `ε_{a,b}^* w` of a `b`-cell `w`
of a globular set `W`, where the label `ε` is the source label `σ` or the target label `τ`
(`Globular/GlobeFace.lean`, `def:gs-faces`).

The predicate `IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`), and
`𝓐.HasDimensionProperty (fun _ _ _ => True)` says that the generators of `𝒜` have the dimension
property (`def:generator-dimension-property`). In `PresentedComplexes/Representables.lean`,
`tableRep E U` is the representable `D^U_E` of a table `U`, and `tableGen E U` sends a cell of
`[U]` to its generating cell (`def:table-representable`). The predicate
`AraCoherator.IsOverFormal ι ⟨n, x⟩` says that the `n`-cell `x` is over the formal coherences:
every generator occurring in `x` is the image of a generator of `𝒜` under the map of generators of
`ι` (`AraCoherator/Generators.lean`, `def:formal-coherences-of-extension`). The function
`AraCoherator.chosenFiller χ ι U c c'` is the chosen filler `fill_U(c, c')` of two `m`-cells of
`D^U_E` (`AraCoherator/ChosenFillers.lean`, `def:chosen-filler`); at a pair without an admissible
lift, in particular at a pair that is not parallel, its value is the identity cell `1_c` for the
operations `O^υ` of `E` along `ι`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace Table.Marking

variable {T : Table}

/-- Restricting a `k`-cell of a globular set along `σ^=_{m,k}` and then along `σ^=_{k,m}` gives the
cell back when `m = k`, since both morphisms are then identities of globes. It shows that the
reading of a lowest mark as a `d`-cell is again a mark (`isMark_lowestPoint`). -/
theorem restrict_sourceOrId_sourceOrId (W : Presheaf Globe.category) {m k : Nat} (h : m = k)
    (x : W.obj k) :
    W.restrict (Globe.sourceOrId k m (Nat.le_of_eq h.symm))
      (W.restrict (Globe.sourceOrId m k (Nat.le_of_eq h)) x) = x := by
  subst h
  rw [Globe.sourceOrId_self]
  exact Eq.trans (W.restrict_id _ _) (W.restrict_id _ _)

/-- **The reading of a cell in dimension `d`** (blueprint `def:lowest-readings` (1)). Let `S` be a
marking of a table `T`, `d = ℓ(S)` and `k = d`. A `k`-cell `c` of `[T]` is read as the `d`-cell
`c^♭ = (σ^=_{d,k})^* c`; the morphism `σ^=_{d,k}` is the identity of `D_d`. The vertical disk is
defined at `d`-cells, and this reading lets the top take it at a lowest mark of dimension `k`
(`rem:lowest-readings`). -/
noncomputable def lowestPoint (S : T.Marking) {k : Nat} (c : T.Cells k) (h : k = S.leastDim) :
    T.Cells S.leastDim :=
  T.cellSet.restrict (Globe.sourceOrId S.leastDim k (Nat.le_of_eq h.symm)) c

/-- At a `d`-cell `u`, the reading `lowestPoint` is `u` itself. -/
theorem lowestPoint_self (S : T.Marking) (u : T.Cells S.leastDim) : S.lowestPoint u rfl = u := by
  show T.cellSet.restrict (Globe.sourceOrId S.leastDim S.leastDim _) u = u
  rw [Globe.sourceOrId_self]
  exact T.cellSet.restrict_id _ u

/-- The reading of a mark of dimension `k = d` as a `d`-cell is a mark, so that its vertical disk is
defined. -/
theorem isMark_lowestPoint (S : T.Marking) {k : Nat} (c : T.Cells k) (hc : S.IsMark c)
    (h : k = S.leastDim) : S.IsMark (S.lowestPoint c h) := by
  intro hm
  apply hc
  have h' := S.cells.restrict_mem (Globe.sourceOrId k S.leastDim (Nat.le_of_eq h)) hm
  rw [lowestPoint, restrict_sourceOrId_sourceOrId T.cellSet h.symm c] at h'
  exact h'

/-- **The lowest target of a mark** (blueprint `def:lowest-readings` (2)). Let `S` be a marking of
a table `T`, `d = ℓ(S)` and `k = d`. For a `k`-cell `c` of `[T]` that is a mark of `S`, the lowest
target of `c` is the `k`-cell `(σ^=_{k,d})^* t(û)` of `[U_S]`, where `û` is the vertical disk of
the reading `u = c^♭`: the target of that disk, read back in dimension `k`. Its generating cell is the value of
the top at a lowest mark (`def:vertical-top-cells`). -/
noncomputable def lowestTarget (S : T.Marking) {k : Nat} (c : T.Cells k) (hc : S.IsMark c)
    (h : k = S.leastDim) : S.verticalTable.Cells k :=
  S.verticalTable.cellSet.restrict (Globe.sourceOrId k S.leastDim (Nat.le_of_eq h))
    (gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.tau
      (S.verticalDisk (S.lowestPoint c h) (S.isMark_lowestPoint c hc h)))

/-- At a `d`-cell `u` that is a mark, `lowestTarget` is the target `t(û)` of the vertical disk
itself. -/
theorem lowestTarget_self (S : T.Marking) (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    S.lowestTarget u hu rfl
      = gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.tau (S.verticalDisk u hu) := by
  have key : ∀ (u' : T.Cells S.leastDim) (hu' : S.IsMark u'), u' = u →
      gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.tau (S.verticalDisk u' hu')
        = gsFace S.verticalTable.cellSet (Nat.lt_succ_self _) Globe.Face.tau
          (S.verticalDisk u hu) := by
    intro u' hu' he
    subst he
    rfl
  show S.verticalTable.cellSet.restrict (Globe.sourceOrId S.leastDim S.leastDim _) _ = _
  rw [Globe.sourceOrId_self]
  exact Eq.trans (S.verticalTable.cellSet.restrict_id _ _) (key _ _ (S.lowestPoint_self u))

/-- For a mark `c` of dimension `k = d`, a dimension `i < k` and a label `ε`, the face
`ε_{i,k}^*` of the lowest target of `c` is `β_U(ε_{i,k}^* c)`. This is the case of a lowest mark in
the proof of `lem:vertical-top-cells` (a); it follows from `lem:vertical-disk` (a) and
`lem:gs-face-face`. -/
theorem gsFace_lowestTarget (S : T.Marking) {k : Nat} (c : T.Cells k) (hc : S.IsMark c)
    (h : k = S.leastDim) {i : Nat} (hi : i < k) (ε : Globe.Face) :
    gsFace S.verticalTable.cellSet hi ε (S.lowestTarget c hc h)
      = S.bottomMap.app i (gsFace T.cellSet hi ε c) := by
  subst h
  have hl := S.lowestTarget_self c hc
  have hp := S.lowestPoint_self c
  rw [hl]
  exact Eq.trans (gsFace_gsFace _ hi (Nat.lt_succ_self _) ε Globe.Face.tau _)
    (S.gsFace_verticalDisk_below c hc hi ε)

/-- A mark `c` of `S` that is not a higher mark is a lowest mark: its dimension is `ℓ(S)`, because
every mark has dimension at least `ℓ(S)` (`lem:marking-least-dim` (b), `rem:higher-mark`). -/
theorem eq_leastDim_of_not_isHigherMark (S : T.Marking) {k : Nat} {c : T.Cells k}
    (hc : S.IsMark c) (hh : ¬ S.IsHigherMark c) : k = S.leastDim :=
  Nat.le_antisymm (Nat.not_lt.mp (fun hlt => hh ⟨hc, hlt⟩)) (S.leastDim_le_of_isMark hc)

end Table.Marking

namespace VerticalTable

variable {Θ : GlobularExtension}

/-- **The case split of the top** (blueprint `def:vertical-top-cells`). For a marking `S` of a table
`T`, a `k`-cell `c` of `[T]` and a `k`-cell `other` of `D^{U_S}_E`, the value is the generating
cell of `β_U(c)` if `c ∈ S`, the cell `other` if `c` is a higher mark of `S` (`def:higher-mark`),
and otherwise, when `c` is a lowest mark (`eq_leastDim_of_not_isHigherMark`), the generating cell
of the lowest target of `c` (`def:lowest-readings` (2)). The cases are decided by classical logic.
The recursion `topCell` supplies for `other` the chosen filler of the values at the faces of `c`
(`rem:vertical-top-cells`). -/
noncomputable def topCase (E : GlobularExtension) {T : Table} (S : T.Marking) (k : Nat)
    (c : T.Cells k) (other : (tableRep E S.verticalTable).val.Cell k) :
    (tableRep E S.verticalTable).val.Cell k :=
  @dite _ (S.cells.mem k c) (Classical.propDecidable _)
    (fun _ => (tableGen E S.verticalTable).app k (S.bottomMap.app k c))
    (fun hc => @dite _ (S.IsHigherMark c) (Classical.propDecidable _)
      (fun _ => other)
      (fun hh => (tableGen E S.verticalTable).app k
        (S.lowestTarget c hc (S.eq_leastDim_of_not_isHigherMark hc hh))))

/-- **The cells of the top** (blueprint `def:vertical-top-cells`). Let `Θ` be a globular extension,
`𝒜` and `E` presented extensions over `Θ`, `χ` an admissible contraction of `𝒜`, `ι : 𝒜 → E` a morphism of
presented extensions with morphism of globular extensions `υ`, `S` a marking of a table `T`, and
`d = ℓ(S)`. For every `n ≥ 0` and every `n`-cell `c` of `[T]`, the `n`-cell `θ_U(c)` of
`D^{U_S}_E` is defined by recursion on `n`: it is the generating cell of `β_U(c)` if `c ∈ S`, the
generating cell of `t(ĉ)` if `c` is a lowest mark, and `fill_{U_S}(θ_U(s c), θ_U(t c))` (the chosen
filler of `def:chosen-filler`, for `χ` and `ι`) if `c` is a higher mark. In dimension `0`, where
no mark is higher, the value given to the third case is the generating cell of `β_U(c)`
(`rem:vertical-top-cells`). -/
noncomputable def topCell {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) (k : Nat) :
    T.Cells k → (tableRep E.ext S.verticalTable).val.Cell k :=
  Nat.rec (motive := fun k => T.Cells k → (tableRep E.ext S.verticalTable).val.Cell k)
    (fun c => topCase E.ext S 0 c ((tableGen E.ext S.verticalTable).app _ (S.bottomMap.app _ c)))
    (fun k ih c => topCase E.ext S (k + 1) c
      (AraCoherator.chosenFiller χ ι S.verticalTable
        (ih (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.sigma c))
        (ih (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.tau c))))
    k

/-- The value of `topCell` at a `0`-cell, as an equation that holds by definition. -/
theorem topCell_zero {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) (c : T.Cells 0) :
    topCell χ ι S 0 c
      = topCase E.ext S 0 c ((tableGen E.ext S.verticalTable).app _ (S.bottomMap.app _ c)) := rfl

/-- The value of `topCell` at a `(k + 1)`-cell `c`, as an equation that holds by definition: the case split `topCase`, with the chosen filler of the values at `s c` and `t c` in
the case of a higher mark. -/
theorem topCell_succ {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) (k : Nat) (c : T.Cells (k + 1)) :
    topCell χ ι S (k + 1) c = topCase E.ext S (k + 1) c
      (AraCoherator.chosenFiller χ ι S.verticalTable
        (topCell χ ι S k (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.sigma c))
        (topCell χ ι S k (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.tau c))) := rfl

/-- The first case of `def:vertical-top-cells`: for a cell `c ∈ S`, the cell `θ_U(c)` is the
generating cell of `β_U(c)`. -/
theorem topCell_of_mem {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat} (c : T.Cells k)
    (hc : S.cells.mem k c) :
    topCell χ ι S k c = (tableGen E.ext S.verticalTable).app k (S.bottomMap.app k c) := by
  cases k with
  | zero => exact dite_eq_left hc
  | succ k => exact dite_eq_left hc

/-- The second case of `def:vertical-top-cells`: for a lowest mark `c` of dimension `k = d`, the
cell `θ_U(c)` is the generating cell of `t(ĉ)`, read as a `k`-cell (the lowest target of
`def:lowest-readings` (2)). -/
theorem topCell_of_lowest {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat} (c : T.Cells k)
    (hc : S.IsMark c) (h : k = S.leastDim) :
    topCell χ ι S k c = (tableGen E.ext S.verticalTable).app k (S.lowestTarget c hc h) := by
  -- A lowest mark is not a higher mark.
  have e₁ : ∀ other, topCase E.ext S k c other
      = (tableGen E.ext S.verticalTable).app k (S.lowestTarget c hc h) := by
    intro other
    refine Eq.trans (dite_eq_right hc) ?_
    exact dite_eq_right (fun hh => Nat.lt_irrefl _
      (Eq.subst (motive := fun t => S.leastDim < t) h hh.2))
  cases k with
  | zero => exact e₁ _
  | succ k => exact e₁ _

/-- The third case of `def:vertical-top-cells`: for a higher mark `c` of dimension `k + 1`,
`θ_U(c) = fill_{U_S}(θ_U(s c), θ_U(t c))`. -/
theorem topCell_of_higher {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat} (c : T.Cells (k + 1))
    (hc : S.IsHigherMark c) :
    topCell χ ι S (k + 1) c = AraCoherator.chosenFiller χ ι S.verticalTable
      (topCell χ ι S k (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.sigma c))
      (topCell χ ι S k (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.tau c)) := by
  refine Eq.trans (topCell_succ χ ι S k c) ?_
  refine Eq.trans (dite_eq_right hc.1) ?_
  exact dite_eq_left hc

/-- **The cells of the top are over the formal coherences** (blueprint
`lem:vertical-top-cells` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a
presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, and `S` a marking of
a table `T`; cells over the formal coherences are taken along `ι`. For every `n ≥ 0` and every
`n`-cell `c` of `[T]`, the cell `θ_U(c)` of `D^{U_S}_E` is over the formal coherences. The cell is
given with its dimension, as the pair `⟨n, θ_U(c)⟩`. -/
theorem isOverFormal_topCell (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    ∀ (k : Nat) (c : T.Cells k), AraCoherator.IsOverFormal ι ⟨k, topCell χ ι S k c⟩ := by
  -- Generating cells are over the formal coherences (`lem:formal-closure` (b)(1)).
  have hgen : ∀ (k : Nat) (x : S.verticalTable.Cells k),
      AraCoherator.IsOverFormal ι (Y := tableRep E.ext S.verticalTable)
        ⟨k, (tableGen E.ext S.verticalTable).app k x⟩ :=
    fun k x => VerticalTable.isOverFormal_tableGen hΘ ι S.verticalTable x
  -- Induction on the dimension, with the three cases of `def:vertical-top-cells`; the first two
  -- give generating cells.
  intro k
  induction k with
  | zero =>
    intro c
    by_cases hc : S.cells.mem _ c
    · rw [topCell_of_mem χ ι S c hc]
      exact hgen 0 _
    · by_cases h : 0 = S.leastDim
      · rw [topCell_of_lowest χ ι S c hc h]
        exact hgen 0 _
      -- A mark of dimension `0` is a lowest mark (`lem:marking-least-dim` (b)).
      · have hle : S.leastDim ≤ 0 := S.leastDim_le_of_isMark hc
        exact absurd (Nat.le_antisymm (Nat.zero_le _) hle) h
  | succ k ih =>
    intro c
    by_cases hc : S.cells.mem (k + 1) c
    · rw [topCell_of_mem χ ι S c hc]
      exact hgen _ _
    · by_cases h : k + 1 = S.leastDim
      · rw [topCell_of_lowest χ ι S c hc h]
        exact hgen _ _
      -- A higher mark: `θ_U(s c)` and `θ_U(t c)` are over the formal coherences by the induction
      -- hypothesis. If they are parallel, their chosen filler is over the formal coherences
      -- (`lem:chosen-filler` (b)); otherwise it is the identity cell of `θ_U(s c)`
      -- (`lem:chosen-filler-lifts` (b)), and `lem:formal-closure` (b)(5) applies.
      · have hk : S.leastDim < k + 1 :=
          Nat.lt_of_le_of_ne (S.leastDim_le_of_isMark hc) (fun he => h he.symm)
        rw [topCell_of_higher χ ι S c ⟨hc, hk⟩]
        have hs := ih (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.sigma c)
        have ht := ih (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.tau c)
        by_cases hp : Parallel E.ext k
            (topCell χ ι S k (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.sigma c))
            (topCell χ ι S k (gsFace T.cellSet (Nat.lt_succ_self k) Globe.Face.tau c))
        · exact AraCoherator.isOverFormal_chosenFiller hΘ hA χ ι S.verticalTable _ _ hp hs ht
        · rw [AraCoherator.chosenFiller_of_not_parallel χ ι S.verticalTable _ _ hp]
          exact (VerticalTable.isOverFormal_tableRep_ops hΘ χ ι S.verticalTable).2.2.2 _ hs

end VerticalTable

end HomotopyHypothesis.Globular
