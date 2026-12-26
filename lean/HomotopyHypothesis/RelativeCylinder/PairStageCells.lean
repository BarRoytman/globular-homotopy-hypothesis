import HomotopyHypothesis.RelativeCylinder.PairStageIncl
import HomotopyHypothesis.RelativeCylinder.SubPairSubterms

/-!
# The cells of one step of the construction of cylinders of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B` with attached cells `z_a`. For `i ≥ 0` let `G_i = A ∪ {a : step(a) < i}`, and let `N_i` be
the set of the indices `a ∉ A` of step `i`, so that `G_{i+1}` is the disjoint union of `G_i` and
`N_i` (`stageSet_pairStepIdx`, `not_stageSet_pairStepIdx`, `step_eq_of_not_stageSet`). This file, in
the subsection "Existence" of `sec:relcylinders-paircylinders`, describes the step from `Z_{G_i}` to
`Z_{G_{i+1}}`.

For `a ∈ N_i` the proper faces of `z_a` lie in `Z_{G_i}` (`mem_stageSet_cellFace_pairStepIdx`): the
set `G_{i+1}` is closed, so the source and the target of `z_a` lie in the submodel on the members of
`G_{i+1}` of step less than `i`, all of which lie in `G_i`. So the inclusion
`j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` attaches the cells `z_a`, `a ∈ N_i`, read in `Z_{G_{i+1}}`,
along their boundaries read in `Z_{G_i}` (`isAttachment_stagePairIncl`, blueprint
`lem:stage-new-cells`). Finally, if `Φ` is consistent and defined at the faces of `(Z, A)`, then the
values of a compatible datum for a sub-pair on a closed set `G ⊇ A` are defined at every cell `y` of
`Z_G` outside the subcomplex of the sub-pair whose image in `Z` is a proper face of an attached cell
`z_a`, `a ∉ A` (`isSome_value_subPair_of_definedAtFaces`). Applied to `G = G_i`, this is the
definedness at the faces of the new cells used by the step of the construction.

The set `N_i` (`PairStepIdx`), the cells `newStageCell` and the cell data `stageNewCells` are the
three parts of `def:stage-cell-data`. The three lemmas on `N_i`, the lemmas
`subPairIncl_newStageCell`, `mem_stageSet_src_tgt_pairStepIdx`,
`mem_stageSet_cellFace_pairStepIdx` and `isSome_value_subPair_of_definedAtFaces` have no blueprint
node of their own.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'` and `g.app _ y` is
`g(y)`. For a pair `P : ComplexPair E.ext B` over `E` relative to a model `B` (`def:complex-pair`),
`P.cx.pres` is the presentation `Q` of the base map `i : B → Z`, with indices `P.cx.pres.Idx` (pairs
of a step `a.1` and an index at that step) and attached cells `P.cx.pres.cellOf a = ⟨k, z_a⟩`;
`P.sub` is `A`, and `P.Mem z` says that `z` lies in `Z_A`. For a set `S` of indices,
`P.cx.pres.submodelOn S` is the submodel `Z_S` (`def:submodel-on`); `P.cx.pres.IsClosedSet S` says
that `S` is closed (`def:closed-index-set`), and `P.cx.pres.below S n` is the set of the members of
`S` of step less than `n` (`def:index-truncation`). From PairCylinderStages.lean and
PairStageIncl.lean: `stageSet P i` is `G_i`, `stagePair hΘ P i` the sub-pair on `G_i`,
`stagePairIdxOf hΘ P a h` an index `a ∈ G_i` read as an index of `Z_{G_i}`, and
`stagePairIncl hΘ P i` the inclusion `j_{i,i+1}`. Cell data `K` on a model (`CellData`,
`Models/Attach.lean`, `def:cell-data`) give indices, dimensions and boundary data, and
`IsAttachment j K c` (`def:is-attachment`) says that `j` attaches the cells `c` along `K`. A
boundary datum of `Z` lying in a sub-presheaf `T` is read in `T` by `Presheaf.Bdry.corestrict`
(`def:bdry-in-sub-presheaf`). `DefinedAtFaces hΘ Φ P` (`def:defined-at-faces`) says that `Φ` is
defined at the faces of `(Z, A)`, `IsConsistent hΘ Φ` (`def:consistent-filler-set`) that `Φ` is
consistent, and `value hΘ Φ d y` is the value `d̂(y)` (`def:pair-values`). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-! ### The new indices of a step -/

/-- The set `N_i` of the new indices of step `i` of a pair `(Z, A)` (blueprint `def:stage-cell-data`
(1)): the indices `a ∉ A` with `step(a) = i`, which are the indices of `G_{i+1}` not in `G_i`. An
element is an index together with the proofs that its step is `i` and that it lies outside `A`. -/
abbrev PairStepIdx (P : ComplexPair E.ext B) (i : Nat) : Type :=
  {a : P.cx.pres.Idx // P.cx.pres.step a = i ∧ ¬ P.sub a}

/-- The new indices of step `i` lie in `G_{i+1}`, their step being less than `i + 1`. -/
theorem stageSet_pairStepIdx (P : ComplexPair E.ext B) {i : Nat} (a : PairStepIdx P i) :
    stageSet P (i + 1) a.val :=
  ⟨false, Nat.lt_of_le_of_lt (Nat.le_of_eq a.property.left) (Nat.lt_succ_self i)⟩

/-- The new indices of step `i` lie outside `G_i`: they are not in `A`, and their step is not less
than `i`. -/
theorem not_stageSet_pairStepIdx (P : ComplexPair E.ext B) {i : Nat} (a : PairStepIdx P i) :
    ¬ stageSet P i a.val := by
  intro h
  cases h with
  | intro b hb =>
    cases b with
    | true => exact a.property.right hb
    | false => exact Nat.lt_irrefl i (Nat.lt_of_le_of_lt (Nat.le_of_eq a.property.left.symm) hb)

/-- Every index of `G_{i+1}` outside `G_i` is a new index of step `i`: for a pair `(Z, A)`, `i ≥ 0`
and an index `a` with `a ∈ G_{i+1}` and `a ∉ G_i`, the step of `a` is `i` and `a ∉ A`. -/
theorem step_eq_of_not_stageSet (P : ComplexPair E.ext B) {i : Nat} {a : P.cx.pres.Idx}
    (h : stageSet P (i + 1) a) (h' : ¬ stageSet P i a) : a.1 = i ∧ ¬ P.sub a := by
  have hna : ¬ P.sub a := fun hs => h' ⟨true, hs⟩
  refine ⟨?_, hna⟩
  cases h with
  | intro b hb =>
    cases b with
    | true => exact absurd hb hna
    | false =>
      have hlt : a.1 < i + 1 := hb
      exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.not_lt.mp (fun hai => h' ⟨false, hai⟩))

/-- The cell `z_a` of a new index `a ∈ N_i`, read in the stage at `i + 1` (blueprint
`def:stage-cell-data` (2)): the attached cell of the index `a` read in the presentation of
`Z_{G_{i+1}}`. -/
noncomputable def newStageCell (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) {i : Nat}
    (a : PairStepIdx P i) :
    (stagePair hΘ P (i + 1)).cx.model.val.Cell (P.cx.pres.cellOf a.val).1 :=
  ((stagePair hΘ P (i + 1)).cx.pres.cellOf (stagePairIdxOf hΘ P a.val (stageSet_pairStepIdx P a))).2

/-- The inclusion `j_{G_{i+1}}` sends the cell `z_a` of a new index `a ∈ N_i`, read in
`Z_{G_{i+1}}`, to `z_a`. An unfolding equation of `newStageCell`. -/
theorem subPairIncl_newStageCell (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) {i : Nat}
    (a : PairStepIdx P i) :
    (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1))).app _
      (newStageCell hΘ P a) = (P.cx.pres.cellOf a.val).2 :=
  rfl

/-! ### The faces of the new cells, and the step as an attachment -/

/-- For a pair `(Z, A)`, `i ≥ 0` and a new index `a ∈ N_i` such that `z_a` is an `(m + 1)`-cell `y`,
the source and the target of `y` lie in `Z_{G_i}`. The set `G_{i+1}` is closed and contains `a`, so
they lie in the submodel on the members of `G_{i+1}` of step less than `i`, which lie in `G_i`
(`lem:submodel-on-least`). -/
theorem mem_stageSet_src_tgt_pairStepIdx (P : ComplexPair E.ext B) {i : Nat} (a : PairStepIdx P i)
    (m : Nat) (y : P.cx.model.val.Cell (m + 1)) (hy : P.cx.pres.cellOf a.val = ⟨m + 1, y⟩) :
    (P.cx.pres.submodelOn (stageSet P i)).mem _ (P.cx.model.val.src y) ∧
      (P.cx.pres.submodelOn (stageSet P i)).mem _ (P.cx.model.val.tgt y) := by
  have hc := isClosedSet_stageSet P (i + 1) a.val (stageSet_pairStepIdx P a) m y hy
  have hle : (P.cx.pres.submodelOn (P.cx.pres.below (stageSet P (i + 1)) a.val.1)).Le
      (P.cx.pres.submodelOn (stageSet P i)) :=
    P.cx.pres.submodelOn_mono (fun _ hb => ⟨false, Nat.lt_of_lt_of_eq hb.right a.property.left⟩)
  exact ⟨hle _ _ hc.left, hle _ _ hc.right⟩

/-- The proper faces of the new cells lie in the previous stage: for a pair `(Z, A)`, `i ≥ 0`, a new
index `a ∈ N_i`, `m` less than the dimension of `z_a` and a face label `ε`, the face of `z_a` in
dimension `m` with label `ε` lies in `Z_{G_i}`. It is a face of the source or of the target of
`z_a` (`lem:iterated-face-face`), which lie in `Z_{G_i}` by `mem_stageSet_src_tgt_pairStepIdx`. -/
theorem mem_stageSet_cellFace_pairStepIdx (P : ComplexPair E.ext B) {i : Nat} (a : PairStepIdx P i)
    {m : Nat} (hm : m < (P.cx.pres.cellOf a.val).1) (ε : Globe.Face) :
    (P.cx.pres.submodelOn (stageSet P i)).mem _
      (cellFace P.cx.model.val hm ε (P.cx.pres.cellOf a.val).2) := by
  -- The statement for the cell `z_a` given with its dimension, so that the dimension can be split.
  have hface : ∀ (s : Σ k : Nat, P.cx.model.val.Cell k), P.cx.pres.cellOf a.val = s →
      ∀ (j : Nat) (hj : j < s.1) (ε' : Globe.Face),
        (P.cx.pres.submodelOn (stageSet P i)).mem _ (cellFace P.cx.model.val hj ε' s.2) := by
    intro s hs j hj ε'
    cases s with
    | mk k y =>
      cases k with
      | zero => exact absurd hj (Nat.not_lt_zero j)
      | succ k =>
        have hst := mem_stageSet_src_tgt_pairStepIdx P a k y hs
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hjk =>
          rw [← cellFace_cellFace P.cx.model.val hjk (Nat.lt_succ_self k) ε' Globe.Face.sigma y]
          exact (P.cx.pres.submodelOn (stageSet P i)).restrict_mem _ hst.left
        | inr hjk =>
          subst hjk
          cases ε' with
          | sigma => exact hst.left
          | tau => exact hst.right
  exact hface _ rfl m hm ε

/-- **The cell data of step `i`** (blueprint `def:stage-cell-data` (3)): for a pair `(Z, A)` and
`i ≥ 0`, the cell data `K_i` on `Z_{G_i}` with indices the new indices `a ∈ N_i`, the dimension of
`z_a` at `a`, and the boundary datum of `z_a`, which lies in `Z_{G_i}`
(`mem_stageSet_src_tgt_pairStepIdx`), read there. -/
noncomputable def stageNewCells (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) :
    CellData (stagePair hΘ P i).cx.model.val where
  Index := PairStepIdx P i
  dim a := (P.cx.pres.cellOf a.val).1
  bdry a := Presheaf.Bdry.corestrict (P.cx.pres.submodelOn (stageSet P i)) _
    (P.cx.model.val.bdryOf _ (P.cx.pres.cellOf a.val).2)
    (Presheaf.memIn_bdryOf _ _ (mem_stageSet_src_tgt_pairStepIdx P a))

/-- **The cells of step `i`** (blueprint `lem:stage-new-cells`). Let `Θ` be a globular completion,
`E` a presented extension over `Θ`, `(Z, A)` a pair over `E` relative to a model `B` and `i ≥ 0`.
The inclusion `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` attaches the cells `z_a`, for the indices `a ∉ A`
of step `i`, read in `Z_{G_{i+1}}`, along their boundaries, which lie in `Z_{G_i}`. It is
`thm:attach-to-submodel` for the closed set `G_i` inside `G_{i+1}`, with `V = Z_{G_i}` and
`v = j_{G_i}`, injective with image `Z_{G_i}`, and with the index map `a ↦ a` onto the members of
`G_{i+1}` outside `G_i`. -/
theorem isAttachment_stagePairIncl (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) :
    IsAttachment (stagePairIncl hΘ P i) (stageNewCells hΘ P i) (fun a => newStageCell hΘ P a) := by
  -- Step 1: `v = j_{G_i}` is injective at every object, with image `Z_{G_i}`.
  have hv : ∀ b : E.ext.cat.Obj, Function.Injective
      ((P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)).app b) :=
    fun _ _ _ h => Subtype.ext h
  have hvS : ∀ (b : E.ext.cat.Obj) (y : P.cx.model.val.obj b),
      (P.cx.pres.submodelOn (stageSet P i)).mem b y ↔
        ∃ x, (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)).app b x
          = y := by
    intro b y
    constructor
    · exact fun h => ⟨⟨y, h⟩, rfl⟩
    · intro hx
      cases hx with
      | intro x hx' =>
        exact Eq.subst (motive := fun t => (P.cx.pres.submodelOn (stageSet P i)).mem b t) hx'
          x.property
  -- Step 2: the index map `σ(a) = a` is injective, and its image is `G_{i+1}` minus `G_i`.
  have hσ : Function.Injective (fun a : PairStepIdx P i => a.val) := fun _ _ h => Subtype.ext h
  have hσS : ∀ a : PairStepIdx P i, stageSet P (i + 1) a.val ∧ ¬ stageSet P i a.val :=
    fun a => ⟨stageSet_pairStepIdx P a, not_stageSet_pairStepIdx P a⟩
  have hσsurj : ∀ c : P.cx.pres.Idx, stageSet P (i + 1) c → ¬ stageSet P i c →
      ∃ a : PairStepIdx P i, a.val = c :=
    fun c hc hc' => ⟨⟨c, step_eq_of_not_stageSet P hc hc'⟩, rfl⟩
  -- Step 3: the boundary of `z_a` is the image under `j_{G_i}` of its boundary read in `Z_{G_i}`.
  have hbd : ∀ a : PairStepIdx P i,
      P.cx.model.val.bdryOf _ (P.cx.pres.cellOf a.val).2
        = Presheaf.Bdry.map
            (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) _
            ((stageNewCells hΘ P i).bdry a) :=
    fun a => (Presheaf.Bdry.map_incl_corestrict (P.cx.pres.submodelOn (stageSet P i)) _
      (P.cx.model.val.bdryOf _ (P.cx.pres.cellOf a.val).2)
      (Presheaf.memIn_bdryOf _ _ (mem_stageSet_src_tgt_pairStepIdx P a))).symm
  -- Step 4: thm:attach-to-submodel, whose cells `submodelOnCellMk _ z_a _` are `newStageCell`.
  exact P.cx.pres.isAttachment_submodelOn (E.isCellular hΘ) (isClosedSet_stageSet P i)
    (fun _ h => stageSet_succ_of P h) _ hv hvS (stageNewCells hΘ P i) (fun a => a.val) hσ hσS
    hσsurj (fun a => (P.cx.pres.cellOf a.val).2) (fun _ => rfl) hbd

/-! ### Definedness of values at the faces of the attached cells -/

/-- Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations
on its globular extension, `Φ` a consistent filler set on `E` for `O`, and `(Z, A)` a pair over `E`
relative to a model `B` such that `Φ` is defined at the faces of `(Z, A)`. Let `G` be a closed set
of indices of `Z` with `A ⊆ G`, `Y` a model of `E` and `d` a cylinder datum for the sub-pair on `G`
in `Y` that is compatible relative to `Φ`. Let `a ∉ A` be an index, `m` less than the dimension of
`z_a`, `ε` a face label, and `y` an `m`-cell of `Z_G` outside the subcomplex of the sub-pair with
`j_G(y)` the face of `z_a` in dimension `m` with label `ε`. Then the value of `d` at `y` relative to
`Φ` is defined.

By `thm:values-defined` (a) it suffices that `Φ` is defined at the occurrences of `y` relative to the
sub-pair; by `lem:sub-pair-occurrences` this is the same as being defined at the occurrences of
`j_G(y)`, the face of `z_a`, relative to `(Z, A)`, which is the hypothesis that `Φ` is defined at the
faces of `(Z, A)`. -/
theorem isSome_value_subPair_of_definedAtFaces (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) {P : ComplexPair E.ext B} (h : DefinedAtFaces hΘ Φ P)
    {G : P.cx.pres.Idx → Prop} {hG : P.cx.pres.IsClosedSet G} (hle : ∀ a, P.sub a → G a)
    {Y : Mod E.ext} (d : PairCylDatum (P.subPair (E.isCellular hΘ) G hG) Y)
    (hd : IsCompatible hΘ Φ d) (a : P.cx.pres.Idx) (ha : ¬ P.sub a) {m : Nat}
    (hm : m < (P.cx.pres.cellOf a).1) (ε : Globe.Face)
    (y : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell m)
    (hy : (P.subPairIncl (E.isCellular hΘ) G hG).app _ y
      = cellFace P.cx.model.val hm ε (P.cx.pres.cellOf a).2)
    (hout : ¬ (P.subPair (E.isCellular hΘ) G hG).Mem y) :
    (value hΘ Φ d y).isSome := by
  refine (isSome_value_iff hΘ Φ hΦ d hd y hout).mpr
    (@Iff.mpr _ _ (definedAtOccurrences_subPair_iff hΘ Φ P G hG hle y) ?_)
  rw [hy]
  exact h a ha m hm ε

end HomotopyHypothesis.Globular.FillerSet
