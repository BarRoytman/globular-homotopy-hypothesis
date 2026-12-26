import HomotopyHypothesis.NormalForm.Cells

/-!
# The ranked normal form of the cells of a relative cell complex

This file formalizes lem:stage-rank-attached, lem:normal-form-stage-rank and thm:normal-form-rank
of the section "The ranked normal form of cells" (`sec:normal-form-cells`,
chapter/normalforms/cells.tex) of the blueprint chapter "Normal forms", for relative cell
complexes of models of an extension that is cellular over a globular completion.

Let `Θ` be a globular completion, `F : Θ → D` a relative cellular morphism with a
presentation `P`, whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers
`φ_g` (def:presentation-generators), and `Q` a presentation of a relative cell complex
`i : X → Y` of models of `D`. The ranked normal form of cells (`IsCompletion.exists_rank`,
thm:normal-form-rank) says two things. Every cell of `Y` is exactly one old cell `i(x)`, one
attached cell of `Q`, or one generated cell `φ_g^* w`, `w ∈ Y(F(a_g))` not in the image
of `i`: this is the normal form of cells (thm:normal-form, NormalForm/Cells.lean). And there is
a rank `ρ` on the cells of `Y`, with values in the natural numbers, such that:

* the cells of rank `0` are exactly the old cells;
* the source and the target of an attached cell of positive dimension have smaller rank than
  the cell;
* every component `F(c)^* w` of `w`, for `c` a cell of `Θ` at `a_g`, and the
  source and the target of `φ_g^* w` have smaller rank than the generated cell `φ_g^* w`.

So induction on cells is strong induction on `ρ`, the three kinds of cells being the cases.
The rank is the stage rank `ρ_{Q'}` (def:stage-rank), read in `F^* Y`, for a presentation `Q'`
of `F^* i` in which every attached cell of `Q` and every generated cell `φ_g^* w` is an attached
cell, `φ_g^* w` at a step whose source stage contains `w`; the presentation given by
restriction along `F` (thm:restriction-cellular) is one, and the properties hold for every such
`Q'` (`IsCompletion.stageRank_spec`, lem:normal-form-stage-rank). Two facts about the stage
rank over the completion `Θ` carry the proof (`RelCellComplex.stageRank_cellAt`,
`RelCellComplex.stageRank_src_tgt_lt`, lem:stage-rank-attached): a cell attached at step `n`
lies in stage `n + 1` and not in stage `n`, so its stage rank is `n + 1`; and a cell of stage
rank `n + 1` is the image of a cell of stage `n + 1` that does not come from stage `n`, hence of
an attached cell of step `n` (thm:completion-attach-generated), so its source and target come
from stage `n`. Then: rank `0` is the base of `Q'` (lem:stage-rank), whose cells are those of
`X`; an attached or generated cell has positive rank, being an attached cell of `Q'`; and the
components of `w` lie in the stage containing `w`, which is the source stage of the step
attaching `φ_g^* w`. The headline form `exists_rank` is in NormalForm/Main.lean. The same two
facts carry the rank for the normal form of morphisms (thm:cellular-morphisms-rank,
NormalForm/MorphismRank.lean). The elementary facts used in the proofs of
lem:stage-rank-attached, with no node, are declared beside their notions: the stages increase
(`RelCellComplex.InStage.mono`) and an element outside stage `n` has stage rank greater than `n`
(`RelCellComplex.lt_stageRank`), in Models/Complex.lean; a cell whose boundary datum is the
image of a boundary datum under a morphism has its source and target in the image
(`Presheaf.exists_src_tgt_of_bdryOf_eq`), in Globular/PresheafCell.lean.

## Background

Recall from Models/Complex.lean the stage rank `Q'.stageRank y` of an element `y` of the top of a
presentation `Q'` (def:stage-rank): the least `n` such that `y` lies in stage `n` (`Q'.InStage n y`,
def:in-stage: `y` is the image of an element of the stage `n` of `Q'`); it is `0` exactly on the
image of the base (lem:stage-rank). Recall from ComplexRestriction/RestrictComplexes.lean the index
set of the restriction of `Q` (`restrictIdx P.genSystem Q`, def:restriction-index): the indices of
`Q` and the generated indices of `i` (`genIdx P.genSystem i`, def:generated-indices), the pairs
`(g, w)` of a generator `g` and an element `w ∈ Y(F(a_g))` not in the image of `i`, with the cell of
an index read in `F^* Y` (`restrictIdxCell`): the attached cell of an index of `Q`, and the
generated cell `φ_g^* w` of a pair. The stage clause of a pair `(g, w)` in a presentation `Q'` of
`F^* i` is that `w` lies in stage `n` of `Q'` (`Q'.InStage n w`, def:in-stage); the restriction
theorem states it as `restrictIdxStage₀` (thm:restriction-cellular), which is `Q'.InStage n w` on
the pairs by definition. A cell `y` of `Y` is read in `F^* Y` by the identification of
def:cell-to-restrict (`Y.val.cellToRestrict F y`), the identity on paper.

In the statements, the attached cell of an index `a` of `Q`, with its dimension, is
`Q.cellOf a` (def:presentation-index), and `Q.cellOf a = ⟨m + 1, y⟩` says that it is the
`(m + 1)`-cell `y`. The generated cell `φ_g^* w` is `Y.val.restrict (P.genSystem.fill g) w`,
with `φ_g = P.genSystem.fill g` and `d_g = P.genSystem.pairDim g`. For a `k`-cell
`c : ι(D_k) → a_g` of `Θ` (`Θ.Cell k (P.genArity g)`, def:cell), `F.cell c` is its image `F(c)`,
a `k`-cell of `D` at `F(a_g)` (def:image-cell), and the component `F(c)^* w = Y(F(c))(w)` of `w`
is `Y.val.restrict (F.cell c) w`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Completion

variable {Θ : GlobularExtension} {X X' : Mod Θ} {i : (modelCat Θ).Hom X X'}

/-- Over a completion, the stage rank of an attached cell (blueprint lem:stage-rank-attached (1)).
For a globular completion `Θ`, a presentation `Q` of a morphism of models `i : X → X'` of `Θ` as a
relative cell complex, with steps `x_n`, cells `c_{n,a}` attached at the steps `n` and legs
`λ^Q_n`, every `n ≥ 0` and every index `a ∈ A_n`, the attached cell `λ^Q_{n+1}(c_{n,a})` has
stage rank `n + 1`. It lies in stage `n + 1`, and not in stage `n`: an element of stage `n`, read
in the top, is `λ^Q_{n+1}(x_n(z))` for an element `z` of stage `n`, which is never the attached
cell of step `n` (lem:completion-complex-attached-new). -/
theorem RelCellComplex.stageRank_cellAt (hΘ : IsCompletion Θ) (Q : RelCellComplex i) (n : Nat)
    (a : (Q.cells n).Index) : Q.stageRank (Q.cellAt n a) = n + 1 := by
  have hnot : ¬ Q.InStage n (Q.cellAt n a) := fun h => Exists.elim h (fun z hz =>
    Q.step_ne_cellAt_of_isCompletion hΘ z a (congrArg (Sigma.mk ((Q.cells n).dim a))
      (Eq.trans (PresheafHom.congr_app (Q.cocone.leg_step n) _ z) hz)))
  exact Nat.le_antisymm (Q.stageRank_le ⟨Q.newCell n a, rfl⟩) (Q.lt_stageRank hnot)

/-- Over a completion, the stage ranks of sources and targets (blueprint
lem:stage-rank-attached (2)). For a globular completion `Θ`, a presentation `Q` of a morphism of
models `i : X → X'` of `Θ` as a relative cell complex, and an `(m + 1)`-cell `y` of `X'` of
positive stage rank, the source and the target of `y` have smaller stage rank than `y`. If the
stage rank of `y` is `n + 1`, then `y = λ^Q_{n+1}(z)` for a cell `z` of stage `n + 1` that is not
the image of a cell of stage `n`; since the step `x_n` attaches cells to stage `n`, `z` is an
attached cell of step `n` (thm:completion-attach-generated), whose source and target are images
of cells of stage `n`, so they lie in stage `n`. -/
theorem RelCellComplex.stageRank_src_tgt_lt (hΘ : IsCompletion Θ) (Q : RelCellComplex i)
    {m : Nat} (y : X'.val.Cell (m + 1)) (hy : 0 < Q.stageRank y) :
    Q.stageRank (X'.val.src y) < Q.stageRank y ∧ Q.stageRank (X'.val.tgt y) < Q.stageRank y := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
  have hst : Q.InStage (n + 1) y :=
    Eq.subst (motive := fun r => Q.InStage r y) hn (Q.inStage_stageRank y)
  have hnot : ¬ Q.InStage n y := fun h =>
    Nat.not_succ_le_self n (Eq.subst (motive := fun r => r ≤ n) hn (Q.stageRank_le h))
  -- An element of stage `n` read in the top has stage rank below `n + 1`.
  have hlt : ∀ {b : Θ.cat.Obj} {y' : X'.val.obj b}, Q.InStage n y' →
      Q.stageRank y' < Q.stageRank y :=
    fun h => Eq.subst (motive := fun r => _ < r) hn.symm (Nat.lt_succ_of_le (Q.stageRank_le h))
  -- The preimage `z` of `y` in stage `n + 1` is a base cell or an attached cell of step
  -- `n`; a base cell would put `y` in stage `n`.
  obtain ⟨z, hz⟩ := hst
  rcases IsAttachment.isBaseOrAttached_of_isCompletion hΘ (Q.attach n)
      (⟨m + 1, z⟩ : Σ k : Nat, (Q.chain.next n).val.Cell k) with ⟨x, hx⟩ | ⟨a, ha⟩
  · exact absurd ⟨x, Eq.trans (PresheafHom.congr_app (Q.cocone.leg_step n) _ x).symm
      (Eq.trans (congrArg ((Q.cocone.leg (n + 1)).app _) hx) hz)⟩ hnot
  · -- The source and target of the attached cell are images of cells of stage `n`.
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := Presheaf.exists_src_tgt_of_bdryOf_eq (Q.chain.step n)
      _ _ _ ((Q.attach n).bdry_cell a) m z ha
    refine ⟨hlt ⟨s, ?_⟩, hlt ⟨t, ?_⟩⟩
    · refine Eq.trans (PresheafHom.congr_app (Q.cocone.leg_step n) _ s).symm ?_
      refine Eq.trans (congrArg ((Q.cocone.leg (n + 1)).app _) hs) ?_
      exact Eq.trans (Presheaf.map_src (Q.cocone.leg (n + 1)) z) (congrArg X'.val.src hz)
    · refine Eq.trans (PresheafHom.congr_app (Q.cocone.leg_step n) _ t).symm ?_
      refine Eq.trans (congrArg ((Q.cocone.leg (n + 1)).app _) ht) ?_
      exact Eq.trans (Presheaf.map_tgt (Q.cocone.leg (n + 1)) z) (congrArg X'.val.tgt hz)

end Completion

section Ranks

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}

/-- The stage ranks of a restricted presentation (blueprint lem:normal-form-stage-rank). Let `Θ` be
a globular completion, `F : Θ → D` a relative cellular morphism with a presentation `P`, whose
generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers `φ_g`
(def:presentation-generators), `Q` a presentation of a relative cell complex `i : X → Y` of models
of `D`, and `Q'` a presentation of `F^* i` in which every cell of the restriction index set of `Q`
(def:restriction-index) is an attached cell: every attached cell of `Q` and every generated cell
`φ_g^* w`, for a generator `g` and an element `w ∈ Y(F(a_g))` not in the image of `i` (a generated
index `(g, w)` of `i`, def:generated-indices), both read in `F^* Y`, the cell `φ_g^* w` at a step
whose source stage of `Q'` contains `w` (def:in-stage). The presentation of thm:restriction-cellular
is one. Rank a cell `y` of `Y` by `ρ_{Q'}(y)`, the stage rank for `Q'` of `y` read in `F^* Y`
(def:stage-rank). Then:
* a cell has rank `0` if and only if it is `i(x)` for a cell `x` of `X`;
* the source and the target of an attached cell of `Q` of positive dimension have smaller rank
  than the cell;
* for every generator `g` and every `w ∈ Y(F(a_g))` not in the image of `i`, every component
  `F(c)^* w` of `w`, for `c` a cell of `Θ` at `a_g`, and the source and the target of `φ_g^* w`
  have smaller rank than `φ_g^* w`.

Proof: rank `0` is the image of the base `F^* X` of `Q'` (lem:stage-rank), whose cells are
those of `X`, on which `F^* i` acts as `i` (lem:cell-to-restrict-inv, lem:cell-to-restrict-map,
lem:cell-of-restrict-map). An attached or generated cell is an attached cell of `Q'`, so it has
stage rank `n + 1` for the step `n` attaching it, and its source and target, which are the same
in `F^* Y` (lem:cell-to-restrict-face), have smaller stage rank (lem:stage-rank-attached). For
`φ_g^* w`, the element `w` lies in stage `n`, hence so does each component `F(c)^* w`, which is
the restriction of `w` along `c` in `F^* Y` (lem:cell-to-restrict-restrict-cell); its stage rank
is at most `n`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.stageRank_spec (hΘ : IsCompletion Θ)
    (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)
    (Q' : RelCellComplex (restrictModelHom F i))
    (hQ' : ∀ s : restrictIdx P.genSystem Q, ∃ a : Q'.Idx,
      restrictIdxCell P.genSystem Q s = Q'.cellOf a ∧
        ∀ r : genIdx P.genSystem i, s = Sum.inr r → Q'.InStage a.1 r.2.val) :
    (∀ (k : Nat) (y : Y.val.Cell k),
      Q'.stageRank (Y.val.cellToRestrict F y) = 0 ↔ ∃ x : X.val.Cell k, i.app _ x = y) ∧
    (∀ (a : Q.Idx) (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
      Q'.stageRank (Y.val.cellToRestrict F (Y.val.src y))
          < Q'.stageRank (Y.val.cellToRestrict F y) ∧
        Q'.stageRank (Y.val.cellToRestrict F (Y.val.tgt y))
          < Q'.stageRank (Y.val.cellToRestrict F y)) ∧
    (∀ (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g))), (¬ ∃ x, i.app _ x = w) →
      (∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
        Q'.stageRank (Y.val.cellToRestrict F (Y.val.restrict (F.cell c) w))
          < Q'.stageRank (Y.val.cellToRestrict F (Y.val.restrict (P.genSystem.fill g) w))) ∧
      Q'.stageRank (Y.val.cellToRestrict F (Y.val.src (Y.val.restrict (P.genSystem.fill g) w)))
          < Q'.stageRank (Y.val.cellToRestrict F (Y.val.restrict (P.genSystem.fill g) w)) ∧
        Q'.stageRank (Y.val.cellToRestrict F (Y.val.tgt (Y.val.restrict (P.genSystem.fill g) w)))
          < Q'.stageRank (Y.val.cellToRestrict F (Y.val.restrict (P.genSystem.fill g) w))) := by
  -- A cell of the restriction index set is an attached cell of `Q'`, of stage rank
  -- `n + 1` for the step `n` attaching it, at which its stage clause holds.
  have hrank : ∀ s : restrictIdx P.genSystem Q, ∃ n : Nat,
      Q'.stageRank (restrictIdxCell P.genSystem Q s).2 = n + 1 ∧
        ∀ r : genIdx P.genSystem i, s = Sum.inr r → Q'.InStage n r.2.val := fun s =>
    Exists.elim (hQ' s) (fun a ha => ⟨a.1, Eq.trans
      (congrArg (fun t : Σ n : Nat, (restrictModel F Y).val.Cell n => Q'.stageRank t.2) ha.left)
      (Q'.stageRank_cellAt hΘ a.1 a.2), ha.right⟩)
  -- A cell of positive rank: its source and target, read in `F^* Y`, have smaller rank.
  have hbd : ∀ (m : Nat) (y : Y.val.Cell (m + 1)), 0 < Q'.stageRank (Y.val.cellToRestrict F y) →
      Q'.stageRank (Y.val.cellToRestrict F (Y.val.src y))
          < Q'.stageRank (Y.val.cellToRestrict F y) ∧
        Q'.stageRank (Y.val.cellToRestrict F (Y.val.tgt y))
          < Q'.stageRank (Y.val.cellToRestrict F y) := by
    intro m y hy
    have h := Q'.stageRank_src_tgt_lt hΘ (Y.val.cellToRestrict F y) hy
    exact ⟨Eq.subst (motive := fun t => Q'.stageRank t < _)
      (Presheaf.cellToRestrict_src F Y.val y) h.left,
      Eq.subst (motive := fun t => Q'.stageRank t < _)
      (Presheaf.cellToRestrict_tgt F Y.val y) h.right⟩
  refine ⟨fun k y => ?_, fun a m y ha => ?_, fun g w hw => ?_⟩
  · -- Part (1), rank `0`: the base of `Q'` is `F^* X`, whose cells are those of `X`.
    refine Iff.trans (Q'.stageRank_eq_zero_iff _) (Iff.intro (fun h => ?_) (fun h => ?_))
    · refine Exists.elim h (fun x hx => ⟨X.val.cellOfRestrict F x, ?_⟩)
      refine Eq.trans (Presheaf.cellOfRestrict_map F i x) ?_
      refine Eq.trans (congrArg (Y.val.cellOfRestrict F) hx) ?_
      exact Y.val.cellOfRestrict_cellToRestrict F y
    · refine Exists.elim h (fun x hx => ⟨X.val.cellToRestrict F x, ?_⟩)
      exact Eq.trans (Presheaf.cellToRestrict_map F i x) (congrArg (Y.val.cellToRestrict F) hx)
  · -- Part (2): an attached cell of `Q` is an attached cell of `Q'`, so it has positive rank.
    refine hbd m y (Exists.elim (hrank (Sum.inl a)) (fun n hn => ?_))
    refine Eq.subst (motive := fun r => 0 < r) ?_ (Nat.succ_pos n)
    refine Eq.trans hn.left.symm ?_
    exact congrArg (fun t : Σ k : Nat, Y.val.Cell k => Q'.stageRank (Y.val.cellToRestrict F t.2)) ha
  · -- Part (3): a generated cell is attached at a step `n` whose source stage contains `w`, so
    -- its components have rank at most `n`, and it has rank `n + 1`.
    obtain ⟨n, hn, hstage⟩ := hrank (Sum.inr ⟨g, ⟨w, hw⟩⟩)
    refine ⟨fun k c => ?_, hbd _ _ (Eq.subst (motive := fun r => 0 < r) hn.symm
      (Nat.succ_pos n))⟩
    refine Eq.subst (motive := fun r => _ < r) hn.symm (Nat.lt_succ_of_le ?_)
    refine Eq.subst (motive := fun t => Q'.stageRank t ≤ n)
      (Presheaf.cellToRestrict_restrict_cell F Y.val c w).symm ?_
    exact Q'.stageRank_le (RelCellComplex.InStage.restrict c (hstage ⟨g, ⟨w, hw⟩⟩ rfl))

/-- The ranked normal form of cells (blueprint thm:normal-form-rank), working form. Let `Θ` be a
globular completion, `F : Θ → D` a relative cellular morphism with a presentation `P`, whose
generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers `φ_g`
(def:presentation-generators), and `Q` a presentation of a relative cell complex `i : X → Y` of
models of `D`. Then every `k`-cell of `Y` is exactly one of: `i(x)` for a unique `k`-cell `x` of
`X`; the cell attached by `Q` at a unique index; or the generated cell `φ_g^* w` for a unique
generator `g` with `d_g + 1 = k` and a unique element `w ∈ Y(F(a_g))` not in the image of `i` (the
map `normalCellMap P Q` is injective and surjective). And there is a rank `ρ` on the cells of `Y`,
of all dimensions, with values in the natural numbers, such that:
* a cell has rank `0` if and only if it is `i(x)` for a cell `x` of `X`;
* the source and the target of an attached cell of `Q` of positive dimension have smaller rank
  than the cell;
* for every generator `g` and every `w ∈ Y(F(a_g))` not in the image of `i`, every component
  `F(c)^* w` of `w`, for `c` a cell of `Θ` at `a_g`, and the source and the target of the
  generated cell `φ_g^* w` have smaller rank than `φ_g^* w`.

Proof: the first part is the normal form of cells (`IsCompletion.normalCellMap_bijective`,
thm:normal-form). For the rank, restriction along `F` gives a presentation `Q'` of `F^* i`
(thm:restriction-cellular, `Θ` being cellular by thm:completion-cellular), in which every
attached cell of `Q` and every generated cell is an attached cell, with the stage clause; the
stage rank for `Q'` of a cell read in `F^* Y` is such a rank (`IsCompletion.stageRank_spec`,
lem:normal-form-stage-rank). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.exists_rank (hΘ : IsCompletion Θ)
    (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i) :
    (Function.Injective (normalCellMap P Q) ∧ Function.Surjective (normalCellMap P Q)) ∧
    ∃ ρ : (Σ k : Nat, Y.val.Cell k) → Nat,
      (∀ (k : Nat) (y : Y.val.Cell k), ρ ⟨k, y⟩ = 0 ↔ ∃ x : X.val.Cell k, i.app _ x = y) ∧
      (∀ (a : Q.Idx) (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
        ρ ⟨m, Y.val.src y⟩ < ρ ⟨m + 1, y⟩ ∧ ρ ⟨m, Y.val.tgt y⟩ < ρ ⟨m + 1, y⟩) ∧
      (∀ (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g))), (¬ ∃ x, i.app _ x = w) →
        (∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
          ρ ⟨k, Y.val.restrict (F.cell c) w⟩
            < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩) ∧
        ρ ⟨P.genSystem.pairDim g, Y.val.src (Y.val.restrict (P.genSystem.fill g) w)⟩
            < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ ∧
          ρ ⟨P.genSystem.pairDim g, Y.val.tgt (Y.val.restrict (P.genSystem.fill g) w)⟩
            < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩) :=
  -- The normal form of cells; then the presentation of the restriction, and the stage
  -- rank for it.
  ⟨hΘ.normalCellMap_bijective P Q,
    Exists.elim (IsCellular.restrict_relCellComplex hΘ.isCellular P Q) (fun Q' hQ' =>
      Exists.elim hQ' (fun _ he => ⟨fun t => Q'.stageRank (Y.val.cellToRestrict F t.2),
        hΘ.stageRank_spec P Q Q' (fun s => Exists.elim (he.right.left s) (fun a ha =>
          ⟨a, Eq.subst (motive := fun r => restrictIdxCell P.genSystem Q r = Q'.cellOf a) ha
            (he.right.right a).left, fun _ hs =>
            Eq.subst (motive := fun r => restrictIdxStage₀ P.genSystem Q Q' r a.1)
              (Eq.trans ha hs) (he.right.right a).right⟩))⟩))⟩

end Ranks

end HomotopyHypothesis.Model
