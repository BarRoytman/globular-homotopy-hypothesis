import HomotopyHypothesis.NormalForm.Rank

/-!
# A rank for the normal form of the morphisms of a cellular extension over a completion

This file formalizes thm:cellular-morphisms-rank of the section "Morphisms of a cellular
extension over a completion" (`sec:normal-form-morphisms`, chapter/normalforms/morphisms.tex) of
the blueprint chapter "Normal forms".

Let `Θ` be a globular completion, `F : Θ → D` a relative cellular morphism with a
presentation `P`, whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers
`φ_g : ι(D_{d_g + 1}) → F(a_g)` (def:presentation-generators), and `Y` an object of `Θ`. By the
normal form of morphisms (`IsCompletion.normalFormMap_bijective`, thm:cellular-morphisms,
NormalForm/Morphisms.lean), every cell `ι(D_k) → F(Y)` of `D` is exactly one `F(y)`, for a cell
`y` of `Y` in `Θ`, or one `w ∘ φ_g`, for a generator `g` and a morphism `w : F(a_g) → F(Y)` of
`D`. The rank for the normal form of morphisms (`IsCompletion.exists_morphismRank`,
thm:cellular-morphisms-rank) is a function `ρ` from these cells to the natural numbers such that:

* the cells of rank `0` are exactly the cells `F(y)`;
* the source and the target of a cell `w ∘ φ_g` have smaller rank than `w ∘ φ_g`, and so does
  every composite `w ∘ F(c)`, for `c` a cell of `Θ` at `a_g`.

So induction on the cells of `D` at `F(Y)` is strong induction on `ρ`, the two kinds of cells
being the cases. The rank of a cell is its stage rank (def:stage-rank), read in the restricted
representable `F^* y(F(Y))`, for the presentation `Q` of the comparison
`κ^F_Y : y(Y) → F^* y(F(Y))` given by cor:representable-complex: the first stage of `Q` in
which the cell lies. The presentation `Q` attaches each cell `w ∘ φ_g` at a step whose source
stage contains `w`, and the two facts about the stage rank over a completion
(`RelCellComplex.stageRank_cellAt`, `RelCellComplex.stageRank_src_tgt_lt`,
lem:stage-rank-attached, NormalForm/Rank.lean) carry the proof, as for the ranked normal form of
cells (thm:normal-form-rank). The headline form `exists_morphismRank` is in NormalForm/Main.lean.

As for the normal form of morphisms, the statement concerns morphisms of globular extensions
only, so its declaration is in the namespace `HomotopyHypothesis.Globular`.

## Background

Recall from Cellular/Generators.lean the generator system `P.genSystem` of a presentation `P`
of a relative cellular morphism `F : Θ → D` (def:presentation-generators): generators `g` of the
tower of `P` (`P.tower.Gen`), with arities `a_g = P.genArity g` in `Θ`, numbers
`d_g = P.genSystem.pairDim g` and fillers `φ_g = P.genSystem.fill g`, `(d_g + 1)`-cells of `D`
at `F(a_g)`. Recall from Globular/Cell.lean that a `k`-cell `u` of an object `x` of a globular
extension `E` (`E.Cell k x`, def:cell) is a morphism `u : ι(D_k) → x`, whose source and target,
for `k = m + 1`, are the `m`-cells `E.src u` and `E.tgt u`, and that `F.cell c` is the image
`F(c)` of a cell `c` (def:image-cell), read at the globe of the target along
`F(ι(D_k)) = ι(D_k)`; so `D.cat.comp w (F.cell c)` is the composite `w ∘ F(c)`, a `k`-cell of
`D` at `F(Y)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}

/-- A rank for the normal form of morphisms (blueprint thm:cellular-morphisms-rank). Let `Θ` be a
globular completion (def:completion), `F : Θ → D` a relative cellular morphism with a presentation
`P` (def:rel-cellular), whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers
`φ_g : ι(D_{d_g + 1}) → F(a_g)` (def:presentation-generators), and `Y` an object of `Θ`. Then there
is a rank `ρ` on the cells of `D` at `F(Y)`, of all dimensions, with values in the natural numbers,
such that:
* a `k`-cell `u : ι(D_k) → F(Y)` has rank `0` if and only if it is `F(y)` for a `k`-cell `y`
  of `Y` in `Θ` (def:image-cell);
* for every generator `g` and every morphism `w : F(a_g) → F(Y)` of `D`, the source and the
  target of the cell `u = w ∘ φ_g` have smaller rank than `u`, and so does every composite
  `w ∘ F(c)`, for `c` a `k`-cell of `Θ` at `a_g` and `F(c)` its image, a `k`-cell of `D` at
  `F(a_g)` (def:image-cell).

Proof: `Θ` is cellular (thm:completion-cellular), so the comparison
`κ^F_Y : y(Y) → F^* y(F(Y))`, `f ↦ F(f)` (def:yoneda-to-restrict), has a presentation `Q`
as a relative cell complex of models of `Θ` that attaches exactly the cells `w ∘ φ_g`, read in
`F^* y(F(Y))`, each at a step whose source stage contains `w` (cor:representable-complex). Rank
a cell of `D` at `F(Y)` by the stage rank for `Q` of the cell read in `F^* y(F(Y))`
(def:stage-rank, def:cell-to-restrict). A cell has rank `0` exactly when, read in
`F^* y(F(Y))`, it is the image under `κ^F_Y` of a cell of the base `y(Y)` (lem:stage-rank),
that is, the morphism `F(y)` for a `k`-cell `y` of `Y`, which read back is the image cell `F(y)`
(def:image-cell, lem:cell-to-restrict-inv). The cell `w ∘ φ_g` is attached at some step `n`, so
it has stage rank `n + 1`, and its source and target, which are the same read in
`F^* y(F(Y))` (lem:cell-to-restrict-face), have smaller stage rank (lem:stage-rank-attached).
The morphism `w` lies in stage `n`, hence so does each composite `w ∘ F(c)`, which read in
`F^* y(F(Y))` is the restriction of `w` along `c` (lem:cell-to-restrict-restrict-cell); its
stage rank is at most `n`. Of the bijection of def:attaches-exactly only the surjectivity is
used. -/
theorem IsCompletion.exists_morphismRank (hΘ : IsCompletion Θ) (P : RelCellular F)
    (Y : Θ.cat.Obj) :
    ∃ ρ : (Σ k : Nat, D.Cell k (F.obj Y)) → Nat,
      (∀ (k : Nat) (u : D.Cell k (F.obj Y)), ρ ⟨k, u⟩ = 0 ↔ ∃ y : Θ.Cell k Y, F.cell y = u) ∧
      (∀ (g : P.tower.Gen) (w : D.cat.Hom (F.obj (P.genArity g)) (F.obj Y)),
        ρ ⟨P.genSystem.pairDim g, D.src (D.cat.comp w (P.genSystem.fill g))⟩
            < ρ ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩ ∧
          ρ ⟨P.genSystem.pairDim g, D.tgt (D.cat.comp w (P.genSystem.fill g))⟩
            < ρ ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩ ∧
          ∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
            ρ ⟨k, D.cat.comp w (F.cell c)⟩
              < ρ ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩) := by
  -- The presentation of the comparison at `Y`; the rank of a cell is the stage rank of
  -- the cell read in `F^* y(F(Y))`.
  obtain ⟨Q, e, _, he_surj, he⟩ := IsCellular.yonedaToRestrict_relCellComplex hΘ.isCellular P Y
  refine ⟨fun t => Q.stageRank ((yonedaModel D (F.obj Y)).val.cellToRestrict F t.2),
    fun k u => ?_, fun g w => ?_⟩
  · -- Rank `0`: the base of `Q` is `y(Y)`, whose cell `y` goes to the morphism `F(y)`,
    -- read back as the image cell `F(y)`.
    refine Iff.trans (Q.stageRank_eq_zero_iff _) (Iff.intro (fun h => ?_) (fun h => ?_))
    · refine Exists.elim h (fun y hy => ⟨y, ?_⟩)
      refine Eq.trans ?_ ((yonedaModel D (F.obj Y)).val.cellOfRestrict_cellToRestrict F u)
      exact congrArg ((yonedaModel D (F.obj Y)).val.cellOfRestrict F) hy
    · refine Exists.elim h (fun y hy => ⟨y, ?_⟩)
      refine Eq.trans ((yonedaModel D (F.obj Y)).val.cellToRestrict_cellOfRestrict F _).symm ?_
      exact congrArg ((yonedaModel D (F.obj Y)).val.cellToRestrict F) hy
  · -- The cell `w ∘ φ_g` is attached at a step `n` whose source stage contains `w`, so it
    -- has stage rank `n + 1`.
    obtain ⟨a, ha⟩ := he_surj ⟨g, w⟩
    have hcell : freeIdxCell P.genSystem (yonedaModel D (F.obj Y)) ⟨g, w⟩ = Q.cellOf a :=
      Eq.subst (motive := fun s => freeIdxCell P.genSystem _ s = Q.cellOf a) ha (he a).left
    have hstage : Q.InStage a.1 w :=
      Eq.subst (motive := fun s => freeIdxStage P.genSystem Q s a.1) ha (he a).right
    have hn : Q.stageRank ((yonedaModel D (F.obj Y)).val.cellToRestrict F
        (D.cat.comp w (P.genSystem.fill g))) = a.1 + 1 :=
      Eq.trans (congrArg (fun t : Σ n : Nat,
          (restrictModel F (yonedaModel D (F.obj Y))).val.Cell n => Q.stageRank t.2) hcell)
        (Q.stageRank_cellAt hΘ a.1 a.2)
    -- Its source and target, read in `F^* y(F(Y))`, have smaller stage rank.
    have hbd := Q.stageRank_src_tgt_lt hΘ ((yonedaModel D (F.obj Y)).val.cellToRestrict F
      (D.cat.comp w (P.genSystem.fill g))) (Eq.subst (motive := fun r => 0 < r) hn.symm
        (Nat.succ_pos a.1))
    refine ⟨Eq.subst (motive := fun t => Q.stageRank t < _)
      (Presheaf.cellToRestrict_src F (yonedaModel D (F.obj Y)).val _) hbd.left,
      Eq.subst (motive := fun t => Q.stageRank t < _)
      (Presheaf.cellToRestrict_tgt F (yonedaModel D (F.obj Y)).val _) hbd.right, fun k c => ?_⟩
    -- Each composite `w ∘ F(c)` is the restriction of `w` along `c` in `F^* y(F(Y))`,
    -- so it lies in stage `n`, and its stage rank is at most `n`.
    refine Eq.subst (motive := fun r => _ < r) hn.symm (Nat.lt_succ_of_le ?_)
    refine Eq.subst (motive := fun t => Q.stageRank t ≤ a.1)
      (Presheaf.cellToRestrict_restrict_cell F (yonedaModel D (F.obj Y)).val c w).symm ?_
    exact Q.stageRank_le (RelCellComplex.InStage.restrict c hstage)

end HomotopyHypothesis.Globular
