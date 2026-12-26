import HomotopyHypothesis.Composites.Insert

/-!
# Inserting a filling step: the legs of the insertion

This file formalizes def:insertion-next-leg, def:insertion-legs and lem:insert-legs of the section
"Inserting a filling step" (`sec:insertion`, chapter/composites/insertion.tex) of the blueprint
chapter "Composites of relative cellular morphisms".

The notation is that of Composites/Insert.lean: `R` presents `h : A → X`, with stages `R_n`, steps
`r_n` adjoining exactly the fillers of filler data `K_n = (I_n, p_n, φ_n)`, and legs
`ρ_n : R_n → X`; `J : X → X'` is a morphism and `L = (I, q, ψ)` filler data over `J`; the
insertion of `L` into `R` above the threshold `k` has stages `R'_n`, steps `r'_n` adjoining the
fillers `χ_n`, comparisons `θ_n : R_n → R'_n`, and the schedule `(s_i, q'_i)` with
`ρ_{s_i}(q'_i) = q_i`. Nothing in this file assumes that `J` adjoins exactly the fillers of `L`.

The legs `ρ'_n : R'_n → X'` are built by recursion together with their equation
`ρ'_n ∘ θ_n = J ∘ ρ_n` (`RelCellular.insLegData`, def:insertion-legs). First `ρ'_0 = J ∘ h`,
since `θ_0 = id` and `ρ_0 = h`. Given `ρ'_n`, the next leg `ρ'_{n+1} : R'_{n+1} → X'` extends
`ρ'_n` along `r'_n`, carrying the filler `χ_{n,j}` adjoined for `θ_n(p_{n,j})` to
`(J ∘ ρ_{n+1})(φ_{n,j})`, and the filler `χ_{n,i}` adjoined for `θ_n(q'_i)`, `s_i = n`, to `ψ_i`
(`RelCellular.insNewFillers`, `RelCellular.insLegNext`, def:insertion-next-leg). These are
fillers of the right pairs by the cocone equation `ρ_{n+1} ∘ r_n = ρ_n` and by
`J ∘ ρ_{s_i} = (ρ'_n ∘ θ_n) ∘ r_{s_i,n}` (`RelCellular.insPath`). Then
`ρ'_{n+1} ∘ θ_{n+1} = J ∘ ρ_{n+1}` (`RelCellular.insLegNext_spec`): both sides extend `J ∘ ρ_n`
along `r_n`, carrying each `φ_{n,j}` to `(J ∘ ρ_{n+1})(φ_{n,j})`, and `r_n` adjoins exactly the
fillers of `K_n`. The legs form a cocone under the chain of the tower `R'`
(`RelCellular.insCocone`), and `ρ'_n ∘ θ_n = J ∘ ρ_n` for every `n` (`RelCellular.insLeg_theta`,
lem:insert-legs).

The fillers are compared as packaged cells (rem:insertion-encoding): the extension condition
`Extends K k U` is equivalent to `U ∘ F = G` together with equality of the packaged cells of
`U(φ_j)` and `k_j` (`extends_iff_cellT`, rem:extends-packaged), and every filler computation below
is a chain of such equalities.

## Background

Recall from Globular/CellTriple.lean that the packaged cell `E.cellT c` of an `n`-cell `c` at an
object `y` is the triple `(n, y, c)` (rem:packaged-cells), and that the packaged cell of an image is
preserved by equal triples (`GlobularFunctor.cellT_congr`), by equal morphisms
(`GlobularFunctor.cellT_eq_of_eq`) and by composites (`GlobularFunctor.cellT_comp`). Recall from
Globular/FillerCast.lean the moves of fillers (rem:filler-moves): along an equation of morphisms
(`Filler.cast`) or of pairs (`Filler.castPair`), each keeping the packaged cell
(`Filler.cast_cellT`, `Filler.castPair_cellT`), and between images under a composite and iterated
images (`Filler.ofComp`, `Filler.toComp`). Recall from Cellular/Lift.lean the filler
`Filler.mapAlong V G φ` of `(V ∘ G)(p)`, the image under `V` of a filler `φ` of `G(p)`, and the
image fillers `imageFillers K V` (def:carried-fillers), and from Cellular/FillingIso.lean that
`U` extends `U ∘ F` along `F`, carrying the fillers of `K` to their images carried along any
equation `U ∘ F = G` (`extends_of_eq`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Insert

variable {A X X' : GlobularExtension} {h : GlobularFunctor A X} (R : RelCellular h)
  {J : GlobularFunctor X X'} (L : FillerData J) (k : Nat)

/-! ### The legs -/

/-- The equation of morphisms behind a prescribed filler at a scheduled index. For a morphism
`G : R'_n → X'` with `G ∘ θ_n = J ∘ ρ_n` and `i ∈ I` with `s_i = n`,
`J ∘ ρ_{s_i} = (G ∘ θ_n) ∘ r_{s_i,n}`, where `r_{s_i,n}` is the composite of the steps of `R` from
`s_i` to `n`. It has no blueprint node of its own; it is used in def:insertion-next-leg (1). -/
theorem RelCellular.insPath (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n))
    (i : {i : L.Index // R.sched L k i = n}) :
    GlobularFunctor.comp J (R.cocone.leg (R.sched L k i.1))
      = GlobularFunctor.comp (GlobularFunctor.comp G (R.insStage L k n).θ)
          (chainH R.tower.chain (Nat.le_of_eq i.2)) :=
  Eq.trans (congrArg (fun t => GlobularFunctor.comp J t)
      (R.cocone.leg_chainUp (Nat.le_of_eq i.2)).symm)
    (congrArg (fun t => GlobularFunctor.comp t (chainH R.tower.chain (Nat.le_of_eq i.2))) hG.symm)

/-- The prescribed fillers after `G` (blueprint def:insertion-next-leg (1)). For a morphism
`G : R'_n → X'` with `G ∘ θ_n = J ∘ ρ_n`, the family, indexed by `I'_n`, of fillers of the pairs
`G(p'_{n,ι})`: at `j ∈ I_n`, the carried filler `(J ∘ ρ_{n+1})(φ_{n,j})`, read along
`(J ∘ ρ_{n+1}) ∘ r_n = J ∘ ρ_n = G ∘ θ_n`; at `i ∈ I` with `s_i = n`, the filler `ψ_i` of
`J(q_i)`, read as a filler of the image of `q'_i` along
`J ∘ ρ_{s_i} = (G ∘ θ_n) ∘ r_{s_i,n}` (def:filler-composite-image, def:filler-along-equations). -/
noncomputable def RelCellular.insNewFillers (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)) :
    (i : R.insIndex L k n) → Filler X' (ParallelPair.map G (R.insPair L k n (R.insStage L k n) i))
  | Sum.inl j => Filler.ofComp (Filler.cast
      ((congrArg (fun t => GlobularFunctor.comp J t) (R.cocone.leg_step n)).trans hG.symm)
      (Filler.mapAlong (GlobularFunctor.comp J (R.cocone.leg (n + 1))) (R.tower.chain.step n)
        ((R.tower.fillers n).filler j)))
  | Sum.inr i => Filler.ofComp (Filler.ofComp (Filler.cast (R.insPath L k n G hG i)
      (Filler.toComp (Filler.castPair (R.schedPair_spec L k i.1).symm (L.filler i.1)))))

/-- The prescribed filler at an index of `I_n`. For `G : R'_n → X'` with `G ∘ θ_n = J ∘ ρ_n` and
`j ∈ I_n`, the packaged cell of the prescribed filler at `j` is that of
`(J ∘ ρ_{n+1})(φ_{n,j})` (rem:packaged-cells). It has no blueprint node of its own; it is used in
the proofs of lem:insert-legs and lem:insert-colimit. -/
theorem RelCellular.insNewFillers_inl (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n))
    (j : (R.tower.fillers n).Index) :
    X'.cellT (R.insNewFillers L k n G hG (Sum.inl j)).cell
      = X'.cellT ((GlobularFunctor.comp J (R.cocone.leg (n + 1))).cell
          ((R.tower.fillers n).filler j).cell) :=
  Filler.cast_cellT _ (Filler.mapAlong (GlobularFunctor.comp J (R.cocone.leg (n + 1)))
    (R.tower.chain.step n) ((R.tower.fillers n).filler j))

/-- The prescribed filler at a scheduled index. For `G : R'_n → X'` with `G ∘ θ_n = J ∘ ρ_n` and
`i ∈ I` with `s_i = n`, the packaged cell of the prescribed filler at `i` is that of `ψ_i`
(rem:packaged-cells). It has no blueprint node of its own; it is used in the proof of
lem:insert-colimit. -/
theorem RelCellular.insNewFillers_inr (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n))
    (i : {i : L.Index // R.sched L k i = n}) :
    X'.cellT (R.insNewFillers L k n G hG (Sum.inr i)).cell = X'.cellT (L.filler i.1).cell :=
  Eq.trans (Filler.cast_cellT (R.insPath L k n G hG i) _)
    (Filler.castPair_cellT (R.schedPair_spec L k i.1).symm (L.filler i.1))

/-- The next leg exists (proof of blueprint def:insertion-next-leg (2)). For `G : R'_n → X'` with
`G ∘ θ_n = J ∘ ρ_n`, there is a morphism `U : R'_{n+1} → X'` that extends `G` along `r'_n`,
carrying `χ_n` to the prescribed fillers (def:extends), by condition (i) of def:is-filling-by for
`r'_n`. -/
theorem RelCellular.insLeg_exists (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)) :
    ∃ U : GlobularFunctor (R.insStage L k (n + 1)).D X',
      Extends (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
          FillerData (R.insStep L k n))
        (R.insNewFillers L k n G hG) U :=
  (R.insStep_isFillingBy L k n X' G (R.insNewFillers L k n G hG)).left

/-- The next leg after `G` (blueprint def:insertion-next-leg (2)). For `G : R'_n → X'` with
`G ∘ θ_n = J ∘ ρ_n`, a morphism `R'_{n+1} → X'` that extends `G` along `r'_n`, carrying `χ_n` to
the prescribed fillers (def:extends), chosen; it exists by `RelCellular.insLeg_exists`. -/
noncomputable def RelCellular.insLegNext (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)) :
    GlobularFunctor (R.insStage L k (n + 1)).D X' :=
  Classical.choose (R.insLeg_exists L k n G hG)

/-- The defining property of the next leg (blueprint def:insertion-next-leg (2)). For
`G : R'_n → X'` with `G ∘ θ_n = J ∘ ρ_n`, the next leg extends `G` along `r'_n`, carrying `χ_n` to
the prescribed fillers (def:extends). It is used in the proofs of lem:insert-legs and
lem:insert-colimit. -/
theorem RelCellular.insLegNext_extends (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)) :
    Extends (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
        FillerData (R.insStep L k n))
      (R.insNewFillers L k n G hG) (R.insLegNext L k n G hG) :=
  Classical.choose_spec (R.insLeg_exists L k n G hG)

/-- The inductive step of the proof of blueprint def:insertion-legs and lem:insert-legs. For
`G : R'_n → X'` with `G ∘ θ_n = J ∘ ρ_n`, the next leg `U` after `G` satisfies
`U ∘ θ_{n+1} = J ∘ ρ_{n+1}`. Both sides extend `J ∘ ρ_n` along `r_n`, carrying each `φ_{n,j}` to
`(J ∘ ρ_{n+1})(φ_{n,j})`: for `J ∘ ρ_{n+1}` by lem:extends-image-fillers (in the form
`extends_of_eq`), and for `U ∘ θ_{n+1}` by condition (i) of def:extends for `θ_{n+1}` and `U` and
`U(χ_{n,j}) = (J ∘ ρ_{n+1})(φ_{n,j})`. Since `r_n` adjoins exactly the fillers of `K_n`, the two
are equal. It has no blueprint node of its own. -/
theorem RelCellular.insLegNext_spec (n : Nat) (G : GlobularFunctor (R.insStage L k n).D X')
    (hG : GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)) :
    GlobularFunctor.comp (R.insLegNext L k n G hG) (R.insStage L k (n + 1)).θ
      = GlobularFunctor.comp J (R.cocone.leg (n + 1)) := by
  let kk : FillerFamily (R.tower.fillers n) (GlobularFunctor.comp J (R.cocone.leg n)) := fun j =>
    Filler.cast (congrArg (fun t => GlobularFunctor.comp J t) (R.cocone.leg_step n))
      (imageFillers (R.tower.fillers n) (GlobularFunctor.comp J (R.cocone.leg (n + 1))) j)
  have ha : Extends (R.tower.fillers n) kk (GlobularFunctor.comp J (R.cocone.leg (n + 1))) :=
    extends_of_eq (R.tower.fillers n) (GlobularFunctor.comp J (R.cocone.leg (n + 1)))
      (congrArg (fun t => GlobularFunctor.comp J t) (R.cocone.leg_step n))
  obtain ⟨hθ1, hθ2⟩ := (extends_iff_cellT _ _ _).mp (R.insNext_extends L k n (R.insStage L k n))
  obtain ⟨hU1, hU2⟩ := (extends_iff_cellT _ _ _).mp (R.insLegNext_extends L k n G hG)
  have hb : Extends (R.tower.fillers n) kk
      (GlobularFunctor.comp (R.insLegNext L k n G hG) (R.insStage L k (n + 1)).θ) := by
    refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun j => ?_⟩
    · exact Eq.trans (congrArg (fun t => GlobularFunctor.comp (R.insLegNext L k n G hG) t) hθ1)
        (Eq.trans (congrArg (fun t => GlobularFunctor.comp t (R.insStage L k n).θ) hU1) hG)
    · refine Eq.trans (GlobularFunctor.cellT_comp _ _ _) ?_
      refine Eq.trans ((R.insLegNext L k n G hG).cellT_congr (hθ2 j)) ?_
      refine Eq.trans (hU2 (Sum.inl j)) ?_
      refine Eq.trans (R.insNewFillers_inl L k n G hG j) ?_
      exact (Filler.cast_cellT (congrArg (fun t => GlobularFunctor.comp J t) (R.cocone.leg_step n))
        (imageFillers (R.tower.fillers n) (GlobularFunctor.comp J (R.cocone.leg (n + 1))) j)).symm
  exact (R.tower.free n X' _ kk).right _ _ hb ha

/-- The legs of the insertion at the stage data, with their equation (blueprint
def:insertion-legs). By recursion on `n`, together with the equation `ρ'_n ∘ θ_n = J ∘ ρ_n`, which
the recursion needs: `ρ'_0 = J ∘ h`, and `ρ'_{n+1}` is the next leg after `ρ'_n`. -/
noncomputable def RelCellular.insLegData (n : Nat) :
    {G : GlobularFunctor (R.insStage L k n).D X' //
      GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)} :=
  Nat.rec (motive := fun n => {G : GlobularFunctor (R.insStage L k n).D X' //
      GlobularFunctor.comp G (R.insStage L k n).θ = GlobularFunctor.comp J (R.cocone.leg n)})
    ⟨GlobularFunctor.comp J h, congrArg (fun t => GlobularFunctor.comp J t) R.leg_zero.symm⟩
    (fun m G => ⟨R.insLegNext L k m G.1 G.2, R.insLegNext_spec L k m _ _⟩) n

/-- The cocone equation at the stage data: `ρ'_{n+1} ∘ r'_n = ρ'_n` for every `n`, condition (i)
of def:extends for the next leg. It has no blueprint node of its own; it gives the cocone of
def:insertion-legs. -/
theorem RelCellular.insLegData_step (n : Nat) :
    GlobularFunctor.comp (R.insLegData L k (n + 1)).1 (R.insStep L k n) = (R.insLegData L k n).1 :=
  ((extends_iff_cellT _ _ _).mp (R.insLegNext_extends L k n _ _)).left

/-- The legs of the insertion (blueprint def:insertion-legs): `ρ'_n : R'_n → X'`, the legs at the
stage data, read off at `0` and at `n + 1` at the stages of the tower `R'`
(rem:insertion-encoding). -/
noncomputable def RelCellular.insLeg (n : Nat) :
    GlobularFunctor ((R.insTower L k).chain.obj n) X' :=
  match n with
  | 0 => (R.insLegData L k 0).1
  | m + 1 => (R.insLegData L k (m + 1)).1

/-- The legs of the insertion form a cocone (blueprint def:insertion-legs):
`ρ'_{n+1} ∘ r'_n = ρ'_n` for every `n`. -/
theorem RelCellular.insLeg_step (n : Nat) :
    GlobularFunctor.comp (R.insLeg L k (n + 1)) ((R.insTower L k).chain.step n) = R.insLeg L k n :=
  match n with
  | 0 => R.insLegData_step L k 0
  | m + 1 => R.insLegData_step L k (m + 1)

/-- The cocone of the insertion (blueprint def:insertion-legs): the cocone `ρ'` under the chain of
the tower `R'`, with vertex `X'` and legs `ρ'_n` (def:chain-cocone). -/
noncomputable def RelCellular.insCocone : (R.insTower L k).chain.CoconeAt (C := extCat) X' where
  leg := R.insLeg L k
  leg_step := R.insLeg_step L k

/-- The legs after the comparisons (blueprint lem:insert-legs). For a presentation `R` of
`h : A → X` with legs `ρ_n`, a morphism `J : X → X'`, filler data `L` over `J` and a natural
number `k`, the legs `ρ'_n` and the comparisons `θ_n` of the insertion of `L` into `R` above `k`
satisfy `ρ'_n ∘ θ_n = J ∘ ρ_n` for every natural number `n`. -/
theorem RelCellular.insLeg_theta (n : Nat) :
    GlobularFunctor.comp (R.insLeg L k n) (R.insTheta L k n)
      = GlobularFunctor.comp J (R.cocone.leg n) :=
  match n with
  | 0 => (R.insLegData L k 0).2
  | m + 1 => (R.insLegData L k (m + 1)).2

end Insert

end HomotopyHypothesis.Globular
