import HomotopyHypothesis.Composites.InsertIso

/-!
# Inserting a filling step: Steps 1 and 2 of the proof that the legs form a colimit

This file formalizes Steps 1 and 2 of the blueprint proof of lem:insert-colimit, in the section
"Inserting a filling step" (`sec:insertion`, chapter/composites/insertion.tex) of the blueprint
chapter "Composites of relative cellular morphisms"; the lemma itself is in
Composites/InsertColimit.lean.

The notation is that of Composites/Insert.lean: `R` presents `h : A → X`, with stages `R_n`, steps
`r_n` and legs `ρ_n : R_n → X`, a colimit cocone; `L = (I, q, ψ)` is filler data over a morphism
`J : X → X'`; the insertion of `L` into `R` above the threshold `k` has stages `R'_n`, steps `r'_n`
adjoining the fillers `χ_n`, comparisons `θ_n : R_n → R'_n`, and the schedule `(s_i, q'_i)` with
`ρ_{s_i}(q'_i) = q_i`. Let `e` be a cocone under the chain of the tower `R'`, with vertex `W` and
legs `e_n : R'_n → W`. Nothing in this file assumes that `J` adjoins exactly the fillers of `L`.

* Step 1: the morphisms `e_n ∘ θ_n` form a cocone under the chain of `R`, by
  lem:insert-comparison (`RelCellular.insOldCocone`), so there is a morphism `m : X → W` with
  `m ∘ ρ_n = e_n ∘ θ_n` for every `n` (`RelCellular.insDescOld`, `RelCellular.insDescOld_leg`).
* Step 2: for every `i ∈ I`, the image `e_{s_i+1}(χ_{s_i,i})` of the filler adjoined at step `s_i`
  for the pair `θ_{s_i}(q'_i)` is a filler of the image pair `m(q_i)`
  (`RelCellular.insDescFillers`), read along `e_{s_i+1} ∘ r'_{s_i} = e_{s_i}`, along
  `(e_{s_i} ∘ θ_{s_i}) ∘ r_{s_i,s_i} = m ∘ ρ_{s_i}` (`RelCellular.insDescPath`) and along
  `ρ_{s_i}(q'_i) = q_i`; its packaged cell is that of `e_{s_i+1}(χ_{s_i,i})`
  (`RelCellular.insDescFillers_cellT`).

Two encodings (rem:insertion-encoding). A cocone under the chain of `R'` is read at the stage data
of the recursion (`RelCellular.insConeStage`), at `0` and at `n + 1` separately, since the stages
of the tower agree with the recursion only case by case. The index at step `n` of a scheduled
`i ∈ I` carries a proof of `s_i = n`; `RelCellular.insSched_cellT` identifies the packaged cells
for every such proof with the one at `n = s_i`.

## Background

Recall from Prerequisites/Chain.lean that a cocone `e` over a chain with vertex `W`
(`ChainFrom.CoconeAt`, def:chain-cocone) has legs `e.leg n` with `e.leg (n + 1) ∘ step n = e.leg n`
(`e.leg_step n`), and that for a colimit cocone `ρ` every cocone `e` has a mediating morphism
`ρ.desc e` with `ρ.desc e ∘ ρ_n = e_n` (`IsColimit.desc`, `IsColimit.desc_leg`, def:chain-colimit).
The packaged cells and the moves of fillers are recalled in Composites/InsertLegs.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Insert

variable {A X X' : GlobularExtension} {h : GlobularFunctor A X} (R : RelCellular h)
  {J : GlobularFunctor X X'} (L : FillerData J) (k : Nat)

variable {W : GlobularExtension} (e : (R.insTower L k).chain.CoconeAt (C := extCat) W)

/-- The legs of a cocone under the chain of the tower `R'`, read at the stage data: for such a
cocone `e` with vertex `W`, the leg `e_n : R'_n → W`, with source the globular extension of the
stage datum at `n`. It has no blueprint node of its own; it is used in the proof of
lem:insert-colimit. -/
noncomputable def RelCellular.insConeStage (n : Nat) : GlobularFunctor (R.insStage L k n).D W :=
  match n with
  | 0 => e.leg 0
  | m + 1 => e.leg (m + 1)

/-- The cocone equation `e_{n+1} ∘ r'_n = e_n`, read at the stage data, for every `n`. It has no
blueprint node of its own; it is used in the proof of lem:insert-colimit. -/
theorem RelCellular.insConeStage_step (n : Nat) :
    GlobularFunctor.comp (R.insConeStage L k e (n + 1)) (R.insStep L k n)
      = R.insConeStage L k e n :=
  match n with
  | 0 => e.leg_step 0
  | m + 1 => e.leg_step (m + 1)

/-- Step 1 of the proof of blueprint lem:insert-colimit, the cocone. For a cocone `e` under the
chain of the tower `R'` with vertex `W`, the cocone under the chain of `R` with vertex `W` and legs
`e_n ∘ θ_n`: `e_{n+1} ∘ θ_{n+1} ∘ r_n = e_{n+1} ∘ r'_n ∘ θ_n = e_n ∘ θ_n` by
lem:insert-comparison. It has no blueprint node of its own. -/
noncomputable def RelCellular.insOldCocone : R.tower.chain.CoconeAt (C := extCat) W where
  leg n := GlobularFunctor.comp (e.leg n) (R.insTheta L k n)
  leg_step n := by
    show GlobularFunctor.comp (e.leg (n + 1))
        (GlobularFunctor.comp (R.insTheta L k (n + 1)) (R.tower.chain.step n))
      = GlobularFunctor.comp (e.leg n) (R.insTheta L k n)
    refine Eq.trans (congrArg (fun t => GlobularFunctor.comp (e.leg (n + 1)) t)
      (R.insTheta_step L k n)) ?_
    exact congrArg (fun t => GlobularFunctor.comp t (R.insTheta L k n)) (e.leg_step n)

/-- Step 1 of the proof of blueprint lem:insert-colimit, the morphism out of `X`: the morphism
`m : X → W` with `m ∘ ρ_n = e_n ∘ θ_n` for every `n`, given by the colimit property of the legs
`ρ_n` of `R` (lem:chain-colimit-desc). It has no blueprint node of its own. -/
noncomputable def RelCellular.insDescOld : GlobularFunctor X W :=
  R.isColimit.desc (R.insOldCocone L k e)

/-- Step 1 of the proof of blueprint lem:insert-colimit, the equation: `m ∘ ρ_n = e_n ∘ θ_n` for
every `n`, with `e_n` and `θ_n` read at the stage data. It has no blueprint node of its own. -/
theorem RelCellular.insDescOld_leg (n : Nat) :
    GlobularFunctor.comp (R.insDescOld L k e) (R.cocone.leg n)
      = GlobularFunctor.comp (R.insConeStage L k e n) (R.insStage L k n).θ :=
  match n with
  | 0 => R.isColimit.desc_leg (R.insOldCocone L k e) 0
  | m + 1 => R.isColimit.desc_leg (R.insOldCocone L k e) (m + 1)

/-- Step 2 of the proof of blueprint lem:insert-colimit, first reading. For `i ∈ I`, the image
`e_{s_i+1}(χ_{s_i,i})` of the filler adjoined at step `s_i` for the pair `θ_{s_i}(q'_i)`, read
along `e_{s_i+1} ∘ r'_{s_i} = e_{s_i}` as a filler of the image of that pair under `e_{s_i}`. It
has no blueprint node of its own. -/
noncomputable def RelCellular.insDescRaw (i : L.Index) :
    Filler W (ParallelPair.map (R.insConeStage L k e (R.sched L k i))
      (R.insPair L k (R.sched L k i) (R.insStage L k (R.sched L k i)) (Sum.inr ⟨i, rfl⟩))) :=
  Filler.cast (R.insConeStage_step L k e (R.sched L k i))
    (Filler.mapAlong (R.insConeStage L k e (R.sched L k i + 1)) (R.insStep L k (R.sched L k i))
      (chosenFillFiller (R.insPair L k (R.sched L k i) (R.insStage L k (R.sched L k i)))
        (Sum.inr ⟨i, rfl⟩)))

/-- For `i ∈ I`, the packaged cell of the filler `RelCellular.insDescRaw` at `i` is that of
`e_{s_i+1}(χ_{s_i,i})` (rem:packaged-cells). It has no blueprint node of its own; it is used in
the proof of lem:insert-colimit. -/
theorem RelCellular.insDescRaw_cellT (i : L.Index) :
    W.cellT (R.insDescRaw L k e i).cell
      = W.cellT ((R.insConeStage L k e (R.sched L k i + 1)).cell
          (chosenFillFiller (R.insPair L k (R.sched L k i) (R.insStage L k (R.sched L k i)))
            (Sum.inr ⟨i, rfl⟩)).cell) :=
  Filler.cast_cellT (R.insConeStage_step L k e (R.sched L k i))
    (Filler.mapAlong (R.insConeStage L k e (R.sched L k i + 1)) (R.insStep L k (R.sched L k i))
      (chosenFillFiller (R.insPair L k (R.sched L k i) (R.insStage L k (R.sched L k i)))
        (Sum.inr ⟨i, rfl⟩)))

/-- The equation of morphisms used in Step 2 of the proof of blueprint lem:insert-colimit: for
`i ∈ I`, `(e_{s_i} ∘ θ_{s_i}) ∘ r_{s_i,s_i} = m ∘ ρ_{s_i}`, where `r_{s_i,s_i}` is the composite
of the steps of `R` from `s_i` to `s_i`, an identity. It has no blueprint node of its own. -/
theorem RelCellular.insDescPath (i : L.Index) :
    GlobularFunctor.comp (GlobularFunctor.comp (R.insConeStage L k e (R.sched L k i))
        (R.insStage L k (R.sched L k i)).θ)
        (chainH R.tower.chain (Nat.le_of_eq (rfl : R.sched L k i = R.sched L k i)))
      = GlobularFunctor.comp (R.insDescOld L k e) (R.cocone.leg (R.sched L k i)) :=
  (congrArg (fun t => GlobularFunctor.comp t
      (chainH R.tower.chain (Nat.le_of_eq (rfl : R.sched L k i = R.sched L k i))))
      (R.insDescOld_leg L k e (R.sched L k i)).symm).trans
    (congrArg (fun t => GlobularFunctor.comp (R.insDescOld L k e) t)
      (R.cocone.leg_chainUp (Nat.le_of_eq (rfl : R.sched L k i = R.sched L k i))))

/-- Step 2 of the proof of blueprint lem:insert-colimit: the family of fillers for `L` along `m`.
At `i ∈ I`, the filler `e_{s_i+1}(χ_{s_i,i})` of the image pair `m(q_i)`, read along
`RelCellular.insDescPath` and along `ρ_{s_i}(q'_i) = q_i`. It has no blueprint node of its own. -/
noncomputable def RelCellular.insDescFillers (i : L.Index) :
    Filler W (ParallelPair.map (R.insDescOld L k e) (L.pair i)) :=
  Filler.castPair (R.schedPair_spec L k i) (Filler.ofComp (Filler.cast (R.insDescPath L k e i)
    (Filler.toComp (Filler.toComp (R.insDescRaw L k e i)))))

/-- For `i ∈ I`, the packaged cell of the filler `RelCellular.insDescFillers` at `i` is that of
`e_{s_i+1}(χ_{s_i,i})` (rem:packaged-cells). It has no blueprint node of its own; it is used in
the proof of lem:insert-colimit. -/
theorem RelCellular.insDescFillers_cellT (i : L.Index) :
    W.cellT (R.insDescFillers L k e i).cell
      = W.cellT ((R.insConeStage L k e (R.sched L k i + 1)).cell
          (chosenFillFiller (R.insPair L k (R.sched L k i) (R.insStage L k (R.sched L k i)))
            (Sum.inr ⟨i, rfl⟩)).cell) :=
  Eq.trans (Filler.castPair_cellT (R.schedPair_spec L k i) _) (Eq.trans
    (Filler.cast_cellT (R.insDescPath L k e i)
      (Filler.toComp (Filler.toComp (R.insDescRaw L k e i))))
    (R.insDescRaw_cellT L k e i))

/-- The adjoined filler of a scheduled index does not depend on the proof of its stage. For
`i ∈ I`, a natural number `n` and a proof `hi` of `s_i = n`, the packaged cell of the image under
`e_{n+1}` of the filler adjoined at step `n` for the index `(i, hi)` is that of
`e_{s_i+1}(χ_{s_i,i})`. It has no blueprint node of its own; it is used in the proof of
lem:insert-colimit. -/
theorem RelCellular.insSched_cellT (i : L.Index) :
    ∀ (n : Nat) (hi : R.sched L k i = n),
      W.cellT ((R.insConeStage L k e (n + 1)).cell
          (chosenFillFiller (R.insPair L k n (R.insStage L k n)) (Sum.inr ⟨i, hi⟩)).cell)
        = W.cellT ((R.insConeStage L k e (R.sched L k i + 1)).cell
          (chosenFillFiller (R.insPair L k (R.sched L k i) (R.insStage L k (R.sched L k i)))
            (Sum.inr ⟨i, rfl⟩)).cell) := by
  intro n hi
  subst hi
  rfl

end Insert

end HomotopyHypothesis.Globular
