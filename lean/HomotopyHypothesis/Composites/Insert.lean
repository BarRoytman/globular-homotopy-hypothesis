import HomotopyHypothesis.Composites.UnionPairs
import HomotopyHypothesis.Cellular.ChosenFilling
import HomotopyHypothesis.Cellular.FillingIso

/-!
# Inserting a filling step above a threshold: the schedule, the stages, the tower

This file formalizes def:insertion-schedule, def:insertion-pairs, def:insertion-next-stage,
def:insertion-stages, def:insertion and lem:insert-comparison of the section "Inserting a filling
step" (`sec:insertion`, chapter/composites/insertion.tex) of the blueprint chapter "Composites of
relative cellular morphisms".

Let `R` be a presentation of a morphism `h : A → X` of globular extensions, with stages `R_n`, steps
`r_n : R_n → R_{n+1}` adjoining exactly the fillers of filler data `K_n = (I_n, p_n, φ_n)`, and legs
`ρ_n : R_n → X`. Let `J : X → X'` be a morphism of globular extensions, `L = (I, q, ψ)` filler data
over `J`, and `k` a natural number, the threshold. The insertion builds a presentation of `J ∘ h`
whose tower adjoins, at step `n`, fillers for the images of the pairs of `K_n` and for the pairs
`q_i` scheduled at `n`; no pair is scheduled below `k`.

The schedule. By lem:union-stage-pair every `q_i` is the image pair `ρ_{s_i}(q'_i)` of a pair `q'_i`
of a stage `R_{s_i}` with `s_i ≥ k`; such `s_i` and `q'_i` are chosen (`RelCellular.sched`,
`RelCellular.schedPair`).

The stages. Put `R'_0 = A` and `θ_0 = id_A`. Given a stage datum at `n`, a globular extension `R'_n`
with a morphism `θ_n : R_n → R'_n` (`InsStage`), let `R'_{n+1}` be the chosen filling extension of
`R'_n` for the family `p'_n` of the pairs `θ_n(p_{n,j})`, `j ∈ I_n`, and `θ_n(q'_i)`, `s_i = n`
(`RelCellular.insPair`, `RelCellular.insNext`), with its morphism `r'_n : R'_n → R'_{n+1}`
(`RelCellular.insStep`); and let `θ_{n+1} : R_{n+1} → R'_{n+1}` be a chosen morphism that extends
`r'_n ∘ θ_n` along `r_n`, carrying the fillers of `K_n` to the adjoined fillers of the pairs
`θ_n(p_{n,j})`, which exists by the universal property of `r_n`. Then `θ_{n+1} ∘ r_n = r'_n ∘ θ_n`
(`RelCellular.insTheta_step`, lem:insert-comparison), and the `r'_n` form a cellular tower from `A`
(`RelCellular.insTower`).

The filling extensions are the chosen filling extensions of Cellular/ChosenFilling.lean
(`chosenFillExt`, `chosenFillGlobular`, `chosenFillFiller`, with the universal property
`isFillingBy_chosenFillGlobular`, def:chosen-filling), choices from the theorem that filling
extensions exist (`exists_filling`, thm:filling-exists). Nothing about the construction that proves
that theorem is used. The legs of the new tower and their equation are in
Composites/InsertLegs.lean, the isomorphisms below the threshold in Composites/InsertIso.lean, and
the colimit property in Composites/InsertDesc.lean and Composites/InsertColimit.lean.

The stage data `(R'_n, θ_n)` are built by recursion (`RelCellular.insStage`), and the tower and
the comparisons are then read off at `0` and at `n + 1` separately, so that the stages of the tower
and the targets of the comparisons agree with the recursion by definition
(rem:insertion-encoding).

## Background

Recall from Cellular/Tower.lean that a cellular tower `t : CellularTower A` (def:cellular-tower) has
a chain `t.chain` of globular extensions from `A`, filler data `t.fillers n` over its `n`-th step
(def:filler-data) and the property `t.free n` that the step adjoins exactly these fillers
(def:is-filling-by), and that a presentation `R : RelCellular h` (def:rel-cellular) has a tower
`R.tower` and a colimit cocone `R.cocone` with `R.cocone.leg 0 = h`. Recall from
Cellular/Filling.lean that filler data `K = (I, p, φ)` over a morphism `F` consist of pairs `p_i`
of its source and fillers `φ_i` of their images, that a family of fillers for `K` along `G`
(`FillerFamily K G`, def:filler-family) is a filler of `G(p_i)` for every `i`, and that
`Extends K k U` says that `U` extends `G` along `F` carrying `φ` to `k` (def:extends). The
filler `Filler.toComp φ` is a filler of an iterated image `A(B(p))` read as a filler of the image of
`p` under `A ∘ B`, with the same cell (rem:filler-moves, Globular/FillerCast.lean); `chainH c h`
is the composite of the steps of `c` from `s` to `n`, for `h : s ≤ n` (def:tower-composite).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- A stage datum at `n` (blueprint def:insertion-pairs (1)). For a chain `c` of globular
extensions from `A` and a natural number `n`, a pair `(D, θ)` of a globular extension `D` and a
morphism `θ : c_n → D` from the stage `n` of `c`. -/
structure InsStage {A : GlobularExtension} (c : ChainFrom extCat A) (n : Nat) : Type 1 where
  D : GlobularExtension
  θ : GlobularFunctor (c.obj n) D

section Insert

variable {A X X' : GlobularExtension} {h : GlobularFunctor A X} (R : RelCellular h)
  {J : GlobularFunctor X X'} (L : FillerData J) (k : Nat)

/-! ### The schedule -/

/-- Every pair of `L` comes from a stage at or above the threshold: lem:union-stage-pair, as used
in the proof of blueprint def:insertion-schedule. For a presentation `R` of `h : A → X` with
stages `R_ℓ` and legs `ρ_ℓ`, filler data `L = (I, q, ψ)` over `J : X → X'`, a natural number `k`
and `i ∈ I`, there are a natural number `ℓ ≥ k` and a parallel pair `q'` of `R_ℓ` with
`ρ_ℓ(q') = q_i`. It has no blueprint node of its own. -/
theorem RelCellular.sched_exists (i : L.Index) :
    ∃ ℓ : Nat, k ≤ ℓ ∧ ∃ q : ParallelPair (R.tower.chain.obj ℓ),
      ParallelPair.map (R.cocone.leg ℓ) q = L.pair i :=
  R.exists_stage_pair k (L.pair i)

/-- The stage of an index in the schedule (blueprint def:insertion-schedule). For a presentation
`R` of `h : A → X`, filler data `L = (I, q, ψ)` over `J : X → X'`, a threshold `k` and `i ∈ I`,
the chosen stage `s_i ≥ k` at which a filler of the pair `q_i` is adjoined. -/
noncomputable def RelCellular.sched (i : L.Index) : Nat :=
  Classical.choose (R.sched_exists L k i)

/-- The scheduled stages are at or above the threshold (blueprint def:insertion-schedule):
`k ≤ s_i` for every `i ∈ I`. -/
theorem RelCellular.sched_ge (i : L.Index) : k ≤ R.sched L k i :=
  (Classical.choose_spec (R.sched_exists L k i)).left

/-- The scheduled pair (blueprint def:insertion-schedule). For `i ∈ I`, the chosen parallel pair
`q'_i` of the stage `R_{s_i}` with `ρ_{s_i}(q'_i) = q_i`. -/
noncomputable def RelCellular.schedPair (i : L.Index) :
    ParallelPair (R.tower.chain.obj (R.sched L k i)) :=
  Classical.choose (Classical.choose_spec (R.sched_exists L k i)).right

/-- The scheduled pair lies over the pair of `L` (blueprint def:insertion-schedule): for `i ∈ I`,
`ρ_{s_i}(q'_i) = q_i`. -/
theorem RelCellular.schedPair_spec (i : L.Index) :
    ParallelPair.map (R.cocone.leg (R.sched L k i)) (R.schedPair L k i) = L.pair i :=
  Classical.choose_spec (Classical.choose_spec (R.sched_exists L k i)).right

/-! ### The stages -/

/-- The indices adjoined at step `n` (blueprint def:insertion-pairs (2)): the set `I'_n`, the
disjoint union of the index set `I_n` of the filler data `K_n` of the step `r_n` of `R` and of the
set of the `i ∈ I` with `s_i = n`. -/
noncomputable def RelCellular.insIndex (n : Nat) : Type :=
  Sum (R.tower.fillers n).Index {i : L.Index // R.sched L k i = n}

/-- The pairs adjoined at step `n` (blueprint def:insertion-pairs (3)). For a stage datum
`S = (D, θ)` at `n`, the family `p'_S` of parallel pairs of `D` indexed by `I'_n`: the pair
`θ(p_{n,j})` at `j ∈ I_n`, and the pair `θ(q'_i)` at `i ∈ I` with `s_i = n`. The pair `q'_i` of
`R_{s_i}` is read in `R_n` through the composite `r_{s_i,n}` of the steps from `s_i` to `n`, which
is the identity since `s_i = n`. -/
noncomputable def RelCellular.insPair (n : Nat) (S : InsStage R.tower.chain n) :
    R.insIndex L k n → ParallelPair S.D
  | Sum.inl j => ParallelPair.map S.θ ((R.tower.fillers n).pair j)
  | Sum.inr i => ParallelPair.map S.θ
      (ParallelPair.map (chainH R.tower.chain (Nat.le_of_eq i.2)) (R.schedPair L k i.1))

/-- The fillers of the old pairs in the next stage (blueprint def:insertion-next-stage (1)). For a
natural number `n` and a stage datum `S = (D, θ)` at `n`, let `p' = p'_S` be the family of the
pairs adjoined at step `n` (`RelCellular.insPair`) and `ι_{p'} : D → D_{p'}`, `χ_{p'}` its chosen
filling extension. The family of fillers for `K_n` along `ι_{p'} ∘ θ` given at `j ∈ I_n` by the
filler `χ_{p',j}` of `θ(p_{n,j})`, read as a filler of the image of `p_{n,j}` under `ι_{p'} ∘ θ`
(def:filler-composite-image). -/
noncomputable def RelCellular.insOldFillers (n : Nat) (S : InsStage R.tower.chain n) :
    FillerFamily (R.tower.fillers n)
      (GlobularFunctor.comp (chosenFillGlobular (R.insPair L k n S)) S.θ) :=
  fun j => Filler.toComp (chosenFillFiller (R.insPair L k n S) (Sum.inl j))

/-- The next comparison exists (proof of blueprint def:insertion-next-stage (2)). For a natural
number `n` and a stage datum `S = (D, θ)` at `n`, with `ι_{p'} : D → D_{p'}` the chosen filling
morphism of the pairs adjoined at step `n`, there is a morphism `U : R_{n+1} → D_{p'}` that
extends `ι_{p'} ∘ θ` along `r_n`, carrying `φ_n` to the fillers of `RelCellular.insOldFillers`
(def:extends), by condition (i) of def:is-filling-by for `r_n`. -/
theorem RelCellular.insTheta_exists (n : Nat) (S : InsStage R.tower.chain n) :
    ∃ U : GlobularFunctor (R.tower.chain.obj (n + 1)) (chosenFillExt (R.insPair L k n S)),
      Extends (R.tower.fillers n) (R.insOldFillers L k n S) U :=
  (R.tower.free n _ _ (R.insOldFillers L k n S)).left

/-- The next stage datum (blueprint def:insertion-next-stage (2)). For a natural number `n` and a
stage datum `S = (D, θ)` at `n`, the stage datum `(D_{p'}, θ_+)` at `n + 1`, where
`ι_{p'} : D → D_{p'}` is the chosen filling extension of the pairs `p' = p'_S` adjoined at step
`n`, and `θ_+ : R_{n+1} → D_{p'}` is a morphism that extends `ι_{p'} ∘ θ` along `r_n`, carrying
`φ_n` to the fillers of `RelCellular.insOldFillers`, chosen (`RelCellular.insTheta_exists`). -/
noncomputable def RelCellular.insNext (n : Nat) (S : InsStage R.tower.chain n) :
    InsStage R.tower.chain (n + 1) where
  D := chosenFillExt (R.insPair L k n S)
  θ := Classical.choose (R.insTheta_exists L k n S)

/-- The defining property of the next stage datum (blueprint def:insertion-next-stage (2)): for a
stage datum `S = (D, θ)` at `n`, the morphism `θ_+` of the next stage datum extends `ι_{p'} ∘ θ`
along `r_n`, carrying `φ_n` to the fillers of `RelCellular.insOldFillers` (def:extends). -/
theorem RelCellular.insNext_extends (n : Nat) (S : InsStage R.tower.chain n) :
    Extends (R.tower.fillers n) (R.insOldFillers L k n S) (R.insNext L k n S).θ :=
  Classical.choose_spec (R.insTheta_exists L k n S)

/-- The stage data of the insertion (blueprint def:insertion-stages (1)), by recursion on `n`:
`(R'_0, θ_0) = (A, id_A)`, and `(R'_{n+1}, θ_{n+1})` is the next stage datum after
`(R'_n, θ_n)` (`RelCellular.insNext`). -/
noncomputable def RelCellular.insStage (n : Nat) : InsStage R.tower.chain n :=
  Nat.rec (motive := fun n => InsStage R.tower.chain n) ⟨A, GlobularFunctor.id A⟩
    (fun m S => R.insNext L k m S) n

/-- The steps of the insertion (blueprint def:insertion-stages (2)): the chosen filling morphism
`r'_n = ι_{p'_n} : R'_n → R'_{n+1}` of the family `p'_n` of the pairs adjoined at step `n`. -/
noncomputable def RelCellular.insStep (n : Nat) :
    GlobularFunctor (R.insStage L k n).D (R.insStage L k (n + 1)).D :=
  chosenFillGlobular (R.insPair L k n (R.insStage L k n))

/-- The steps of the insertion adjoin exactly the chosen fillers (blueprint
def:insertion-stages (2)): `r'_n` adjoins exactly the fillers of `K'_n = (I'_n, p'_n, χ_n)`
(def:is-filling-by, def:chosen-filling). -/
theorem RelCellular.insStep_isFillingBy (n : Nat) :
    IsFillingBy (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
      FillerData (R.insStep L k n)) :=
  isFillingBy_chosenFillGlobular _

/-- The comparisons commute with the steps, read at the stage data: lem:insert-comparison before
the tower is assembled. `θ_{n+1} ∘ r_n = r'_n ∘ θ_n` for every `n`, where `θ_n` is the morphism of
the stage datum at `n`; this is condition (i) of def:extends for `θ_{n+1}`. It has no blueprint
node of its own. -/
theorem RelCellular.insTheta_step' (n : Nat) :
    GlobularFunctor.comp (R.insStage L k (n + 1)).θ (R.tower.chain.step n)
      = GlobularFunctor.comp (R.insStep L k n) (R.insStage L k n).θ :=
  Exists.elim (R.insNext_extends L k n (R.insStage L k n)) (fun hU _ => GlobularFunctor.ext hU)

/-- The tower of the insertion (blueprint def:insertion (1)): the cellular tower `R'` from `A`
with chain `A = R'_0 → R'_1 → ⋯`, steps `r'_n` and filler data `K'_n`. Its stages, steps and
filler data are read off the stage data at `0` and at `n + 1` separately
(rem:insertion-encoding). -/
noncomputable def RelCellular.insTower : CellularTower A where
  chain :=
    { next := fun n => (R.insStage L k (n + 1)).D
      step := fun n => match n with
        | 0 => R.insStep L k 0
        | m + 1 => R.insStep L k (m + 1) }
  fillers n := match n with
    | 0 => ⟨_, _, chosenFillFiller (R.insPair L k 0 (R.insStage L k 0))⟩
    | m + 1 => ⟨_, _, chosenFillFiller (R.insPair L k (m + 1) (R.insStage L k (m + 1)))⟩
  free n := match n with
    | 0 => R.insStep_isFillingBy L k 0
    | m + 1 => R.insStep_isFillingBy L k (m + 1)

/-- The comparisons of the insertion (blueprint def:insertion (2)): `θ_n : R_n → R'_n`, from the
stage `n` of `R` to the stage `n` of the tower `R'`; `θ_0` is the identity of `A`. -/
noncomputable def RelCellular.insTheta (n : Nat) :
    GlobularFunctor (R.tower.chain.obj n) ((R.insTower L k).chain.obj n) :=
  match n with
  | 0 => GlobularFunctor.id A
  | m + 1 => (R.insStage L k (m + 1)).θ

/-- The comparisons commute with the steps (blueprint lem:insert-comparison). For a presentation
`R` of `h : A → X` with steps `r_n`, filler data `L` over `J : X → X'` and a natural number `k`,
the comparisons `θ_n` of the insertion of `L` into `R` above `k` and the steps `r'_n` of its tower
satisfy `θ_{n+1} ∘ r_n = r'_n ∘ θ_n` for every natural number `n`. -/
theorem RelCellular.insTheta_step (n : Nat) :
    GlobularFunctor.comp (R.insTheta L k (n + 1)) (R.tower.chain.step n)
      = GlobularFunctor.comp ((R.insTower L k).chain.step n) (R.insTheta L k n) :=
  match n with
  | 0 => R.insTheta_step' L k 0
  | m + 1 => R.insTheta_step' L k (m + 1)

end Insert

end HomotopyHypothesis.Globular
