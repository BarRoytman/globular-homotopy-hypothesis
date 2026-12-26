import HomotopyHypothesis.Composites.InsertDesc

/-!
# Inserting a filling step: the legs form a colimit cocone, and the insertion theorem

This file formalizes lem:insert-colimit, def:insertion-presentation and thm:insert-filling of the
section "Inserting a filling step" (`sec:insertion`, chapter/composites/insertion.tex) of the
blueprint chapter "Composites of relative cellular morphisms".

The notation is that of Composites/Insert.lean, and now `J : X → X'` adjoins exactly the fillers
of the filler data `L = (I, q, ψ)` (the hypothesis `hJ`). The legs `ρ'_n` of the insertion form a
colimit cocone in the category of globular extensions (`RelCellular.insCocone_isColimit`,
lem:insert-colimit). For a cocone `e` under the chain of the tower `R'`, with legs
`e_n : R'_n → W`, let `m : X → W` be the morphism of Step 1, with `m ∘ ρ_n = e_n ∘ θ_n`
(Composites/InsertDesc.lean). Step 3: a morphism `u : X' → W` that extends `m` along `J`,
carrying each `ψ_i` to `e_{s_i+1}(χ_{s_i,i})` (`RelCellular.insDesc`), has `u ∘ ρ'_n = e_n` for
every `n` (`RelCellular.insDesc_leg`): at `0` because `u ∘ J ∘ h = m ∘ ρ_0 = e_0 ∘ θ_0`, and at
`n + 1` because both sides extend `e_n` along `r'_n` with the same fillers. Step 4: if also
`u' ∘ ρ'_n = e_n` for every `n`, then `u' ∘ J = m` by the
colimit property of the legs `ρ_n` and lem:insert-legs, and `u'` carries the `ψ_i` to the same
fillers, so `u' = u` by the uniqueness in the universal property of `J`.

So the insertion is a presentation of `J ∘ h` (`RelCellular.insert`, def:insertion-presentation),
and the insertion theorem follows (`RelCellular.exists_insert`, thm:insert-filling): let `R` be a
presentation of a morphism `h : A → X` (stages `R_n`, steps `r_n`, legs `ρ_n`), let `J : X → X'`
adjoin exactly the fillers of filler data `L`, and let `k` be a natural number; then there are a
presentation `R'` of `J ∘ h` (stages `R'_n`, steps `r'_n`, legs `ρ'_n`) and morphisms
`θ_n : R_n → R'_n` with `θ_{n+1} ∘ r_n = r'_n ∘ θ_n` and `ρ'_n ∘ θ_n = J ∘ ρ_n` for every `n`, and
`θ_n` an isomorphism of the category of globular extensions for every `n ≤ k`.

## Background

Recall from Prerequisites/Chain.lean that a cocone `ρ'` over a chain is a colimit cocone
(`ChainFrom.CoconeAt.IsColimit`, def:chain-colimit) when every cocone `e` with vertex `W` has
exactly one morphism `u` out of its vertex with `u ∘ ρ'_n = e_n` for every `n`; the mediating
morphisms out of a colimit are determined by their composites with the legs
(`ChainFrom.CoconeAt.IsColimit.hom_ext`). The packaged cells, the moves of fillers and the
extension condition with packaged cells are recalled in Composites/InsertLegs.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Insert

variable {A X X' : GlobularExtension} {h : GlobularFunctor A X} (R : RelCellular h)
  {J : GlobularFunctor X X'} (L : FillerData J) (k : Nat)

variable {W : GlobularExtension} (e : (R.insTower L k).chain.CoconeAt (C := extCat) W)

variable (hJ : IsFillingBy L)

/-- Step 3 of the proof of blueprint lem:insert-colimit, the morphism out of `X'`. For a cocone
`e` under the chain of the tower `R'` with vertex `W`, and `J` adjoining exactly the fillers of `L`,
a morphism `u : X' → W` that extends `m : X → W` along `J`, carrying each `ψ_i` to
`e_{s_i+1}(χ_{s_i,i})` (def:extends), chosen; it exists by condition (i) of def:is-filling-by for
`J`. It has no blueprint node of its own. -/
noncomputable def RelCellular.insDesc : GlobularFunctor X' W :=
  Classical.choose ((hJ W (R.insDescOld L k e) (R.insDescFillers L k e)).left)

/-- The defining property of `u` in Step 3 of the proof of blueprint lem:insert-colimit: `u`
extends `m` along `J`, carrying `ψ` to the fillers `RelCellular.insDescFillers` (def:extends). It
has no blueprint node of its own. -/
theorem RelCellular.insDesc_extends :
    Extends L (R.insDescFillers L k e) (R.insDesc L k e hJ) :=
  Classical.choose_spec ((hJ W (R.insDescOld L k e) (R.insDescFillers L k e)).left)

/-- Step 3 of the proof of blueprint lem:insert-colimit, the equation: `u ∘ ρ'_n = e_n` for every
`n`, read at the stage data, by induction on `n`. At `n + 1`, both sides extend `e_n` along
`r'_n`, carrying each adjoined filler `χ_{n,ι}` to `e_{n+1}(χ_{n,ι})`. It has no blueprint node of
its own. -/
theorem RelCellular.insDesc_leg : ∀ n : Nat,
    GlobularFunctor.comp (R.insDesc L k e hJ) (R.insLegData L k n).1 = R.insConeStage L k e n := by
  obtain ⟨hu1, hu2⟩ := (extends_iff_cellT _ _ _).mp (R.insDesc_extends L k e hJ)
  intro n
  induction n with
  | zero =>
    show GlobularFunctor.comp (GlobularFunctor.comp (R.insDesc L k e hJ) J) h = e.leg 0
    refine Eq.trans (congrArg (fun t => GlobularFunctor.comp t h) hu1) ?_
    refine Eq.trans (congrArg (fun t => GlobularFunctor.comp (R.insDescOld L k e) t)
      R.leg_zero.symm) ?_
    exact R.insDescOld_leg L k e 0
  | succ n ih =>
    let ff := fun i => Filler.cast (R.insConeStage_step L k e n)
      (imageFillers (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
        FillerData (R.insStep L k n)) (R.insConeStage L k e (n + 1)) i)
    have ha := extends_of_eq (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
        FillerData (R.insStep L k n)) (R.insConeStage L k e (n + 1)) (R.insConeStage_step L k e n)
    obtain ⟨hU1, hU2⟩ := (extends_iff_cellT _ _ _).mp (R.insLegNext_extends L k n
      (R.insLegData L k n).1 (R.insLegData L k n).2)
    obtain ⟨_, hθ2⟩ := (extends_iff_cellT _ _ _).mp (R.insNext_extends L k n (R.insStage L k n))
    have hb : Extends (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
        FillerData (R.insStep L k n)) ff
        (GlobularFunctor.comp (R.insDesc L k e hJ) (R.insLegData L k (n + 1)).1) := by
      refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun i => ?_⟩
      · exact Eq.trans (congrArg (fun t => GlobularFunctor.comp (R.insDesc L k e hJ) t) hU1) ih
      · refine Eq.trans (GlobularFunctor.cellT_comp _ _ _) ?_
        refine Eq.trans ((R.insDesc L k e hJ).cellT_congr (hU2 i)) ?_
        refine Eq.trans ?_ (Filler.cast_cellT (R.insConeStage_step L k e n)
          (imageFillers (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
            FillerData (R.insStep L k n)) (R.insConeStage L k e (n + 1)) i)).symm
        match i with
        | Sum.inl j =>
          refine Eq.trans ((R.insDesc L k e hJ).cellT_congr (R.insNewFillers_inl L k n _ _ j)) ?_
          refine Eq.trans (GlobularFunctor.cellT_comp _ _ _).symm ?_
          refine Eq.trans (GlobularFunctor.cellT_eq_of_eq
            (congrArg (fun t => GlobularFunctor.comp t (R.cocone.leg (n + 1))) hu1) _) ?_
          refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (R.insDescOld_leg L k e (n + 1)) _) ?_
          refine Eq.trans (GlobularFunctor.cellT_comp _ _ _) ?_
          exact (R.insConeStage L k e (n + 1)).cellT_congr (hθ2 j)
        | Sum.inr i =>
          refine Eq.trans ((R.insDesc L k e hJ).cellT_congr (R.insNewFillers_inr L k n
            (R.insLegData L k n).1 (R.insLegData L k n).2 i)) ?_
          refine Eq.trans (hu2 i.1) ?_
          refine Eq.trans (R.insDescFillers_cellT L k e i.1) ?_
          exact (R.insSched_cellT L k e i.1 n i.2).symm
    exact (R.insStep_isFillingBy L k n W _ ff).right _ _ hb ha

include hJ in
/-- The legs of the insertion form a colimit cocone (blueprint lem:insert-colimit). For a
presentation `R` of a morphism `h : A → X` of globular extensions, a morphism `J : X → X'` that
adjoins exactly the fillers of filler data `L` over `J`, and a natural number `k`, the cocone `ρ'`
of the legs of the insertion of `L` into `R` above `k` is a colimit cocone in the category of
globular extensions under the chain of its tower (def:chain-colimit). -/
theorem RelCellular.insCocone_isColimit : (R.insCocone L k).IsColimit := by
  intro W e
  refine ⟨R.insDesc L k e hJ, fun n => ?_, fun u'' hu'' => ?_⟩
  · match n with
    | 0 => exact R.insDesc_leg L k e hJ 0
    | m + 1 => exact R.insDesc_leg L k e hJ (m + 1)
  · -- Step 4 (uniqueness): for `u'` with `u' ∘ ρ'_n = e_n`, first `u' ∘ J = m`, by
    -- lem:insert-legs and lem:chain-colimit-hom-ext; then `u'` extends `m` along `J` with the
    -- same fillers as `u`, so `u' = u`.
    have hJu : GlobularFunctor.comp u'' J = R.insDescOld L k e := by
      refine ChainFrom.CoconeAt.IsColimit.hom_ext R.isColimit _ _ (fun n => ?_)
      refine Eq.trans ?_ (R.isColimit.desc_leg (R.insOldCocone L k e) n).symm
      show GlobularFunctor.comp u'' (GlobularFunctor.comp J (R.cocone.leg n))
        = GlobularFunctor.comp (e.leg n) (R.insTheta L k n)
      refine Eq.trans (congrArg (fun t => GlobularFunctor.comp u'' t)
        (R.insLeg_theta L k n).symm) ?_
      exact congrArg (fun t => GlobularFunctor.comp t (R.insTheta L k n)) (hu'' n)
    have hext : Extends L (R.insDescFillers L k e) u'' := by
      refine (extends_iff_cellT _ _ _).mpr ⟨hJu, fun i => ?_⟩
      let s := R.sched L k i
      obtain ⟨_, hU2⟩ := (extends_iff_cellT _ _ _).mp (R.insLegNext_extends L k s
        (R.insLegData L k s).1 (R.insLegData L k s).2)
      have hinr : X'.cellT (R.insNewFillers L k s (R.insLegData L k s).1 (R.insLegData L k s).2
          (Sum.inr ⟨i, rfl⟩)).cell = X'.cellT (L.filler i).cell :=
        R.insNewFillers_inr L k s (R.insLegData L k s).1 (R.insLegData L k s).2 ⟨i, rfl⟩
      refine Eq.trans (u''.cellT_congr hinr.symm) ?_
      refine Eq.trans (u''.cellT_congr (hU2 (Sum.inr ⟨i, rfl⟩)).symm) ?_
      refine Eq.trans (GlobularFunctor.cellT_comp _ _ _).symm ?_
      refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (hu'' (s + 1)) _) ?_
      exact (R.insDescFillers_cellT L k e i).symm
    exact (hJ W _ _).right _ _ hext (R.insDesc_extends L k e hJ)

/-- The insertion as a presentation (blueprint def:insertion-presentation). For a presentation `R`
of a morphism `h : A → X` of globular extensions, a morphism `J : X → X'` that adjoins exactly the
fillers of filler data `L` over `J`, and a natural number `k`, the presentation `(R', ρ')` of
`J ∘ h` formed by the tower of the insertion of `L` into `R` above `k` and the cocone of its legs;
its leg at `0` is `J ∘ h` by definition, and `ρ'` is a colimit cocone by lem:insert-colimit. -/
noncomputable def RelCellular.insert : RelCellular (GlobularFunctor.comp J h) where
  tower := R.insTower L k
  cocone := R.insCocone L k
  leg_zero := rfl
  isColimit := R.insCocone_isColimit L k hJ

include hJ in
/-- Inserting a filling step above a threshold (blueprint thm:insert-filling). Let `R` be a
presentation of a morphism `h : A → X` of globular extensions, with stages `R_n`, steps `r_n` and
legs `ρ_n`; let `J : X → X'` be a morphism adjoining exactly the fillers of filler data `L` over
`J`; and let `k` be a natural number. Then there are a presentation `R'` of `J ∘ h`, with stages
`R'_n`, steps `r'_n` and legs `ρ'_n`, and morphisms `θ_n : R_n → R'_n` such that
`θ_{n+1} ∘ r_n = r'_n ∘ θ_n` for every `n`, `ρ'_n ∘ θ_n = J ∘ ρ_n` for every `n`, and `θ_n` is an
isomorphism of the category of globular extensions for every `n ≤ k`. The proof takes for `R'`
the insertion of `L` into `R` above `k`; the three properties are lem:insert-comparison,
lem:insert-legs and lem:insert-iso. -/
theorem RelCellular.exists_insert :
    ∃ (R' : RelCellular (GlobularFunctor.comp J h))
      (θ : (n : Nat) → GlobularFunctor (R.tower.chain.obj n) (R'.tower.chain.obj n)),
      (∀ n, GlobularFunctor.comp (θ (n + 1)) (R.tower.chain.step n)
        = GlobularFunctor.comp (R'.tower.chain.step n) (θ n)) ∧
      (∀ n, GlobularFunctor.comp (R'.cocone.leg n) (θ n)
        = GlobularFunctor.comp J (R.cocone.leg n)) ∧
      (∀ n, n ≤ k → ∃ e : Iso (C := extCat) (R.tower.chain.obj n) (R'.tower.chain.obj n),
        e.hom = θ n) :=
  ⟨R.insert L k hJ, R.insTheta L k, R.insTheta_step L k, R.insLeg_theta L k, R.insTheta_iso L k⟩

end Insert

end HomotopyHypothesis.Globular
