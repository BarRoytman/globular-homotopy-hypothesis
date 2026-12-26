import HomotopyHypothesis.Transfinite.ExtRoundsLaws
import HomotopyHypothesis.Prerequisites.ChainOfSteps
import HomotopyHypothesis.Composites.UnionPairs

/-!
# The colimit property of the rounds of a presentation of a morphism of globular extensions

Let `I` be a well-ordered set, `F : C → D` a morphism of globular extensions and `P` a
presentation of length `I` of `F` as a relative cellular morphism, with the rounds `S_n` of
`Transfinite/ExtRoundsLaws.lean`. At a level `u`, the round `S_n` has the globular extension
`B^u_n` (`rB`), the transitions `t^{u,u'}_n` (`rt`) and the morphism `π^u_n : B^u_n → E_u`
(`rπ`); its step `b^u_n : B^u_n → B^u_{n+1}` (`rι`) adjoins exactly fillers `φ^u_{n,g}` of the
pairs `t^{src(g),u}_n(q_{n,g})`, `g ∈ N_u(S_n)`.

This file proves the first part of the subsection "The colimit property of the rounds" of the
blueprint section "The rounds" (`sec:transfinite-rounds`): the definition `def:rounds-ext-colimit`
(`LevelColimit`), the lemmas `lem:rounds-ext-nu` (`exists_nu`), `lem:rounds-ext-agree`
(`eq_of_cells`), `lem:rounds-ext-filler-nu` (`cell_eq_of_nu`) and `lem:rounds-ext-colimit-base`
(`levelColimit_base`), the definition `def:rounds-ext-presentation` (`levelChain`, `levelPairs`,
`levelFillers`, `levelTower`, `levelCocone`, `levelPresentation`) and the lemma
`lem:rounds-ext-new-of-colimit` (`exists_new_of_colimit`). It also gives the notation `rB`, `rι`,
`rπ`, `rt` of `def:rounds-ext-next`, part (2).

The rounds have the colimit property at `u` when the `π^u_n` are a colimit cocone of the chain of
the `B^u_n` and the `b^u_n`. `Transfinite/ExtStage.lean` proves it at every stage, by well-founded
induction on the stages, and at the top, with the three lemmas `exists_nu`, `eq_of_cells` and
`cell_eq_of_nu` of this file. At the base the colimit property holds directly
(`levelColimit_base`): no generator is new at any round at or below the base. Where it holds at
`u`, the rounds at `u` form a presentation of `π^u_0 = F_{*,u}` as a relative cellular morphism
(`levelPresentation`), so every parallel pair of `E_u` comes from a round (`lem:union-stage-pair`);
at the source stage of a generator, this makes the generator new at some round
(`exists_new_of_colimit`).

## Background

Recall from `Prerequisites/ChainSteps.lean` that `IsChainColimit obj step ℓ`
(`def:chain-colimit-unbundled`) says that morphisms `ℓ_n : X_n → B` satisfy
`ℓ_{n+1} ∘ x_n = ℓ_n` and that every family `e_n : X_n → Y` with `e_{n+1} ∘ x_n = e_n` factors
through them by exactly one morphism `B → Y`; `IsChainColimit.desc` gives the factorization
(`lem:chain-colimit-unbundled-desc`). Recall from `Prerequisites/ChainOfSteps.lean` that
`ChainFrom.ofSteps obj step` is the chain starting at `X_0` with stages `X_n` and steps `x_n`, that
`ChainFrom.ofStepsCocone ℓ hℓ` is the cocone of the `ℓ_n` under it (`def:chain-of-steps`), and that
it is a colimit cocone when the `ℓ_n` are (`ChainFrom.ofStepsCocone_isColimit`,
`lem:chain-of-steps`).

Recall from `Cellular/Tower.lean` that a cellular tower from `C` (`CellularTower C`,
`def:cellular-tower`) is a chain of globular extensions starting at `C` (`chain`), filler data
over every step (`fillers`), and the property that every step adjoins exactly their fillers
(`free`); and that a presentation `RelCellular G` of a morphism `G` as a relative cellular morphism
(`def:rel-cellular`) is such a tower with a colimit cocone whose leg at `0` is `G`. Recall from
`Composites/UnionPairs.lean` that, for a presentation of a morphism `G : C → B` with stages `A_ℓ`
and legs `λ_ℓ`, every parallel pair of `B` is `λ_ℓ(q')` for a parallel pair `q'` of some stage
`A_ℓ` (`RelCellular.exists_stage_pair`, `lem:union-stage-pair`). Recall from `Cellular/Lift.lean`
that `imageFillers K U` is the family of the image fillers `U(K.filler j)` (`def:carried-fillers`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section RoundsColimit

variable {C D : GlobularExtension} {F : GlobularFunctor C D} {I : Type} {W : WellOrder I}

/-- The globular extension `B^u_n` of the round `S_n` at a level `u` (`def:rounds-ext-next`, part
(2)). -/
noncomputable abbrev rB (P : TRelCellular W F) (n : Nat) (u : Level I) : GlobularExtension :=
  (rounds P n).B u

/-- The step `b^u_n : B^u_n → B^u_{n+1}` of the round `S_n` at a level `u` (`def:rounds-ext-next`,
part (2)); it adjoins exactly the fillers `φ^u_{n,g}`, `g ∈ N_u(S_n)`. -/
noncomputable abbrev rι (P : TRelCellular W F) (n : Nat) (u : Level I) :
    GlobularFunctor (rB P n u) (rB P (n + 1) u) :=
  (rounds P n).ι u

/-- The morphism `π^u_n : B^u_n → E_u` of the round `S_n` to a level `u` (`def:rounds-ext-next`,
part (2)). -/
noncomputable abbrev rπ (P : TRelCellular W F) (n : Nat) (u : Level I) :
    GlobularFunctor (rB P n u) (levObj P u) :=
  (rounds P n).π u

/-- The transition `t^{u,u'}_n : B^u_n → B^{u'}_n` of the round `S_n`, for levels `u ≤ u'`
(`def:rounds-ext-next`, part (2)). -/
noncomputable abbrev rt (P : TRelCellular W F) (n : Nat) {u u' : Level I}
    (h : Level.le W u u') : GlobularFunctor (rB P n u) (rB P n u') :=
  (rounds P n).t h

/-- The colimit property of the rounds at a level (`def:rounds-ext-colimit`). For a presentation `P`
of length `I` of `F : C → D` and a level `u`, the morphisms `π^u_n : B^u_n → E_u` are a colimit
cocone in the category of globular extensions, with vertex `E_u`, of the chain given by the
stages `B^u_n` and the steps `b^u_n` (`def:chain-colimit-unbundled`). -/
def LevelColimit (P : TRelCellular W F) (u : Level I) : Prop :=
  IsChainColimit (C := extCat) (fun n => rB P n u) (fun n => rι P n u) (fun n => rπ P n u)

variable {P : TRelCellular W F}

/-- A cocone under the rounds factors at the stages below (`lem:rounds-ext-nu`). Let `P` be a
presentation of length `I` of `F : C → D`, `u` a level, `s` a stage with `s ≤ u` at which the
rounds have the colimit property, and `e_n : B^u_n → Y` morphisms with `e_{n+1} ∘ b^u_n = e_n` for
every `n`. Then there is a morphism `ν : E_s → Y` with `ν ∘ π^s_n = e_n ∘ t^{s,u}_n` for every
`n`: the factorization of the morphisms `e_n ∘ t^{s,u}_n`, which are compatible with the steps at
`s` because `t^{s,u}_{n+1} ∘ b^s_n = b^u_n ∘ t^{s,u}_n` (`Round.nextT_ι`). -/
theorem exists_nu (P : TRelCellular W F) {u : Level I} {σ : Option I}
    (hσ : Level.le W (.stage σ) u) (hc : LevelColimit P (.stage σ)) {Y : GlobularExtension}
    (e : (n : Nat) → GlobularFunctor (rB P n u) Y)
    (he : ∀ n : Nat, GlobularFunctor.comp (e (n + 1)) (rι P n u) = e n) :
    ∃ ν : GlobularFunctor (P.tower.chain.obj σ) Y, ∀ n : Nat,
      GlobularFunctor.comp ν (rπ P n (.stage σ)) = GlobularFunctor.comp (e n) (rt P n hσ) := by
  have hcone : ∀ n : Nat,
      GlobularFunctor.comp (GlobularFunctor.comp (e (n + 1)) (rt P (n + 1) hσ))
          (rι P n (.stage σ))
        = GlobularFunctor.comp (e n) (rt P n hσ) := by
    intro n
    show GlobularFunctor.comp (e (n + 1))
        (GlobularFunctor.comp (rt P (n + 1) hσ) (rι P n (.stage σ)))
      = GlobularFunctor.comp (e n) (rt P n hσ)
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (e (n + 1)) T)
      ((rounds P n).nextT_ι hσ)) ?_
    exact congrArg (fun T => GlobularFunctor.comp T (rt P n hσ)) (he n)
  exact hc.desc Y (fun n => GlobularFunctor.comp (e n) (rt P n hσ)) hcone

/-- Agreeing with a cocone at round `0` and on the adjoined fillers (`lem:rounds-ext-agree`). Let
`P` be a presentation of length `I` of `F : C → D`, `u` a level, `e_n : B^u_n → Y` morphisms with
`e_{n+1} ∘ b^u_n = e_n` for every `n`, and `m : E_u → Y` a morphism with `m ∘ π^u_0 = e_0` and
`m(F_{st(g),u}(h_g)) = e_{n+1}(φ^u_{n,g})` for every `n` and every `g ∈ N_u(S_n)`, as packaged
cells. Then `m ∘ π^u_n = e_n` for every `n`. By induction on `n`: `m ∘ π^u_{n+1}` and `e_{n+1}` both
extend `e_n` along `b^u_n` and carry each `φ^u_{n,g}` to `e_{n+1}(φ^u_{n,g})` (the second by
`extends_of_eq`), so they are equal by the uniqueness clause of the filling property of `b^u_n`. -/
theorem eq_of_cells (P : TRelCellular W F) (u : Level I) {Y : GlobularExtension}
    (e : (n : Nat) → GlobularFunctor (rB P n u) Y)
    (he : ∀ n : Nat, GlobularFunctor.comp (e (n + 1)) (rι P n u) = e n)
    (m : GlobularFunctor (levObj P u) Y) (h0 : GlobularFunctor.comp m (rπ P 0 u) = e 0)
    (hcell : ∀ (n : Nat) (g : (rounds P n).Index u),
      Y.cellT (m.cell ((levMap P g.property.2).cell (P.tower.filler g.val.1 g.val.2).cell))
        = Y.cellT ((e (n + 1)).cell ((rounds P n).φ u g).cell)) :
    ∀ n : Nat, GlobularFunctor.comp m (rπ P n u) = e n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hR : Extends ((rounds P n).K u)
        (fun j => Filler.cast (he n) (imageFillers ((rounds P n).K u) (e (n + 1)) j))
        (e (n + 1)) :=
      extends_of_eq ((rounds P n).K u) (e (n + 1)) (he n)
    refine ((rounds P n).isFill u Y (e n) _).right _ _ ?_ hR
    refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun g => ?_⟩
    · show GlobularFunctor.comp m (GlobularFunctor.comp (rπ P (n + 1) u) (rι P n u)) = e n
      exact Eq.trans (congrArg (fun T => GlobularFunctor.comp m T) ((rounds P n).nextPi_ι u)) ih
    · refine Eq.trans (GlobularFunctor.cellT_comp m (rπ P (n + 1) u) ((rounds P n).φ u g).cell) ?_
      refine Eq.trans (m.cellT_congr ((rounds P n).nextPi_φ u g)) ?_
      exact Eq.trans (hcell n g)
        (Filler.cast_cellT (he n) (imageFillers ((rounds P n).K u) (e (n + 1)) g)).symm

/-- The filler of a generator under a factorization at its stage (`lem:rounds-ext-filler-nu`). Let
`P` be a presentation of length `I` of `F : C → D`, `u` a level, `e_k : B^u_k → Y` morphisms,
`n` a natural number, `g ∈ N_u(S_n)`, and `ν : E_{st(g)} → Y` a morphism with
`ν ∘ π^{st(g)}_k = e_k ∘ t^{st(g),u}_k` for every `k`. Then `ν(h_g) = e_{n+1}(φ^u_{n,g})`, as
packaged cells. The filler `φ^{st(g)}_{n,g}`, adjoined for `g` at the level of its own stage, is
carried to `h_g` by `π^{st(g)}_{n+1}` and to `φ^u_{n,g}` by `t^{st(g),u}_{n+1}`. -/
theorem cell_eq_of_nu (P : TRelCellular W F) (u : Level I) {Y : GlobularExtension}
    (e : (n : Nat) → GlobularFunctor (rB P n u) Y) (n : Nat) (g : (rounds P n).Index u)
    (ν : GlobularFunctor (P.tower.chain.obj (some g.val.1)) Y)
    (hν : ∀ k : Nat, GlobularFunctor.comp ν (rπ P k (.stage (some g.val.1)))
      = GlobularFunctor.comp (e k) (rt P k g.property.2)) :
    Y.cellT (ν.cell (P.tower.filler g.val.1 g.val.2).cell)
      = Y.cellT ((e (n + 1)).cell ((rounds P n).φ u g).cell) := by
  let g₀ : (rounds P n).Index (.stage (some g.val.1)) := ⟨g.val, g.property.1, Level.le_refl W _⟩
  -- The filler adjoined for `g` at the level of its own stage is carried to `h_g` by
  -- `π^{st(g)}_{n+1}`.
  have hφ : (P.tower.chain.obj (some g.val.1)).cellT
        ((rπ P (n + 1) (.stage (some g.val.1))).cell ((rounds P n).φ _ g₀).cell)
      = (P.tower.chain.obj (some g.val.1)).cellT (P.tower.filler g.val.1 g.val.2).cell := by
    refine Eq.trans ((rounds P n).nextPi_φ _ g₀) ?_
    refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (levMap_refl P _ g₀.property.2) _) ?_
    exact congrArg (fun c => (P.tower.chain.obj (some g.val.1)).cellT c)
      (GlobularFunctor.id_cell _ (P.tower.filler g.val.1 g.val.2).cell)
  refine Eq.trans (ν.cellT_congr hφ).symm ?_
  refine Eq.trans (GlobularFunctor.cellT_comp ν (rπ P (n + 1) _) ((rounds P n).φ _ g₀).cell).symm ?_
  refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (hν (n + 1)) ((rounds P n).φ _ g₀).cell) ?_
  refine Eq.trans (GlobularFunctor.cellT_comp (e (n + 1)) (rt P (n + 1) g.property.2)
    ((rounds P n).φ _ g₀).cell) ?_
  exact (e (n + 1)).cellT_congr ((rounds P n).nextT_φ g.property.2 g₀)

/-- The image of the filler adjoined for a generator does not depend on the proof that the
generator is new. Let `P` be a presentation of length `I` of `F : C → D`, `u` a level,
`e_k : B^u_k → Y` morphisms, `g` a generator with `st(g) ≤ u`, and `n = n'` natural numbers at
whose rounds `g` is new. Then `e_{n+1}(φ^u_{n,g}) = e_{n'+1}(φ^u_{n',g})` as packaged cells. An
element of `N_u(S_n)` carries the proof that it is new at `S_n`, so the equation `n = n'` must be
substituted before the two fillers can be compared (`rem:rounds-encoding`); on paper they are the
same. It serves the proof of `lem:rounds-ext-colimit-succ` and has no blueprint node of its
own. -/
theorem cell_round_congr (P : TRelCellular W F) (u : Level I) {Y : GlobularExtension}
    (e : (n : Nat) → GlobularFunctor (rB P n u) Y) (g : P.tower.Gen)
    (hgu : Level.le W (.stage (some g.1)) u) :
    ∀ {n n' : Nat}, n = n' → ∀ (hn : (rounds P n).New g) (hn' : (rounds P n').New g),
      Y.cellT ((e (n + 1)).cell ((rounds P n).φ u ⟨g, hn, hgu⟩).cell)
        = Y.cellT ((e (n' + 1)).cell ((rounds P n').φ u ⟨g, hn', hgu⟩).cell) := by
  intro n n' h
  subst h
  intro _ _
  rfl

/-- The colimit property at the base (`lem:rounds-ext-colimit-base`): for a presentation `P` of
length `I` of `F : C → D`, the rounds of `P` have the colimit property at the base `*`. No
generator `g` satisfies `st(g) ≤ *`, and `π^*_0 = F_{*,*}` is the identity of `C`. So a cocone
`(e_n)` at the base satisfies `e_0 ∘ π^*_n = e_n` for every `n`, by `eq_of_cells` with `m = e_0`
and no condition on fillers, and a morphism `m'` with `m' ∘ π^*_n = e_n` for every `n` is
`m' = m' ∘ π^*_0 = e_0`. -/
theorem levelColimit_base (P : TRelCellular W F) : LevelColimit P (.stage none) := by
  refine ⟨fun n => (rounds P n).nextPi_ι _, fun Y e he => ?_⟩
  have hπ0 : rπ P 0 (.stage none) = GlobularFunctor.id C :=
    levMap_refl P (.stage none) (Level.base_le W (.stage none))
  have h0 : GlobularFunctor.comp (e 0) (rπ P 0 (.stage none)) = e 0 :=
    congrArg (fun T => GlobularFunctor.comp (e 0) T) hπ0
  refine ⟨e 0, eq_of_cells P (.stage none) e he (e 0) h0 (fun n g => ?_), fun m' hm' => ?_⟩
  · have hle : Level.le W (.stage (some g.val.1)) (.stage none) := g.property.2
    have hfalse : False :=
      Or.elim hle (fun h => W.not_stageLt_none (some g.val.1) h)
        (fun h => Option.some_ne_none _ h)
    exact False.elim hfalse
  · have hm'0 : GlobularFunctor.comp m' (rπ P 0 (.stage none))
        = GlobularFunctor.comp m' (GlobularFunctor.id C) :=
      congrArg (fun T => GlobularFunctor.comp m' T) hπ0
    exact Eq.trans hm'0.symm (hm' 0)

/-- The chain of the rounds at a level (`def:rounds-ext-presentation`, part (1)). For a
presentation `P` of length `I` of `F : C → D` and a level `u`, the chain starting at `C` with the
stages `B^u_n` and the steps `b^u_n` (`def:chain-of-steps`). -/
noncomputable def levelChain (P : TRelCellular W F) (u : Level I) : ChainFrom extCat C :=
  ChainFrom.ofSteps (C := extCat) (fun n => rB P n u) (fun n => rι P n u)

/-- The pairs of the filler data of the tower of the rounds at a level
(`def:rounds-ext-presentation`, part (1)). For a level `u`, a natural number `n` and
`g ∈ N_u(S_n)`, the pair `t^{src(g),u}_n(q_{n,g})` of `K_u(S_n)`, read as a pair of
the `n`-th object of the chain of the rounds at `u`. It is given by cases on `n`, so that in each
case it is a pair of that object by definition (`rem:rounds-encoding`). -/
noncomputable def levelPairs (P : TRelCellular W F) (u : Level I) :
    (n : Nat) → (rounds P n).Index u → ParallelPair ((levelChain P u).obj n)
  | 0, g => (rounds P 0).pairs u g
  | k + 1, g => (rounds P (k + 1)).pairs u g

/-- The fillers of the filler data of the tower of the rounds at a level
(`def:rounds-ext-presentation`, part (1)). For a level `u`, a natural number `n` and
`g ∈ N_u(S_n)`, the filler `φ^u_{n,g}`, read as a filler of the image of `levelPairs P u n g`
under the step `n` of the chain. It is given by cases on `n`, as `levelPairs` is. -/
noncomputable def levelFillers (P : TRelCellular W F) (u : Level I) :
    (n : Nat) → (g : (rounds P n).Index u) →
      Filler ((levelChain P u).next n)
        (ParallelPair.map ((levelChain P u).step n) (levelPairs P u n g))
  | 0, g => (rounds P 0).φ u g
  | k + 1, g => (rounds P (k + 1)).φ u g

/-- The tower of the rounds at a level (`def:rounds-ext-presentation`, part (1)). For a presentation
`P` of length `I` of `F : C → D` and a level `u`, the cellular tower from `C`
(`def:cellular-tower`) whose chain is `levelChain P u` and whose filler data at `n` are
`K_u(S_n)`. The index sets `N_u(S_n)` need no case distinction; the pairs and fillers, whose types
mention the `n`-th object of the chain, are given by cases on `n` (`rem:rounds-encoding`). -/
noncomputable def levelTower (P : TRelCellular W F) (u : Level I) : CellularTower C where
  chain := levelChain P u
  fillers n := ⟨(rounds P n).Index u, levelPairs P u n, levelFillers P u n⟩
  free n := match n with
    | 0 => (rounds P 0).isFill u
    | k + 1 => (rounds P (k + 1)).isFill u

/-- The cocone of the rounds at a level (`def:rounds-ext-presentation`, part (2)). For a level `u`,
the cocone with vertex `E_u` under the chain of the rounds at `u` whose leg at `n` is `π^u_n`
(`def:chain-of-steps`); its cocone equations are `π^u_{n+1} ∘ b^u_n = π^u_n` (`Round.nextPi_ι`). -/
noncomputable def levelCocone (P : TRelCellular W F) (u : Level I) :
    (levelChain P u).CoconeAt (levObj P u) :=
  ChainFrom.ofStepsCocone (C := extCat) (obj := fun n => rB P n u) (step := fun n => rι P n u)
    (fun n => rπ P n u) (fun n => (rounds P n).nextPi_ι u)

/-- The presentation of the rounds at a level (`def:rounds-ext-presentation`, part (3)). For a
presentation `P` of length `I` of `F : C → D` and a level `u` at which the rounds have the colimit
property, the tower and the cocone of the rounds at `u` form a presentation of
`π^u_0 = F_{*,u} : C → E_u` as a relative cellular morphism (`def:rel-cellular`). -/
noncomputable def levelPresentation (P : TRelCellular W F) (u : Level I)
    (hc : LevelColimit P u) : RelCellular (rπ P 0 u) where
  tower := levelTower P u
  cocone := levelCocone P u
  leg_zero := rfl
  isColimit := ChainFrom.ofStepsCocone_isColimit hc

/-- A generator whose source stage has the colimit property is new at some round
(`lem:rounds-ext-new-of-colimit`). For a presentation `P` of length `I` of `F : C → D` and a
generator `g` of `P` such that the rounds of `P` have the colimit property at `src(g)`, `g` is new
at `S_n` for some `n`. By `lem:union-stage-pair`, applied to the presentation of the rounds at
`src(g)` with the lower bound `k = 0` on the stage `ℓ` (so that `ℓ` is unconstrained), the pair
`p_g` is `π^{src(g)}_ℓ(q)` for some `ℓ` and some parallel pair `q` of `B^{src(g)}_ℓ`; then
`exists_new_of_pair` applies. The pair `q` is a pair of the `ℓ`-th object of the chain of the
rounds, read as a pair of `B^{src(g)}_ℓ` by cases on `ℓ`. -/
theorem exists_new_of_colimit (P : TRelCellular W F) (g : P.tower.Gen)
    (hc : LevelColimit P (.stage (P.tower.src g.1 g.2))) : ∃ n : Nat, (rounds P n).New g := by
  obtain ⟨ℓ, _, q, hq⟩ := (levelPresentation P (.stage (P.tower.src g.1 g.2)) hc).exists_stage_pair
    0 (P.tower.pair g.1 g.2)
  cases ℓ with
  | zero => exact exists_new_of_pair P (n := 0) q hq
  | succ k => exact exists_new_of_pair P (n := k + 1) q hq

end RoundsColimit

end HomotopyHypothesis.Globular
