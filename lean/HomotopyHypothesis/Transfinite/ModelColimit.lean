import HomotopyHypothesis.Transfinite.ModelRoundsLaws
import HomotopyHypothesis.Prerequisites.Directed
import HomotopyHypothesis.Models.DirectedCells

/-!
# The colimit property of the rounds of a presentation of a morphism of models

Let `E` be a globular extension, `I` a well-ordered set, `i : X → X'` a morphism of models of `E`
and `P` a presentation of length `I` of `i` as a relative cell complex, with the rounds `S_n` of
`Transfinite/ModelRoundsLaws.lean`. At a level `u`, the round `S_n` has the model `B^{(u,n)}`
(`rB`), the transitions `t^{u,u'}_n` (`rt`) and the morphism `π^u_n : B^{(u,n)} → X^{(u)}` (`rπ`);
its step `b^u_n : B^{(u,n)} → B^{(u,n+1)}` (`rι`) attaches cells `ζ^u_{n,g}`, `g ∈ N_u(S_n)`.

This file proves the first part of the subsection "The colimit property of the rounds of models"
of the blueprint section "The rounds" (`sec:transfinite-rounds`): the lemma
`lem:model-chain-steps-bdry` (`IsChainColimit.exists_leg_bdry`), the definition
`def:rounds-model-colimit` (`LevelColimit`), and the lemmas `lem:rounds-model-nu` (`exists_nu`),
`lem:rounds-model-agree` (`eq_of_cells`), `lem:rounds-model-cell-nu` (`cell_eq_of_nu`) and
`lem:rounds-model-colimit-base` (`levelColimit_base`). It also gives the notation `rB`, `rι`, `rπ`,
`rt` of `def:rounds-model-next`, part (2).

The rounds have the colimit property at `u` when the `π^u_n` are a colimit cocone of the chain of
the `B^{(u,n)}` and the `b^u_n`. `Transfinite/ModelStage.lean` proves it at every stage and at the
top with the three lemmas `exists_nu`, `eq_of_cells` and `cell_eq_of_nu` of this file; at the base
it holds directly (`levelColimit_base`), since no cell is attached at the base. The lemma
`IsChainColimit.exists_leg_bdry` says that every boundary datum of the vertex of a colimit cocone of
a chain of models given by its stages and steps comes from a stage. Applied to the rounds at the
source stage of a cell, it makes the cell new at some round.

## Background

Recall from `Prerequisites/ChainSteps.lean` that `IsChainColimit obj step ℓ`
(`def:chain-colimit-unbundled`) says that the morphisms `ℓ_n : X_n → B` satisfy
`ℓ_{n+1} ∘ x_n = ℓ_n` and that every family `e_n : X_n → V` satisfying the same equations factors
through them by exactly one morphism `B → V`; `IsChainColimit.desc` gives the factorization
(`lem:chain-colimit-unbundled-desc`). Recall from `Prerequisites/Directed.lean` that the morphisms
`ℓ_n` are such a colimit cocone exactly when the cocone with the legs `ℓ_n` under the diagram of the
chain over the directed set ℕ is a colimit (`isChainColimit_iff_isColimit_chainDiagram`,
`lem:chain-steps-diagram-colimit`), and from `Models/DirectedCells.lean` that every boundary datum
of the vertex of a colimit cocone of a diagram of models over a directed set is the image of a
boundary datum of some stage (`exists_directed_stage_bdry`, `lem:model-directed-cells` (1)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- Boundary data of a colimit of a chain of models given by its stages and steps
(`lem:model-chain-steps-bdry`). Let `E` be a globular extension, `Y^{(n)}` models of `E` with
morphisms of models `y_n : Y^{(n)} → Y^{(n+1)}`, and `μ_n : Y^{(n)} → Z` morphisms of models that
form a colimit cocone of this chain in the category of models of `E`
(`def:chain-colimit-unbundled`). Then for every `k` and every boundary datum `β` of dimension `k`
of `Z` there are `n` and a boundary datum `β'` of dimension `k` of `Y^{(n)}` with `μ_n(β') = β`.
It is part (1) of `lem:model-directed-cells` (`exists_directed_stage_bdry`) for the cocone with the
legs `μ_n` under the diagram of the chain over the directed set ℕ, a colimit by
`lem:chain-steps-diagram-colimit`. -/
theorem _root_.HomotopyHypothesis.CategoryTheory.IsChainColimit.exists_leg_bdry
    {E : GlobularExtension} {obj : Nat → Mod E}
    {step : (n : Nat) → (modelCat E).Hom (obj n) (obj (n + 1))} {Z : Mod E}
    {μ : (n : Nat) → (modelCat E).Hom (obj n) Z} (h : IsChainColimit obj step μ) :
    ∀ (k : Nat) (β : Z.val.Bdry k), ∃ (n : Nat) (β' : (obj n).val.Bdry k),
      Presheaf.Bdry.map (μ n) k β' = β :=
  exists_directed_stage_bdry ((isChainColimit_iff_isColimit_chainDiagram h.leg_step).mp h)

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'} {I : Type}
  {W : WellOrder I}

/-! ### The rounds read at a round and a level -/

/-- The model `B^{(u,n)}` of the round `S_n` at a level `u` (`def:rounds-model-next`, part (2)). -/
noncomputable abbrev rB (P : TRelCellComplex W i) (n : Nat) (u : Level I) : Mod E :=
  (rounds P n).B u

/-- The step `b^u_n : B^{(u,n)} → B^{(u,n+1)}` of the round `S_n` at a level `u`
(`def:rounds-model-next`, part (2)); its target is the model of `S_{n+1}` at `u` by definition. -/
noncomputable abbrev rι (P : TRelCellComplex W i) (n : Nat) (u : Level I) :
    (modelCat E).Hom (rB P n u) (rB P (n + 1) u) :=
  (rounds P n).ι u

/-- The morphism `π^u_n : B^{(u,n)} → X^{(u)}` of the round `S_n` to a level `u`
(`def:rounds-model-next`, part (2)). -/
noncomputable abbrev rπ (P : TRelCellComplex W i) (n : Nat) (u : Level I) :
    (modelCat E).Hom (rB P n u) (levObj P u) :=
  (rounds P n).π u

/-- The transition `t^{u,u'}_n : B^{(u,n)} → B^{(u',n)}` of the round `S_n`, for levels `u ≤ u'`
(`def:rounds-model-next`, part (2)). -/
noncomputable abbrev rt (P : TRelCellComplex W i) (n : Nat) {u u' : Level I}
    (h : Level.le W u u') : (modelCat E).Hom (rB P n u) (rB P n u') :=
  (rounds P n).t h

/-- The colimit property of the rounds of models at a level (`def:rounds-model-colimit`). For a
presentation `P` of length `I` of `i : X → X'` and a level `u`, the morphisms of models
`π^u_n : B^{(u,n)} → X^{(u)}` are a colimit cocone in the category of models, with vertex
`X^{(u)}`, of the chain given by the stages `B^{(u,n)}` and the steps `b^u_n`
(`def:chain-colimit-unbundled`). -/
def LevelColimit (P : TRelCellComplex W i) (u : Level I) : Prop :=
  IsChainColimit (fun n => rB P n u) (fun n => rι P n u) (fun n => rπ P n u)

variable {P : TRelCellComplex W i}

/-! ### The tools of the colimit argument -/

/-- A cocone under the rounds of models factors at the stages below (`lem:rounds-model-nu`). Let `P`
be a presentation of length `I` of `i : X → X'`, `u` a level, `s` a stage with `s ≤ u` at which
the rounds have the colimit property, `Y` a model and `e_n : B^{(u,n)} → Y` morphisms of models
with `e_{n+1} ∘ b^u_n = e_n` for every `n`. Then there is a morphism of models `ν : X^{(s)} → Y`
with `ν ∘ π^s_n = e_n ∘ t^{s,u}_n` for every `n`: the factorization of the morphisms
`e_n ∘ t^{s,u}_n`, which are compatible with the steps at `s` because
`t^{s,u}_{n+1} ∘ b^s_n = b^u_n ∘ t^{s,u}_n` (`Round.nextT_ι`). -/
theorem exists_nu (P : TRelCellComplex W i) {u : Level I} {σ : Option I}
    (hσ : Level.le W (.stage σ) u) (hc : LevelColimit P (.stage σ)) {Y : Mod E}
    (e : (n : Nat) → (modelCat E).Hom (rB P n u) Y)
    (he : ∀ n : Nat, (modelCat E).comp (e (n + 1)) (rι P n u) = e n) :
    ∃ ν : (modelCat E).Hom (P.tower.chain.obj σ) Y, ∀ n : Nat,
      (modelCat E).comp ν (rπ P n (.stage σ)) = (modelCat E).comp (e n) (rt P n hσ) := by
  refine hc.desc Y (fun n => (modelCat E).comp (e n) (rt P n hσ)) (fun n => ?_)
  show (modelCat E).comp (e (n + 1)) ((modelCat E).comp (rt P (n + 1) hσ) (rι P n (.stage σ)))
    = (modelCat E).comp (e n) (rt P n hσ)
  refine Eq.trans (congrArg (fun t => (modelCat E).comp (e (n + 1)) t)
    ((rounds P n).nextT_ι hσ)) ?_
  exact congrArg (fun t => (modelCat E).comp t (rt P n hσ)) (he n)

/-- Agreeing with a cocone at round `0` and on the attached cells (`lem:rounds-model-agree`). Let
`P` be a presentation of length `I` of `i : X → X'`, `u` a level, `Y` a model, `e_n : B^{(u,n)} → Y`
morphisms of models with `e_{n+1} ∘ b^u_n = e_n` for every `n`, and `m : X^{(u)} → Y` a morphism of
models with `m ∘ π^u_0 = e_0` and `m(i_{st(g),u}(c_g)) = e_{n+1}(ζ^u_{n,g})` for every `n` and every
`g ∈ N_u(S_n)`. Then `m ∘ π^u_n = e_n` for every `n`. By induction on `n`: `m ∘ π^u_{n+1}` and
`e_{n+1}` agree after `b^u_n` and on the cells `ζ^u_{n,g}`, so they are equal by
`lem:attachment-hom-ext`. -/
theorem eq_of_cells (P : TRelCellComplex W i) (u : Level I) {Y : Mod E}
    (e : (n : Nat) → (modelCat E).Hom (rB P n u) Y)
    (he : ∀ n : Nat, (modelCat E).comp (e (n + 1)) (rι P n u) = e n)
    (m : (modelCat E).Hom (levObj P u) Y) (h0 : (modelCat E).comp m (rπ P 0 u) = e 0)
    (hcell : ∀ (n : Nat) (g : ((rounds P n).cells u).Index),
      m.app _ ((levMap P g.property.2).app _ (P.tower.newCell g.val.1 g.val.2))
        = (e (n + 1)).app _ ((rounds P n).c u g)) :
    ∀ n : Nat, (modelCat E).comp m (rπ P n u) = e n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine ((rounds P n).isAtt u).hom_ext _ _ ?_ (fun g => ?_)
    · show (modelCat E).comp m ((modelCat E).comp (rπ P (n + 1) u) (rι P n u))
        = (modelCat E).comp (e (n + 1)) (rι P n u)
      refine Eq.trans (congrArg (fun t => (modelCat E).comp m t) ((rounds P n).nextPi_ι u)) ?_
      exact Eq.trans ih (he n).symm
    · show m.app _ ((rπ P (n + 1) u).app _ ((rounds P n).c u g)) = (e (n + 1)).app _ _
      exact Eq.trans (congrArg (m.app _) ((rounds P n).nextPi_c u g)) (hcell n g)

/-- The cell of a cell of `P` under a factorization at its stage (`lem:rounds-model-cell-nu`). Let
`P` be a presentation of length `I` of `i : X → X'`, `u` a level, `Y` a model,
`e_k : B^{(u,k)} → Y` morphisms of models, `n` a natural number, `g ∈ N_u(S_n)`, and
`ν : X^{(st(g))} → Y` a morphism of models with `ν ∘ π^{st(g)}_k = e_k ∘ t^{st(g),u}_k` for every
`k`. Then `ν(c_g) = e_{n+1}(ζ^u_{n,g})`. The cell `ζ^{st(g)}_{n,g}`, attached for `g` at the level
of its own stage, is carried to `c_g` by `π^{st(g)}_{n+1}` and to `ζ^u_{n,g}` by
`t^{st(g),u}_{n+1}`; the hypothesis at `k = n + 1` gives the claim. -/
theorem cell_eq_of_nu (P : TRelCellComplex W i) (u : Level I) {Y : Mod E}
    (e : (n : Nat) → (modelCat E).Hom (rB P n u) Y) (n : Nat)
    (g : ((rounds P n).cells u).Index) (ν : (modelCat E).Hom (P.tower.chain.obj (some g.val.1)) Y)
    (hν : ∀ k : Nat, (modelCat E).comp ν (rπ P k (.stage (some g.val.1)))
      = (modelCat E).comp (e k) (rt P k g.property.2)) :
    ν.app _ (P.tower.newCell g.val.1 g.val.2) = (e (n + 1)).app _ ((rounds P n).c u g) := by
  let g₀ : ((rounds P n).cells (.stage (some g.val.1))).Index :=
    ⟨g.val, g.property.1, Level.le_refl W _⟩
  have h1 : (rπ P (n + 1) (.stage (some g.val.1))).app _ ((rounds P n).c _ g₀)
      = P.tower.newCell g.val.1 g.val.2 :=
    Eq.trans ((rounds P n).nextPi_c _ g₀)
      (PresheafHom.congr_app (levMap_refl P (.stage (some g.val.1)) g₀.property.2) _ _)
  refine Eq.trans (congrArg (ν.app _) h1.symm) ?_
  refine Eq.trans (PresheafHom.congr_app (hν (n + 1)) _ ((rounds P n).c _ g₀)) ?_
  exact congrArg ((e (n + 1)).app _) ((rounds P n).nextT_c g.property.2 g₀)

/-- The image of the cell attached for a cell of `P` does not depend on the proof that it is new.
Let `P` be a presentation of length `I` of `i : X → X'`, `u` a level, `Y` a model,
`e_k : B^{(u,k)} → Y` morphisms of models, `g` a cell of `P` with `st(g) ≤ u`, and `n = n'`
natural numbers at whose rounds `g` is new. Then `e_{n+1}(ζ^u_{n,g}) = e_{n'+1}(ζ^u_{n',g})`. An
element of `N_u(S_n)` carries the proof that it is new at `S_n`, so the equation `n = n'` must be
substituted before the two cells can be compared (`rem:rounds-encoding`); on paper they are the
same. It serves the proof of `lem:rounds-model-colimit-succ` and has no blueprint node of its
own. -/
theorem cell_round_congr (P : TRelCellComplex W i) (u : Level I) {Y : Mod E}
    (e : (n : Nat) → (modelCat E).Hom (rB P n u) Y) (g : P.Idx)
    (hgu : Level.le W (.stage (some g.1)) u) :
    ∀ {n n' : Nat}, n = n' → ∀ (hn : (rounds P n).New g) (hn' : (rounds P n').New g),
      (e (n + 1)).app _ ((rounds P n).c u ⟨g, hn, hgu⟩)
        = (e (n' + 1)).app _ ((rounds P n').c u ⟨g, hn', hgu⟩) := by
  intro n n' h
  subst h
  intro _ _
  rfl

/-- The colimit property of the rounds of models at the base (`lem:rounds-model-colimit-base`): for
a presentation `P` of length `I` of `i : X → X'`, the rounds of `P` have the colimit property at
the base `*`. No cell `g` satisfies `st(g) ≤ *`, and `π^*_0 = i_{*,*}` is the identity of `X`. So a
cocone `(e_n)` at the base satisfies `e_0 ∘ π^*_n = e_n` for every `n`, by `eq_of_cells` with
`m = e_0` and no condition on cells, and a factorization `m'` is `m' ∘ π^*_0 = e_0`. -/
theorem levelColimit_base (P : TRelCellComplex W i) : LevelColimit P (.stage none) := by
  refine ⟨fun n => (rounds P n).nextPi_ι _, fun Y e he => ?_⟩
  have hπ0 : rπ P 0 (.stage none) = (modelCat E).id X :=
    levMap_refl P (.stage none) (Level.base_le W (.stage none))
  have h0 : (modelCat E).comp (e 0) (rπ P 0 (.stage none)) = e 0 :=
    congrArg (fun t => (modelCat E).comp (e 0) t) hπ0
  refine ⟨e 0, eq_of_cells P (.stage none) e he (e 0) h0 (fun n g => ?_), fun m' hm' => ?_⟩
  · -- No cell is attached at the base: `st(g) ≤ *` is impossible for `st(g) ∈ I`.
    refine False.elim (Or.elim g.property.2 (fun h => W.not_stageLt_none (some g.val.1) h)
      (fun h => ?_))
    exact Option.some_ne_none _ h
  · exact Eq.trans (congrArg (fun t => (modelCat E).comp m' t) hπ0).symm (hm' 0)

end HomotopyHypothesis.Model
