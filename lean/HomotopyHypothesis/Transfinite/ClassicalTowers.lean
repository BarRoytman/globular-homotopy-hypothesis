import HomotopyHypothesis.Transfinite.Towers

/-!
# Freeness at a successor stage, and classical towers

Let `E` be a globular extension, `I` a well-ordered set and `(E_s, F_{s,s'})` a chain of length `I`
in the category of globular extensions starting at `E`. This file proves that a stage is free when
the step into it from its predecessor adjoins exactly some fillers, and that a classical tower,
with a filling step into every successor stage and continuity at every limit stage, is a cellular
tower of length `I`. It formalizes, in the blueprint section "Towers of length `I`"
(`sec:transfinite-towers`), the lemma `lem:free-stage-succ` (`isFreeStage_of_succ`), the definition
`def:classical-tower` (`ClassicalTower`, `ClassicalTower.Index`), the lemma `lem:classical-tower`
(`ClassicalTower.isFreeStage`) and the definition `def:classical-tower-tower`
(`ClassicalTower.toTower`).

Freeness at a successor stage. Let `t ∈ I` be the successor of the stage `s₀`, and let `F_{s₀,t}`
adjoin exactly the fillers of filler data `K` over it. A morphism `U : E_t → D` with
`U ∘ F_{s₀,t} = G_{s₀}`, for a cocone `G` below `t`, satisfies `U ∘ F_{s,t} = G_s` for every stage
`s < t` (`lem:below-cocone-succ`, part (2)), so the filling property of `F_{s₀,t}` gives the
morphism of `def:free-stage` and its uniqueness. The equations of fillers pass between the form
with a transport of `def:extends` and the form with packaged cells of `def:free-stage`
(`rem:extends-transport`, `rem:packaged-cells`, `rem:free-stage`).

Classical towers. The generators of a classical tower adjoined at `t ∈ I` are the indices of
`K_{s,t}` for the stage `s` of which `t` is the successor; there is at most one such `s`, and none
if `t` is a limit (`lem:succ-unique`, `rem:classical-tower`). The proof of `lem:classical-tower`
splits into the two cases of its blueprint proof: at a successor, freeness is
`lem:free-stage-succ` for the step from the predecessor (`ClassicalTower.isFreeStage_succ`); at a
limit, where no generator is adjoined, freeness is continuity of the chain
(`ClassicalTower.isFreeStage_limit`). The second case is an instance of
`isFreeStage_of_isContinuousAt`: at a stage at which no generator is adjoined, freeness is
continuity (`rem:free-stage`); the same fact gives freeness at the starts of the blocks of the
tower of a transfinite composite (`Transfinite/CompositeExtTower.lean`). The tower of length `I`
of a classical tower (`ClassicalTower.toTower`) compares the definition of a tower of length `I`
(`def:transfinite-tower`) with the classical one.

## Background

Recall from `Cellular/Filling.lean` that filler data `K` over a morphism `F : A → B` of globular
extensions (`FillerData F`, `def:filler-data`) consist of an index set `K.Index`, parallel pairs
`K.pair j` of `A` and fillers `K.filler j` in `B` of their images; that a family of fillers for `K`
along a morphism `G : A → D` (`FillerFamily K G`, `def:filler-family`) is a filler in `D` of
`G(K.pair j)` for every `j`; that `Extends K k U` says that `U : B → D` satisfies `U ∘ F = G` and
carries the filler of every `j` to `k j`, read through the transport that this equation gives
(`def:extends`); and that `F` adjoins exactly the fillers of `K` (`IsFillingBy K`,
`def:is-filling-by`) when for every such `G` and `k` exactly one such `U` exists. Recall from
`Globular/CellTriple.lean` that cells corresponding under a transport have equal packaged cells,
and conversely (`cellT_eq_of_eqToHom`, `eqToHom_of_cellT_eq`, `rem:packaged-cells`).

Recall from `Prerequisites/WellOrder.lean` that `W.IsSucc s t` says that `t` is the successor of
`s` and `W.IsLimit t` that `t` is a limit (`def:succ-limit-stage`), that every element is least, a
successor or a limit (`WellOrder.trichotomy`, `lem:stage-trichotomy`), and that an element is the
successor of at most one element and a limit is the successor of none (`WellOrder.IsSucc.eq`,
`WellOrder.IsLimit.not_isSucc`, `lem:succ-unique`). Recall from
`Prerequisites/TransfiniteChain.lean` that the chain is continuous at `t` (`IsContinuousAt`,
`def:transfinite-chain-continuous`) when every cocone below `t` factors through the morphisms
`F_{s,t}`, `s < t`, by exactly one morphism, and that a morphism out of a successor stage that
agrees with a cocone below it at the predecessor agrees with it at every earlier stage
(`TChainFrom.BelowCocone.comp_map_eq_leg_of_succ`, `lem:below-cocone-succ`). Freeness of a stage
(`IsFreeStage`, `def:free-stage`) and towers of length `I` (`TCellularTower`,
`def:transfinite-tower`) are those of `Transfinite/Towers.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

variable {E : GlobularExtension} {I : Type} {W : WellOrder I}

/-- Freeness at a successor stage (`lem:free-stage-succ`). Let `E` be a globular extension, `I` a
well-ordered set with well-order `W`, `c` a chain `(E_s, F_{s,s'})` of length `I` in the category
of globular extensions starting at `E`, `t ∈ I` the successor of a stage `s₀`, and `K` filler data
over `F_{s₀,t}` such that `F_{s₀,t}` adjoins exactly the fillers of `K` (`def:is-filling-by`). Then
`E_t` is freely generated by the earlier stages and the fillers of `K`, each with source stage
`s₀` (`def:free-stage`). -/
theorem isFreeStage_of_succ (c : TChainFrom extCat W E) (t : I) {s₀ : Option I}
    (h₀ : W.stages.IsSucc s₀ (some t)) (K : FillerData (c.map (W.stages.le_of_lt h₀.left)))
    (hK : IsFillingBy K) :
    IsFreeStage c t (fun _ : K.Index => s₀) (fun _ => h₀.left) K.pair K.filler := by
  intro D G k
  -- Existence: the leg `G_{s₀}` at the predecessor, and the fillers `k` as a family of fillers
  -- along it.
  let G₀ : GlobularFunctor (c.obj s₀) D := G.leg s₀ h₀.left
  let k₀ : FillerFamily K G₀ := fun j => k j
  obtain ⟨⟨U, hU⟩, huniq⟩ := hK D G₀ k₀
  obtain ⟨hfun, hcell⟩ := hU
  have hU₀ : GlobularFunctor.comp U (c.map (W.stages.le_of_lt h₀.left)) = G₀ :=
    GlobularFunctor.ext hfun
  have hlegs : ∀ (s : Option I) (hs : W.stages.lt s (some t)),
      GlobularFunctor.comp U (c.map (W.stages.le_of_lt hs)) = G.leg s hs :=
    G.comp_map_eq_leg_of_succ h₀ U hU₀
  have hcells : ∀ j : K.Index, D.cellT (Filler.map U (K.filler j)).cell = D.cellT (k j).cell :=
    fun j => cellT_eq_of_eqToHom _ _ _ (hcell j)
  refine ⟨U, ⟨hlegs, hcells⟩, fun U' hU' => ?_⟩
  -- Uniqueness: `U'` extends `G_{s₀}` along `F_{s₀,t}`, carrying the fillers of `K` to `k`, so it
  -- is `U`.
  have hfun' : Functor.comp U'.functor (c.map (W.stages.le_of_lt h₀.left)).functor = G₀.functor :=
    congrArg GlobularFunctor.functor (hU'.left s₀ h₀.left)
  have hext' : Extends K k₀ U' := ⟨hfun', fun j => eqToHom_of_cellT_eq (hU'.right j) _⟩
  exact huniq U' U hext' ⟨hfun, hcell⟩

/-- A classical cellular tower of length `I` (`def:classical-tower`, part (1)). For a globular
extension `E` and a well-ordered set `I` with well-order `W`: a chain `(E_s, F_{s,s'})` of length
`I` in the category of globular extensions starting at `E` (`chain`); for all stages `s` and `t`
such that `t` is the successor of `s`, filler data `K_{s,t}` over `F_{s,t}` (`fillers`) such that
`F_{s,t}` adjoins exactly their fillers (`free`, `def:is-filling-by`); and continuity of the chain
at every limit stage (`continuous`, `def:transfinite-chain-continuous`). -/
structure ClassicalTower (E : GlobularExtension) {I : Type} (W : WellOrder I) : Type 1 where
  chain : TChainFrom extCat W E
  fillers : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
    FillerData (chain.map (W.stages.le_of_lt h.left))
  free : ∀ {s t : Option I} (h : W.stages.IsSucc s t), IsFillingBy (fillers h)
  continuous : ∀ t : Option I, W.stages.IsLimit t → chain.IsContinuousAt t

/-- The generators of a classical tower adjoined at `t ∈ I` (`def:classical-tower`, part (2)): the
pairs `(s, j)` of a stage `s` of which `t` is the successor and an index `j` of `K_{s,t}`. In Lean
a generator is a triple of the stage `s`, a proof that `t` is the successor of `s`, and the index
`j`; no predecessor is chosen (`rem:classical-tower`). -/
def ClassicalTower.Index (T : ClassicalTower E W) (t : I) : Type :=
  Σ' (s : Option I) (h : W.stages.IsSucc s (some t)), (T.fillers h).Index

/-- Freeness of a classical tower at a successor stage: case (1) of the proof of
`lem:classical-tower`. For a classical tower `T` of length `I` from `E` and `t ∈ I` the successor
of a stage `s₀`, the stage `E_t` is freely generated by the earlier stages and the fillers of the
generators adjoined at `t` (`def:free-stage`). The generators adjoined at `t` are the triples
`(s₀, h, j)`, since `s₀` is the only stage of which `t` is the successor (`lem:succ-unique`), and
`lem:free-stage-succ` applies to the step from `s₀`. It has no blueprint node of its own. -/
theorem ClassicalTower.isFreeStage_succ (T : ClassicalTower E W) (t : I) {s₀ : Option I}
    (h₀ : W.stages.IsSucc s₀ (some t)) :
    IsFreeStage T.chain t (fun i : T.Index t => i.1) (fun i => i.2.1.left)
      (fun i => (T.fillers i.2.1).pair i.2.2) (fun i => (T.fillers i.2.1).filler i.2.2) := by
  have hfree : IsFreeStage T.chain t (fun _ : (T.fillers h₀).Index => s₀) (fun _ => h₀.left)
      (T.fillers h₀).pair (T.fillers h₀).filler :=
    isFreeStage_of_succ T.chain t h₀ (T.fillers h₀) (T.free h₀)
  intro D G k
  -- The fillers `k` at the generators of the step from the predecessor `s₀`.
  let k₀ : (j : (T.fillers h₀).Index) →
      Filler D (ParallelPair.map (G.leg s₀ h₀.left) ((T.fillers h₀).pair j)) :=
    fun j => k ⟨s₀, h₀, j⟩
  obtain ⟨U, ⟨hlegs, hcell⟩, huniq⟩ := hfree D G k₀
  have hcells : ∀ i : T.Index t,
      D.cellT (Filler.map U ((T.fillers i.2.1).filler i.2.2)).cell = D.cellT (k i).cell := by
    intro i
    obtain ⟨s, h, j⟩ := i
    have hs : s = s₀ := h.eq h₀
    subst hs
    exact hcell j
  refine ⟨U, ⟨hlegs, hcells⟩, fun U' hU' => ?_⟩
  -- `U'` agrees with `G` and carries the fillers of the step from `s₀` to `k₀`.
  have hcells' : ∀ j : (T.fillers h₀).Index,
      D.cellT (Filler.map U' ((T.fillers h₀).filler j)).cell = D.cellT (k₀ j).cell :=
    fun j => hU'.right ⟨s₀, h₀, j⟩
  exact huniq U' ⟨hU'.left, hcells'⟩

/-- At a stage at which no generator is adjoined, freeness is continuity (`rem:free-stage`). For a
chain `c` of length `I` in the category of globular extensions starting at `E`, `t ∈ I`, and data
`src`, `pair`, `filler` indexed by an empty set `K`: if `c` is continuous at `t`
(`def:transfinite-chain-continuous`), then `E_t` is freely generated by the earlier stages and
these (no) fillers (`def:free-stage`). It serves case (2) of the proof of `lem:classical-tower` and
Step 3 of the proof of `cor:transfinite-composite`, and has no blueprint node of its own. -/
theorem isFreeStage_of_isContinuousAt (c : TChainFrom extCat W E) (t : I) {K : Type}
    (src : K → Option I) (src_lt : ∀ i : K, W.stages.lt (src i) (some t))
    (pair : (i : K) → ParallelPair (c.obj (src i)))
    (filler : (i : K) → Filler (c.next t)
      (ParallelPair.map (c.map (W.stages.le_of_lt (src_lt i))) (pair i)))
    (hK : K → False) (hc : c.IsContinuousAt (some t)) :
    IsFreeStage c t src src_lt pair filler := by
  intro D G _
  obtain ⟨m, hm, hmu⟩ := hc D G
  exact ⟨m, ⟨hm, fun i => False.elim (hK i)⟩, fun U' hU' => hmu U' hU'.left⟩

/-- Freeness of a classical tower at a limit stage: case (2) of the proof of `lem:classical-tower`.
For a classical tower `T` of length `I` from `E` and a limit stage `t ∈ I`, the stage `E_t` is
freely generated by the earlier stages and the fillers of the generators adjoined at `t`
(`def:free-stage`). There are none, since a limit is the successor of no stage
(`lem:succ-unique`, part (2)), so this is the continuity of the chain at `t`
(`isFreeStage_of_isContinuousAt`). It has no blueprint node of its own. -/
theorem ClassicalTower.isFreeStage_limit (T : ClassicalTower E W) (t : I)
    (hl : W.stages.IsLimit (some t)) :
    IsFreeStage T.chain t (fun i : T.Index t => i.1) (fun i => i.2.1.left)
      (fun i => (T.fillers i.2.1).pair i.2.2) (fun i => (T.fillers i.2.1).filler i.2.2) :=
  isFreeStage_of_isContinuousAt T.chain t _ _ _ _ (fun i => hl.not_isSucc i.2.1)
    (T.continuous (some t) hl)

/-- The stages of a classical tower are free (`lem:classical-tower`). For a classical tower `T` of
length `I` from `E`, with chain `(E_s, F_{s,s'})` and filler data `K_{s,t}`, and every `t ∈ I`,
the stage `E_t` is freely generated by the earlier stages and the fillers of the generators
`(s, j)` adjoined at `t`, each with source stage `s` and the pair and filler of `j` in `K_{s,t}`
(`def:free-stage`). -/
theorem ClassicalTower.isFreeStage (T : ClassicalTower E W) (t : I) :
    IsFreeStage T.chain t (fun i : T.Index t => i.1) (fun i => i.2.1.left)
      (fun i => (T.fillers i.2.1).pair i.2.2) (fun i => (T.fillers i.2.1).filler i.2.2) := by
  -- The base lies below `t` (`def:stage-order`), so `t` is not least (`lem:stage-trichotomy`).
  cases W.stages.trichotomy (some t) with
  | inl hmin => exact absurd (W.stageLt_none_some t) (hmin none)
  | inr h =>
    cases h with
    | inl hs =>
      -- Case (1) of the blueprint proof: `t` is the successor of a stage `s₀`.
      obtain ⟨s₀, h₀⟩ := hs
      exact T.isFreeStage_succ t h₀
    | inr hl =>
      -- Case (2): `t` is a limit.
      exact T.isFreeStage_limit t hl

/-- The tower of length `I` of a classical tower (`def:classical-tower-tower`). For a classical
tower `T` of length `I` from `E`, the cellular tower of length `I` with the chain of `T` whose
generators adjoined at `t ∈ I` are the generators `(s, j)` of `T` adjoined at `t`, each with
source stage `s`, pair and filler those of `j` in `K_{s,t}`. Its freeness at every `t ∈ I` is
`lem:classical-tower` (`ClassicalTower.isFreeStage`). -/
def ClassicalTower.toTower (T : ClassicalTower E W) : TCellularTower E W where
  chain := T.chain
  Index := T.Index
  src _ i := i.1
  src_lt _ i := i.2.1.left
  pair _ i := (T.fillers i.2.1).pair i.2.2
  filler _ i := (T.fillers i.2.1).filler i.2.2
  free := T.isFreeStage

end HomotopyHypothesis.Globular
