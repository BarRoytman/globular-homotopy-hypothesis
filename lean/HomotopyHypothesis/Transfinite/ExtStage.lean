import HomotopyHypothesis.Transfinite.ExtRoundsColimit

/-!
# The colimit property of the rounds at every stage and at the top, for globular extensions

Let `I` be a well-ordered set, `F : C → D` a morphism of globular extensions and `P` a
presentation of length `I` of `F` as a relative cellular morphism, with chain `(E_s, F_{s,s'})`,
legs `λ_s`, and the rounds `S_n` with the notation of `Transfinite/ExtRoundsColimit.lean`. This
file proves that the rounds of `P` have the colimit property at every level, and that every
generator of `P` is new at some round. It formalizes the end of the subsection "The colimit
property of the rounds" of the blueprint section "The rounds" (`sec:transfinite-rounds`): the
lemmas `lem:rounds-ext-colimit-succ` (`levelColimit_some`), `lem:rounds-ext-colimit-stage`
(`isChainColimit_stage`), `lem:rounds-ext-new-every` (`exists_new`) and
`lem:rounds-ext-colimit-top` (`isChainColimit_top`). Nothing is assumed of `C`.

The colimit property at the stages is a proposition, proved by well-founded induction on the
stages: at the base by `levelColimit_base`, and at `a ∈ I` by `levelColimit_some`, whose proof
has the four steps of the blueprint proof. Given a cocone `e_n : B^a_n → Y` under the rounds at
`a`: (1) the factorizations `ν_s : E_s → Y` at the stages `s < a` (`exists_nu`) form a cocone
below `a`; (2) every generator `g` adjoined at `a` is new at a round `r_g`, and
`e_{r_g+1}(φ^a_{r_g,g})` is a filler of `ν_{src(g)}(p_g)`; (3) the freeness of `E_a` gives
`U : E_a → Y`, and `U ∘ π^a_n = e_n` for every `n` (`eq_of_cells`); (4) every other such morphism
is `U`, by the uniqueness clause of the freeness of `E_a`. At the top the same argument runs with
the colimit property of the cocone of `P` in place of the freeness of a stage.

## Background

Recall from `Transfinite/Towers.lean` that the freeness of the stage `E_a` (`IsFreeStage`,
`def:free-stage`; the field `P.tower.free a`) says: for every globular extension `Y`, every cocone
`G` below `a` with vertex `Y` (`TChainFrom.BelowCocone`, `def:below-cocone`, with legs `G_s` at
the stages `s < a`) and every family of fillers `k_j` in `Y` of the pairs `G_{src(j)}(p_j)` of the
generators `j` adjoined at `a`, there is exactly one morphism `U : E_a → Y` with
`U ∘ F_{s,a} = G_s` for every stage `s < a` and `U(h_j) = k_j` for every `j`, fillers compared as
packaged cells (`rem:packaged-cells`). Recall from `Prerequisites/TransfiniteChain.lean` that a
cocone under the chain of `P` (`TChainFrom.CoconeAt`, `def:transfinite-chain-cocone`) has legs at
all the stages, and that `P.isColimit` says that every such cocone factors through the legs `λ_s`
of `P` by exactly one morphism (`def:transfinite-chain-colimit`). Recall from
`Prerequisites/WellOrder.lean` that the order of the stages is well-founded (`W.stageLt_wf`,
`def:stage-order`), that the base lies below every element of `I` (`W.stageLt_none_some`), and that
no stage lies below the base (`W.not_stageLt_none`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section RoundsStage

variable {C D : GlobularExtension} {F : GlobularFunctor C D} {I : Type} {W : WellOrder I}

/-- The colimit property at an element of `I` (`lem:rounds-ext-colimit-succ`). For a presentation
`P` of length `I` of `F : C → D` and `a ∈ I` such that the rounds of `P` have the colimit property
at every stage `s < a`, they have the colimit property at `a`. The factorization of a cocone
`e_n : B^a_n → Y` is given by the freeness of `E_a` (`def:free-stage`), applied to the
factorizations `ν_s` at the stages `s < a` (`exists_nu`) and to the images under the cocone of the
fillers adjoined for the generators of `E_a`. -/
theorem levelColimit_some (P : TRelCellular W F) (a : I)
    (ih : ∀ τ : Option I, W.stages.lt τ (some a) → LevelColimit P (.stage τ)) :
    LevelColimit P (.stage (some a)) := by
  refine ⟨fun n => (rounds P n).nextPi_ι _, fun Y e he => ?_⟩
  have hle : ∀ τ : Option I, W.stages.lt τ (some a) → Level.le W (.stage τ) (.stage (some a)) :=
    fun τ hτ => W.stages.le_of_lt hτ
  -- Step 1 of the blueprint proof: the factorizations `ν_s` at the stages `s < a`, chosen.
  have hν : ∀ (τ : Option I) (hτ : W.stages.lt τ (some a)),
      ∃ ν : GlobularFunctor (P.tower.chain.obj τ) Y, ∀ n : Nat,
        GlobularFunctor.comp ν (rπ P n (.stage τ))
          = GlobularFunctor.comp (e n) (rt P n (hle τ hτ)) :=
    fun τ hτ => exists_nu P (hle τ hτ) (ih τ hτ) e he
  let ν : (τ : Option I) → W.stages.lt τ (some a) → GlobularFunctor (P.tower.chain.obj τ) Y :=
    fun τ hτ => Classical.choose (hν τ hτ)
  have hνs : ∀ (τ : Option I) (hτ : W.stages.lt τ (some a)) (n : Nat),
      GlobularFunctor.comp (ν τ hτ) (rπ P n (.stage τ))
        = GlobularFunctor.comp (e n) (rt P n (hle τ hτ)) :=
    fun τ hτ => Classical.choose_spec (hν τ hτ)
  -- Step 1, continued: the `ν_s` form a cocone below `a`, by the uniqueness clause at `s`.
  have hcompat : ∀ {τ τ' : Option I} (h : W.stages.le τ τ') (hτ : W.stages.lt τ (some a))
      (hτ' : W.stages.lt τ' (some a)),
      GlobularFunctor.comp (ν τ' hτ') (P.tower.chain.map h) = ν τ hτ := by
    intro τ τ' h hτ hτ'
    refine (ih τ hτ).hom_ext Y _ _ (fun n => ?_)
    show GlobularFunctor.comp (ν τ' hτ') (GlobularFunctor.comp (levMap P (u := .stage τ)
      (u' := .stage τ') h) (rπ P n (.stage τ))) = _
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (ν τ' hτ') T)
      ((rounds P n).π_nat (u := .stage τ) (u' := .stage τ') h).symm) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp T (rt P n (u := .stage τ)
      (u' := .stage τ') h)) (hνs τ' hτ' n)) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (e n) T)
      ((rounds P n).t_comp (u := .stage τ) (u' := .stage τ') h (hle τ' hτ') (hle τ hτ))) ?_
    exact (hνs τ hτ n).symm
  let G : P.tower.chain.BelowCocone (some a) Y :=
    { leg := ν, leg_map := fun h hτ hτ' => hcompat h hτ hτ' }
  -- Step 2: the round `r_j` at which a generator `j` adjoined at `a` is new, chosen.
  have hr : ∀ j : P.tower.Index a, ∃ r : Nat, (rounds P r).New ⟨a, j⟩ :=
    fun j => exists_new_of_colimit P ⟨a, j⟩ (ih _ (P.tower.src_lt a j))
  let r : P.tower.Index a → Nat := fun j => Classical.choose (hr j)
  have hrs : ∀ j : P.tower.Index a, (rounds P (r j)).New ⟨a, j⟩ :=
    fun j => Classical.choose_spec (hr j)
  let gidx : (j : P.tower.Index a) → (rounds P (r j)).Index (.stage (some a)) :=
    fun j => ⟨⟨a, j⟩, hrs j, Level.le_refl W _⟩
  -- Step 2, continued: the filler `e_{r_j+1}(φ^a_{r_j,j})` fills the pair `ν_{src(j)}(p_j)`.
  have hpair : ∀ j : P.tower.Index a,
      ParallelPair.map (e (r j + 1))
          (ParallelPair.map (rι P (r j) (.stage (some a))) ((rounds P (r j)).pairs _ (gidx j)))
        = ParallelPair.map (G.leg _ (P.tower.src_lt a j)) (P.tower.pair a j) := by
    intro j
    have hs : Level.le W (.stage (P.tower.src a j)) (.stage (some a)) :=
      srcLe P ⟨a, j⟩ (gidx j).property.2
    refine Eq.trans (ParallelPair.map_comp' (e (r j + 1)) (rι P (r j) _) _).symm ?_
    refine Eq.trans (congrArg (fun T => ParallelPair.map T ((rounds P (r j)).pairs _ (gidx j)))
      (he (r j))) ?_
    refine Eq.trans (ParallelPair.map_comp' (e (r j)) (rt P (r j) hs) _).symm ?_
    refine Eq.trans (congrArg (fun T => ParallelPair.map T ((rounds P (r j)).q ⟨a, j⟩ (hrs j)))
      (hνs _ (P.tower.src_lt a j) (r j)).symm) ?_
    refine Eq.trans (ParallelPair.map_comp' (ν _ (P.tower.src_lt a j))
      (rπ P (r j) (.stage (P.tower.src a j))) _) ?_
    exact congrArg (ParallelPair.map (ν _ (P.tower.src_lt a j)))
      ((rounds P (r j)).q_spec ⟨a, j⟩ (hrs j))
  let k : (j : P.tower.Index a) →
      Filler Y (ParallelPair.map (G.leg (P.tower.src a j) (P.tower.src_lt a j))
        (P.tower.pair a j)) :=
    fun j => Filler.ofPairEq (hpair j) (Filler.map (e (r j + 1)) ((rounds P (r j)).φ _ (gidx j)))
  have hk : ∀ j : P.tower.Index a, Y.cellT (k j).cell
      = Y.cellT ((e (r j + 1)).cell ((rounds P (r j)).φ _ (gidx j)).cell) :=
    fun j => Filler.ofPairEq_cellT (hpair j)
      (Filler.map (e (r j + 1)) ((rounds P (r j)).φ _ (gidx j)))
  -- Step 3: the morphism `U : E_a → Y` given by the freeness of `E_a`.
  obtain ⟨U, ⟨hU1, hU2⟩, hUu⟩ := P.tower.free a Y G k
  have hπ0 : rπ P 0 (.stage none) = GlobularFunctor.id C :=
    levMap_refl P (.stage none) (Level.base_le W (.stage none))
  have hνbase : ν none (W.stageLt_none_some a) = e 0 := by
    have h₁ : GlobularFunctor.comp (ν none (W.stageLt_none_some a)) (rπ P 0 (.stage none))
        = GlobularFunctor.comp (ν none (W.stageLt_none_some a)) (GlobularFunctor.id C) :=
      congrArg (fun T => GlobularFunctor.comp (ν none (W.stageLt_none_some a)) T) hπ0
    exact Eq.trans h₁.symm (hνs none (W.stageLt_none_some a) 0)
  have h0 : GlobularFunctor.comp U (rπ P 0 (.stage (some a))) = e 0 :=
    Eq.trans (hU1 none (W.stageLt_none_some a)) hνbase
  -- The filler adjoined for `j` at `a` in the round `S_{r_j}` is carried to `h_j` by
  -- `π^a_{r_j + 1}`; used in Step 4.
  have hφa : ∀ j : P.tower.Index a,
      (P.tower.chain.obj (some a)).cellT
          ((rπ P (r j + 1) (.stage (some a))).cell ((rounds P (r j)).φ _ (gidx j)).cell)
        = (P.tower.chain.obj (some a)).cellT (P.tower.filler a j).cell := by
    intro j
    refine Eq.trans ((rounds P (r j)).nextPi_φ _ (gidx j)) ?_
    refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (levMap_refl P _ (gidx j).property.2) _) ?_
    exact congrArg (fun c => (P.tower.chain.obj (some a)).cellT c)
      (GlobularFunctor.id_cell _ (P.tower.filler a j).cell)
  refine ⟨U, eq_of_cells P _ e he U h0 (fun n g => ?_), fun U' hU' => hUu U' ⟨?_, ?_⟩⟩
  · -- Step 3, on the fillers: a generator adjoined at a stage `st(g) < a`, through `ν_{st(g)}`;
    -- or at `a` itself, where `n = r_g` is substituted (`rem:rounds-encoding`).
    cases g with
    | mk gv gp =>
      cases gp with
      | intro hnew hle' =>
        cases hle' with
        | inl hlt =>
          refine Eq.trans (GlobularFunctor.cellT_comp U
            (levMap P (u := .stage (some gv.1)) (u' := .stage (some a)) (Or.inl hlt))
            (P.tower.filler gv.1 gv.2).cell).symm ?_
          refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (hU1 (some gv.1) hlt) _) ?_
          exact cell_eq_of_nu P _ e n ⟨gv, hnew, Or.inl hlt⟩ (ν (some gv.1) hlt)
            (hνs (some gv.1) hlt)
        | inr heq =>
          obtain ⟨a', j'⟩ := gv
          have ha : a = a' := (Option.some.inj heq).symm
          subst ha
          have hid : (P.tower.chain.obj (some a)).cellT
              ((levMap P (u := .stage (some a)) (u' := .stage (some a)) (Or.inr heq)).cell
                (P.tower.filler a j').cell)
              = (P.tower.chain.obj (some a)).cellT (P.tower.filler a j').cell :=
            Eq.trans (GlobularFunctor.cellT_eq_of_eq
              (levMap_refl P (.stage (some a)) (Or.inr heq)) _)
              (congrArg (fun c => (P.tower.chain.obj (some a)).cellT c)
                (GlobularFunctor.id_cell _ (P.tower.filler a j').cell))
          refine Eq.trans (U.cellT_congr hid) ?_
          refine Eq.trans (hU2 j') ?_
          refine Eq.trans (hk j') ?_
          exact cell_round_congr P _ e ⟨a, j'⟩ (Level.le_refl W _)
            (new_unique P (hrs j') hnew) (hrs j') hnew
  · -- Step 4, uniqueness at the stages below `a`.
    intro τ hτ
    refine (ih τ hτ).hom_ext Y _ _ (fun n => ?_)
    show GlobularFunctor.comp U' (GlobularFunctor.comp (levMap P (u := .stage τ)
      (u' := .stage (some a)) (hle τ hτ)) (rπ P n (.stage τ))) = _
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp U' T)
      ((rounds P n).π_nat (hle τ hτ)).symm) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp T (rt P n (hle τ hτ))) (hU' n)) ?_
    exact (hνs τ hτ n).symm
  · -- Step 4, uniqueness on the fillers adjoined at `a`.
    intro j
    refine Eq.trans (U'.cellT_congr (hφa j)).symm ?_
    refine Eq.trans (GlobularFunctor.cellT_comp U' (rπ P (r j + 1) _)
      ((rounds P (r j)).φ _ (gidx j)).cell).symm ?_
    refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (hU' (r j + 1)) _) ?_
    exact (hk j).symm

/-- The colimit property at every stage (`lem:rounds-ext-colimit-stage`): for a presentation `P` of
length `I` of `F : C → D` and every stage `s` of length `I`, the rounds of `P` have the colimit
property at `s`. By well-founded induction on the stages, of this proposition: at the base by
`levelColimit_base`, and at `a ∈ I` by `levelColimit_some`. -/
theorem isChainColimit_stage (P : TRelCellular W F) :
    ∀ σ : Option I, LevelColimit P (.stage σ) := by
  intro σ
  induction σ using W.stageLt_wf.induction with
  | _ σ ih =>
    cases σ with
    | none => exact levelColimit_base P
    | some a => exact levelColimit_some P a (fun τ hτ => ih τ hτ)

/-- Every generator is new at some round (`lem:rounds-ext-new-every`): for a presentation `P` of
length `I` of `F : C → D` and a generator `g` of `P`, `g` is new at `S_n` for some `n`. The rounds
have the colimit property at `src(g)` (`isChainColimit_stage`), and `exists_new_of_colimit`
applies. -/
theorem exists_new (P : TRelCellular W F) (g : P.tower.Gen) : ∃ n : Nat, (rounds P n).New g :=
  exists_new_of_colimit P g (isChainColimit_stage P _)

/-- The colimit property at the top (`lem:rounds-ext-colimit-top`): for a presentation `P` of length
`I` of `F : C → D`, the morphisms `π^⊤_n : B^⊤_n → D` are a colimit cocone of the chain of the
`B^⊤_n` and the `b^⊤_n`. A cocone `e_n : B^⊤_n → Y` gives at every stage `s` a morphism
`ν_s : E_s → Y` (`exists_nu`, with the colimit property at `s`); the `ν_s` form a cocone under the
chain of `P`, whose factorization `m : D → Y` through the legs of `P`
(`def:transfinite-chain-colimit`) satisfies `m ∘ π^⊤_n = e_n` for every `n` (`eq_of_cells`,
`cell_eq_of_nu`). Uniqueness follows from the uniqueness clauses at the stages and of the colimit
property of `P`. -/
theorem isChainColimit_top (P : TRelCellular W F) : LevelColimit P .top := by
  refine ⟨fun n => (rounds P n).nextPi_ι _, fun Y e he => ?_⟩
  have hle : ∀ τ : Option I, Level.le W (.stage τ) .top := fun _ => trivial
  -- The factorizations `ν_s` at all the stages, chosen.
  have hν : ∀ τ : Option I, ∃ ν : GlobularFunctor (P.tower.chain.obj τ) Y, ∀ n : Nat,
      GlobularFunctor.comp ν (rπ P n (.stage τ)) = GlobularFunctor.comp (e n) (rt P n (hle τ)) :=
    fun τ => exists_nu P (hle τ) (isChainColimit_stage P τ) e he
  let ν : (τ : Option I) → GlobularFunctor (P.tower.chain.obj τ) Y :=
    fun τ => Classical.choose (hν τ)
  have hνs : ∀ (τ : Option I) (n : Nat),
      GlobularFunctor.comp (ν τ) (rπ P n (.stage τ))
        = GlobularFunctor.comp (e n) (rt P n (hle τ)) :=
    fun τ => Classical.choose_spec (hν τ)
  -- The `ν_s` form a cocone under the chain of `P`, by the uniqueness clause at `s`.
  have hcompat : ∀ {τ τ' : Option I} (h : W.stages.le τ τ'),
      GlobularFunctor.comp (ν τ') (P.tower.chain.map h) = ν τ := by
    intro τ τ' h
    refine (isChainColimit_stage P τ).hom_ext Y _ _ (fun n => ?_)
    show GlobularFunctor.comp (ν τ') (GlobularFunctor.comp (levMap P (u := .stage τ)
      (u' := .stage τ') h) (rπ P n (.stage τ))) = _
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (ν τ') T)
      ((rounds P n).π_nat (u := .stage τ) (u' := .stage τ') h).symm) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp T (rt P n (u := .stage τ)
      (u' := .stage τ') h)) (hνs τ' n)) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (e n) T)
      ((rounds P n).t_comp (u := .stage τ) (u' := .stage τ') h (hle τ') (hle τ))) ?_
    exact (hνs τ n).symm
  let G : P.tower.chain.CoconeAt Y := { leg := ν, leg_map := fun h => hcompat h }
  -- The morphism `m : D → Y` given by the colimit property of `P`.
  obtain ⟨m, hm, hmu⟩ := P.isColimit Y G
  have hπ0 : rπ P 0 (.stage none) = GlobularFunctor.id C :=
    levMap_refl P (.stage none) (Level.base_le W (.stage none))
  have hνbase : ν none = e 0 := by
    have h₁ : GlobularFunctor.comp (ν none) (rπ P 0 (.stage none))
        = GlobularFunctor.comp (ν none) (GlobularFunctor.id C) :=
      congrArg (fun T => GlobularFunctor.comp (ν none) T) hπ0
    exact Eq.trans h₁.symm (hνs none 0)
  have h0 : GlobularFunctor.comp m (rπ P 0 .top) = e 0 := Eq.trans (hm none) hνbase
  refine ⟨m, eq_of_cells P .top e he m h0 (fun n g => ?_), fun m' hm' => hmu m' (fun τ => ?_)⟩
  · refine Eq.trans (GlobularFunctor.cellT_comp m (levMap P g.property.2)
      (P.tower.filler g.val.1 g.val.2).cell).symm ?_
    refine Eq.trans (GlobularFunctor.cellT_eq_of_eq (hm (some g.val.1)) _) ?_
    exact cell_eq_of_nu P .top e n g (ν (some g.val.1)) (hνs (some g.val.1))
  · refine (isChainColimit_stage P τ).hom_ext Y _ _ (fun n => ?_)
    show GlobularFunctor.comp m' (GlobularFunctor.comp (levMap P (u := .stage τ) (u' := .top)
      (hle τ)) (rπ P n (.stage τ))) = _
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp m' T)
      ((rounds P n).π_nat (hle τ)).symm) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp T (rt P n (hle τ))) (hm' n)) ?_
    exact (hνs τ n).symm

end RoundsStage

end HomotopyHypothesis.Globular
