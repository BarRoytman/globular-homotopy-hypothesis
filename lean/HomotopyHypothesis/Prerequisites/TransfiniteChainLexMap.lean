import HomotopyHypothesis.Prerequisites.TransfiniteChainLex

/-!
# The refined chain of a chain of length `I`

This file completes Step 1 of the proofs of `cor:transfinite-composite` and
`cor:transfinite-composite-model` (blueprint section `sec:transfinite-composites`): the morphisms of
the refined chain, the refined chain itself, and the facts about its morphisms that Steps 2 to 4
use. These constructions have no blueprint node of their own.

The setting is that of `Prerequisites/TransfiniteChainLex.lean`: a chain `c` of length `I` in a
category `C` starting at `X`, with objects `c_s` and morphisms `c_{s,t}`, and chains `B` of its
successor steps (`TChainFrom.StepChains`); the block of a stage `s` with a successor is the chain
`b_s` of the step to its chosen successor `s⁺`, with objects `(b_s)_n`, steps `x_n` and cocone legs
`ρ_n`.

The refined chain (`StepChains.lexChain`) is a chain of length `Lex(I^◁)`, the lexicographic stages
of the stages of length `I` (`def:lex-stages`), starting at `X`, with object `lexObj (s, n)` at
`(s, n)`: `c_s` for `n = 0` and `(b_s)_n` for `n ≥ 1`. Its morphism from `(s, n)` to `(s', n')`
(`StepChains.lexMap`) is
* within a block (`s = s'`, `n ≤ n'`), the composite `x_{n,n'}` of the steps of `b_s`
  (`lexWithin`);
* across blocks (`s < s'`), the morphism from `(s, n)` to `c_{s'}` (`lexExit`) followed by the
  morphism from `(s', 0)` to `(s', n')` within the block of `s'` (`lexEntry`).
The base of the refined chain has the object `X`, and its morphism to a lexicographic stage `q` is
that of `(∗, 0)` to `q`, where `∗` is the base of `I^◁`; the stage `(∗, 0)` has the object `X`
as well (`StepChains.lexChainMap`, `rem:transfinite-composite`). The laws of a chain
(`lexMap_refl`, `lexMap_comp`) come from those of `Prerequisites/TransfiniteChainLex.lean`, in four
cases according to whether each of the two comparisons stays within a block.

The rest of the file gives the morphisms used in Steps 2 to 4: between starts of blocks they are
those of `c` (`lexMap_lexStart`); within a block, between consecutive stages, they are the steps of
`b_s` (`lexMap_lexAt_zero`, `lexMap_lexAt_succ`, and `blockHom_step` for a variable stage); and from
`(s, m)` to the start `(s⁺, 0)` of the next block, the cocone leg `ρ_m` (`lexMap_lexAt_lexStart`).

## Background

Recall from `Prerequisites/WellOrderLex.lean` the well-order `W'.lex` on the lexicographic stages
of a well-ordered set `W'` (`def:lex-stages`), here for `W' = W.stages`; the facts `W'.lex_le_cases`
and `W'.lex_le_same` (a comparison `(s, n) ≤ (s', n')` has `s < s'`, or `s = s'` and `n ≤ n'`); the
start `W'.lexStart s = (s, 0)` of a block, `W'.lexStart_le_of_least`, and `W'.lexAt_isSucc`
(`lem:lex-block-succ`); and, for a comparison `p ≤ q` in which the element of `p` is not below that
of `q`, `W'.lexMove_valid` (the number of `q` is admissible for the element of `p`) and
`W'.lexMove_eq` (the stage with the element of `p` and the number of `q` is `q`). Recall from
`Prerequisites/TransfiniteChain.lean` that a chain `TChainFrom C W' X` of length `W'` has objects
`stageObj X next` (the base `none` goes to `X`) and morphisms for all stages `x ≤ y`, with
`map_refl` and `map_comp`. The morphism `eqToHom e` of an equation `e` between objects
(`def:transport`, `Prerequisites/Iso.lean`) is the identity when both sides agree
(`eqToHom_of_refl`); `dite_eq_left` and `dite_eq_right` (Lean core) evaluate a case distinction
whose condition is decided.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

namespace TChainFrom

namespace StepChains

variable {C : Category.{u}} {I : Type} {W : WellOrder I} {X : C.Obj} {c : TChainFrom C W X}
  (B : c.StepChains)

/-! ### The morphisms of the refined chain -/

open Classical in
/-- The morphism of the refined chain from the lexicographic stage `p` to `q ≥ p`. Across blocks,
it leaves the block of `p` to `c_{s'}` and enters the block of `q`; within a block, it is the
morphism within the block, carried along the equation of the target stage. As in the blueprint,
"same block or not" is a classical case distinction on whether the element of `p` is below that of
`q`: the two elements are arbitrary elements of a well-ordered set, so no definition by cases on
them can identify them, and in the case where they are equal the morphism is carried along that
equation by a transport morphism. -/
noncomputable def lexMap (p q : W.stages.LexStage) (h : W.stages.lex.le p q) :
    C.Hom (B.lexObj p) (B.lexObj q) :=
  if hlt : W.stages.lt p.stage q.stage then
    C.comp (B.lexEntry q) (B.lexExit p q.stage hlt)
  else
    C.comp (eqToHom (congrArg B.lexObj (W.stages.lexMove_eq h hlt)))
      (B.lexWithin p.stage p.pos q.pos p.valid (W.stages.lexMove_valid h hlt)
        (W.stages.lex_le_same h hlt).right)

/-- The morphism of the refined chain across blocks: if the element of `p` is below that of `q`,
the morphism from `p` to `q` is the morphism out of the block of `p` followed by the entry into the
block of `q`. -/
theorem lexMap_cross (p q : W.stages.LexStage) (hlt : W.stages.lt p.stage q.stage) :
    B.lexMap p q (Or.inl (Or.inl hlt)) = C.comp (B.lexEntry q) (B.lexExit p q.stage hlt) :=
  dite_eq_left hlt

/-- The morphism of the refined chain within a block: from `(s, n)` to `(s, n')` it is the
morphism within the block of `s`; the transport is along an equation of a stage with itself, hence
the identity. -/
theorem lexMap_same (s : Option I) (n n' : Nat) (v : n = 0 ∨ W.stages.HasSucc s)
    (v' : n' = 0 ∨ W.stages.HasSucc s) (hn : n ≤ n') :
    B.lexMap ⟨s, n, v⟩ ⟨s, n', v'⟩ (W.stages.lex_le_of_pos_le rfl hn)
      = B.lexWithin s n n' v v' hn := by
  have h : W.stages.lex.le ⟨s, n, v⟩ ⟨s, n', v'⟩ := W.stages.lex_le_of_pos_le rfl hn
  have hirr : ¬ W.stages.lt s s := W.stages.lt_irrefl s
  have e : B.lexMap ⟨s, n, v⟩ ⟨s, n', v'⟩ h
      = C.comp (eqToHom (congrArg B.lexObj (W.stages.lexMove_eq h hirr)))
        (B.lexWithin s n n' v (W.stages.lexMove_valid h hirr) hn) :=
    dite_eq_right hirr
  refine Eq.trans e ?_
  refine Eq.trans (congrArg (fun t => C.comp t (B.lexWithin s n n' v v' hn))
    (eqToHom_of_refl _)) ?_
  exact C.id_comp _

/-- Condition (1) of `def:transfinite-chain` for the refined chain: the morphism from a
lexicographic stage to itself is the identity (`lexMap_same` and `lexWithin_refl`). -/
theorem lexMap_refl (p : W.stages.LexStage) :
    B.lexMap p p (W.stages.lex.le_refl p) = C.id (B.lexObj p) := by
  cases p with
  | mk s n v =>
    exact Eq.trans (B.lexMap_same s n n v v (Nat.le_refl n)) (B.lexWithin_refl s n v)

/-- Condition (2) of `def:transfinite-chain` for the refined chain: for lexicographic stages
`p ≤ q ≤ r`, the morphism from `q` to `r` after that from `p` to `q` is that from `p` to `r`. There
are four cases, by whether each comparison stays within a block: within then within is
`lexWithin_comp`; within then across is `lexExit_within`; across then within is `lexWithin_comp`
from the start of the block; across then across is `lexExit_entry` and `map_lexExit`. -/
theorem lexMap_comp (p q r : W.stages.LexStage) (h₁ : W.stages.lex.le p q)
    (h₂ : W.stages.lex.le q r) :
    C.comp (B.lexMap q r h₂) (B.lexMap p q h₁) = B.lexMap p r (W.stages.lex.le_trans h₁ h₂) := by
  obtain ⟨s, n, v⟩ := p
  obtain ⟨s', n', v'⟩ := q
  obtain ⟨s'', n'', v''⟩ := r
  cases W.stages.lex_le_cases h₁ with
  | inl hpq =>
    have hpq' : W.stages.lt s s' := hpq
    cases W.stages.lex_le_cases h₂ with
    | inl hqr =>
      -- Across blocks, then across blocks.
      have hqr' : W.stages.lt s' s'' := hqr
      have hpr : W.stages.lt s s'' := W.stages.lt_trans hpq' hqr'
      rw [B.lexMap_cross ⟨s', n', v'⟩ ⟨s'', n'', v''⟩ hqr',
        B.lexMap_cross ⟨s, n, v⟩ ⟨s', n', v'⟩ hpq', B.lexMap_cross ⟨s, n, v⟩ ⟨s'', n'', v''⟩ hpr]
      have hexit : C.comp (C.comp (B.lexExit ⟨s', n', v'⟩ s'' hqr')
            (B.lexEntry ⟨s', n', v'⟩)) (B.lexExit ⟨s, n, v⟩ s' hpq')
          = B.lexExit ⟨s, n, v⟩ s'' hpr :=
        Eq.trans (congrArg (fun t => C.comp t (B.lexExit ⟨s, n, v⟩ s' hpq'))
          (B.lexExit_entry ⟨s', n', v'⟩ s'' hqr'))
          (B.map_lexExit ⟨s, n, v⟩ s' s'' hpq' (W.stages.le_of_lt hqr'))
      refine Eq.trans (C.assoc _ _ _) ?_
      refine congrArg (C.comp (B.lexEntry ⟨s'', n'', v''⟩)) ?_
      refine Eq.trans (C.assoc _ _ _).symm ?_
      exact hexit
    | inr hqr =>
      -- Across blocks, then within a block.
      obtain ⟨e₂, hn₂⟩ := hqr
      have e₂' : s' = s'' := e₂
      subst e₂'
      rw [B.lexMap_same s' n' n'' v' v'' hn₂, B.lexMap_cross ⟨s, n, v⟩ ⟨s', n', v'⟩ hpq',
        B.lexMap_cross ⟨s, n, v⟩ ⟨s', n'', v''⟩ hpq']
      refine Eq.trans (C.assoc _ _ _).symm ?_
      exact congrArg (fun t => C.comp t (B.lexExit ⟨s, n, v⟩ s' hpq'))
        (B.lexWithin_comp s' 0 n' n'' (Or.inl rfl) v' v'' (Nat.zero_le n') hn₂)
  | inr hpq =>
    obtain ⟨e₁, hn₁⟩ := hpq
    have e₁' : s = s' := e₁
    subst e₁'
    cases W.stages.lex_le_cases h₂ with
    | inl hqr =>
      -- Within a block, then across blocks.
      have hqr' : W.stages.lt s s'' := hqr
      rw [B.lexMap_cross ⟨s, n', v'⟩ ⟨s'', n'', v''⟩ hqr', B.lexMap_same s n n' v v' hn₁,
        B.lexMap_cross ⟨s, n, v⟩ ⟨s'', n'', v''⟩ hqr']
      refine Eq.trans (C.assoc _ _ _) ?_
      exact congrArg (C.comp (B.lexEntry ⟨s'', n'', v''⟩))
        (B.lexExit_within s n n' v v' hn₁ s'' hqr')
    | inr hqr =>
      -- Within a block, then within a block.
      obtain ⟨e₂, hn₂⟩ := hqr
      have e₂' : s = s'' := e₂
      subst e₂'
      rw [B.lexMap_same s n' n'' v' v'' hn₂, B.lexMap_same s n n' v v' hn₁,
        B.lexMap_same s n n'' v v'' (Nat.le_trans hn₁ hn₂)]
      exact B.lexWithin_comp s n n' n'' v v' v'' hn₁ hn₂

/-! ### The refined chain -/

/-- The morphisms of the refined chain between the stages of length `Lex(I^◁)`: the base is read
as the lexicographic stage `(∗, 0)`, whose object is `X` by definition, and the morphisms are those
of `lexMap`. It is given by cases on the two stages; a stage at or below the base is the base. -/
noncomputable def lexChainMap : {x y : Option W.stages.LexStage} → W.stages.lex.stages.le x y →
    C.Hom (stageObj X B.lexObj x) (stageObj X B.lexObj y)
  | none, none, _ => B.lexMap (W.stages.lexStart none) (W.stages.lexStart none)
      (W.stages.lex.le_refl _)
  | none, some q, _ => B.lexMap (W.stages.lexStart none) q
      (W.stages.lexStart_le_of_least W.stages_none_le q)
  | some _, none, h => False.elim (Or.elim h (fun h' => h') (fun h' => Option.some_ne_none _ h'))
  | some p, some q, h => B.lexMap p q (W.stages.lex.le_of_stages_le_some h)

/-- **The refined chain**: the chain of length `Lex(I^◁)` (the lexicographic stages of the stages
of length `I`, `def:lex-stages`) in `C` starting at `X`, with the object `lexObj (s, n)` at
`(s, n)` and the morphisms `lexMap`. It is the chain of Step 1 of the proofs of
`cor:transfinite-composite` and `cor:transfinite-composite-model`. -/
noncomputable def lexChain : TChainFrom C W.stages.lex X where
  next := B.lexObj
  map := B.lexChainMap
  map_refl x _ := by
    cases x with
    | none => exact B.lexMap_refl (W.stages.lexStart none)
    | some p => exact B.lexMap_refl p
  map_comp {x y z} h₁ h₂ _ := by
    have hb : ∀ q : W.stages.LexStage, W.stages.lex.le (W.stages.lexStart none) q :=
      W.stages.lexStart_le_of_least W.stages_none_le
    cases x with
    | none =>
      cases y with
      | none =>
        cases z with
        | none => exact B.lexMap_comp _ _ _ (hb _) (hb _)
        | some r => exact B.lexMap_comp _ _ r (hb _) (hb _)
      | some q =>
        cases z with
        | none => exact False.elim (Or.elim h₂ (fun h' => h') (fun h' => Option.some_ne_none _ h'))
        | some r => exact B.lexMap_comp _ q r (hb _) (W.stages.lex.le_of_stages_le_some h₂)
    | some p =>
      cases y with
      | none => exact False.elim (Or.elim h₁ (fun h' => h') (fun h' => Option.some_ne_none _ h'))
      | some q =>
        cases z with
        | none => exact False.elim (Or.elim h₂ (fun h' => h') (fun h' => Option.some_ne_none _ h'))
        | some r =>
          exact B.lexMap_comp p q r (W.stages.lex.le_of_stages_le_some h₁)
            (W.stages.lex.le_of_stages_le_some h₂)

/-! ### Starts of blocks, and steps within a block -/

/-- Between starts of blocks the morphisms of the refined chain are those of `c`: for stages
`r ≤ r'` of length `I`, the morphism from `(r, 0)` to `(r', 0)` is `c_{r,r'}`. Across blocks it is
`c_{r,r'}` followed by the identity of `c_{r'}`; within a block it is the identity, which is
`c_{r,r}`. Used in Steps 3 and 4 of the proofs of `cor:transfinite-composite` and
`cor:transfinite-composite-model`. -/
theorem lexMap_lexStart (r r' : Option I) (hrr : W.stages.le r r') :
    B.lexMap (W.stages.lexStart r) (W.stages.lexStart r') (W.stages.lexStart_le_lexStart hrr)
      = c.map hrr := by
  cases hrr with
  | inl hlt =>
    exact Eq.trans (B.lexMap_cross (W.stages.lexStart r) (W.stages.lexStart r') hlt)
      (C.id_comp (c.map (W.stages.le_of_lt hlt)))
  | inr e =>
    subst e
    exact Eq.trans (B.lexMap_same r 0 0 _ _ (Nat.le_refl 0)) (c.map_refl r _).symm

/-- The first step within a block: for a stage `s` with a successor, the morphism of the refined
chain from `(s, 0)` to `(s, 1)` is the step `x_0` of `b_s`. Used in Step 2 of the proofs of
`cor:transfinite-composite` and `cor:transfinite-composite-model`. -/
theorem lexMap_lexAt_zero {s : Option I} (hs : W.stages.HasSucc s) :
    B.lexMap (W.stages.lexAt hs 0) (W.stages.lexAt hs 1)
      (W.stages.lex.le_of_lt (W.stages.lexAt_isSucc hs 0).left) = (B.blockChain hs).step 0 :=
  Eq.trans (B.lexMap_same s 0 1 _ _ (Nat.zero_le 1))
    (chainUp_succ (C := C) (B.blockChain hs).obj (B.blockChain hs).step 0)

/-- The later steps within a block: for a stage `s` with a successor, the morphism of the refined
chain from `(s, k + 1)` to `(s, k + 2)` is the step `x_{k+1}` of `b_s`. Used in Step 2 of the proofs
of `cor:transfinite-composite` and `cor:transfinite-composite-model`. -/
theorem lexMap_lexAt_succ {s : Option I} (hs : W.stages.HasSucc s) (k : Nat) :
    B.lexMap (W.stages.lexAt hs (k + 1)) (W.stages.lexAt hs (k + 2))
      (W.stages.lex.le_of_lt (W.stages.lexAt_isSucc hs (k + 1)).left)
      = (B.blockChain hs).step (k + 1) :=
  Eq.trans (B.lexMap_same s (k + 1) (k + 2) _ _ (Nat.le_succ (k + 1)))
    (chainUp_succ (C := C) (B.blockChain hs).obj (B.blockChain hs).step (k + 1))

/-- The steps within a block, through the identities `blockHom`: for a stage `s` with a successor
and every `m`, the morphism of the refined chain from `(s, m)` to `(s, m + 1)` after `blockHom` at
`m` is `blockHom` at `m + 1` after the step `x_m` of `b_s`. By cases on `m`, from
`lexMap_lexAt_zero` and `lexMap_lexAt_succ`. Used in Step 3 of the proofs of
`cor:transfinite-composite` and `cor:transfinite-composite-model`. -/
theorem blockHom_step {s : Option I} (hs : W.stages.HasSucc s) (m : Nat) :
    C.comp (B.blockHom hs (m + 1)) ((B.blockChain hs).step m)
      = C.comp (B.lexMap (W.stages.lexAt hs m) (W.stages.lexAt hs (m + 1))
          (W.stages.lex.le_of_lt (W.stages.lexAt_isSucc hs m).left))
        (B.blockHom hs m) := by
  cases m with
  | zero =>
    refine Eq.trans (C.id_comp ((B.blockChain hs).step 0)) ?_
    refine Eq.trans (B.lexMap_lexAt_zero hs).symm ?_
    exact (C.comp_id _).symm
  | succ k =>
    refine Eq.trans (C.id_comp ((B.blockChain hs).step (k + 1))) ?_
    refine Eq.trans (B.lexMap_lexAt_succ hs k).symm ?_
    exact (C.comp_id _).symm

/-- Into the next block: for a stage `s` with a successor `s⁺` and every `m`, the morphism of the
refined chain from `(s, m)` to `(s⁺, 0)` after `blockHom` at `m` is the cocone leg `ρ_m` of `b_s`.
It is the morphism out of the block to `c_{s⁺}`, followed by the identity of `c_{s⁺}`: for `m = 0`,
`c_{s,s⁺} = ρ_0` (`StepChains.leg_zero`), and otherwise `c_{s⁺,s⁺} ∘ ρ_m = ρ_m`. Used in Step 3 of
the proofs of `cor:transfinite-composite` and `cor:transfinite-composite-model`. -/
theorem lexMap_lexAt_lexStart {s : Option I} (hs : W.stages.HasSucc s) (m : Nat) :
    C.comp (B.lexMap (W.stages.lexAt hs m) (W.stages.lexStart (W.stages.succ hs))
        (Or.inl (Or.inl (W.stages.succ_isSucc hs).left)))
      (B.blockHom hs m) = (B.blockCocone hs).leg m := by
  have hlt : W.stages.lt s (W.stages.succ hs) := (W.stages.succ_isSucc hs).left
  cases m with
  | zero =>
    refine Eq.trans (C.comp_id _) ?_
    refine Eq.trans (B.lexMap_cross (W.stages.lexAt hs 0) (W.stages.lexStart (W.stages.succ hs))
      hlt) ?_
    refine Eq.trans (C.id_comp _) ?_
    exact (B.leg_zero (W.stages.succ_isSucc hs)).symm
  | succ k =>
    refine Eq.trans (C.comp_id _) ?_
    refine Eq.trans (B.lexMap_cross (W.stages.lexAt hs (k + 1))
      (W.stages.lexStart (W.stages.succ hs)) hlt) ?_
    refine Eq.trans (C.id_comp _) ?_
    refine Eq.trans (congrArg (fun t => C.comp t ((B.blockCocone hs).leg (k + 1)))
      (c.map_refl (W.stages.succ hs) _)) ?_
    exact C.id_comp _

end StepChains

end TChainFrom

end HomotopyHypothesis.CategoryTheory
