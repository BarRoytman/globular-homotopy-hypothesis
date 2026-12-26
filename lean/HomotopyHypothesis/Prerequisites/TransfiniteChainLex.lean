import HomotopyHypothesis.Prerequisites.WellOrderLex
import HomotopyHypothesis.Prerequisites.TransfiniteChain
import HomotopyHypothesis.Prerequisites.Chain

/-!
# Refining a chain of length `I`: blocks, stages, and morphisms within and out of a block

This file begins the refined chain of Step 1 of the proofs of `cor:transfinite-composite` and
`cor:transfinite-composite-model` (blueprint section `sec:transfinite-composites`). The refined
chain, its continuity and its cocone are built in the proofs of these corollaries and have no node
of their own. They are built once, for chains of length `I` in any category, so the files sit in
`Prerequisites/`; the morphisms of the refined chain are in
`Prerequisites/TransfiniteChainLexMap.lean`, its continuity and its cocone in
`Prerequisites/TransfiniteChainLexColimit.lean`.

Let `C` be a category, `I` a well-ordered set and `c` a chain of length `I` in `C` starting at `X`
(`def:transfinite-chain`), with objects `c_s` and morphisms `c_{s,t}`. The data
(`TChainFrom.StepChains`) are, for all stages `s, t` with `t` the successor of `s`
(`def:succ-limit-stage`), a chain `b_{s,t}` indexed by `ℕ` starting at `c_s` (`def:chain`) and a
cocone under it with vertex `c_t` (`def:chain-cocone`) whose leg at `0` is `c_{s,t}`. In the
corollaries these are the chain and the colimit cocone of a presentation of the morphism `c_{s,t}`.
That the cocones are colimits is not part of the data: only the continuity of the refined chain at
the starts of the blocks uses it, where it is a hypothesis.

For a stage `s` with a chosen successor `s⁺`, the block of `s` is the chain `b_s = b_{s,s⁺}`
(`StepChains.blockChain`), with objects `(b_s)_n`, steps `x_n`, composites `x_{n,m}`
(`StepChains.blockUp`), and cocone legs `ρ_n : (b_s)_n → c_{s⁺}` (`StepChains.blockCocone`).
The refined chain has as length the lexicographic stages `Lex(I^◁)` of the stages of length `I`
(`def:lex-stages`) and starts at `X`. This file defines its object at `(s, n)`
(`StepChains.lexObj`), which is `c_s` for `n = 0` and `(b_s)_n` for `n ≥ 1`, and two kinds of
morphisms:
* within the block of `s`, from `(s, n)` to `(s, n')` for `n ≤ n'`, the composite `x_{n,n'}`
  (`StepChains.lexWithin`), in particular from the start `(s, 0)` of the block
  (`StepChains.lexEntry`);
* out of the block of `s`, from `(s, n)` to `c_r` for a stage `r > s` (`StepChains.lexExit`), which
  is `c_{s,r}` for `n = 0` and `c_{s⁺,r} ∘ ρ_n` for `n ≥ 1`.

Their laws are the cases of the proof of Step 1 in which a comparison stays within a block:
morphisms within a block compose (`lexWithin_comp`, `lem:chain-composite`); leaving a block after
moving within it is leaving it (`lexExit_within`, from `lem:chain-cocone-composite` and
`ρ_0 = c_{s,s⁺}`); leaving a block after entering it at its start is the morphism of `c`
(`lexExit_entry`); and the morphisms of `c` compose with leaving a block (`map_lexExit`).

The object `lexObj (s, n)` is defined by cases on `n`, and the object `(b_s)_n` by cases on `n`
through another definition (`chainObj`). The two agree by definition for `n = 0` and for
`n = k + 1` separately, but not for a variable `n`; the identity `StepChains.blockHom` between them,
given by cases on `n`, makes statements that compare them well formed for a variable `n`.

## Background

Recall from `Prerequisites/WellOrderLex.lean` the lexicographic stages `W'.LexStage` of a
well-ordered set `W'` (`def:lex-stages`), here for `W' = W.stages`: an element `stage`, a number
`pos` and a proof `valid` of `pos = 0 ∨ HasSucc stage`; the stage `W'.lexAt hs n = (s, n)` of the
block of an element `s` with a successor; and the chosen successor `W'.succ hs`, with
`W'.succ_isSucc hs`. Recall from `Prerequisites/Chain.lean` that a chain `ChainFrom C X`
(`def:chain`) has objects `obj n`, with `obj 0 = X` and `obj (n + 1) = next n` by definition, steps
`step n` and cocones `CoconeAt` with legs `leg n`; that `chainUp obj step h` is the composite of the
steps from `n` to `m` for `h : n ≤ m` (`def:chain-composite`), with `chainUp_refl` and
`chainUp_trans` (`lem:chain-composite`); and that `ChainFrom.CoconeAt.leg_chainUp` says
`γ_m ∘ x_{n,m} = γ_n` (`lem:chain-cocone-composite`). Recall from
`Prerequisites/TransfiniteChain.lean` the chains of length `I` (`TChainFrom`,
`def:transfinite-chain`), with objects `c.obj s` and morphisms `c.map h` for proofs `h` of
`s ≤ t`, and the laws `c.map_refl` and `c.map_comp`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

namespace TChainFrom

variable {C : Category.{u}} {I : Type} {W : WellOrder I} {X : C.Obj}

/-- Chains of the successor steps of a chain `c` of length `I`: the data of the construction in
Step 1 of the proofs of `cor:transfinite-composite` and `cor:transfinite-composite-model`, with no
blueprint node of its own. For all stages `s, t` with `t` the successor of `s`, a chain `b_{s,t}`
indexed by `ℕ` starting at `c_s` (`chain`) and a cocone under it with vertex `c_t` (`cocone`) whose
leg at `0` is `c_{s,t}` (`leg_zero`). The cocones need not be colimits; the lemmas that need it
assume it. -/
structure StepChains (c : TChainFrom C W X) where
  chain : ∀ {s t : Option I}, W.stages.IsSucc s t → ChainFrom C (c.obj s)
  cocone : ∀ {s t : Option I} (h : W.stages.IsSucc s t), (chain h).CoconeAt (c.obj t)
  leg_zero : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
    (cocone h).leg 0 = c.map (W.stages.le_of_lt h.left)

namespace StepChains

variable {c : TChainFrom C W X} (B : c.StepChains)

/-! ### Blocks -/

/-- The chain `b_s = b_{s,s⁺}` of the block of a stage `s` with a successor:
`(b_s)_0 = c_s → (b_s)_1 → ⋯`, for the chosen successor `s⁺` of `s`. -/
noncomputable def blockChain {s : Option I} (hs : W.stages.HasSucc s) : ChainFrom C (c.obj s) :=
  B.chain (W.stages.succ_isSucc hs)

/-- The cocone of the block of a stage `s` with a successor `s⁺`: the given cocone under `b_s`
with vertex `c_{s⁺}` and legs `ρ_n`. -/
noncomputable def blockCocone {s : Option I} (hs : W.stages.HasSucc s) :
    (B.blockChain hs).CoconeAt (c.obj (W.stages.succ hs)) :=
  B.cocone (W.stages.succ_isSucc hs)

/-- The composite `x_{n,m}` of the steps of the block `b_s` from `n` to `m`
(`def:chain-composite`). -/
noncomputable def blockUp {s : Option I} (hs : W.stages.HasSucc s) {n m : Nat} (h : n ≤ m) :
    C.Hom ((B.blockChain hs).obj n) ((B.blockChain hs).obj m) :=
  chainUp (B.blockChain hs).obj (B.blockChain hs).step h

/-! ### The stages, and the morphisms within and out of a block -/

/-- The object of the refined chain at the lexicographic stage `(s, n)`: `c_s` for `n = 0`, and
the object `(b_s)_{k+1}` of the block for `n = k + 1`; by cases on `n`. -/
noncomputable def lexObj : W.stages.LexStage → C.Obj
  | ⟨s, 0, _⟩ => c.obj s
  | ⟨_, k + 1, v⟩ => (B.blockChain (v.resolve_left (Nat.succ_ne_zero k))).next k

/-- The morphism of the refined chain from `(s, n)` to `(s, n')` within the block of `s`, for
`n ≤ n'`: the identity of `c_s` for `n = n' = 0`, and otherwise the composite `x_{n,n'}` of the
steps of `b_s`; by cases on `n` and `n'`. -/
noncomputable def lexWithin (s : Option I) : (n n' : Nat) → (v : n = 0 ∨ W.stages.HasSucc s) →
    (v' : n' = 0 ∨ W.stages.HasSucc s) → n ≤ n' →
      C.Hom (B.lexObj ⟨s, n, v⟩) (B.lexObj ⟨s, n', v'⟩)
  | 0, 0, _, _, _ => C.id (c.obj s)
  | 0, k' + 1, _, v', h => B.blockUp (v'.resolve_left (Nat.succ_ne_zero k')) h
  | k + 1, 0, _, _, h => absurd h (Nat.not_succ_le_zero k)
  | _ + 1, k' + 1, _, v', h => B.blockUp (v'.resolve_left (Nat.succ_ne_zero k')) h

/-- The morphism out of the block of `s`, from the lexicographic stage `p = (s, n)` to the object
`c_r` of `c` at a stage `r > s`: `c_{s,r}` for `n = 0`, and `c_{s⁺,r} ∘ ρ_n` for `n = k + 1`, where
`s⁺ ≤ r` since `s⁺` is the successor of `s`. -/
noncomputable def lexExit : (p : W.stages.LexStage) → (r : Option I) → W.stages.lt p.stage r →
    C.Hom (B.lexObj p) (c.obj r)
  | ⟨_, 0, _⟩, _, h => c.map (W.stages.le_of_lt h)
  | ⟨_, k + 1, v⟩, r, h => C.comp
      (c.map ((W.stages.succ_isSucc (v.resolve_left (Nat.succ_ne_zero k))).right r h))
      ((B.blockCocone (v.resolve_left (Nat.succ_ne_zero k))).leg (k + 1))

/-- The morphism into the lexicographic stage `q = (s', n')` from the start `(s', 0)` of its
block, whose object is `c_{s'}`: the morphism within the block from `0` to `n'`. -/
noncomputable def lexEntry (q : W.stages.LexStage) : C.Hom (c.obj q.stage) (B.lexObj q) :=
  B.lexWithin q.stage 0 q.pos (Or.inl rfl) q.valid (Nat.zero_le q.pos)

/-- The identity from the object `(b_s)_n` of the block to the object of the refined chain at
`(s, n)`. The two objects are equal by definition for `n = 0` and for `n = k + 1` separately, so the
identity is given by cases on `n`. -/
noncomputable def blockHom {s : Option I} (hs : W.stages.HasSucc s) :
    (n : Nat) → C.Hom ((B.blockChain hs).obj n) (B.lexObj (W.stages.lexAt hs n))
  | 0 => C.id (c.obj s)
  | k + 1 => C.id ((B.blockChain hs).next k)

/-- Composing with `blockHom` is injective: two morphisms out of the object at `(s, n)` that agree
after `blockHom` are equal, since `blockHom` is an identity in each case of `n`. It is used in Step
3 of the proofs of `cor:transfinite-composite` and `cor:transfinite-composite-model`. -/
theorem comp_blockHom_inj {s : Option I} (hs : W.stages.HasSucc s) (n : Nat) {Z : C.Obj}
    (f g : C.Hom (B.lexObj (W.stages.lexAt hs n)) Z)
    (h : C.comp f (B.blockHom hs n) = C.comp g (B.blockHom hs n)) : f = g := by
  cases n with
  | zero => exact Eq.trans (C.comp_id f).symm (Eq.trans h (C.comp_id g))
  | succ k => exact Eq.trans (C.comp_id f).symm (Eq.trans h (C.comp_id g))

/-! ### Laws of the morphisms within and out of a block -/

/-- The morphism within a block from `n` to `n` is the identity: by definition for `n = 0`, and by
`chainUp_refl` for `n ≥ 1`. -/
theorem lexWithin_refl (s : Option I) (n : Nat) (v : n = 0 ∨ W.stages.HasSucc s) :
    B.lexWithin s n n v v (Nat.le_refl n) = C.id (B.lexObj ⟨s, n, v⟩) := by
  cases n with
  | zero => rfl
  | succ k => exact chainUp_refl (C := C) _ _ (k + 1)

/-- Morphisms within a block compose: for `n ≤ n' ≤ n''`, the morphism from `n'` to `n''` after
the morphism from `n` to `n'` is the morphism from `n` to `n''`. If `n' = 0` the first morphism is
the identity of `c_s`; otherwise this is `chainUp_trans` (`lem:chain-composite`). -/
theorem lexWithin_comp (s : Option I) (n n' n'' : Nat) (v : n = 0 ∨ W.stages.HasSucc s)
    (v' : n' = 0 ∨ W.stages.HasSucc s) (v'' : n'' = 0 ∨ W.stages.HasSucc s) (h₁ : n ≤ n')
    (h₂ : n' ≤ n'') :
    C.comp (B.lexWithin s n' n'' v' v'' h₂) (B.lexWithin s n n' v v' h₁)
      = B.lexWithin s n n'' v v'' (Nat.le_trans h₁ h₂) := by
  cases n with
  | zero =>
    cases n' with
    | zero =>
      cases n'' with
      | zero => exact C.comp_id _
      | succ _ => exact C.comp_id _
    | succ k' =>
      cases n'' with
      | zero => exact absurd h₂ (Nat.not_succ_le_zero k')
      | succ _ => exact chainUp_trans (C := C) _ _ h₁ h₂
  | succ k =>
    cases n' with
    | zero => exact absurd h₁ (Nat.not_succ_le_zero k)
    | succ k' =>
      cases n'' with
      | zero => exact absurd h₂ (Nat.not_succ_le_zero k')
      | succ _ => exact chainUp_trans (C := C) _ _ h₁ h₂

/-- Leaving a block after moving within it is leaving it: for `n ≤ n'` and `s < r`, the morphism
from `(s, n')` to `c_r` after the morphism from `(s, n)` to `(s, n')` is the morphism from `(s, n)`
to `c_r`. For `n' ≥ 1` this is `ρ_{n'} ∘ x_{n,n'} = ρ_n` (`lem:chain-cocone-composite`), and for
`n = 0` moreover `ρ_0 = c_{s,s⁺}` and `c_{s⁺,r} ∘ c_{s,s⁺} = c_{s,r}`. -/
theorem lexExit_within (s : Option I) (n n' : Nat) (v : n = 0 ∨ W.stages.HasSucc s)
    (v' : n' = 0 ∨ W.stages.HasSucc s) (hn : n ≤ n') (r : Option I) (hr : W.stages.lt s r) :
    C.comp (B.lexExit ⟨s, n', v'⟩ r hr) (B.lexWithin s n n' v v' hn)
      = B.lexExit ⟨s, n, v⟩ r hr := by
  cases n' with
  | zero =>
    cases n with
    | zero => exact C.comp_id _
    | succ k => exact absurd hn (Nat.not_succ_le_zero k)
  | succ k' =>
    have hs : W.stages.HasSucc s := v'.resolve_left (Nat.succ_ne_zero k')
    have hleg : C.comp ((B.blockCocone hs).leg (k' + 1)) (B.blockUp hs hn)
        = (B.blockCocone hs).leg n :=
      (B.blockCocone hs).leg_chainUp hn
    have hassoc : C.comp (C.comp (c.map ((W.stages.succ_isSucc hs).right r hr))
          ((B.blockCocone hs).leg (k' + 1))) (B.blockUp hs hn)
        = C.comp (c.map ((W.stages.succ_isSucc hs).right r hr))
          (C.comp ((B.blockCocone hs).leg (k' + 1)) (B.blockUp hs hn)) :=
      C.assoc _ _ _
    cases n with
    | zero =>
      have hzero : (B.blockCocone hs).leg 0
          = c.map (W.stages.le_of_lt (W.stages.succ_isSucc hs).left) :=
        B.leg_zero (W.stages.succ_isSucc hs)
      have hcomp : C.comp (c.map ((W.stages.succ_isSucc hs).right r hr))
            (c.map (W.stages.le_of_lt (W.stages.succ_isSucc hs).left))
          = c.map (W.stages.le_of_lt hr) :=
        c.map_comp _ _ _
      refine Eq.trans hassoc ?_
      refine Eq.trans (congrArg (C.comp (c.map ((W.stages.succ_isSucc hs).right r hr)))
        (hleg.trans hzero)) ?_
      exact hcomp
    | succ _ =>
      refine Eq.trans hassoc ?_
      exact congrArg (C.comp (c.map ((W.stages.succ_isSucc hs).right r hr))) hleg

/-- Leaving a block after entering it at its start is the morphism of `c`: for a lexicographic
stage `q = (s, n)` and `s < r`, the morphism from `q` to `c_r` after the morphism from `(s, 0)` to
`q` is `c_{s,r}`. It is the case `n = 0` of `lexExit_within`. -/
theorem lexExit_entry (q : W.stages.LexStage) (r : Option I) (hr : W.stages.lt q.stage r) :
    C.comp (B.lexExit q r hr) (B.lexEntry q) = c.map (W.stages.le_of_lt hr) :=
  B.lexExit_within q.stage 0 q.pos (Or.inl rfl) q.valid (Nat.zero_le q.pos) r hr

/-- The morphisms of `c` compose with leaving a block: for a lexicographic stage `p = (s, n)`,
`s < r` and `r ≤ r'`, the morphism `c_{r,r'}` after the morphism from `p` to `c_r` is the morphism
from `p` to `c_{r'}`, by the composition law of `c`. -/
theorem map_lexExit (p : W.stages.LexStage) (r r' : Option I) (hr : W.stages.lt p.stage r)
    (hrr : W.stages.le r r') :
    C.comp (c.map hrr) (B.lexExit p r hr) = B.lexExit p r' (W.stages.lt_of_lt_of_le hr hrr) := by
  cases p with
  | mk s n v =>
    cases n with
    | zero => exact c.map_comp _ _ _
    | succ k =>
      have hs : W.stages.HasSucc s := v.resolve_left (Nat.succ_ne_zero k)
      have hcomp : C.comp (c.map hrr) (c.map ((W.stages.succ_isSucc hs).right r hr))
          = c.map ((W.stages.succ_isSucc hs).right r' (W.stages.lt_of_lt_of_le hr hrr)) :=
        c.map_comp _ _ _
      refine Eq.trans (C.assoc _ _ _).symm ?_
      exact congrArg (fun t => C.comp t ((B.blockCocone hs).leg (k + 1))) hcomp

end StepChains

end TChainFrom

end HomotopyHypothesis.CategoryTheory
