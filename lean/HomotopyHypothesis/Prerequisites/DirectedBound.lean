import HomotopyHypothesis.Prerequisites.Directed
import HomotopyHypothesis.Prerequisites.Free

/-!
# Upper bounds of finite families in a directed set

This file formalizes the lemma `lem:directed-finite-bound` of the section "Directed sets"
(`sec:directed-sets`) of the Prerequisites chapter: in a directed set, every family of elements
indexed by a finite set has an upper bound. Finiteness is that of `def:finite-set`: every family
of natural numbers indexed by the set has an upper bound. The lemma serves the colimits of
diagrams of presheaves over a directed set (`Prerequisites/PresheafDirected.lean`), where finitely
many elements, or finitely many equations, are taken at one stage.

The proof is by contradiction. If a family `(i_v)_{v ∈ V}` has no upper bound, then above every
element `k` some `i_v` escapes, `i_v ≰ k`. Starting from the chosen element of the directed set and
passing each time to an upper bound of the current element and of the escaping `i_v` gives elements
`v_0, v_1, …` of `V` that are pairwise distinct; the family of natural numbers that is `n` at `v_n`
and `0` elsewhere then has no upper bound.

## Background

Recall from `Prerequisites/Directed.lean` that a directed set `O : DirectedOrder I` has a
reflexive, transitive relation `O.le` in which any two elements have an upper bound (`O.upper`) and
a chosen element `O.base`, and from `Prerequisites/Free.lean` that `IsFinite V` says that every
function `V → ℕ` has an upper bound.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

namespace DirectedOrder

variable {I : Type} (O : DirectedOrder I)

open Classical in
/-- **Upper bounds of finite families** (blueprint `lem:directed-finite-bound`): in a directed set
`I`, every family `(i_v)_{v ∈ V}` of elements indexed by a finite set `V` has an upper bound, an
element `k` with `i_v ≤ k` for every `v ∈ V`. The proof builds, from a family without upper bound,
pairwise distinct elements `v_0, v_1, …` of `V`, on which the family `v_n ↦ n` is unbounded. -/
theorem exists_upper_of_isFinite {V : Type} (hV : IsFinite V) (f : V → I) :
    ∃ k : I, ∀ v : V, O.le (f v) k := by
  refine Classical.byContradiction (fun hno => ?_)
  -- Above every element some member of the family escapes.
  have hstep : ∀ k : I, ∃ v : V, ¬ O.le (f v) k := by
    intro k
    refine Classical.byContradiction (fun h => hno ⟨k, fun v => ?_⟩)
    exact Classical.byContradiction (fun hv => h ⟨v, hv⟩)
  let esc : I → V := fun k => Classical.choose (hstep k)
  let nxt : I → I := fun k => Classical.choose (O.upper k (f (esc k)))
  have hle_next : ∀ k : I, O.le k (nxt k) := fun k =>
    (Classical.choose_spec (O.upper k (f (esc k)))).left
  have hesc_next : ∀ k : I, O.le (f (esc k)) (nxt k) := fun k =>
    (Classical.choose_spec (O.upper k (f (esc k)))).right
  have hesc_not : ∀ k : I, ¬ O.le (f (esc k)) k := fun k => Classical.choose_spec (hstep k)
  -- The increasing sequence of elements, and the escaping members above them.
  let stage : Nat → I := fun n => Nat.rec (motive := fun _ => I) O.base (fun _ k => nxt k) n
  have hmono : ∀ {m n : Nat}, m ≤ n → O.le (stage m) (stage n) := by
    intro m n h
    induction h with
    | refl => exact O.le_refl _
    | step _ ih => exact O.le_trans ih (hle_next _)
  let elt : Nat → V := fun n => esc (stage n)
  have hdistinct : ∀ {m n : Nat}, m < n → elt m ≠ elt n := by
    intro m n hmn he
    have h1 : O.le (f (elt m)) (stage (m + 1)) := hesc_next (stage m)
    have h2 : O.le (stage (m + 1)) (stage n) := hmono (Nat.succ_le_of_lt hmn)
    have h3 : O.le (f (elt n)) (stage n) :=
      Eq.subst (motive := fun w => O.le (f w) (stage n)) he (O.le_trans h1 h2)
    exact hesc_not (stage n) h3
  have hinj : ∀ m n : Nat, elt m = elt n → m = n := by
    intro m n he
    cases Nat.lt_or_ge m n with
    | inl h => exact absurd he (hdistinct h)
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl h' => exact h'.symm
      | inr h' => exact absurd he.symm (hdistinct h')
  -- The family of natural numbers that is `n` at `v_n` and `0` elsewhere is unbounded.
  let g : V → Nat := fun v => if h : ∃ n, elt n = v then Classical.choose h else 0
  have hg : ∀ n : Nat, g (elt n) = n := by
    intro n
    have h : ∃ m, elt m = elt n := ⟨n, rfl⟩
    have hg' : g (elt n) = Classical.choose h := dite_eq_left h
    exact Eq.trans hg' (hinj _ _ (Classical.choose_spec h))
  obtain ⟨N, hN⟩ := hV g
  have hbad : N + 1 ≤ N := Eq.subst (motive := fun t => t ≤ N) (hg (N + 1)) (hN (elt (N + 1)))
  exact Nat.not_succ_le_self N hbad

end DirectedOrder

end HomotopyHypothesis.CategoryTheory
