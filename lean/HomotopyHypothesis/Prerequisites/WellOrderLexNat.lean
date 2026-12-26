import HomotopyHypothesis.Prerequisites.WellOrderLex

/-!
# The lexicographic stages of the natural numbers

This file proves that every natural number `n` has the successor `n + 1` in the well-ordered set
`ℕ` (`WellOrder.nat_hasSucc`). Consequently every pair of natural numbers is a lexicographic stage
of `ℕ`, and the lexicographic stages of `ℕ` are ordered lexicographically as pairs
(`lem:nat-pairs-lex-stages`). The lemma belongs to the subsection "Lexicographic stages" of the
blueprint section "Well-ordered sets" (`sec:well-orders`) of the Prerequisites chapter, whose other
results are in `Prerequisites/WellOrderLex.lean`.

## Background

Recall from `Prerequisites/WellOrder.lean` that `WellOrder.nat` is `ℕ` with its usual order
(`def:nat-well-order`), and that `W.IsSucc s t` says that `t` is the successor of `s` in a
well-ordered set `W`: `s < t`, and every `r` with `s < r` satisfies `t ≤ r`
(`def:succ-limit-stage` (1)). Recall from `Prerequisites/WellOrderLex.lean` that `W.HasSucc s` says
that `s` has a successor in `W`, and that a pair `(s, m)` of an element `s` and a natural number
`m` is a lexicographic stage of `W` when `m = 0` or `s` has a successor (`def:lex-stages`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory.WellOrder

/-- **Every natural number has a successor** (`lem:nat-pairs-lex-stages`). For every natural number `n`,
the number `n + 1` is the successor of `n` in the well-ordered set `ℕ`: `n < n + 1`, and every
natural number `r` with `n < r` satisfies `n + 1 ≤ r` (`def:succ-limit-stage` (1)). -/
theorem nat_hasSucc (n : Nat) : WellOrder.nat.HasSucc n := by
  refine ⟨n + 1, Nat.lt_succ_self n, ?_⟩
  intro r hr
  have h : n + 1 ≤ r := Nat.succ_le_of_lt hr
  cases Nat.lt_or_eq_of_le h with
  | inl hlt => exact Or.inl hlt
  | inr heq => exact Or.inr heq

end HomotopyHypothesis.CategoryTheory.WellOrder
