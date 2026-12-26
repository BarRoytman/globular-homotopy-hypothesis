import HomotopyHypothesis.VerticalExtension.Ancestry

/-!
# Keys of marked generators and induction on keys

This file formalizes the first subsection of the section "What a filler reads, and the order" of the chapter
"The vertical extension" (`sec:verticalext-order`): the lexicographic order on triples of natural numbers and the
key `key_α(W, S)` of a marked generator `(W, S)` relative to an ancestry `α` (`def:vertical-key`), and induction on
keys (`lem:vertical-key-induction`). The key is `(0, 0, 0)` if `W` has no ancestor, and
`(ρ(g) + 1, generation(W), dim T_g + generation(W) - ℓ(S))` if `W` has the ancestor `g` of arity table `T_g`.

The formalization departs from the blueprint in two points, both recorded in `rem:vertical-key-levels`. The levels
of the generators of `𝓜` are a parameter `lv` of the key, an arbitrary natural number for every generator; the
chapter later takes the levels of the generators of the tower. The third entry is the truncated subtraction of
natural numbers, which is the case distinction in the blueprint definition of that entry.

The main declarations are `KeyLt`, `Ancestry.key` and `keyLt_induction`. The theorems `keyLt_def`,
`Ancestry.key_of_none` and `Ancestry.key_of_some` are unfolding equations with no blueprint node of their own; the
last two are the rewriting steps of the comparisons of keys in `Descent.lean`.

## Background

A presented extension `E` over `Θ` (`PresentedExt Θ`, `PresentedComplexes/Presented.lean`,
`def:presented-extension`) is a globular extension with a base `Θ → E.ext` and sets `E.Gen T n` of generators of
arity table `T` and dimension `n`. A marked generator of `E` (`def:filler-set`) is a pair `(W, S)` of a generator
`W ∈ Gen^E_{T,n}` and a marking `S` of `T`. An ancestry `α` of `E` over `𝓜` (`Ancestry 𝓜 E`, `Ancestry.lean`,
`def:ancestry`) assigns to every generator `W` of `E` an ancestor `ancestor(W)`, which is a generator of `𝓜` or
none, and a generation `generation(W)`, a natural number. The dimension `dim T` of a table `T` (`Table.dim`,
`Globular/TableLabels.lean`, `def:table-dim`) is its largest long label, and the least mark dimension `ℓ(S)` of a marking
`S` of `T` (`Table.Marking.leastDim`, `Tables/Markings.lean`, `def:marking-least-dim`) is the least `n ≤ dim T`
such that some `n`-cell of `[T]` is a mark of `S`, and `dim T + 1` if there is none.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

/-- **The lexicographic order on triples of natural numbers** (blueprint `def:vertical-key` (1)):
`(a', b', c') <_lex (a, b, c)` if `a' < a`, or `a' = a` and `b' < b`, or `a' = a`, `b' = b` and `c' < c`. A triple
`(a, b, c)` is the nested pair `(a, (b, c))`, so that `k.1`, `k.2.1` and `k.2.2` are its three entries. -/
def KeyLt (k' k : Nat × Nat × Nat) : Prop :=
  k'.1 < k.1 ∨ (k'.1 = k.1 ∧ (k'.2.1 < k.2.1 ∨ (k'.2.1 = k.2.1 ∧ k'.2.2 < k.2.2)))

/-- The unfolding equation of `KeyLt`, for rewriting. -/
theorem keyLt_def (k' k : Nat × Nat × Nat) :
    KeyLt k' k ↔ (k'.1 < k.1 ∨ (k'.1 = k.1 ∧ (k'.2.1 < k.2.1 ∨ (k'.2.1 = k.2.1 ∧ k'.2.2 < k.2.2)))) := Iff.rfl

variable {𝓜 E : PresentedExt Θ}

/-- **The key of a marked generator** (blueprint `def:vertical-key` (2)). Let `Θ` be a globular extension, `𝓜` and `E`
presented extensions over `Θ`, `ρ` (the argument `lv`) a level function, assigning a natural number `ρ(g)`, the level
of `g`, to every generator `g` of `𝓜`, and `α` an ancestry of `E` over `𝓜`. The key of a marked generator `(W, S)` of
`E` relative to `α` is `key_α(W, S) = (0, 0, 0)` if `W` has no ancestor, and
`key_α(W, S) = (ρ(g) + 1, generation(W), dim T_g + generation(W) - ℓ(S))` if `ancestor(W) = g` and `g` has the arity
table `T_g`. The subtraction is truncated at `0`, which is the second case of the third entry in the blueprint
(`rem:vertical-key-levels`). The ancestor is matched as the triple `⟨T_g, n_g, g⟩` of `Ancestry.ancestor`. -/
noncomputable def Ancestry.key (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E) {T : Table} {n : Nat}
    (W : E.Gen T n) (S : T.Marking) : Nat × Nat × Nat :=
  match A.ancestor W with
  | none => (0, 0, 0)
  | some ⟨T₀, _, g⟩ => (lv g + 1, A.generation W, T₀.dim + A.generation W - S.leastDim)

/-- The key of a marked generator `(W, S)` whose generator `W` has no ancestor is `(0, 0, 0)`; the first case of
`Ancestry.key`, for rewriting. -/
theorem Ancestry.key_of_none (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E)
    {T : Table} {n : Nat} (W : E.Gen T n) (S : T.Marking) (h : A.ancestor W = none) :
    A.key lv W S = (0, 0, 0) := by
  unfold Ancestry.key
  rw [h]

/-- The key of a marked generator `(W, S)` whose generator `W` has the ancestor `g` of arity table `T₀` is
`(ρ(g) + 1, generation(W), dim T₀ + generation(W) - ℓ(S))`; the second case of `Ancestry.key`, for rewriting. -/
theorem Ancestry.key_of_some (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E)
    {T : Table} {n : Nat} (W : E.Gen T n) (S : T.Marking) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀)
    (h : A.ancestor W = some ⟨T₀, n₀, g⟩) :
    A.key lv W S = (lv g + 1, A.generation W, T₀.dim + A.generation W - S.leastDim) := by
  unfold Ancestry.key
  rw [h]

/-- **Induction on keys** (blueprint `lem:vertical-key-induction`). Let `Q` be a property of triples of natural
numbers. Suppose that, for every triple `k`, if `Q` holds at every triple `k'` with `k' <_lex k`, then `Q` holds at
`k`. Then `Q` holds at every triple of natural numbers. -/
theorem keyLt_induction {Q : Nat × Nat × Nat → Prop}
    (h : ∀ k : Nat × Nat × Nat, (∀ k' : Nat × Nat × Nat, KeyLt k' k → Q k') → Q k) (k : Nat × Nat × Nat) :
    Q k := by
  -- Three nested strong inductions: on `a`; for fixed `a` on `b`, for all `c`; for fixed `a` and `b` on `c`.
  have main : ∀ a b c : Nat, Q (a, b, c) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        intro c
        induction c using Nat.strongRecOn with
        | ind c ihc =>
          -- The three cases of `(a', b', c') <_lex (a, b, c)` are covered by the three induction hypotheses, in order.
          refine h (a, b, c) (fun k' hk' => ?_)
          obtain ⟨a', b', c'⟩ := k'
          cases hk' with
          | inl ha => exact iha a' ha b' c'
          | inr hr =>
            obtain ⟨hae, hr⟩ := hr
            have hae' : a' = a := hae
            subst hae'
            cases hr with
            | inl hb => exact ihb b' hb c'
            | inr hc =>
              obtain ⟨hbe, hc⟩ := hc
              have hbe' : b' = b := hbe
              subst hbe'
              exact ihc c' hc
  obtain ⟨a, b, c⟩ := k
  exact main a b c

end VerticalExt

end HomotopyHypothesis.Globular
