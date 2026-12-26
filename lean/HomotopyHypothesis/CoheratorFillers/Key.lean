import HomotopyHypothesis.Prerequisites.WellOrderLexNat
import HomotopyHypothesis.Tables.Markings
import HomotopyHypothesis.AraCoherator.Admissible

/-!
# The order on marked generators

This file formalizes the blueprint section "The order on marked generators"
(`sec:coheratorfillers-order`) of the chapter "Relative cylinders over Ara coherators". For a
marking `S` of a table `T` and a natural number `n`, the key of `S` in dimension `n` is the
lexicographic stage
`key_n(S) = (n + 1, (n + 1) - ℓ(S))`
of `ℕ` (`Table.Marking.key`, `def:marked-key` (1)), and the key of `S'` in dimension `n'` is
smaller than the key of `S` in dimension `n` when `key_{n'}(S') < key_n(S)` in `Lex(ℕ)`
(`Table.Marking.KeyLt`, `def:marked-key` (2)). The key of a marked generator `(X, S)` with
`X ∈ Gen_{T,n}` is `key_n(S)` (`rem:marked-key-coherator`). The results are the two parts of
`lem:coherator-key-order`, namely that a smaller dimension gives a smaller key
(`Table.Marking.keyLt_of_lt`) and that, in equal dimension `n`, a larger least mark dimension at
most `n + 1` gives a smaller key (`Table.Marking.keyLt_of_leastDim_lt`); and the two parts of
`lem:coherator-key-induction`, namely that having a smaller key is transitive (`Table.Marking.KeyLt.trans`) and admits induction over the
marked generators of every presented extension `𝒜` (`AraCoherator.keyLt_induction`). Later sections
of the chapter prove statements about the filler set of `𝒜` by this induction; the filler set itself
is defined by a recursion on the two entries of the key, not by this induction.

Two points of the formalization are recorded in `rem:marked-key-coherator`. The key is a function
of a marking and a number, not of a marked generator, since it depends on the generator only
through its dimension; so both parts of `lem:coherator-key-order` and part (a) of
`lem:coherator-key-induction` are stated for markings and numbers. The subtraction `(n + 1) - ℓ(S)` is
the truncated subtraction of natural numbers, which gives the second case `(n + 1, 0)` of
`def:marked-key` (1) when `ℓ(S) > n + 1`; that case never occurs for a marked generator of `𝒜` when
the generators of `𝒜` have the dimension property, by `lem:marking-least-dim-bound`. That every
natural number `D` has the successor `D + 1` in `ℕ` (`lem:nat-pairs-lex-stages`) is the theorem
`WellOrder.nat_hasSucc` of `Prerequisites/WellOrderLexNat.lean`; it makes every pair of natural
numbers a lexicographic stage.

## Background

Recall from `Prerequisites/WellOrderLex.lean` that a lexicographic stage of a well-ordered set `K`
(`WellOrder.LexStage`, `def:lex-stages`) is a pair `(s, m)` of an element `s ∈ K` (`stage`) and a
natural number `m` (`pos`) such that `m = 0` or `s` has a successor in `K` (`WellOrder.HasSucc`);
the stages form the well-ordered set `Lex(K)` under the lexicographic order
(`WellOrder.lexLt`): `(s', m') < (s, m)` if `s' < s`, or `s' = s` and `m' < m`. For an element `s`
with a successor, witnessed by `hs`, the stage `(s, m)` is `WellOrder.lexAt hs m`, and
`WellOrder.nat` is `ℕ` with its usual order (`def:nat-well-order`). Recall from
`Tables/Markings.lean` that the least mark dimension `ℓ(S)` of a marking `S` of a table `T`
(`Table.Marking.leastDim`, `def:marking-least-dim`) is the least `m ≤ dim T` such that some
`m`-cell of `[T]` is a mark of `S`, and `dim T + 1` if there is none. Finally, for a presented
extension `𝒜` over `Θ` (`PresentedExt`, `def:presented-extension`), `𝓐.Gen T n` is the set
`Gen^𝒜_{T,n}` of its generators of arity table `T` and dimension `n`, the output of such a generator
is an `(n + 1)`-cell, and `𝓐.HasDimensionProperty (fun _ _ _ => True)` says that the set of all
generators of `𝒜` has the dimension property: `dim T ≤ n + 1` for every generator of arity table `T`
and dimension `n` (`AraCoherator/Admissible.lean`, `def:generator-dimension-property`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

variable {Θ : GlobularExtension}

namespace Table.Marking

/-- **The key of a marking in dimension `n`** (`def:marked-key` (1)). For a marking `S` of a table
`T` and a natural number `n`, `key_n(S)` is the lexicographic stage
`(n + 1, (n + 1) - ℓ(S))` of `ℕ`. The subtraction is truncated, so the second entry is `0` when
`ℓ(S) > n + 1`. For a marked generator `(X, S)` with `X ∈ Gen_{T,n}`, the key `key(X, S)` of
`rem:marked-key-coherator` is `S.key n`. -/
noncomputable def key {T : Table} (S : T.Marking) (n : Nat) : WellOrder.nat.LexStage :=
  WellOrder.nat.lexAt (WellOrder.nat_hasSucc (n + 1)) (n + 1 - S.leastDim)

/-- The first entry of `key_n(S)` is `n + 1`, the dimension of the output of a generator of
dimension `n`. -/
theorem key_stage {T : Table} (S : T.Marking) (n : Nat) : (S.key n).stage = n + 1 := rfl

/-- The second entry of `key_n(S)` is `(n + 1) - ℓ(S)`, with truncated subtraction. -/
theorem key_pos {T : Table} (S : T.Marking) (n : Nat) : (S.key n).pos = n + 1 - S.leastDim := rfl

/-- **Having a smaller key** (`def:marked-key` (2)). For markings `S'` of a table `T'` and `S` of a
table `T` and natural numbers `n'` and `n`, the relation `key_{n'}(S') < key_n(S)` in `Lex(ℕ)`.
For marked generators `(X', S')` with `X' ∈ Gen_{T',n'}` and `(X, S)` with `X ∈ Gen_{T,n}`, it says
that `(X', S')` has a smaller key than `(X, S)` (`rem:marked-key-coherator`). -/
def KeyLt {T' T : Table} (S' : T'.Marking) (n' : Nat) (S : T.Marking) (n : Nat) : Prop :=
  WellOrder.nat.lexLt (S'.key n') (S.key n)

/-- The order of `lem:nat-pairs-lex-stages` on keys: `key_{n'}(S') < key_n(S)` exactly when
`n' + 1 < n + 1`, or `n' + 1 = n + 1` and `(n' + 1) - ℓ(S') < (n + 1) - ℓ(S)`. -/
theorem keyLt_def {T' T : Table} (S' : T'.Marking) (n' : Nat) (S : T.Marking) (n : Nat) :
    S'.KeyLt n' S n ↔
      n' + 1 < n + 1 ∨ (n' + 1 = n + 1 ∧ n' + 1 - S'.leastDim < n + 1 - S.leastDim) := Iff.rfl

/-- **A smaller dimension gives a smaller key** (`lem:coherator-key-order` (a)). Let `S'` and `S`
be markings of tables `T'` and `T`, and let `n' < n` be natural numbers. Then
`key_{n'}(S') < key_n(S)`. -/
theorem keyLt_of_lt {T' T : Table} (S' : T'.Marking) (S : T.Marking) {n' n : Nat} (h : n' < n) :
    S'.KeyLt n' S n :=
  Or.inl (Nat.succ_lt_succ h)

/-- **A larger least mark dimension gives a smaller key** (`lem:coherator-key-order` (b)). Let `S'`
and `S` be markings of tables `T'` and `T`, and `n` a natural number, such that
`ℓ(S) < ℓ(S') ≤ n + 1`. Then `key_n(S') < key_n(S)`. For a marked generator `(X', S')` with
`X' ∈ Gen^𝒜_{T',n}` of a presented extension `𝒜` whose generators have the dimension property, the
bound `ℓ(S') ≤ dim T' ≤ n + 1` holds by `lem:marking-least-dim-bound` (`leastDim_le_dim`). -/
theorem keyLt_of_leastDim_lt {T' T : Table} {n : Nat} (S' : T'.Marking) (S : T.Marking)
    (h : S.leastDim < S'.leastDim) (h' : S'.leastDim ≤ n + 1) : S'.KeyLt n S n := by
  -- The bound `ℓ(S') ≤ n + 1` makes neither subtraction truncated.
  have hlt : S.leastDim < n + 1 := Nat.lt_of_lt_of_le h h'
  exact Or.inr ⟨rfl, Nat.sub_lt_sub_left hlt h⟩

/-- **Having a smaller key is transitive** (`lem:coherator-key-induction` (a)). Let `S''`,
`S'` and `S` be markings of tables and `n''`, `n'` and `n` natural numbers. If
`key_{n''}(S'') < key_{n'}(S')` and `key_{n'}(S') < key_n(S)`, then `key_{n''}(S'') < key_n(S)`. -/
theorem KeyLt.trans {T'' T' T : Table} {S'' : T''.Marking} {S' : T'.Marking} {S : T.Marking}
    {n'' n' n : Nat} (h₁ : S''.KeyLt n'' S' n') (h₂ : S'.KeyLt n' S n) : S''.KeyLt n'' S n :=
  WellOrder.nat.lexLt_trans h₁ h₂

end Table.Marking

namespace AraCoherator

/-- **Induction on the key** (`lem:coherator-key-induction` (b)). Let `Θ` be a globular
extension, `𝒜` a presented extension over `Θ`, and `P` a property of the pairs `(X, S)` of a
generator `X ∈ Gen^𝒜_{T,n}` and a marking `S` of its arity table `T` (the table and the dimension
are implicit arguments of `P`). Suppose that for all `T`, `n`, `X ∈ Gen^𝒜_{T,n}` and markings `S`
of `T`, if `P` holds at every pair `(X', S')` with `X' ∈ Gen^𝒜_{T',n'}` and
`key_{n'}(S') < key_n(S)`, then `P` holds at `(X, S)`. Then `P` holds at every such pair. These
pairs are the marked generators of `𝒜`, and the hypothesis says that `P` holds at a marked
generator whenever it holds at every marked generator of smaller key. -/
theorem keyLt_induction {𝓐 : PresentedExt Θ}
    (P : {T : Table} → {n : Nat} → 𝓐.Gen T n → T.Marking → Prop)
    (h : ∀ {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking),
      (∀ {T' : Table} {n' : Nat} (X' : 𝓐.Gen T' n') (S' : T'.Marking),
        S'.KeyLt n' S n → P X' S') → P X S)
    {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking) : P X S := by
  -- The induction runs on the key `q`, not on the marked generators: the statement `Q(q)` of the
  -- blueprint proof is that `P` holds at every marked generator of key `q`, and it is proved by
  -- well-founded induction on `q` in `Lex(ℕ)`.
  have key : ∀ (q : WellOrder.nat.LexStage) {T : Table} {n : Nat} (X : 𝓐.Gen T n)
      (S : T.Marking), S.key n = q → P X S := by
    intro q
    induction q using (WellOrder.lexLt_wf WellOrder.nat).induction with
    | _ q ih =>
      intro T n X S hq
      refine h X S (fun X' S' hlt => ?_)
      have hlt' : WellOrder.nat.lexLt (S'.key _) q :=
        Eq.subst (motive := fun r => WellOrder.nat.lexLt (S'.key _) r) hq hlt
      exact ih (S'.key _) hlt' X' S' rfl
  exact key (S.key n) X S rfl

end AraCoherator

end HomotopyHypothesis.Globular
