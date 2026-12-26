import HomotopyHypothesis.CoheratorFillers.Key
import HomotopyHypothesis.CoheratorFillers.VerticalCell

/-!
# The filler set of an Ara coherator

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property and `χ` an admissible contraction of `𝒜`, with the composition operations
`𝒪^id` of `𝒜` along its identity. This file defines the filler set `Φ^𝒜` of `𝒜` (blueprint
`def:coherator-filler-set`) and proves its recursion equation and its uniqueness
(`lem:coherator-filler-set-recursion`). The value of `Φ^𝒜` at a marked generator `(X, S)` is the
filler of `𝒜` `F_Ψ(X, S)` relative to the filler set `Ψ` of the values of `Φ^𝒜` at the marked
generators of smaller key.

The definition passes through the filler sets `Φ^𝒜_{<(D,e)}` below the pairs `(D, e)`, defined by
recursion on `D` and, for a fixed `D`, by recursion on `e`. The filler set `Φ^𝒜_{<(0,e)}` is defined
at no marked generator; `Φ^𝒜_{<(D+1,0)} = Φ^𝒜_{<(D,D+1)}`; and `Φ^𝒜_{<(D+1,e+1)}` agrees with
`Φ^𝒜_{<(D+1,e)}` except at the marked generators `(X, S)` of key `(D + 1, e)`, where its value is
`F_Ψ(X, S)` with `Ψ = Φ^𝒜_{<(D+1,e)}`. Then `Φ^𝒜(X, S) = F_Ψ(X, S)` with `Ψ = Φ^𝒜_{<(D,e)}` and
`(D, e) = key(X, S)`. The results are: `Φ^𝒜_{<(D,e)}` is the restriction of `Φ^𝒜` to the marked
generators of key less than `(D, e)` (part (a) of the lemma); the recursion equation
`Φ^𝒜(X, S) = F_Ψ(X, S)` with `Ψ = Φ^𝒜_{<(X,S)}`, the restriction of `Φ^𝒜` to the marked generators
of key less than `key(X, S)` (part (b)); and `Φ^𝒜` is the only filler set that is defined at every
marked generator and satisfies the recursion equation (part (c)).

The formalization follows the blueprint, with the encodings of
`rem:coherator-filler-set-encoding`. Both recursions are structural recursions on the natural
numbers, the inner one nested in the outer, written as applications of `Nat.rec`, so that the
defining equations of the blueprint hold by definition; the inner recursion is `fillersBelowAux`,
and its step is `extendAtKey`. The order of the keys is not encoded into one natural number, and
the definition does not use the well-foundedness of the order of keys; only the proof of part (c)
does. For `X ∈ Gen^𝒜_{T,n}`, the condition `key(X, S) = (D, e)` is tested through the two equations
`n + 1 = D` and `n + 1 - ℓ(S) = e`. The restriction `Φ_{<(X,S)}` takes the marking `S` and the
dimension `n` of `X` as arguments, not `X`, since the key of `(X, S)` depends on `X` only through
`n`. The definitions take the hypothesis `hA` on the dimension property because the filler of `𝒜`
does (`VerticalCell.lean`): the vertical table and the filler through it are formed with it.

The definitions are `FillerSet.restrictBefore` (`def:filler-set-before`), `AraCoherator.extendAtKey`, `AraCoherator.fillersBelowAux` and
`AraCoherator.fillersBelow` (`def:fillers-below`), and `AraCoherator.coheratorFillerSet`
(`def:coherator-filler-set`); the results are `AraCoherator.fillersBelow_eq_restrict`, `AraCoherator.coheratorFillerSet_recursion`
and `AraCoherator.eq_coheratorFillerSet` (parts (a), (b) and (c) of
`lem:coherator-filler-set-recursion`). The restriction is stated over every presented extension;
the remaining lemmas are defining equations, for rewriting. The recursion starts with the empty
filler set (`FillerSet.empty`, `def:empty-filler-set`), and the proof of part (a) uses
`FillerSet.restrict_congr`, both in `RelativeCylinder/FillerSets.lean`.

## Background

A globular completion (`IsCompletion Θ`, in `Globular/Completion.lean`, blueprint
`def:completion`) is a globular extension `Θ` with a morphism of globular extensions to every
globular extension and exactly one two-cell between any two such morphisms. A presented extension
`𝒜` over `Θ` (`PresentedExt`, `def:presented-extension`) has sets `Gen^𝒜_{T,n}` of generators
(`𝓐.Gen T n`); the hypothesis `hA` says that every generator of arity table `T` and dimension `n`
satisfies `dim T ≤ n + 1` (`def:generator-dimension-property`), and `χ` is an admissible contraction
of `𝒜` (`def:admissible-contraction`). The composition operations `𝒪^id` of `𝒜` (`coheratorOps χ`,
in `CoheratorFillers/Occurrences.lean`, `def:coherator-ops`) are the operations of `𝒜` along its
identity (`def:extension-ops`).

A filler set `Φ` on `𝒜` for `𝒪^id` (`FillerSet`, in `RelativeCylinder/FillerSets.lean`, blueprint
`def:filler-set`) assigns to every marked generator `(X, S)`, with `X ∈ Gen^𝒜_{T,n}` and `S` a
marking of `T`, either nothing or an `(n+2)`-cell `Φ(X, S)` of the chosen relative cylinder `J_S`;
the value `Φ.val X S` is `none` for nothing and `some x` for the cell `x`. The restriction `Φ|_P` of
`Φ` to a set `P` of marked generators (`FillerSet.restrict`) has the value `Φ(X, S)` at
`(X, S) ∈ P` and nothing elsewhere.

The key of a marked generator `(X, S)` with `X ∈ Gen^𝒜_{T,n}` (`S.key n`, in
`CoheratorFillers/Key.lean`, blueprint `def:marked-key` and `rem:marked-key-coherator`) is the pair `(n + 1, n + 1 - ℓ(S))`, an
element of the well-ordered set `Lex(ℕ)` of the lexicographic stages of `ℕ` (`def:lex-stages`),
where `ℓ(S)` is the least mark dimension of `S` and the subtraction is truncated. A pair `(D, e)` is
written `WellOrder.nat.lexAt (WellOrder.nat_hasSucc D) e` as an element of `Lex(ℕ)`, and its order
is `WellOrder.nat.lexLt`: `(D', e') < (D, e)` if `D' < D`, or `D' = D` and `e' < e`. The marked
generator `(X', S')`, with `X'` of dimension `n'`, has a smaller key than `(X, S)` when
`S'.KeyLt n' S n`. The filler of `𝒜` `F_Ψ(X, S)` at `(X, S)` relative to a filler set `Ψ`
(`coheratorFiller hΘ hA χ Ψ X S`, in `CoheratorFillers/VerticalCell.lean`, blueprint
`def:coherator-filler`) is the filler of `(X, S)` through the vertical cell relative to `Ψ`, an
`(n+2)`-cell of `J_S`; it is defined for every filler set `Ψ`.
-/
set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace FillerSet

variable {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Restriction to the marked generators of smaller key** (blueprint `def:filler-set-before`).
Let `E` be a presented extension, `O` composition operations on `E`, `Φ` a filler set on `E` for
`O`, `S` a marking of a table `T` and `n` a natural number. The filler set `Φ.restrictBefore S n` is
the restriction of `Φ` to the marked generators `(X', S')`, with `X' ∈ Gen_{T',n'}`, such that
`key_{n'}(S') < key_n(S)` (`def:marked-key` (2)). For `X ∈ Gen_{T,n}` it is written `Φ_{<(X,S)}`:
the restriction of `Φ` to the marked generators of key less than `key(X, S)`.

The key of `(X, S)` depends on `X` only through its dimension `n`, so the arguments are the
marking `S` and the number `n` (`rem:coherator-filler-set-encoding`). -/
noncomputable def restrictBefore (Φ : FillerSet E O) {T : Table} (S : T.Marking) (n : Nat) : FillerSet E O :=
  Φ.restrict (fun {_} {n'} _ S' => S'.KeyLt n' S n)

/-- The defining equation of `Φ_{<(X,S)}`, for rewriting: for `X ∈ Gen_{T,n}` and a marked
generator `(W, S')` with `W` of dimension `n'`, the value at `(W, S')` is `Φ(W, S')` if
`key(W, S') < key(X, S)`, and nothing otherwise. -/
theorem restrictBefore_val (Φ : FillerSet E O) {T : Table} (S : T.Marking) (n : Nat) {T' : Table} {n' : Nat}
    (W : E.Gen T' n') (S' : T'.Marking) :
    (Φ.restrictBefore S n).val W S' = (open Classical in if S'.KeyLt n' S n then Φ.val W S' else none) :=
  rfl

end FillerSet

namespace AraCoherator

/-- **The extension of a filler set at a pair** (blueprint `def:fillers-below` (1)). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `Φ` a filler set on `𝒜` for `𝒪^id` and `D`, `e`
natural numbers. The extension `ext_{(D,e)}(Φ)` of `Φ` at `(D, e)` takes, at a marked generator
`(X, S)` with `X ∈ Gen^𝒜_{T,n}`, the value `F_Φ(X, S)` (the filler of `𝒜` relative to `Φ`) if
`n + 1 = D` and `(n + 1) - ℓ(S) = e`, and the value of `Φ` otherwise. The subtraction is truncated.
The two equations say that `key(X, S) = (D, e)` (`rem:coherator-filler-set-encoding`). -/
noncomputable def extendAtKey (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (Φ : FillerSet 𝓐 (coheratorOps χ)) (D e : Nat) : FillerSet 𝓐 (coheratorOps χ) :=
  ⟨fun {_} {n} X S =>
    if n + 1 = D ∧ n + 1 - S.leastDim = e then some (coheratorFiller hΘ hA χ Φ X S) else Φ.val X S⟩

/-- The defining equation of `ext_{(D,e)}(Φ)`, for rewriting. -/
theorem extendAtKey_val (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (Φ : FillerSet 𝓐 (coheratorOps χ)) (D e : Nat) {T : Table} {n : Nat} (X : 𝓐.Gen T n)
    (S : T.Marking) :
    (extendAtKey hΘ hA χ Φ D e).val X S =
      if n + 1 = D ∧ n + 1 - S.leastDim = e then some (coheratorFiller hΘ hA χ Φ X S) else Φ.val X S :=
  rfl

/-- **The inner recursion** of `def:fillers-below` (2), for a fixed first entry `D`. Under the
hypotheses of `extendAtKey`, and starting from a filler set `Φ₀` on `𝒜` for `𝒪^id`, its value at
`e` is obtained from `Φ₀` by taking the extensions at the pairs `(D, 0), (D, 1), …, (D, e - 1)` in
turn: the value at `0` is `Φ₀`, and the value at `e + 1` is the extension at `(D, e)` of the value
at `e`. With `D + 1` in place of `D` and `Φ₀ = Φ^𝒜_{<(D,D+1)}`, its value at `e` is
`Φ^𝒜_{<(D+1,e)}` (`rem:coherator-filler-set-encoding`). -/
noncomputable def fillersBelowAux (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D : Nat)
    (Φ₀ : FillerSet 𝓐 (coheratorOps χ)) (e : Nat) : FillerSet 𝓐 (coheratorOps χ) :=
  Nat.rec (motive := fun _ => FillerSet 𝓐 (coheratorOps χ)) Φ₀
    (fun e Φ => extendAtKey hΘ hA χ Φ D e) e

/-- The inner recursion at `0` is the starting filler set `Φ₀`. -/
theorem fillersBelowAux_zero (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D : Nat)
    (Φ₀ : FillerSet 𝓐 (coheratorOps χ)) : fillersBelowAux hΘ hA χ D Φ₀ 0 = Φ₀ := rfl

/-- The inner recursion at `e + 1` is the extension at `(D, e)` of its value at `e`. -/
theorem fillersBelowAux_succ (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D : Nat)
    (Φ₀ : FillerSet 𝓐 (coheratorOps χ)) (e : Nat) :
    fillersBelowAux hΘ hA χ D Φ₀ (e + 1)
      = extendAtKey hΘ hA χ (fillersBelowAux hΘ hA χ D Φ₀ e) D e := rfl

/-- **The filler sets below a pair** (blueprint `def:fillers-below` (2)). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜` and `D`, `e` natural numbers. The filler set
`Φ^𝒜_{<(D,e)}` on `𝒜` for `𝒪^id` is defined by recursion on `D`: `Φ^𝒜_{<(0,e)}` is defined at no
marked generator, and `Φ^𝒜_{<(D+1,e)}` is the value at `e` of the inner recursion `fillersBelowAux`
started at `Φ^𝒜_{<(D,D+1)}`. By `fillersBelow_eq_restrict` it is the restriction of `Φ^𝒜` to the
marked generators of key less than `(D, e)`. -/
noncomputable def fillersBelow (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D : Nat) :
    Nat → FillerSet 𝓐 (coheratorOps χ) :=
  Nat.rec (motive := fun _ => Nat → FillerSet 𝓐 (coheratorOps χ))
    (fun _ => FillerSet.empty _ _) (fun D ih => fillersBelowAux hΘ hA χ (D + 1) (ih (D + 1))) D

/-- The filler set `Φ^𝒜_{<(0,e)}` is the empty filler set (`def:fillers-below` (2)). -/
theorem fillersBelow_zero (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (e : Nat) :
    fillersBelow hΘ hA χ 0 e = FillerSet.empty _ _ := rfl

/-- The equation `Φ^𝒜_{<(D+1,0)} = Φ^𝒜_{<(D,D+1)}` of `def:fillers-below` (2). -/
theorem fillersBelow_succ_zero (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D : Nat) :
    fillersBelow hΘ hA χ (D + 1) 0 = fillersBelow hΘ hA χ D (D + 1) := rfl

/-- The equation of `def:fillers-below` (2) at `(D + 1, e + 1)`: the filler set
`Φ^𝒜_{<(D+1,e+1)}` is the extension `ext_{(D+1,e)}(Φ^𝒜_{<(D+1,e)})` of `Φ^𝒜_{<(D+1,e)}` at
`(D + 1, e)`. -/
theorem fillersBelow_succ_succ (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D e : Nat) :
    fillersBelow hΘ hA χ (D + 1) (e + 1)
      = extendAtKey hΘ hA χ (fillersBelow hΘ hA χ (D + 1) e) (D + 1) e := rfl

/-- **The filler set of an Ara coherator** (blueprint `def:coherator-filler-set`). Let
`Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property and `χ` an admissible contraction of `𝒜`. The filler set `Φ^𝒜` on `𝒜` for `𝒪^id` is
defined at every marked generator `(X, S)`, with the value
`Φ^𝒜(X, S) = F_Ψ(X, S)` for `Ψ = Φ^𝒜_{<(D,e)}`, where `D = n + 1` and `e = (n + 1) - ℓ(S)` for
`X ∈ Gen^𝒜_{T,n}` (truncated subtraction); the pair `(D, e)` is the key of `(X, S)`. -/
noncomputable def coheratorFillerSet (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) :
    FillerSet 𝓐 (coheratorOps χ) :=
  ⟨fun {_} {n} X S =>
    some (coheratorFiller hΘ hA χ (fillersBelow hΘ hA χ (n + 1) (n + 1 - S.leastDim)) X S)⟩

/-- The defining equation of the filler set `Φ^𝒜`, for rewriting. -/
theorem coheratorFillerSet_val (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) {T : Table}
    {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking) :
    (coheratorFillerSet hΘ hA χ).val X S
      = some (coheratorFiller hΘ hA χ (fillersBelow hΘ hA χ (n + 1) (n + 1 - S.leastDim)) X S) := rfl

/-- **The filler set below a pair is a restriction of `Φ^𝒜`** (blueprint
`lem:coherator-filler-set-recursion` (a)). Let `Θ` be a globular completion, `𝒜` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of
`𝒜` and `D`, `e` natural numbers. The filler set `Φ^𝒜_{<(D,e)}` is the restriction of `Φ^𝒜` to the
marked generators `(X, S)` of `𝒜` with `key(X, S) < (D, e)` in `Lex(ℕ)`.

In the statement, `S.key n` is `key(X, S)` for `X ∈ Gen^𝒜_{T,n}`, and
`lexAt (nat_hasSucc D) e` is the pair `(D, e)` as an element of `Lex(ℕ)`. The proof is an
induction on `D` with, in the successor case, an inner induction on `e`. -/
theorem fillersBelow_eq_restrict (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (D e : Nat) :
    fillersBelow hΘ hA χ D e = (coheratorFillerSet hΘ hA χ).restrict
      (fun {_} {n} _ S =>
        WellOrder.nat.lexLt (S.key n) (WellOrder.nat.lexAt (WellOrder.nat_hasSucc D) e)) := by
  revert e
  induction D with
  | zero =>
    -- Case `D = 0`: no key is less than `(0, e)`, since the first entry `n + 1` of a key is
    -- positive.
    intro e
    refine FillerSet.ext (fun {_} {n} X S => ?_)
    have hn : ¬ WellOrder.nat.lexLt (S.key n) (WellOrder.nat.lexAt (WellOrder.nat_hasSucc 0) e) :=
      fun h => Or.elim h (fun h₁ => Nat.not_lt_zero _ h₁) (fun h₂ => Nat.succ_ne_zero _ h₂.left)
    rw [FillerSet.restrict_def, ite_eq_right hn]
    rfl
  | succ D ih =>
    intro e
    induction e with
    | zero =>
      -- Case `(D + 1, 0)`: by definition and the induction hypothesis on `D`, the left side is the
      -- restriction to the keys less than `(D, D + 1)`. A key `(n + 1, m)` with `m ≤ n + 1` is less
      -- than `(D, D + 1)` exactly when `n + 1 ≤ D`, exactly when it is less than `(D + 1, 0)`.
      rw [fillersBelow_succ_zero, ih (D + 1)]
      refine FillerSet.restrict_congr _ _ _ (fun {_} {n} _ S => ?_)
      show (n + 1 < D ∨ (n + 1 = D ∧ n + 1 - S.leastDim < D + 1))
        ↔ (n + 1 < D + 1 ∨ (n + 1 = D + 1 ∧ n + 1 - S.leastDim < 0))
      constructor
      · intro h
        cases h with
        | inl h₁ => exact Or.inl (Nat.lt_succ_of_lt h₁)
        | inr h₂ => exact Or.inl (Nat.lt_succ_of_le (Nat.le_of_eq h₂.left))
      · intro h
        cases h with
        | inl h₁ =>
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₁) with
          | inl hlt => exact Or.inl hlt
          | inr heq =>
            exact Or.inr ⟨heq, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq heq))⟩
        | inr h₂ => exact absurd h₂.right (Nat.not_lt_zero _)
    | succ e ihe =>
      -- Case `(D + 1, e + 1)`, with the inner induction hypothesis at `(D + 1, e)`.
      refine FillerSet.ext (fun {_} {n} X S => ?_)
      rw [fillersBelow_succ_succ, extendAtKey_val]
      by_cases hk : n + 1 = D + 1 ∧ n + 1 - S.leastDim = e
      · -- The key of `(X, S)` is `(D + 1, e)`: the new value is `Φ^𝒜(X, S)` by the definition of
        -- `Φ^𝒜`, and `(D + 1, e) < (D + 1, e + 1)`.
        have hlt : WellOrder.nat.lexLt (S.key n)
            (WellOrder.nat.lexAt (WellOrder.nat_hasSucc (D + 1)) (e + 1)) :=
          Or.inr ⟨hk.left, Nat.lt_succ_of_le (Nat.le_of_eq hk.right)⟩
        rw [ite_eq_left hk, FillerSet.restrict_def, ite_eq_left hlt, coheratorFillerSet_val]
        have hfb : fillersBelow hΘ hA χ (n + 1) (n + 1 - S.leastDim)
            = fillersBelow hΘ hA χ (D + 1) e := by
          rw [hk.right, hk.left]
        rw [hfb]
      · -- The key of `(X, S)` is not `(D + 1, e)`: the value is that of `Φ^𝒜_{<(D+1,e)}`, and a key
        -- other than `(D + 1, e)` is less than `(D + 1, e)` exactly when it is less than
        -- `(D + 1, e + 1)`.
        rw [ite_eq_right hk, ihe, FillerSet.restrict_def, FillerSet.restrict_def]
        have hiff : (n + 1 < D + 1 ∨ (n + 1 = D + 1 ∧ n + 1 - S.leastDim < e))
            ↔ (n + 1 < D + 1 ∨ (n + 1 = D + 1 ∧ n + 1 - S.leastDim < e + 1)) := by
          constructor
          · intro h
            cases h with
            | inl h₁ => exact Or.inl h₁
            | inr h₂ => exact Or.inr ⟨h₂.left, Nat.lt_succ_of_lt h₂.right⟩
          · intro h
            cases h with
            | inl h₁ => exact Or.inl h₁
            | inr h₂ =>
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₂.right) with
              | inl hlt => exact Or.inr ⟨h₂.left, hlt⟩
              | inr heq => exact absurd ⟨h₂.left, heq⟩ hk
        by_cases hp : WellOrder.nat.lexLt (S.key n) (WellOrder.nat.lexAt (WellOrder.nat_hasSucc (D + 1)) e)
        · have hp' : WellOrder.nat.lexLt (S.key n)
              (WellOrder.nat.lexAt (WellOrder.nat_hasSucc (D + 1)) (e + 1)) := hiff.mp hp
          rw [ite_eq_left hp, ite_eq_left hp']
        · have hp' : ¬ WellOrder.nat.lexLt (S.key n)
              (WellOrder.nat.lexAt (WellOrder.nat_hasSucc (D + 1)) (e + 1)) := fun h => hp (hiff.mpr h)
          rw [ite_eq_right hp, ite_eq_right hp']

/-- **The recursion equation** (blueprint `lem:coherator-filler-set-recursion` (b)). Let
`Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property and `χ` an admissible contraction of `𝒜`. For every marked generator `(X, S)` of
`𝒜`, `Φ^𝒜(X, S) = F_Ψ(X, S)` with `Ψ = Φ^𝒜_{<(X,S)}`, the restriction of `Φ^𝒜` to the marked
generators of key less than `key(X, S)`. -/
theorem coheratorFillerSet_recursion (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) {T : Table}
    {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking) :
    (coheratorFillerSet hΘ hA χ).val X S
      = some (coheratorFiller hΘ hA χ ((coheratorFillerSet hΘ hA χ).restrictBefore S n) X S) := by
  rw [coheratorFillerSet_val, fillersBelow_eq_restrict]
  rfl

/-- **Uniqueness of the filler set of an Ara coherator** (blueprint
`lem:coherator-filler-set-recursion` (c)). Let `Θ` be a globular completion, `𝒜` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of
`𝒜` and `Φ` a filler set on `𝒜` for `𝒪^id` such that, for every marked generator `(X, S)` of `𝒜`,
the filler set `Φ` is defined at `(X, S)` and `Φ(X, S) = F_Ψ(X, S)` with `Ψ = Φ_{<(X,S)}`. Then
`Φ = Φ^𝒜`. The proof is an induction on keys (`lem:coherator-key-induction` (b)). -/
theorem eq_coheratorFillerSet (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (Φ : FillerSet 𝓐 (coheratorOps χ))
    (h : ∀ {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking),
      Φ.val X S = some (coheratorFiller hΘ hA χ (Φ.restrictBefore S n) X S)) :
    Φ = coheratorFillerSet hΘ hA χ := by
  have hall : ∀ {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking),
      Φ.val X S = (coheratorFillerSet hΘ hA χ).val X S := by
    intro T n X S
    -- Induction on keys: at `(X, S)`, the induction hypothesis makes the restrictions `Φ_{<(X,S)}`
    -- and `Φ^𝒜_{<(X,S)}` equal; the hypothesis on `Φ` and the recursion equation then conclude.
    refine keyLt_induction (fun X S => Φ.val X S = (coheratorFillerSet hΘ hA χ).val X S)
      (fun {_} {m} X S ih => ?_) X S
    have hr : Φ.restrictBefore S m = (coheratorFillerSet hΘ hA χ).restrictBefore S m := by
      refine FillerSet.ext (fun {_} {n'} W S' => ?_)
      rw [FillerSet.restrictBefore_val, FillerSet.restrictBefore_val]
      by_cases hk : S'.KeyLt n' S m
      · rw [ite_eq_left hk, ite_eq_left hk]
        exact ih W S' hk
      · rw [ite_eq_right hk, ite_eq_right hk]
    rw [h X S, coheratorFillerSet_recursion hΘ hA χ X S, hr]
  exact FillerSet.ext hall

end AraCoherator

end HomotopyHypothesis.Globular
