/-!
# Elementary facts

Facts that later chapters use without comment: equality of dependent pairs read through a family
of injective maps, the least number principle, and three facts about optional values. They have
no blueprint node, since on paper they go without saying; they are recorded here because the core
library of Lean does not state them in the form used.

`sigma_eq_of_map_eq` serves the comparison of cells of different dimensions: a cell of a presheaf
`X` is a pair `(k, x)` of a dimension and an element of `X(ι Dₖ)`, so two cells are elements of
`Σ k, X(ι Dₖ)`, and a morphism of presheaves injective at every globe is injective on such pairs.
`exists_least` serves the first stage of a presentation that contains a given element
(`RelCellComplex.stageRank`, `Models/Complex.lean`) and the counting of the new elements of the
stages of a chain (`Models/NewElements.lean`).

An optional value `o : Option α` is either `none` or `some a`, and `o.isSome` says that it is of
the second kind. Later chapters describe partial families of cells, such as the values of a
homotopy out of a cylinder and the values of a filler set, as functions with optional values, the
value `none` marking the cells where the family is undefined. The facts
`exists_eq_some_of_isSome`, `isSome_of_eq_some` and `not_isSome_of_eq_none` pass between a
defined value and the cell it names.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- Two dependent pairs whose images under a family of injective maps are equal are equal: if
`f_j : A_j → B_j` is injective for every `j`, and `(m, f_m(w))` and `(m', f_{m'}(w'))` are equal
as elements of `Σ j, B_j`, then `(m, w) = (m', w')` in `Σ j, A_j`. Proof: the first components
agree; then the second components are equal elements of `B_m`, so `w = w'` by injectivity of
`f_m`. No blueprint node. -/
theorem sigma_eq_of_map_eq {I : Type} {A B : I → Type} (f : (j : I) → A j → B j)
    (hf : ∀ j : I, Function.Injective (f j)) {m m' : I} {w : A m} {w' : A m'}
    (h : (⟨m, f m w⟩ : Σ j : I, B j) = ⟨m', f m' w'⟩) : (⟨m, w⟩ : Σ j : I, A j) = ⟨m', w'⟩ := by
  have h1 : m = m' := (Sigma.mk.inj h).left
  subst h1
  exact congrArg (Sigma.mk m) (hf m (eq_of_heq (Sigma.mk.inj h).right))

/-- The least number principle: if some natural number has the property `P`, then some `n` has
`P` and no `k < n` has it. Proof: by induction on a bound `N` for a number with the property.
Below `0` there is only `0` itself; below `N + 1`, either some `k ≤ N` has `P`, and the induction
hypothesis applies to it, or none does, and then the given number is least. No blueprint node. -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  have hb : ∀ N n, n ≤ N → P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
    intro N
    induction N with
    | zero =>
      intro n hn hp
      have h0 : n = 0 := Nat.le_antisymm hn (Nat.zero_le n)
      subst h0
      exact ⟨0, hp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ N ih =>
      intro n hn hp
      by_cases hlow : ∃ k, k ≤ N ∧ P k
      · exact Exists.elim hlow (fun k hk => ih k hk.left hk.right)
      · refine ⟨n, hp, fun k hk hpk => hlow ⟨k, ?_, hpk⟩⟩
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk hn)
  exact Exists.elim h (fun n hn => hb n n (Nat.le_refl n) hn)

/-- A defined optional value is `some a` for some `a`: if `o.isSome`, then `o = some a` for
some `a`. It names the cell of a defined value of a partial family of cells. -/
theorem exists_eq_some_of_isSome {α : Type} {o : Option α} (h : o.isSome) : ∃ a, o = some a := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some a => exact ⟨a, rfl⟩

/-- The optional value `some a` is defined. -/
theorem isSome_of_eq_some {α : Type} {o : Option α} {a : α} (h : o = some a) : o.isSome := by
  subst h
  rfl

/-- The optional value `none` is not defined. It turns the statement that a partial family of
cells has no value at a cell into a contradiction with a defined value there. -/
theorem not_isSome_of_eq_none {α : Type} {o : Option α} (h : o = none) : ¬ o.isSome := by
  subst h
  exact Bool.false_ne_true

end HomotopyHypothesis.CategoryTheory
