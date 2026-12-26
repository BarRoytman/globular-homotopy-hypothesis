import HomotopyHypothesis.Prerequisites.Free

/-!
# Finite sets: injections, subsets and unions

This file formalizes three lemmas of the section "Free categories and zigzags" (`sec:free`) of
the Prerequisites chapter: blueprint `lem:finite-set-subsets`, `lem:finite-set-small` and
`lem:finite-set-unions`.

A set injecting into a finite set is finite, and so is a subset of a finite subset
(`IsFinite.of_injective`, `isFinite_subtype_mono`); the empty subset and the one-point subsets
are finite (`isFinite_subtype_false`, `isFinite_subtype_eq`); the union of two finite subsets,
and the union of a family of finite subsets indexed by a finite set, are finite
(`isFinite_subtype_or`, `isFinite_subtype_exists`). The chapter "Supports and subcomplexes" uses
these lemmas to show that the supports of the elements of a relative cell complex are finite
(`Supports/Finite.lean`).

## Background

Recall from `Prerequisites/Free.lean` that a set `V` is finite (`IsFinite V`, `def:finite-set`)
when every family of natural numbers indexed by `V` has an upper bound, the form in which
finiteness is used. With the axiom of choice this is finiteness in the usual sense
(`rem:finite-set`); the formalization does not prove the equivalence. A subset of a set `A` is
written as a predicate `R : A → Prop`, and the subset itself as the subtype `{a // R a}` of the
elements satisfying it, so "`R` is finite" is `IsFinite {a // R a}`; the inclusion `R' ⊆ R` is
`∀ a, R' a → R a`, the union `R ∪ R'` is the predicate `R a ∨ R' a`, and the union of a family
`(R_v)_{v ∈ V}` is the predicate `∃ v, R v a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

open Classical in
/-- **Injections into finite sets** (blueprint `lem:finite-set-subsets`, part 1): if `W` is finite
and `e : V → W` is injective, then `V` is finite. Proof: a family `g` of natural numbers on `V`
extends to `W`, by `g(v)` at `e(v)`, well defined since `e` is injective, and by `0` off the image
of `e`; a bound of the extension bounds `g`. -/
theorem IsFinite.of_injective {V W : Type} (hW : IsFinite W) (e : V → W)
    (he : Function.Injective e) : IsFinite V := by
  intro g
  -- The extension of `g` along `e`, by zero off the image of `e`.
  let g' : W → Nat := fun w => if h : ∃ v, e v = w then g (Classical.choose h) else 0
  obtain ⟨N, hN⟩ := hW g'
  refine ⟨N, fun v => ?_⟩
  have h : ∃ v', e v' = e v := ⟨v, rfl⟩
  have hv : Classical.choose h = v := he (Classical.choose_spec h)
  have hg : g' (e v) = g (Classical.choose h) := dite_eq_left h
  exact Nat.le_trans (Nat.le_of_eq (Eq.trans (congrArg g hv.symm) hg.symm)) (hN (e v))

/-- **Subsets of finite subsets** (blueprint `lem:finite-set-subsets`, part 2): for subsets
`R' ⊆ R` of a set `A`, if `R` is finite then so is `R'`. It is `IsFinite.of_injective` for the
inclusion of `R'` into `R`. -/
theorem isFinite_subtype_mono {A : Type} {R R' : A → Prop} (hR : IsFinite {a // R a})
    (h : ∀ a, R' a → R a) : IsFinite {a // R' a} :=
  IsFinite.of_injective hR (fun a => ⟨a.val, h a.val a.property⟩)
    (fun _ _ hab => Subtype.ext (congrArg (fun t : {a // R a} => t.val) hab))

/-- **The empty subset is finite** (blueprint `lem:finite-set-small`): every family on the empty
subset of a set `A` is bounded by `0`. -/
theorem isFinite_subtype_false {A : Type} : IsFinite {_a : A // False} :=
  fun _ => ⟨0, fun a => False.elim a.property⟩

/-- **One-point subsets are finite** (blueprint `lem:finite-set-small`): every family on a
one-point subset `{a₀}` of a set `A` is bounded by its value at `a₀`. -/
theorem isFinite_subtype_eq {A : Type} (a₀ : A) : IsFinite {a : A // a = a₀} :=
  fun g => ⟨g ⟨a₀, rfl⟩, fun ⟨a, h⟩ => by
    subst h
    exact Nat.le_refl _⟩

/-- **Unions of two finite subsets** (blueprint `lem:finite-set-unions`, part 1): for subsets `R`
and `R'` of a set `A`, if both are finite then so is `R ∪ R'`, with the sum of a bound on `R` and
a bound on `R'` as a bound. -/
theorem isFinite_subtype_or {A : Type} {R R' : A → Prop} (hR : IsFinite {a // R a})
    (hR' : IsFinite {a // R' a}) : IsFinite {a // R a ∨ R' a} := by
  intro g
  obtain ⟨N₁, h₁⟩ := hR (fun a => g ⟨a.val, Or.inl a.property⟩)
  obtain ⟨N₂, h₂⟩ := hR' (fun a => g ⟨a.val, Or.inr a.property⟩)
  refine ⟨N₁ + N₂, fun ⟨a, ha⟩ => ?_⟩
  cases ha with
  | inl h => exact Nat.le_trans (h₁ ⟨a, h⟩) (Nat.le_add_right N₁ N₂)
  | inr h => exact Nat.le_trans (h₂ ⟨a, h⟩) (Nat.le_add_left N₂ N₁)

/-- **Finite unions of finite subsets** (blueprint `lem:finite-set-unions`, part 2): if `V` is
finite and `R_v ⊆ A` is finite for every `v ∈ V`, then `⋃_{v ∈ V} R_v` is finite. Proof: for a
family `g` of natural numbers on the union, choose for every `v` a bound `N_v` of `g` on `R_v`; a
bound of the family `v ↦ N_v` on the finite set `V` bounds `g`. -/
theorem isFinite_subtype_exists {V A : Type} (hV : IsFinite V) (R : V → A → Prop)
    (hR : ∀ v : V, IsFinite {a // R v a}) : IsFinite {a // ∃ v : V, R v a} := by
  intro g
  have hb : ∀ v : V, ∃ N : Nat, ∀ a : {a // R v a}, g ⟨a.val, ⟨v, a.property⟩⟩ ≤ N :=
    fun v => hR v _
  obtain ⟨M, hM⟩ := hV (fun v => Classical.choose (hb v))
  exact ⟨M, fun ⟨a, ⟨v, h⟩⟩ => Nat.le_trans (Classical.choose_spec (hb v) ⟨a, h⟩) (hM v)⟩

end HomotopyHypothesis.CategoryTheory
