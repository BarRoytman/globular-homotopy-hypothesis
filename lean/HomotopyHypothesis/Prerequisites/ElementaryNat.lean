import HomotopyHypothesis.Prerequisites.Elementary

/-!
# Counting, searching and listing natural numbers

This file develops four elementary tools on the natural numbers. Let `P` be a property of
natural numbers. The count `countBelow P r` is the number of natural numbers `j < r` with `P j`.
The search `firstFrom P b l` is the least natural number `j` with `l ≤ j < b` and `P j`, and the
bound `b` when there is none, in particular when `l ≥ b`. The listing `nthBelow P b e` is the
`e`-th natural number below `b` with `P`, counting from `0`, and `b` when fewer than `e + 1`
natural numbers below `b` have `P`. The number `finMax k g` is the maximum of the natural
numbers `g 0, …, g (k - 1)`, and `0` when `k = 0`.

The four tools are the blueprint definitions def:nat-count (`countBelow`), def:nat-search
(`firstFrom`, with the bounded search `firstFromAux`), def:nat-list (`nthBelow`) and def:nat-max
(`finMax`) of the section "Counting, searching and listing natural numbers"
(`sec:tablecells-counting`) of the Prerequisites chapter.

All four are defined by structural recursion, so their defining equations hold by `rfl`; the
listing is written with the recursor `Nat.rec`. The search runs the auxiliary `firstFromAux`,
which inspects at most `b - l` numbers from `l`. The
property `P` is decided by classical logic, so it need not be decidable. The results used
elsewhere are `firstFrom_spec`, `firstFrom_eq_of`, the lemmas of the section on listing, which
relate the count to the listing, and the bounds `le_finMax` and `finMax_le_of`.

## Background

No notion from another file of the library appears in the statements. The Lean type `Fin k` is
the set `{0, …, k - 1}`; a function `g : Fin k → Nat` is a sequence `g 0, …, g (k - 1)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-! ### Counting -/

open Classical in
/-- The number of natural numbers `j < r` with the property `P`, by recursion on `r`: none below
`0`, and below `r + 1` the count below `r`, increased by one when `P r` holds. -/
noncomputable def countBelow (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | r + 1 => countBelow P r + (if P r then 1 else 0)

/-- The first defining equation of the count: no natural number below `0` has `P`. -/
theorem countBelow_zero (P : Nat → Prop) : countBelow P 0 = 0 := rfl

open Classical in
/-- The second defining equation of the count. -/
theorem countBelow_succ (P : Nat → Prop) (r : Nat) :
    countBelow P (r + 1) = countBelow P r + (if P r then 1 else 0) := rfl

/-- The count below `r + 1` when `P r` holds: the count below `r` plus one. -/
theorem countBelow_succ_of (P : Nat → Prop) {r : Nat} (h : P r) :
    countBelow P (r + 1) = countBelow P r + 1 := by
  rw [countBelow_succ]
  exact congrArg (fun t => countBelow P r + t) (ite_eq_left h)

/-- The count below `r + 1` when `P r` fails: the count below `r`. -/
theorem countBelow_succ_of_not (P : Nat → Prop) {r : Nat} (h : ¬ P r) :
    countBelow P (r + 1) = countBelow P r := by
  rw [countBelow_succ]
  exact congrArg (fun t => countBelow P r + t) (ite_eq_right h)

/-- One step of the monotonicity of the count, used to prove `countBelow_mono`. -/
theorem countBelow_le_succ (P : Nat → Prop) (r : Nat) :
    countBelow P r ≤ countBelow P (r + 1) := by
  rw [countBelow_succ]
  exact Nat.le_add_right _ _

/-- At most `r` natural numbers below `r` have the property `P`. -/
theorem countBelow_le (P : Nat → Prop) : ∀ r : Nat, countBelow P r ≤ r
  | 0 => Nat.le_refl 0
  | r + 1 => by
    rw [countBelow_succ]
    refine Nat.add_le_add (countBelow_le P r) ?_
    by_cases h : P r
    · rw [ite_eq_left h]; exact Nat.le_refl 1
    · rw [ite_eq_right h]; exact Nat.zero_le 1

/-- If every natural number below `r` has the property `P`, then the count below `r` is `r`. -/
theorem countBelow_of_forall (P : Nat → Prop) : ∀ r : Nat, (∀ j : Nat, j < r → P j) →
    countBelow P r = r
  | 0, _ => rfl
  | r + 1, h => by
    rw [countBelow_succ_of P (h r (Nat.lt_succ_self r)),
      countBelow_of_forall P r (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- The count is monotone: for natural numbers `r ≤ r'`, the count below `r` is at most the count
below `r'`. -/
theorem countBelow_mono (P : Nat → Prop) (r : Nat) :
    ∀ r' : Nat, r ≤ r' → countBelow P r ≤ countBelow P r'
  | 0, h => by
    have h0 : r = 0 := Nat.le_antisymm h (Nat.zero_le r)
    subst h0
    exact Nat.le_refl _
  | r' + 1, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl he => rw [he]; exact Nat.le_refl _
    | inr hl =>
      exact Nat.le_trans (countBelow_mono P r r' (Nat.le_of_lt_succ hl)) (countBelow_le_succ P r')

/-- The count grows strictly past a number with the property: if `P r` holds and `r < r'`, then
the count below `r` is less than the count below `r'`. -/
theorem countBelow_lt_of (P : Nat → Prop) {r r' : Nat} (h : P r) (hr : r < r') :
    countBelow P r < countBelow P r' := by
  have h1 : countBelow P r < countBelow P (r + 1) := by
    rw [countBelow_succ_of P h]
    exact Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le h1 (countBelow_mono P (r + 1) r' (Nat.succ_le_of_lt hr))

/-! ### Searching -/

open Classical in
/-- The search behind `firstFrom`, allowed `f` steps: from `l`, it returns `l` if `P l` holds and
otherwise searches from `l + 1` with `f - 1` steps; with no step left it returns the bound `b`. -/
noncomputable def firstFromAux (P : Nat → Prop) (b : Nat) : Nat → Nat → Nat
  | 0, _ => b
  | f + 1, l => if P l then l else firstFromAux P b f (l + 1)

/-- The search for a number with the property `P` from `l` up to the bound `b`: the least natural
number `j` with `l ≤ j < b` and `P j`, and `b` if there is none. It runs `firstFromAux` with
`b - l` steps, so it returns `b` at once when `l ≥ b`. -/
noncomputable def firstFrom (P : Nat → Prop) (b l : Nat) : Nat :=
  firstFromAux P b (b - l) l

/-- The defining equation of the search. -/
theorem firstFrom_def (P : Nat → Prop) (b l : Nat) :
    firstFrom P b l = firstFromAux P b (b - l) l := rfl

/-- The specification of the search with `f` steps, for natural numbers `l` and `f` with
`l + f = b`: its value `j` satisfies `l ≤ j ≤ b`, no `i` with `l ≤ i < j` has `P`, and `P j`
holds if `j < b`. -/
theorem firstFromAux_spec (P : Nat → Prop) (b : Nat) :
    ∀ (f l : Nat), l + f = b →
      l ≤ firstFromAux P b f l ∧ firstFromAux P b f l ≤ b ∧
      (∀ i : Nat, l ≤ i → i < firstFromAux P b f l → ¬ P i) ∧
      (firstFromAux P b f l < b → P (firstFromAux P b f l))
  | 0, l, h => by
    have hl : l = b := h
    subst hl
    exact ⟨Nat.le_refl l, Nat.le_refl l, fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2)
      (Nat.lt_irrefl l), fun h' => absurd h' (Nat.lt_irrefl l)⟩
  | f + 1, l, h => by
    -- Induction on the number of steps. In the inductive step `l < b`; the cases are `P l` or not.
    have hlb : l < b := by
      rw [← h]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ f)
    by_cases hP : P l
    · have he : firstFromAux P b (f + 1) l = l := ite_eq_left hP
      rw [he]
      exact ⟨Nat.le_refl l, Nat.le_of_lt hlb, fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2)
        (Nat.lt_irrefl l), fun _ => hP⟩
    · have he : firstFromAux P b (f + 1) l = firstFromAux P b f (l + 1) := ite_eq_right hP
      rw [he]
      have h' : l + 1 + f = b := Eq.trans (Nat.add_right_comm l 1 f) h
      have ih := firstFromAux_spec P b f (l + 1) h'
      refine ⟨Nat.le_of_succ_le ih.left, ih.right.left, ?_, ih.right.right.right⟩
      intro i h1 h2
      cases Nat.eq_or_lt_of_le h1 with
      | inl hi => rw [← hi]; exact hP
      | inr hi => exact ih.right.right.left i hi h2

/-- The specification of the search: for natural numbers `l ≤ b`, the value `j` of the search for
`P` from `l` up to `b` satisfies `l ≤ j ≤ b`, no `i` with `l ≤ i < j` has `P`, and `P j` holds
if `j < b`. -/
theorem firstFrom_spec (P : Nat → Prop) {b l : Nat} (h : l ≤ b) :
    l ≤ firstFrom P b l ∧ firstFrom P b l ≤ b ∧
      (∀ i : Nat, l ≤ i → i < firstFrom P b l → ¬ P i) ∧
      (firstFrom P b l < b → P (firstFrom P b l)) :=
  firstFromAux_spec P b (b - l) l (Nat.add_sub_cancel' h)

/-- A search that starts at or past the bound, `b ≤ l`, returns the bound `b`. -/
theorem firstFrom_of_le (P : Nat → Prop) {b l : Nat} (h : b ≤ l) : firstFrom P b l = b := by
  rw [firstFrom_def, Nat.sub_eq_zero_of_le h]
  rfl

/-- The value of the search is at most the bound, whatever the start. -/
theorem firstFrom_le (P : Nat → Prop) (b l : Nat) : firstFrom P b l ≤ b := by
  cases Nat.le_total l b with
  | inl h => exact (firstFrom_spec P h).right.left
  | inr h => rw [firstFrom_of_le P h]; exact Nat.le_refl b

/-- For a start `l ≤ b`, the value of the search is at least `l`. -/
theorem le_firstFrom (P : Nat → Prop) {b l : Nat} (h : l ≤ b) : l ≤ firstFrom P b l :=
  (firstFrom_spec P h).left

/-- A search that stops below the bound stops at a number with the property `P`. -/
theorem firstFrom_prop (P : Nat → Prop) {b l : Nat} (h : firstFrom P b l < b) :
    P (firstFrom P b l) := by
  cases Nat.le_total l b with
  | inl hl => exact (firstFrom_spec P hl).right.right.right h
  | inr hl =>
    rw [firstFrom_of_le P hl] at h
    exact absurd h (Nat.lt_irrefl b)

/-- For every start `l` and every bound, no natural number `i` with `l ≤ i` that is less than the
value of the search from `l` has the property `P`. -/
theorem not_of_lt_firstFrom (P : Nat → Prop) {b l i : Nat} (h1 : l ≤ i)
    (h2 : i < firstFrom P b l) : ¬ P i := by
  cases Nat.le_total l b with
  | inl hl => exact (firstFrom_spec P hl).right.right.left i h1 h2
  | inr hl =>
    rw [firstFrom_of_le P hl] at h2
    exact absurd (Nat.lt_of_lt_of_le h2 hl) (Nat.not_lt_of_ge h1)

/-- The search from `l` stops at or before every number `j ≥ l` with the property `P`. -/
theorem firstFrom_le_of (P : Nat → Prop) {b l j : Nat} (h1 : l ≤ j) (hj : P j) :
    firstFrom P b l ≤ j :=
  Nat.le_of_not_lt (fun hlt => not_of_lt_firstFrom P h1 hlt hj)

/-- The specification determines the search: if a natural number `j` satisfies `l ≤ j ≤ b`, no
`i` with `l ≤ i < j` has `P`, and `P j` holds when `j < b`, then `j` is the value of the search
for `P` from `l` up to `b`. -/
theorem firstFrom_eq_of (P : Nat → Prop) {b l j : Nat} (h1 : l ≤ j) (h2 : j ≤ b)
    (hnot : ∀ i : Nat, l ≤ i → i < j → ¬ P i) (hj : j < b → P j) : firstFrom P b l = j := by
  -- Compare the value of the search with `j`; each strict inequality puts a number with `P`
  -- where the specification of the other side excludes one.
  have hs := firstFrom_spec P (Nat.le_trans h1 h2)
  cases Nat.lt_trichotomy (firstFrom P b l) j with
  | inl hlt =>
    exact absurd (hs.right.right.right (Nat.lt_of_lt_of_le hlt h2)) (hnot _ hs.left hlt)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      exact absurd (hj (Nat.lt_of_lt_of_le hgt hs.right.left)) (hs.right.right.left j h1 hgt)

/-! ### Listing -/

/-- The natural numbers below the bound `b` with the property `P`, listed in increasing order from
index `0`: the entry at `0` is the search from `0`, and the entry at `e + 1` is the search from one
past the entry at `e`. The entry at the count below `b` is `b` (`nthBelow_countBelow`), and so is
every later entry, since a search that starts past the bound returns the bound. -/
noncomputable def nthBelow (P : Nat → Prop) (b : Nat) (e : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (firstFrom P b 0) (fun _ s => firstFrom P b (s + 1)) e

/-- The first defining equation of the listing. -/
theorem nthBelow_zero (P : Nat → Prop) (b : Nat) : nthBelow P b 0 = firstFrom P b 0 := rfl

/-- The second defining equation of the listing. -/
theorem nthBelow_succ (P : Nat → Prop) (b e : Nat) :
    nthBelow P b (e + 1) = firstFrom P b (nthBelow P b e + 1) := rfl

/-- Every entry of the listing is at most the bound. -/
theorem nthBelow_le (P : Nat → Prop) (b : Nat) : ∀ e : Nat, nthBelow P b e ≤ b
  | 0 => firstFrom_le P b 0
  | e + 1 => firstFrom_le P b (nthBelow P b e + 1)

/-- For natural numbers `a ≤ c` such that no `i` with `a ≤ i < c` has the property `P`, the count
below `c` equals the count below `a`. -/
theorem countBelow_eq_of_not (P : Nat → Prop) {a : Nat} :
    ∀ c : Nat, a ≤ c → (∀ i : Nat, a ≤ i → i < c → ¬ P i) → countBelow P c = countBelow P a
  | 0, h, _ => by
    have h0 : a = 0 := Nat.le_antisymm h (Nat.zero_le a)
    rw [h0]
  | c + 1, h, hn => by
    cases Nat.eq_or_lt_of_le h with
    | inl he => rw [he]
    | inr hl =>
      have hac : a ≤ c := Nat.le_of_lt_succ hl
      rw [countBelow_succ_of_not P (hn c hac (Nat.lt_succ_self c))]
      exact countBelow_eq_of_not P c hac (fun i h1 h2 => hn i h1 (Nat.lt_succ_of_lt h2))

/-- An entry of the listing that lies below the bound has the property `P`. -/
theorem nthBelow_prop_of_lt (P : Nat → Prop) (b : Nat) :
    ∀ {e : Nat}, nthBelow P b e < b → P (nthBelow P b e)
  | 0, h => firstFrom_prop P h
  | _ + 1, h => firstFrom_prop P h

/-- The count inverts the listing: if `e` is at most the number of natural numbers below `b` with
the property `P`, then exactly `e` natural numbers below the entry at `e` have `P`. -/
theorem countBelow_nthBelow (P : Nat → Prop) (b : Nat) :
    ∀ e : Nat, e ≤ countBelow P b → countBelow P (nthBelow P b e) = e
  | 0, _ => by
    have hs := firstFrom_spec P (Nat.zero_le b)
    exact countBelow_eq_of_not P (nthBelow P b 0) hs.left hs.right.right.left
  | e + 1, he => by
    -- Induction on `e`. The entry at `e` lies below `b`, for otherwise the count below `b` would
    -- be `e`; so it has `P`, and no number strictly between it and the entry at `e + 1` has `P`.
    have ih : countBelow P (nthBelow P b e) = e :=
      countBelow_nthBelow P b e (Nat.le_of_succ_le he)
    have hlt : nthBelow P b e < b := by
      refine Nat.lt_of_le_of_ne (nthBelow_le P b e) (fun heq => ?_)
      rw [heq] at ih
      rw [ih] at he
      exact Nat.not_succ_le_self e he
    have hP : P (nthBelow P b e) := nthBelow_prop_of_lt P b hlt
    have hs := firstFrom_spec P (Nat.succ_le_of_lt hlt)
    rw [nthBelow_succ, countBelow_eq_of_not P _ hs.left hs.right.right.left,
      countBelow_succ_of P hP, ih]

/-- If `e` is less than the number of natural numbers below `b` with the property `P`, then the
entry of the listing at `e` lies below `b` and has `P`. -/
theorem nthBelow_lt_prop (P : Nat → Prop) (b : Nat) {e : Nat} (he : e < countBelow P b) :
    nthBelow P b e < b ∧ P (nthBelow P b e) := by
  have hc : countBelow P (nthBelow P b e) = e := countBelow_nthBelow P b e (Nat.le_of_lt he)
  have hlt : nthBelow P b e < b := by
    refine Nat.lt_of_le_of_ne (nthBelow_le P b e) (fun heq => ?_)
    rw [heq] at hc
    rw [hc] at he
    exact Nat.lt_irrefl e he
  exact ⟨hlt, nthBelow_prop_of_lt P b hlt⟩

/-- The listing increases strictly: if `e` is less than the number of natural numbers below `b`
with the property `P`, then the entry at `e` is less than the entry at `e + 1`. -/
theorem nthBelow_lt_succ (P : Nat → Prop) (b : Nat) {e : Nat}
    (he : e < countBelow P b) : nthBelow P b e < nthBelow P b (e + 1) := by
  rw [nthBelow_succ]
  exact Nat.lt_of_succ_le (le_firstFrom P (Nat.succ_le_of_lt (nthBelow_lt_prop P b he).left))

/-- The entry of the listing at the number of natural numbers below `b` with the property `P` is
the bound `b`. -/
theorem nthBelow_countBelow (P : Nat → Prop) (b : Nat) :
    nthBelow P b (countBelow P b) = b := by
  -- If the entry were below `b`, it would have `P`, and the count below `b` would exceed the
  -- count below the entry, which `countBelow_nthBelow` gives as the count below `b`.
  have hc : countBelow P (nthBelow P b (countBelow P b)) = countBelow P b :=
    countBelow_nthBelow P b (countBelow P b) (Nat.le_refl _)
  refine Nat.le_antisymm (nthBelow_le P b _) (Nat.le_of_not_lt (fun hlt => ?_))
  have h := countBelow_lt_of P (nthBelow_prop_of_lt P b hlt) hlt
  rw [hc] at h
  exact Nat.lt_irrefl _ h

/-- Every number with the property is listed: if `j < b` and `P j` holds, then the entry of the
listing at the count below `j` is `j`. -/
theorem nthBelow_countBelow_of (P : Nat → Prop) (b : Nat) {j : Nat} (hj : j < b) (hP : P j) :
    nthBelow P b (countBelow P j) = j := by
  -- Both the entry and `j` have `P` and have the same count below them; a strict inequality
  -- between them in either direction would make the counts differ.
  have hcb : countBelow P j < countBelow P b := countBelow_lt_of P hP hj
  have hm := nthBelow_lt_prop P b hcb
  have hc : countBelow P (nthBelow P b (countBelow P j)) = countBelow P j :=
    countBelow_nthBelow P b _ (Nat.le_of_lt hcb)
  cases Nat.lt_trichotomy (nthBelow P b (countBelow P j)) j with
  | inl hlt =>
    have h := countBelow_lt_of P hm.right hlt
    rw [hc] at h
    exact absurd h (Nat.lt_irrefl _)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have h := countBelow_lt_of P hP hgt
      rw [hc] at h
      exact absurd h (Nat.lt_irrefl _)

/-! ### Maximum -/

/-- The maximum of the natural numbers `g 0, …, g (k - 1)`, and `0` when `k = 0`, by recursion on
`k`: the maximum of the last value `g (k - 1)` and the maximum of the values before it. -/
def finMax : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => max (g ⟨k, Nat.lt_succ_self k⟩)
      (finMax k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- Each of the numbers `g 0, …, g (k - 1)` is at most their maximum. -/
theorem le_finMax : ∀ (k : Nat) (g : Fin k → Nat) (i : Fin k), g i ≤ finMax k g
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | k + 1, g, i => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hi =>
      have hgi : g i = g ⟨k, Nat.lt_succ_self k⟩ := congrArg g (Fin.ext hi)
      rw [hgi]
      exact Nat.le_max_left _ _
    | inr hi =>
      have h1 : g i ≤ finMax k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        le_finMax k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i.val, hi⟩
      exact Nat.le_trans h1 (Nat.le_max_right _ _)

/-- A natural number `m` that bounds each of `g 0, …, g (k - 1)` bounds their maximum. -/
theorem finMax_le_of : ∀ (k : Nat) (g : Fin k → Nat) {m : Nat}, (∀ i : Fin k, g i ≤ m) →
    finMax k g ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, g, _, h => Nat.max_le.mpr ⟨h _,
      finMax_le_of k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun _ => h _)⟩

end HomotopyHypothesis.CategoryTheory
