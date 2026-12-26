import HomotopyHypothesis.Globular.GlobeFace

/-!
# Case analysis on morphisms of globes, and the morphism `σ^=_{m,a}`

This file collects facts about the category of globes `𝔾` that the proofs about the cells of tables
use, from the section "Main disks and families" (`sec:tablecells-disks`) on, and defines the
morphism `σ^=_{m,a} : D_m → D_a` of that section.

A morphism `D_n → D_m` forces `n ≤ m` (`le_of_hom`, lem:globe-hom-descend). Every morphism of
globes is a face `ε_{k,n}` with `k < n` or an identity, and `hom_cases` turns this description
(rem:globe-description) into an induction principle. Two morphisms `D_m → D_n` are equal when
`m = n` (`hom_eq_of_dim_eq`, lem:globe-hom (1)). For natural numbers `m ≤ a`, the morphism
`σ^=_{m,a}` is the source face `σ_{m,a}` when `m < a` and the identity `id_a` when `m = a`
(`sourceOrId`, def:globe-source-or-id); the restriction of an `a`-cell along it is the cell
itself when `m = a` and its source in dimension `m` when `m < a`.

The formalization departs from the blueprint in two places. Where the blueprint proofs of the
section "Slots, and when two cells are equal" (`sec:tablecells-slots`) split a morphism
`y : D_n → D_b` into the cases `n < b` and `n = b`, the Lean proofs in Globular/TableSlots.lean apply
`hom_cases`. The blueprint defines `σ^=_{m,a}` by that same case split; the Lean definition is
a recursion on the two dimensions, as for the faces, because in the case `m = a` a case split
would have to transport `id_m` along the equation `m = a`. The two equations of
def:globe-source-or-id are `sourceOrId_of_lt` and `sourceOrId_self` (rem:globe-source-or-id).

Of these declarations only `sourceOrId` is named in a blueprint `\lean{}`, by
def:globe-source-or-id in the section "Main disks and families". They concern the category of
globes alone and are stated here, after the sections on globes, because the sections on the cells
of tables are the first to use them.

## Background

Recall from Globular/Globe.lean that the morphisms `D_n → D_m` of `𝔾` (`Globe.Hom n m`) are
defined by recursion on the two dimensions: none when `m = 0 < n`, one (the identity) when
`n = m = 0`, the two labels `σ` and `τ` (`Globe.Face.sigma`, `Globe.Face.tau`) when
`n = 0 < m`, and those `D_{n-1} → D_{m-1}` when both are positive. The face `ε_{n,m}` with label
`ε` (`Globe.face`, def:globe-face) is defined by the same recursion, for `n < m`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.Globe

/-- For natural numbers `n` and `m`, if there is a morphism `D_n → D_m` of `𝔾`, then `n ≤ m`.
This is lem:globe-hom-descend, stated as an inequality. -/
theorem le_of_hom {n m : Nat} (y : Hom n m) : n ≤ m :=
  Nat.le_of_not_lt (fun hlt => hom_elim_of_lt hlt y)

/-- Case analysis on a morphism of globes (rem:globe-description). Let `P(k, n, y)` be a
property of natural numbers `k`, `n` and morphisms `y : D_k → D_n` of `𝔾`. If `P` holds for
every face `ε_{k,n}` with `k < n` and label `ε`, and for every identity `id_n`, then it holds for
every morphism of `𝔾`.

It is stated as an induction principle, to be applied by `induction y using hom_cases`, rather
than as a disjunction, because the identity case identifies the two dimensions; hypotheses that
mention `k`, `n` or `y` are reverted before it is applied. -/
theorem hom_cases {motive : (k n : Nat) → Hom k n → Prop}
    (of_face : ∀ (k n : Nat) (h : k < n) (e : Face), motive k n (face k n h e))
    (of_id : ∀ n : Nat, motive n n (Globe.id n)) {k n : Nat} (y : Hom k n) : motive k n y := by
  cases Nat.lt_or_ge k n with
  | inl hlt =>
    -- `k < n`: the morphism is a face (rem:globe-description).
    refine Exists.elim (hom_eq_face_of_lt y hlt) (fun e he => ?_)
    rw [he]
    exact of_face k n hlt e
  | inr hge =>
    -- `k ≥ n`: then `k = n` by lem:globe-hom-descend, and the morphism is `id_k` by
    -- lem:globe-hom (1).
    have hkn : k = n := Nat.le_antisymm (le_of_hom y) hge
    subst hkn
    rw [eq_id k y]
    exact of_id k

/-- For natural numbers `m` and `n` with `m = n`, two morphisms `y, y' : D_m → D_n` of `𝔾` are
equal. This is lem:globe-hom (1), stated for two dimensions that are equal but not identical,
so that it applies without transporting `y` and `y'` along the equation. -/
theorem hom_eq_of_dim_eq {m n : Nat} (h : m = n) (y y' : Hom m n) : y = y' := by
  subst h
  exact Eq.trans (eq_id m y) (eq_id m y').symm

/-- The morphism `σ^=_{m,a} : D_m → D_a` of def:globe-source-or-id, for natural numbers
`m ≤ a`: the source face `σ_{m,a}` when `m < a`, and the identity `id_a` when `m = a`. It is
defined by recursion on `m`, written with the recursor `Nat.rec`, as the faces are defined by
recursion: `σ^=_{0,0} = id_0`, `σ^=_{0,a+1} = σ_{0,a+1}`, and `σ^=_{m+1,a+1} = σ^=_{m,a}`, a
morphism `D_{m+1} → D_{a+1}` being a morphism `D_m → D_a`. The two cases of the blueprint
definition are `sourceOrId_of_lt` and `sourceOrId_self`. -/
def sourceOrId (m : Nat) : (a : Nat) → m ≤ a → Hom m a :=
  Nat.rec (motive := fun m => (a : Nat) → m ≤ a → Hom m a)
    (fun a _ => Nat.casesOn (motive := fun a => Hom 0 a) a (Globe.id 0)
      (fun a => face 0 (a + 1) (Nat.zero_lt_succ a) Face.sigma))
    (fun m ih a => Nat.casesOn (motive := fun a => m + 1 ≤ a → Hom (m + 1) a) a
      (fun h => absurd h (Nat.not_succ_le_zero m))
      (fun a h => ih a (Nat.le_of_succ_le_succ h)))
    m

/-- For every natural number `m`, `σ^=_{m,m} = id_m`: the case `m = a` of
def:globe-source-or-id. -/
theorem sourceOrId_self : ∀ (m : Nat) (h : m ≤ m), sourceOrId m m h = Globe.id m
  | 0, _ => rfl
  | m + 1, h => sourceOrId_self m (Nat.le_of_succ_le_succ h)

/-- For natural numbers `m < a`, `σ^=_{m,a} = σ_{m,a}`: the case `m < a` of
def:globe-source-or-id. -/
theorem sourceOrId_of_lt : ∀ (m a : Nat) (h : m ≤ a) (hlt : m < a),
    sourceOrId m a h = face m a hlt Face.sigma
  | 0, 0, _, hlt => absurd hlt (Nat.lt_irrefl 0)
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | m + 1, a + 1, h, hlt =>
    sourceOrId_of_lt m a (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ hlt)

end HomotopyHypothesis.Globular.Globe
