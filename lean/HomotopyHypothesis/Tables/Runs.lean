import HomotopyHypothesis.Globular.TableDisks

/-!
# Linked intervals and runs of a table

Let `T` be a table of width `k`, with long labels `a_i` for `i ≤ k` and short labels `b_j` for
`j < k`, and let `n` be a natural number. An interval `[p, q]` is `n`-linked if `p ≤ q ≤ k`, if
`a_i ≥ n` for `p ≤ i ≤ q`, and if `b_i ≥ n` for `p ≤ i < q`; an `n`-run is an `n`-linked interval
that is maximal under inclusion among the `n`-linked intervals. This file formalizes the
subsection "Runs" of the blueprint section "Runs and chains" (`sec:tablecells-runs`): the
definitions of def:table-run (`Table.IsLinked`, `Table.IsRun`), the characterization of runs by
the short labels at their ends, lem:table-run-ends (`Table.IsRun.of_ends`,
`Table.IsRun.short_lt_start`, `Table.IsRun.short_lt_end`), and the statement that every position
`i` with `a_i ≥ n` lies in exactly one `n`-run, lem:table-run-position (`Table.exists_run`,
`Table.IsRun.eq_of_mem`).

The proofs are those of the blueprint. One difference is of organization: the two inductions in
the proof of lem:table-run-position (a), which find the first and the last position of the run
through a position, are the separate lemmas `Table.exists_run_start` and `Table.exists_run_end`,
and the second one runs on a natural number `d` with `i + d = k` in place of `k - i`. Where the
blueprint assumes `b_{p-1} < n` if `p > 0`, the Lean statements assume `b_i < n` for every
`i < k` with `i + 1 = p`; the two conditions agree because `p ≤ k` wherever they occur
(rem:table-run-positions).

## Background

The vertices of the zigzag of width `k` (`Zigzag.Vert`, in `Prerequisites/Zigzag.lean`) are the
elements of the disjoint union of `Fin (k + 1)` and `Fin k`: the long vertex `L_i` is
`Sum.inl ⟨i, hi⟩` with `hi : i < k + 1`, and the short vertex `S_j` is `Sum.inr ⟨j, hj⟩` with
`hj : j < k`. Hence `T.label (Sum.inl ⟨i, hi⟩)` is the long label `a_i` and
`T.label (Sum.inr ⟨j, hj⟩)` is the short label `b_j`. The ends `p` and `q` of an interval are
plain natural numbers.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- An `n`-linked interval (def:table-run (a)). For a table `T` of width `k` and natural numbers
`n`, `p` and `q`, the interval `[p, q]` is `n`-linked if `p ≤ q ≤ k`, if `a_i ≥ n` for every `i`
with `p ≤ i ≤ q`, and if `b_i ≥ n` for every `i` with `p ≤ i < q`. The bound `q ≤ k` is the field
`lt_width`, written `q < k + 1`. -/
structure Table.IsLinked (T : Table) (n p q : Nat) : Prop where
  le : p ≤ q
  lt_width : q < T.width + 1
  long : ∀ (i : Nat) (hi : i < T.width + 1), p ≤ i → i ≤ q → n ≤ T.label (Sum.inl ⟨i, hi⟩)
  short : ∀ (i : Nat) (hi : i < T.width), p ≤ i → i < q → n ≤ T.label (Sum.inr ⟨i, hi⟩)

/-- The first end `p` of an `n`-linked interval `[p, q]` is a position, `p ≤ k`, in the form
`p < k + 1` that indexes the long vertex `L_p`. Other files use it to read `a_p` and the main disk
at `p`. -/
theorem Table.IsLinked.start_lt {T : Table} {n p q : Nat} (L : T.IsLinked n p q) :
    p < T.width + 1 :=
  Nat.lt_of_le_of_lt L.le L.lt_width

/-- An `n`-run (def:table-run (b)). For a table `T` and natural numbers `n`, `p` and `q`, the
interval `[p, q]` is an `n`-run if it is `n`-linked and if every `n`-linked interval `[p', q']`
with `p' ≤ p` and `q ≤ q'` satisfies `p' = p` and `q' = q`. -/
structure Table.IsRun (T : Table) (n p q : Nat) : Prop where
  linked : T.IsLinked n p q
  maximal : ∀ p' q' : Nat, T.IsLinked n p' q' → p' ≤ p → q ≤ q' → p' = p ∧ q' = q

/-- The short label before a run (lem:table-run-ends (b), first half). Let `T` be a table of width
`k`, let `n`, `p` and `q` be natural numbers such that `[p, q]` is an `n`-run, and suppose that
`p > 0`. Then `b_{p-1} < n`. The number `p - 1` is the argument `i`, with `i < k` and
`i + 1 = p`. -/
theorem Table.IsRun.short_lt_start {T : Table} {n p q : Nat} (R : T.IsRun n p q) (i : Nat)
    (hi : i < T.width) (hp : i + 1 = p) : T.label (Sum.inr ⟨i, hi⟩) < n := by
  -- Suppose that `b_{p-1} ≥ n`. Then `[p - 1, q]` is `n`-linked: its long label at `p - 1`
  -- exceeds `b_{p-1}`, and its other labels are those of `[p, q]`.
  refine Nat.lt_of_not_le (fun hk => ?_)
  have hip : i ≤ p := Eq.subst (motive := fun t => i ≤ t) hp (Nat.le_succ i)
  have hL : T.IsLinked n i q := by
    refine ⟨Nat.le_trans hip R.linked.le, R.linked.lt_width, ?_, ?_⟩
    · intro l hl h1 h2
      cases Nat.eq_or_lt_of_le h1 with
      | inl heq =>
        subst heq
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt hk (T.edge_lt (Zigzag.Edge.left ⟨i, hi⟩)))
      | inr hlt => exact R.linked.long l hl (Eq.subst (motive := fun t => t ≤ l) hp hlt) h2
    · intro l hl h1 h2
      cases Nat.eq_or_lt_of_le h1 with
      | inl heq =>
        subst heq
        exact hk
      | inr hlt => exact R.linked.short l hl (Eq.subst (motive := fun t => t ≤ l) hp hlt) h2
  -- Maximality of `[p, q]`, applied to `[p - 1, q]`, gives `p - 1 = p`, which is impossible.
  exact Nat.succ_ne_self i (Eq.trans hp (R.maximal i q hL hip (Nat.le_refl q)).left.symm)

/-- The short label after a run (lem:table-run-ends (b), second half). Let `T` be a table of width
`k`, let `n`, `p` and `q` be natural numbers such that `[p, q]` is an `n`-run, and suppose that
`q < k`. Then `b_q < n`. -/
theorem Table.IsRun.short_lt_end {T : Table} {n p q : Nat} (R : T.IsRun n p q)
    (hq : q < T.width) : T.label (Sum.inr ⟨q, hq⟩) < n := by
  -- Suppose that `b_q ≥ n`. Then `[p, q + 1]` is `n`-linked: its long label at `q + 1` exceeds
  -- `b_q`, and its other labels are those of `[p, q]`.
  refine Nat.lt_of_not_le (fun hk => ?_)
  have hL : T.IsLinked n p (q + 1) := by
    refine ⟨Nat.le_succ_of_le R.linked.le, Nat.succ_lt_succ hq, ?_, ?_⟩
    · intro l hl h1 h2
      cases Nat.eq_or_lt_of_le h2 with
      | inl heq =>
        subst heq
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt hk (T.edge_lt (Zigzag.Edge.right ⟨q, hq⟩)))
      | inr hlt => exact R.linked.long l hl h1 (Nat.le_of_lt_succ hlt)
    · intro l hl h1 h2
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2) with
      | inl heq =>
        subst heq
        exact hk
      | inr hlt => exact R.linked.short l hl h1 hlt
  -- Maximality of `[p, q]`, applied to `[p, q + 1]`, gives `q + 1 = q`, which is impossible.
  exact Nat.succ_ne_self q (R.maximal p (q + 1) hL (Nat.le_refl p) (Nat.le_succ q)).right

/-- A linked interval bounded by short labels below `n` is a run (lem:table-run-ends (a)). Let `T`
be a table of width `k`, and let `n`, `p` and `q` be natural numbers such that `[p, q]` is
`n`-linked, `b_{p-1} < n` if `p > 0`, and `b_q < n` if `q < k`. Then `[p, q]` is an `n`-run. The
hypothesis `hs` on `b_{p-1}` is stated for every `i < k` with `i + 1 = p`. -/
theorem Table.IsRun.of_ends {T : Table} {n p q : Nat} (L : T.IsLinked n p q)
    (hs : ∀ (i : Nat) (hi : i < T.width), i + 1 = p → T.label (Sum.inr ⟨i, hi⟩) < n)
    (he : ∀ hq : q < T.width, T.label (Sum.inr ⟨q, hq⟩) < n) : T.IsRun n p q := by
  refine ⟨L, ?_⟩
  intro p' q' L' hp' hq'
  constructor
  -- If `p' < p`, then `p' ≤ p - 1 < q'`, so `b_{p-1} ≥ n` because `[p', q']` is `n`-linked.
  · cases Nat.eq_or_lt_of_le hp' with
    | inl heq => exact heq
    | inr hlt =>
      refine Exists.elim (Nat.exists_eq_add_of_lt hlt) (fun m hm => ?_)
      have hmq : p' + m < q' := Nat.lt_of_lt_of_le (Eq.subst (motive := fun t => p' + m < t)
        hm.symm (Nat.lt_succ_self (p' + m))) (Nat.le_trans L.le hq')
      have hmw : p' + m < T.width := Nat.lt_of_lt_of_le hmq (Nat.le_of_lt_succ L'.lt_width)
      exact absurd (L'.short (p' + m) hmw (Nat.le_add_right p' m) hmq)
        (Nat.not_le_of_gt (hs (p' + m) hmw hm.symm))
  -- If `q < q'`, then `q < k` and `p' ≤ q < q'`, so `b_q ≥ n` for the same reason.
  · cases Nat.eq_or_lt_of_le hq' with
    | inl heq => exact heq.symm
    | inr hlt =>
      have hqw : q < T.width := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ L'.lt_width)
      exact absurd (L'.short q hqw (Nat.le_trans hp' L.le) hlt) (Nat.not_le_of_gt (he hqw))

/-- The first position of the `n`-run through a position: the first induction in the proof of
lem:table-run-position (a). For every position `i ≤ k` there is `p ≤ i` such that `b_l ≥ n` for
every `l` with `p ≤ l < i`, and `b_{p-1} < n` if `p > 0`. -/
theorem Table.exists_run_start (T : Table) (n : Nat) : ∀ i : Nat, i < T.width + 1 →
    ∃ p : Nat, p ≤ i ∧
      (∀ (l : Nat) (hl : l < T.width), p ≤ l → l < i → n ≤ T.label (Sum.inr ⟨l, hl⟩)) ∧
      (∀ (l : Nat) (hl : l < T.width), l + 1 = p → T.label (Sum.inr ⟨l, hl⟩) < n) := by
  -- Induction on `i`. For `i = 0` take `p = 0`. In the step from `i` to `i + 1`, take
  -- `p = i + 1` if `b_i < n`, and otherwise the number `p` found for `i`.
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨0, Nat.le_refl 0, fun l _ _ hl0 => absurd hl0 (Nat.not_lt_zero l), ?_⟩
    intro l _ hl0
    exact absurd hl0 (Nat.succ_ne_zero l)
  | succ i ih =>
    intro hi
    have hiw : i < T.width := Nat.lt_of_succ_lt_succ hi
    cases Nat.lt_or_ge (T.label (Sum.inr ⟨i, hiw⟩)) n with
    | inl hlt =>
      refine ⟨i + 1, Nat.le_refl _, ?_, ?_⟩
      · intro l _ h1 h2
        exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
      · intro l _ hl1
        have hli : l = i := Nat.succ.inj hl1
        subst hli
        exact hlt
    | inr hge =>
      refine Exists.elim (ih (Nat.lt_of_succ_lt hi)) (fun p hp => ?_)
      refine ⟨p, Nat.le_trans hp.left (Nat.le_succ i), ?_, hp.right.right⟩
      intro l hl h1 h2
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2) with
      | inl heq =>
        subst heq
        exact hge
      | inr hlt => exact hp.right.left l hl h1 hlt

/-- The last position of the `n`-run through a position: the second induction in the proof of
lem:table-run-position (a). For natural numbers `d` and `i` with `i + d = k` there is `q` with
`i ≤ q ≤ k` such that `b_l ≥ n` for every `l` with `i ≤ l < q`, and `b_q < n` if `q < k`. The
number `d` is `k - i`, quantified first so that the induction runs on it. -/
theorem Table.exists_run_end (T : Table) (n : Nat) : ∀ d i : Nat, i + d = T.width →
    ∃ q : Nat, i ≤ q ∧ q < T.width + 1 ∧
      (∀ (l : Nat) (hl : l < T.width), i ≤ l → l < q → n ≤ T.label (Sum.inr ⟨l, hl⟩)) ∧
      (∀ hq : q < T.width, T.label (Sum.inr ⟨q, hq⟩) < n) := by
  -- Induction on `d`. For `d = 0`, that is `i = k`, take `q = k`. For `d + 1`, take `q = i` if
  -- `b_i < n`, and otherwise the number `q` found for `i + 1`.
  intro d
  induction d with
  | zero =>
    intro i hi
    have hiw : i = T.width := hi
    refine ⟨i, Nat.le_refl i, ?_, fun l _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2)
      (Nat.lt_irrefl _), ?_⟩
    · rw [hiw]
      exact Nat.lt_succ_self _
    · intro hq
      rw [hiw] at hq
      exact absurd hq (Nat.lt_irrefl _)
  | succ d ih =>
    intro i hi
    have h1 : i + 1 ≤ i + (d + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) i
    have hiw : i < T.width :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Eq.subst (motive := fun t => i + 1 ≤ t) hi h1)
    cases Nat.lt_or_ge (T.label (Sum.inr ⟨i, hiw⟩)) n with
    | inl hlt =>
      refine ⟨i, Nat.le_refl i, Nat.lt_succ_of_lt hiw, ?_, fun _ => hlt⟩
      intro l _ h1 h2
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
    | inr hge =>
      have hi' : i + 1 + d = T.width := Eq.trans (Nat.add_right_comm i 1 d) hi
      refine Exists.elim (ih (i + 1) hi') (fun q hq => ?_)
      refine ⟨q, Nat.le_trans (Nat.le_succ i) hq.left, hq.right.left, ?_, hq.right.right.right⟩
      intro l hl h1 h2
      cases Nat.eq_or_lt_of_le h1 with
      | inl heq =>
        subst heq
        exact hge
      | inr hlt => exact hq.right.right.left l hl hlt h2

/-- Every position with a large enough long label lies in a run (lem:table-run-position (a)). Let
`T` be a table of width `k`, let `n` be a natural number, and let `i ≤ k` be a position with
`a_i ≥ n`. Then there is an `n`-run `[p, q]` with `p ≤ i ≤ q`. -/
theorem Table.exists_run (T : Table) {n i : Nat} (hi : i < T.width + 1)
    (hk : n ≤ T.label (Sum.inl ⟨i, hi⟩)) : ∃ p q : Nat, T.IsRun n p q ∧ p ≤ i ∧ i ≤ q := by
  -- The two ends, from `exists_run_start` and from `exists_run_end` with `d = k - i`.
  refine Exists.elim (T.exists_run_start n i hi) (fun p hp => ?_)
  have hd : i + (T.width - i) = T.width := Nat.add_sub_cancel' (Nat.le_of_lt_succ hi)
  refine Exists.elim (T.exists_run_end n (T.width - i) i hd) (fun q hq => ?_)
  -- `[p, q]` is `n`-linked. A long label `a_l` is at least `n`: for `l < i` because
  -- `a_l > b_l ≥ n`, for `l = i` by hypothesis, and for `l > i` because `a_l > b_{l-1} ≥ n`.
  have hL : T.IsLinked n p q := by
    refine ⟨Nat.le_trans hp.left hq.left, hq.right.left, ?_, ?_⟩
    · intro l hl h1 h2
      cases Nat.lt_trichotomy l i with
      | inl hli =>
        have hlw : l < T.width := Nat.lt_of_lt_of_le hli (Nat.le_of_lt_succ hi)
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hp.right.left l hlw h1 hli)
          (T.edge_lt (Zigzag.Edge.left ⟨l, hlw⟩)))
      | inr hge =>
        cases hge with
        | inl heq =>
          subst heq
          exact hk
        | inr hil =>
          refine Exists.elim (Nat.exists_eq_add_of_lt hil) (fun m hm => ?_)
          subst hm
          have hmw : i + m < T.width := Nat.lt_of_succ_lt_succ hl
          exact Nat.le_of_lt (Nat.lt_of_le_of_lt
            (hq.right.right.left (i + m) hmw (Nat.le_add_right i m) h2)
            (T.edge_lt (Zigzag.Edge.right ⟨i + m, hmw⟩)))
    · intro l hl h1 h2
      cases Nat.lt_or_ge l i with
      | inl hli => exact hp.right.left l hl h1 hli
      | inr hil => exact hq.right.right.left l hl hil h2
  -- The bounds on `b_{p-1}` and `b_q` from the two ends are the hypotheses of
  -- `Table.IsRun.of_ends`.
  exact ⟨p, q, Table.IsRun.of_ends hL hp.right.right hq.right.right.right, hp.left, hq.left⟩

/-- Two runs through a common number are equal (lem:table-run-position (b)). Let `T` be a table,
let `n` be a natural number, let `[p, q]` and `[p', q']` be `n`-runs, and let `i` be a natural
number with `p ≤ i ≤ q` and `p' ≤ i ≤ q'`. Then `p = p'` and `q = q'`. -/
theorem Table.IsRun.eq_of_mem {T : Table} {n p q p' q' : Nat} (R : T.IsRun n p q)
    (R' : T.IsRun n p' q') {i : Nat} (h1 : p ≤ i) (h2 : i ≤ q) (h1' : p' ≤ i) (h2' : i ≤ q') :
    p = p' ∧ q = q' := by
  -- A run `[a, c]` cannot contain the first end `a'` of another run with `a < a'`: the short
  -- label `b_{a'-1}` would be at least `n` because `[a, c]` is `n`-linked, and below `n` by
  -- `Table.IsRun.short_lt_start`.
  have hstart : ∀ {a c a' c' : Nat}, T.IsRun n a c → T.IsRun n a' c' → a < a' → a' ≤ c →
      False := by
    intro a c a' c' S S' hlt hle
    refine Exists.elim (Nat.exists_eq_add_of_lt hlt) (fun m hm => ?_)
    have hmc : a + m < c := Nat.lt_of_lt_of_le (Eq.subst (motive := fun t => a + m < t)
      hm.symm (Nat.lt_succ_self (a + m))) hle
    have hmw : a + m < T.width := Nat.lt_of_lt_of_le hmc (Nat.le_of_lt_succ S.linked.lt_width)
    exact absurd (S.linked.short (a + m) hmw (Nat.le_add_right a m) hmc)
      (Nat.not_le_of_gt (S'.short_lt_start (a + m) hmw hm.symm))
  -- In the same way, if `[a, c]` and `[a', c']` are runs with `a' ≤ c < c'`, the short label
  -- `b_c` would be at least `n` and, by `Table.IsRun.short_lt_end`, below `n`.
  have hend : ∀ {a c a' c' : Nat}, T.IsRun n a c → T.IsRun n a' c' → c < c' → a' ≤ c →
      False := by
    intro a c a' c' S S' hlt hle
    have hcw : c < T.width := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ S'.linked.lt_width)
    exact absurd (S'.linked.short c hcw hle hlt) (Nat.not_le_of_gt (S.short_lt_end hcw))
  -- Case splits on the order of `p` and `p'`, and of `q` and `q'`; the strict cases are excluded
  -- by the two facts above, with the runs in either order.
  constructor
  · cases Nat.lt_trichotomy p p' with
    | inl hlt => exact False.elim (hstart R R' hlt (Nat.le_trans h1' h2))
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hstart R' R hgt (Nat.le_trans h1 h2'))
  · cases Nat.lt_trichotomy q q' with
    | inl hlt => exact False.elim (hend R R' hlt (Nat.le_trans h1' h2))
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hend R' R hgt (Nat.le_trans h1 h2'))

end HomotopyHypothesis.Globular
