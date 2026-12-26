import HomotopyHypothesis.Prerequisites.WellOrder

/-!
# Lexicographic stages

This file formalizes the subsection "Lexicographic stages" of the section "Well-ordered sets" of the
Prerequisites chapter (blueprint `sec:well-orders`): successors and the lexicographic stages of a
well-ordered set (`def:lex-stages`), blocks and their starts (`def:lex-block`), successors within a
block (`lem:lex-block-succ`), and three cofinal families (`lem:lex-cofinal`).

Let `K` be a well-ordered set. An element `s` has a successor (`WellOrder.HasSucc`) when some `t` is
the successor of `s` (`def:succ-limit-stage`); the successor is then unique
(`WellOrder.IsSucc.unique`), and `WellOrder.succ` is the one chosen by the axiom of choice, written
`s⁺`. The lexicographic stages of `K` (`WellOrder.LexStage`) are the pairs `(s, n)` of an element
`s ∈ K` and a natural number `n` with `n = 0` unless `s` has a successor, ordered
lexicographically (`WellOrder.lexLt`); they form a well-ordered set `Lex(K)` (`WellOrder.lex`).

The block of `s` is `(s, 0) < (s, 1) < ⋯` if `s` has a successor, all below `(s⁺, 0)`, and its start
`(s, 0)` alone otherwise (`rem:lex-stages`). In the transfinite composites
(`cor:transfinite-composite`, `cor:transfinite-composite-model`), with `K` the stages of length `I`,
the block of `s` indexes a chain indexed by `ℕ` that refines the morphism from `s` to `s⁺`, and the
start `(s, 0)` stands for the stage `s` itself. In particular the base `∗` of the stages contributes
the stage `(∗, 0)`, the least element of `Lex(I^◁)`, which lies directly above the base of the
stages of length `Lex(I^◁)` (`rem:transfinite-composite`).

A lexicographic stage is a structure with a propositional field `valid`, so two with the same
element and number are equal (`WellOrder.LexStage.ext`), objects indexed by them are defined by
cases on `n` with no recursion along `K`, and well-foundedness of `K` enters only the
well-foundedness of `Lex(K)`. The elementary facts about the order (antisymmetry of `≤`, the
comparison of the stage order with the order of `K`, and comparisons of lexicographic stages) have
no blueprint node of their own (`rem:lex-stages`).

## Background

Recall from `Prerequisites/WellOrder.lean` that a well-order `W : WellOrder K` (`def:well-order`)
has a strict order `W.lt` that is irreflexive, transitive, total and well-founded, that `W.le a b`
means `W.lt a b ∨ a = b`, that `W.IsSucc s t` says that `t` is the successor of `s` and
`W.IsLimit t` that `t` is a limit (`def:succ-limit-stage`), and that `W.stages` is the well-order
of the stages of length `K`, encoded as `Option K` with the base `none` below every `some a`
(`def:stage-order`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

namespace WellOrder

variable {K : Type} (W : WellOrder K)

/-! ### Successors -/

/-- **Having a successor** (blueprint `def:lex-stages` (1)): some `t` is the successor of `s`. -/
def HasSucc (s : K) : Prop := ∃ t : K, W.IsSucc s t

/-- Having a successor, unfolded. It holds by definition and has no blueprint node of its own. -/
theorem hasSucc_def (s : K) : W.HasSucc s ↔ ∃ t : K, W.IsSucc s t := Iff.rfl

/-- **The successor** `s⁺` of an element that has one (blueprint `def:lex-stages` (1)), chosen by
the axiom of choice; every successor of `s` equals it (`WellOrder.IsSucc.eq_succ`). -/
noncomputable def succ {s : K} (h : W.HasSucc s) : K := Classical.choose h

/-- The chosen successor `s⁺` is a successor of `s`. It is used in `def:lex-stages` and has no
blueprint node of its own. -/
theorem succ_isSucc {s : K} (h : W.HasSucc s) : W.IsSucc s (W.succ h) := Classical.choose_spec h

/-- `≤` is antisymmetric: `a ≤ b` and `b ≤ a` give `a = b`. It is an elementary consequence of the
conditions of `def:well-order` (`rem:lex-stages`), with no blueprint node of its own. -/
theorem le_antisymm {a b : K} (h₁ : W.le a b) (h₂ : W.le b a) : a = b := by
  cases h₁ with
  | inl h => exact absurd h (W.not_lt_of_le h₂)
  | inr h => exact h

/-- On the elements, the order `≤` of the stages is that of `K`: `a ≤ b` gives `a ≤ b` as stages.
It is a case of `def:stage-order`, with no blueprint node of its own. -/
theorem stages_le_some {a b : K} (h : W.le a b) : W.stages.le (some a) (some b) := by
  cases h with
  | inl h' => exact Or.inl h'
  | inr h' => exact Or.inr (congrArg some h')

/-- On the elements, the order `≤` of the stages is that of `K`: `a ≤ b` as stages gives `a ≤ b`.
It is a case of `def:stage-order`, with no blueprint node of its own. -/
theorem le_of_stages_le_some {a b : K} (h : W.stages.le (some a) (some b)) : W.le a b := by
  cases h with
  | inl h' => exact Or.inl h'
  | inr h' => exact Or.inr (Option.some.inj h')

/-- A successor among the elements is a successor among the stages: if `b` is the successor of `a`
in `K`, then `b` is the successor of `a` in the stages of length `K`, whose base lies below every
element. It is used with `lem:lex-block-succ` in Step 2 of the proofs of
`cor:transfinite-composite` and `cor:transfinite-composite-model`, and has no blueprint node of its
own. -/
theorem stages_isSucc_some {a b : K} (h : W.IsSucc a b) : W.stages.IsSucc (some a) (some b) := by
  refine ⟨h.left, fun r hr => ?_⟩
  cases r with
  | none => exact absurd hr (W.not_stageLt_none (some a))
  | some r' => exact W.stages_le_some (h.right r' hr)

end WellOrder

namespace WellOrder

variable {K : Type} {W : WellOrder K}

/-- An element has at most one successor: if `t` and `t'` are successors of `s`, then `t = t'`,
since each lies at or below the other. It is part (1) of `def:lex-stages`, with no blueprint node
of its own. -/
theorem IsSucc.unique {s t t' : K} (h : W.IsSucc s t) (h' : W.IsSucc s t') : t = t' :=
  W.le_antisymm (h.right t' h'.left) (h'.right t h.left)

/-- A successor is the chosen successor: if `t` is the successor of `s`, then `t = s⁺`. It is used
in `def:lex-stages` and has no blueprint node of its own. -/
theorem IsSucc.eq_succ {s t : K} (h : W.IsSucc s t) : t = W.succ ⟨t, h⟩ :=
  h.unique (W.succ_isSucc ⟨t, h⟩)

end WellOrder

namespace WellOrder

variable {K : Type} (W : WellOrder K)

/-! ### The lexicographic stages -/

/-- **Lexicographic stages** (blueprint `def:lex-stages` (2)): the pairs `(s, n)` of an element
`s ∈ K` (`stage`) and a natural number `n` (`pos`) such that `n = 0` or `s` has a successor
(`valid`). -/
structure LexStage (W : WellOrder K) : Type where
  stage : K
  pos : Nat
  valid : pos = 0 ∨ W.HasSucc stage

/-- Lexicographic stages with the same element and the same number are equal, since the field
`valid` is a proposition (`rem:lex-stages`). It has no blueprint node of its own. -/
theorem LexStage.ext {p q : W.LexStage} (h₁ : p.stage = q.stage) (h₂ : p.pos = q.pos) : p = q := by
  cases p with
  | mk s n v =>
    cases q with
    | mk s' n' v' =>
      have hs : s = s' := h₁
      have hn : n = n' := h₂
      subst hs
      subst hn
      rfl

/-- **The lexicographic order** (blueprint `def:lex-stages` (3)): `(s, n) < (s', n')` when
`s < s'`, or `s = s'` and `n < n'`. -/
def lexLt (p q : W.LexStage) : Prop :=
  W.lt p.stage q.stage ∨ (p.stage = q.stage ∧ p.pos < q.pos)

/-- The lexicographic order, unfolded. It holds by definition and has no blueprint node of its
own. -/
theorem lexLt_def (p q : W.LexStage) :
    W.lexLt p q ↔ W.lt p.stage q.stage ∨ (p.stage = q.stage ∧ p.pos < q.pos) := Iff.rfl

/-- The lexicographic order is irreflexive: neither `s < s` nor `n < n` holds. Part of
`def:lex-stages` (3), with no blueprint node of its own. -/
theorem lexLt_irrefl (p : W.LexStage) : ¬ W.lexLt p p := by
  intro h
  cases h with
  | inl h' => exact W.lt_irrefl p.stage h'
  | inr h' => exact Nat.lt_irrefl p.pos h'.right

/-- The lexicographic order is transitive. There are four cases, by the two comparisons; an equation
of elements is substituted into the other comparison. Part of `def:lex-stages` (3), with no
blueprint node of its own. -/
theorem lexLt_trans {p q r : W.LexStage} (h₁ : W.lexLt p q) (h₂ : W.lexLt q r) : W.lexLt p r := by
  cases h₁ with
  | inl h₁ =>
    cases h₂ with
    | inl h₂ => exact Or.inl (W.lt_trans h₁ h₂)
    | inr h₂ =>
      have h : W.lt p.stage r.stage := Eq.subst (motive := fun x => W.lt p.stage x) h₂.left h₁
      exact Or.inl h
  | inr h₁ =>
    cases h₂ with
    | inl h₂ =>
      have h : W.lt p.stage r.stage :=
        Eq.subst (motive := fun x => W.lt x r.stage) h₁.left.symm h₂
      exact Or.inl h
    | inr h₂ => exact Or.inr ⟨h₁.left.trans h₂.left, Nat.lt_trans h₁.right h₂.right⟩

/-- The lexicographic order is total: compare the elements and, when they are equal, the numbers.
Part of `def:lex-stages` (3), with no blueprint node of its own. -/
theorem lexLt_total (p q : W.LexStage) : W.lexLt p q ∨ p = q ∨ W.lexLt q p := by
  cases W.lt_total p.stage q.stage with
  | inl h => exact Or.inl (Or.inl h)
  | inr h =>
    cases h with
    | inl e =>
      cases Nat.lt_trichotomy p.pos q.pos with
      | inl h' => exact Or.inl (Or.inr ⟨e, h'⟩)
      | inr h' =>
        cases h' with
        | inl e' => exact Or.inr (Or.inl (LexStage.ext W e e'))
        | inr h'' => exact Or.inr (Or.inr (Or.inr ⟨e.symm, h''⟩))
    | inr h' => exact Or.inr (Or.inr (Or.inl h'))

/-- The lexicographic order is well-founded. A lexicographic stage `(s, n)` is accessible by
induction on `s` along the order of `K` and, for a fixed `s`, by induction on `n`: the stages below
`(s, n)` are the `(s', n')` with `s' < s` and the `(s, n')` with `n' < n`. Part of
`def:lex-stages` (3), with no blueprint node of its own. -/
theorem lexLt_wf : WellFounded W.lexLt := by
  have key : ∀ (s : K) (n : Nat) (p : W.LexStage), p.stage = s → p.pos = n → Acc W.lexLt p := by
    intro s
    induction s using W.wf.induction with
    | _ s ihs =>
      intro n
      induction n using Nat.lt_wfRel.wf.induction with
      | _ n ihn =>
        intro p hps hpn
        refine Acc.intro p (fun q hq => ?_)
        cases hq with
        | inl h =>
          have h' : W.lt q.stage s := Eq.subst (motive := fun x => W.lt q.stage x) hps h
          exact ihs q.stage h' q.pos q rfl rfl
        | inr h =>
          have h' : q.pos < n := Eq.subst (motive := fun x => q.pos < x) hpn h.right
          exact ihn q.pos h' q (h.left.trans hps) rfl
  exact WellFounded.intro (fun p => key p.stage p.pos p rfl rfl)

/-- **The well-ordered set of the lexicographic stages** (blueprint `def:lex-stages` (3)): `Lex(K)`
with the lexicographic order. -/
def lex : WellOrder W.LexStage where
  lt := W.lexLt
  lt_irrefl := W.lexLt_irrefl
  lt_trans := W.lexLt_trans
  lt_total := W.lexLt_total
  wf := W.lexLt_wf

/-- The order of `Lex(K)` is `lexLt`. It holds by definition and has no blueprint node of its own.
-/
theorem lex_lt : W.lex.lt = W.lexLt := rfl

/-- **The start of a block** (blueprint `def:lex-block`): the lexicographic stage `(s, 0)`. -/
def lexStart (s : K) : W.LexStage := ⟨s, 0, Or.inl rfl⟩

/-- **Blocks** (blueprint `def:lex-block`): the lexicographic stage `(s, n)` of the block of an
element `s` that has a successor. -/
def lexAt {s : K} (hs : W.HasSucc s) (n : Nat) : W.LexStage := ⟨s, n, Or.inr hs⟩

/-- `≤` between lexicographic stages: if `(s, n) ≤ (s', n')`, then `s < s'`, or `s = s'` and
`n ≤ n'`. It is an elementary property of the order of `def:lex-stages`, with no
blueprint node of its own. -/
theorem lex_le_cases {p q : W.LexStage} (h : W.lex.le p q) :
    W.lt p.stage q.stage ∨ (p.stage = q.stage ∧ p.pos ≤ q.pos) := by
  cases h with
  | inl h' =>
    cases h' with
    | inl h'' => exact Or.inl h''
    | inr h'' => exact Or.inr ⟨h''.left, Nat.le_of_lt h''.right⟩
  | inr h' =>
    subst h'
    exact Or.inr ⟨rfl, Nat.le_refl p.pos⟩

/-- `≤` between lexicographic stages whose elements are not strictly ordered: if `(s, n) ≤ (s', n')`
and `s < s'` fails, then `s = s'` and `n ≤ n'`. It is an elementary property of the order of
`def:lex-stages`, with no blueprint node of its own. -/
theorem lex_le_same {p q : W.LexStage} (h : W.lex.le p q) (hn : ¬ W.lt p.stage q.stage) :
    p.stage = q.stage ∧ p.pos ≤ q.pos := by
  cases W.lex_le_cases h with
  | inl h' => exact absurd h' hn
  | inr h' => exact h'

/-- If `p ≤ q` and the element of `p` is not below that of `q`, the two elements are equal, so the
field `valid` of `q` holds for the element of `p`. It is an elementary property of the order of
`def:lex-stages`, with no blueprint node of its own. The morphisms of the refined chain
(`TChainFrom.StepChains.lexMap`) use it. -/
theorem lexMove_valid {p q : W.LexStage} (h : W.lex.le p q) (hn : ¬ W.lt p.stage q.stage) :
    q.pos = 0 ∨ W.HasSucc p.stage :=
  Eq.subst (motive := fun x => q.pos = 0 ∨ W.HasSucc x) (W.lex_le_same h hn).left.symm q.valid

/-- With the hypotheses of `lexMove_valid`, the lexicographic stage with the element of `p` and the
number of `q` is `q`. It is an elementary property of the order of `def:lex-stages`, with no
blueprint node of its own. -/
theorem lexMove_eq {p q : W.LexStage} (h : W.lex.le p q) (hn : ¬ W.lt p.stage q.stage) :
    (⟨p.stage, q.pos, W.lexMove_valid h hn⟩ : W.LexStage) = q :=
  LexStage.ext W (W.lex_le_same h hn).left rfl

/-- Within a block, `≤` is the order of the numbers: `(s, n) ≤ (s, n')` when `n ≤ n'`. It is an
elementary property of the order of `def:lex-stages`, with no blueprint node of its own. -/
theorem lex_le_of_pos_le {p q : W.LexStage} (e : p.stage = q.stage) (h : p.pos ≤ q.pos) :
    W.lex.le p q := by
  cases Nat.eq_or_lt_of_le h with
  | inl h' => exact Or.inr (LexStage.ext W e h')
  | inr h' => exact Or.inl (Or.inr ⟨e, h'⟩)

/-- The starts of the blocks are ordered as the elements: `s ≤ s'` gives `(s, 0) ≤ (s', 0)`.
It is an elementary property of the order of `def:lex-stages`, with no
blueprint node of its own. -/
theorem lexStart_le_lexStart {s s' : K} (h : W.le s s') :
    W.lex.le (W.lexStart s) (W.lexStart s') := by
  cases h with
  | inl h' => exact Or.inl (Or.inl h')
  | inr h' => exact Or.inr (congrArg W.lexStart h')

/-- The start of the block of a least element lies at or below every lexicographic stage: if `s ≤ x`
for every `x ∈ K`, then `(s, 0) ≤ q` for every `q`. It is an elementary property of the order of
`def:lex-stages`, with no blueprint node of its own. -/
theorem lexStart_le_of_least {s : K} (hs : ∀ x : K, W.le s x) (q : W.LexStage) :
    W.lex.le (W.lexStart s) q := by
  cases hs q.stage with
  | inl h => exact Or.inl (Or.inl h)
  | inr h => exact W.lex_le_of_pos_le h (Nat.zero_le q.pos)

/-- Nothing lies below the start of the block of a minimal element: if no `x ∈ K` lies below `s`,
then no lexicographic stage lies below `(s, 0)`. It is an elementary property of the order of
`def:lex-stages`, with no blueprint node of its own. -/
theorem not_lt_lexStart_of_least {s : K} (hs : ∀ x : K, ¬ W.lt x s) (p : W.LexStage) :
    ¬ W.lex.lt p (W.lexStart s) := by
  intro h
  cases h with
  | inl h' => exact hs p.stage h'
  | inr h' => exact Nat.not_lt_zero p.pos h'.right

/-! ### Successors and cofinality -/

/-- **Successors within a block** (blueprint `lem:lex-block-succ`): if `s` has a successor, then
`(s, n + 1)` is the successor of `(s, n)` in `Lex(K)` for every `n`. A stage above `(s, n)` has a
larger element, or the element `s` and a number `n' > n`, hence `n' ≥ n + 1`. -/
theorem lexAt_isSucc {s : K} (hs : W.HasSucc s) (n : Nat) :
    W.lex.IsSucc (W.lexAt hs n) (W.lexAt hs (n + 1)) := by
  refine ⟨Or.inr ⟨rfl, Nat.lt_succ_self n⟩, fun r hr => ?_⟩
  cases hr with
  | inl h => exact Or.inl (Or.inl h)
  | inr h => exact W.lex_le_of_pos_le h.left (Nat.succ_le_of_lt h.right)

/-- **Cofinal lexicographic stages**, part (1) (blueprint `lem:lex-cofinal`): every lexicographic
stage `(s, n)` lies at or below `(r, 0)` for some `r ∈ K`: `r = s` if `n = 0`, and `r = s⁺`
otherwise. -/
theorem exists_le_lexStart (p : W.LexStage) : ∃ r : K, W.lex.le p (W.lexStart r) := by
  cases p.valid with
  | inl h => exact ⟨p.stage, Or.inr (LexStage.ext W rfl h)⟩
  | inr hs => exact ⟨W.succ hs, Or.inl (Or.inl (W.succ_isSucc hs).left)⟩

/-- **Cofinal lexicographic stages**, part (2) (blueprint `lem:lex-cofinal`): if `t` is the
successor of `s`, every lexicographic stage `p < (t, 0)` lies at or below `(s, m)` for some `m`;
here `(s, m)` is a lexicographic stage since `s` has the successor `t`. The element of `p` is below
`t`, hence at or below `s` (`lem:succ-unique` (3)): if it is below `s`, take `m = 0`; if it is `s`,
take for `m` the number of `p`. -/
theorem exists_le_lexAt {s t : K} (h : W.IsSucc s t) {p : W.LexStage}
    (hp : W.lex.lt p (W.lexStart t)) : ∃ m : Nat, W.lex.le p (W.lexAt ⟨t, h⟩ m) := by
  have hlt : W.lt p.stage t := by
    cases hp with
    | inl h' => exact h'
    | inr h' => exact absurd h'.right (Nat.not_lt_zero p.pos)
  cases h.le_of_lt hlt with
  | inl h' => exact ⟨0, Or.inl (Or.inl h')⟩
  | inr h' => exact ⟨p.pos, Or.inr (LexStage.ext W h' rfl)⟩

/-- **Cofinal lexicographic stages**, part (3) (blueprint `lem:lex-cofinal`): if `t` is a limit,
every lexicographic stage `p < (t, 0)` lies below `(r, 0)` for some `r < t`, an element strictly
between the element of `p` and `t`. -/
theorem exists_lt_lexStart {t : K} (ht : W.IsLimit t) {p : W.LexStage}
    (hp : W.lex.lt p (W.lexStart t)) : ∃ r : K, W.lt r t ∧ W.lex.lt p (W.lexStart r) := by
  have hlt : W.lt p.stage t := by
    cases hp with
    | inl h' => exact h'
    | inr h' => exact absurd h'.right (Nat.not_lt_zero p.pos)
  obtain ⟨r, hpr, hrt⟩ := ht.right p.stage hlt
  exact ⟨r, hrt, Or.inl hpr⟩

end WellOrder

end HomotopyHypothesis.CategoryTheory
