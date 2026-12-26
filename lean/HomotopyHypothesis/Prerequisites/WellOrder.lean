/-!
# Well-ordered sets, the stages of length `I`, successors and limits

This file formalizes the section "Well-ordered sets" of the Prerequisites chapter (blueprint
`sec:well-orders`) up to its last subsection: well-ordered sets (`def:well-order`), the well-ordered
set `ℕ` (`def:nat-well-order`), the stages of length `I` (`def:stage-order`), successors and limits
(`def:succ-limit-stage`), and the lemmas `lem:stage-trichotomy` and `lem:succ-unique`. The
lexicographic stages are in `Prerequisites/WellOrderLex.lean`.

A well-order on a set `I` (`WellOrder I`) is a relation `<` that is irreflexive, transitive, total
and well-founded; `a ≤ b` means `a < b` or `a = b` (`WellOrder.le`). Well-foundedness is stated
through accessibility (`WellFounded`), which is what an induction along `<` uses. No type of
ordinals is introduced: a length is a well-ordered set `I`, given as a parameter, and "of length
`α`" is read as "of length `I`" for a well-ordered set `I` of order type `α` (`rem:well-order`).

The stages of length `I` are the elements of `I` and a new element `∗`, the base, placed below all
of them; they form a well-ordered set `I^◁` (`WellOrder.stages`). They are encoded as `Option I`,
with `none` the base and `some a` the element `a ∈ I`, ordered by `WellOrder.stageLt`.

An element `t` is the successor of `s` (`WellOrder.IsSucc s t`) if `s < t` and `t ≤ r` for every
`r > s`; it is a limit (`WellOrder.IsLimit t`) if some element lies below it and between any `s < t`
and `t` there is another element. Every element is least, a successor or a limit
(`WellOrder.trichotomy`); an element is the successor of at most one element, a limit is not a
successor, and every element below the successor of `s₀` lies at or below `s₀`
(`WellOrder.IsSucc.eq`, `WellOrder.IsLimit.not_isSucc`, `WellOrder.IsSucc.le_of_lt`). These facts do
not use well-foundedness; they hold for every strict total order (`rem:succ-limit`).

The stage order carries the well-founded inductions over the stages in the chains of length `I`
(`Prerequisites/TransfiniteChain.lean`) and in the chapter "Towers and complexes of ordinal length"
(`ch:transfinite`), where successors and limits serve the comparison of towers of length `I` with
the classical ones.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Well-ordered set** (blueprint `def:well-order`). A well-order on a set `I` is a relation `<`
on `I` (`lt`) that is (i) irreflexive, (ii) transitive, (iii) total, `a < b` or `a = b` or `b < a`,
and (iv) well-founded (`wf`): every element is accessible. A well-ordered set is a set with a
well-order. -/
structure WellOrder (I : Type) where
  lt : I → I → Prop
  lt_irrefl : ∀ a : I, ¬ lt a a
  lt_trans : ∀ {a b c : I}, lt a b → lt b c → lt a c
  lt_total : ∀ a b : I, lt a b ∨ a = b ∨ lt b a
  wf : WellFounded lt

namespace WellOrder

variable {I : Type} (W : WellOrder I)

/-- The non-strict order of a well-ordered set (blueprint `def:well-order`): `a ≤ b` when `a < b`
or `a = b`. -/
def le (a b : I) : Prop := W.lt a b ∨ a = b

/-- `a ≤ b` means `a < b` or `a = b`. It holds by definition and has no blueprint node of its own.
-/
theorem le_def (a b : I) : W.le a b ↔ W.lt a b ∨ a = b := Iff.rfl

/-- `≤` is reflexive: `a ≤ a`. It is an elementary consequence of the conditions of `def:well-order`
(`rem:well-order`), with no blueprint node of its own. -/
theorem le_refl (a : I) : W.le a a := Or.inr rfl

/-- `a < b` implies `a ≤ b`. It is an elementary consequence of the conditions of `def:well-order`
(`rem:well-order`), with no blueprint node of its own. -/
theorem le_of_lt {a b : I} (h : W.lt a b) : W.le a b := Or.inl h

/-- `a ≤ b` and `b < c` give `a < c`. It is an elementary consequence of the conditions of
`def:well-order` (`rem:well-order`), with no blueprint node of its own. -/
theorem lt_of_le_of_lt {a b c : I} (h₁ : W.le a b) (h₂ : W.lt b c) : W.lt a c := by
  cases h₁ with
  | inl h => exact W.lt_trans h h₂
  | inr h =>
    subst h
    exact h₂

/-- `a < b` and `b ≤ c` give `a < c`. It is an elementary consequence of the conditions of
`def:well-order` (`rem:well-order`), with no blueprint node of its own. -/
theorem lt_of_lt_of_le {a b c : I} (h₁ : W.lt a b) (h₂ : W.le b c) : W.lt a c := by
  cases h₂ with
  | inl h => exact W.lt_trans h₁ h
  | inr h =>
    subst h
    exact h₁

/-- `≤` is transitive: `a ≤ b` and `b ≤ c` give `a ≤ c`. It is an elementary consequence of the
conditions of `def:well-order` (`rem:well-order`), with no blueprint node of its own. -/
theorem le_trans {a b c : I} (h₁ : W.le a b) (h₂ : W.le b c) : W.le a c := by
  cases h₂ with
  | inl h => exact Or.inl (W.lt_of_le_of_lt h₁ h)
  | inr h =>
    subst h
    exact h₁

/-- `a ≤ b` excludes `b < a`, since `a ≤ b < a` would give `a < a`. It is an elementary consequence
of the conditions of `def:well-order` (`rem:well-order`), with no blueprint node of its own. -/
theorem not_lt_of_le {a b : I} (h : W.le a b) : ¬ W.lt b a :=
  fun h' => W.lt_irrefl a (W.lt_of_le_of_lt h h')

/-- If `b < a` fails, then `a ≤ b`, by totality. It is an elementary consequence of the conditions
of `def:well-order` (`rem:well-order`), with no blueprint node of its own. -/
theorem le_of_not_lt {a b : I} (h : ¬ W.lt b a) : W.le a b := by
  cases W.lt_total a b with
  | inl h' => exact Or.inl h'
  | inr h' =>
    cases h' with
    | inl h'' => exact Or.inr h''
    | inr h'' => exact absurd h'' h

/-- **The well-ordered set `ℕ`** (blueprint `def:nat-well-order`): the natural numbers with their
usual order. The four conditions are taken from the core of Lean (`Nat.lt_irrefl`, `Nat.lt_trans`,
`Nat.lt_trichotomy`, and the well-foundedness `Nat.lt_wfRel.wf`). -/
def nat : WellOrder Nat where
  lt a b := a < b
  lt_irrefl := Nat.lt_irrefl
  lt_trans := Nat.lt_trans
  lt_total := Nat.lt_trichotomy
  wf := Nat.lt_wfRel.wf

/-! ### The stages of length `I` -/

/-- **The stages of length `I`**, their order (blueprint `def:stage-order`). The stages are encoded
as `Option I`: the base `∗` is `none` and the element `a ∈ I` is `some a`. The base lies below every
element of `I`, no stage lies below the base, and `a < b` as stages exactly when `a < b` in `I`.
It is defined by cases on the two stages. -/
def stageLt : Option I → Option I → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some a, some b => W.lt a b

/-- The base lies below every element of `I`: `∗ < b` as stages, for `b ∈ I`. It is a case of
`def:stage-order` and has no blueprint node of its own. -/
theorem stageLt_none_some (b : I) : W.stageLt none (some b) := trivial

/-- On the elements of `I` the order of the stages is the order of `I`. It holds by definition; it
is a case of `def:stage-order` and has no blueprint node of its own. -/
theorem stageLt_some_some (a b : I) : W.stageLt (some a) (some b) ↔ W.lt a b := Iff.rfl

/-- No stage lies below the base: `s < ∗` fails for every stage `s`. It is a case of
`def:stage-order` and has no blueprint node of its own. -/
theorem not_stageLt_none (s : Option I) : ¬ W.stageLt s none := by
  cases s with
  | none => exact fun h => h
  | some _ => exact fun h => h

/-- **The stages of length `I`**, well-foundedness (blueprint `def:stage-order`). The base is
accessible, since no stage lies below it; an element `a ∈ I` is accessible by induction along `<` in
`I`, since the stages below `a` are the base and the elements `b < a` of `I`. -/
theorem stageLt_wf : WellFounded W.stageLt := by
  have hnone : Acc W.stageLt none :=
    Acc.intro none (fun s hs => absurd hs (W.not_stageLt_none s))
  have hsome : ∀ a : I, Acc W.stageLt (some a) := by
    intro a
    induction a using W.wf.induction with
    | _ a ih =>
      refine Acc.intro (some a) (fun s hs => ?_)
      cases s with
      | none => exact hnone
      | some b => exact ih b hs
  refine WellFounded.intro (fun s => ?_)
  cases s with
  | none => exact hnone
  | some a => exact hsome a

/-- **The stages of length `I`** (blueprint `def:stage-order`): the well-ordered set `I^◁` of the
stages, with the order `stageLt`. Irreflexivity, transitivity and totality are checked by cases on
which of the stages involved are the base; well-foundedness is `stageLt_wf`. -/
def stages : WellOrder (Option I) where
  lt := W.stageLt
  lt_irrefl s := by
    cases s with
    | none => exact fun h => h
    | some a => exact W.lt_irrefl a
  lt_trans {s t r} h₁ h₂ := by
    cases s with
    | none =>
      cases t with
      | none => exact absurd h₁ (W.not_stageLt_none none)
      | some _ =>
        cases r with
        | none => exact absurd h₂ (W.not_stageLt_none _)
        | some _ => exact trivial
    | some a =>
      cases t with
      | none => exact absurd h₁ (W.not_stageLt_none _)
      | some b =>
        cases r with
        | none => exact absurd h₂ (W.not_stageLt_none _)
        | some c => exact W.lt_trans (b := b) h₁ h₂
  lt_total s t := by
    cases s with
    | none =>
      cases t with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => exact Or.inl trivial
    | some a =>
      cases t with
      | none => exact Or.inr (Or.inr trivial)
      | some b =>
        cases W.lt_total a b with
        | inl h => exact Or.inl h
        | inr h =>
          cases h with
          | inl h' => exact Or.inr (Or.inl (congrArg some h'))
          | inr h' => exact Or.inr (Or.inr h')
  wf := W.stageLt_wf

/-- The order of the well-ordered set of stages is `stageLt`. It holds by definition and has no
blueprint node of its own. -/
theorem stages_lt : W.stages.lt = W.stageLt := rfl

/-- The base lies at or below every stage: `∗ ≤ s` for every stage `s` of length `I`. It is a
consequence of `def:stage-order` and has no blueprint node of its own. -/
theorem stages_none_le (s : Option I) : W.stages.le none s := by
  cases s with
  | none => exact Or.inr rfl
  | some _ => exact Or.inl trivial

/-! ### Successor and limit elements -/

/-- **Successor** (blueprint `def:succ-limit-stage` (1)): `t` is the successor of `s` if `s < t`
and `t ≤ r` for every `r` with `s < r`. -/
def IsSucc (s t : I) : Prop := W.lt s t ∧ ∀ r : I, W.lt s r → W.le t r

/-- **Limit** (blueprint `def:succ-limit-stage` (2)): `t` is a limit if some element lies below
`t`, and for every `s < t` there is an `r` with `s < r < t`. -/
def IsLimit (t : I) : Prop :=
  (∃ s : I, W.lt s t) ∧ ∀ s : I, W.lt s t → ∃ r : I, W.lt s r ∧ W.lt r t

/-- **Every element is least, a successor or a limit** (blueprint `lem:stage-trichotomy`). For
every `t` in a well-ordered set, no element lies below `t`, or `t` is the successor of some `s`, or
`t` is a limit. If some element lies below `t` and `t` is not a limit, some `s < t` has nothing
strictly between it and `t`, and then `t` is the successor of `s` by totality. The case
distinctions are classical, and well-foundedness is not used (`rem:succ-limit`). -/
theorem trichotomy (t : I) :
    (∀ s : I, ¬ W.lt s t) ∨ (∃ s : I, W.IsSucc s t) ∨ W.IsLimit t := by
  by_cases hb : ∃ s : I, W.lt s t
  · by_cases hl : ∀ s : I, W.lt s t → ∃ r : I, W.lt s r ∧ W.lt r t
    · exact Or.inr (Or.inr ⟨hb, hl⟩)
    · -- Some `s < t` has nothing strictly between it and `t`, and `t` is its successor.
      have hs : ∃ s : I, W.lt s t ∧ ¬ ∃ r : I, W.lt s r ∧ W.lt r t := by
        refine Classical.byContradiction (fun hn => hl (fun s hst => ?_))
        exact Classical.byContradiction (fun hr => hn ⟨s, hst, hr⟩)
      obtain ⟨s, hst, hnr⟩ := hs
      have hsucc : W.IsSucc s t :=
        ⟨hst, fun r hsr => W.le_of_not_lt (fun hrt => hnr ⟨r, hsr, hrt⟩)⟩
      exact Or.inr (Or.inl ⟨s, hsucc⟩)
  · exact Or.inl (fun s hs => hb ⟨s, hs⟩)

end WellOrder

namespace WellOrder

variable {I : Type} {W : WellOrder I}

/-- **Predecessors**, part (1) (blueprint `lem:succ-unique`): if `t` is the successor of `s` and of
`s'`, then `s = s'`. By totality: `s < s'` would give `t ≤ s' < t`, and `s' < s` would give
`t ≤ s < t`. -/
theorem IsSucc.eq {s s' t : I} (h : W.IsSucc s t) (h' : W.IsSucc s' t) : s = s' := by
  cases W.lt_total s s' with
  | inl hlt =>
    have hts' : W.le t s' := h.right s' hlt
    exact absurd h'.left (W.not_lt_of_le hts')
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hts : W.le t s := h'.right s hgt
      exact absurd h.left (W.not_lt_of_le hts)

/-- **Predecessors**, part (2) (blueprint `lem:succ-unique`): a limit `t` is the successor of no
element. If `t` were the successor of `s`, then `s < t` gives an `r` with `s < r < t`, while the
successor property gives `t ≤ r`. Only the second clause of the definition of a limit is used. -/
theorem IsLimit.not_isSucc {s t : I} (hl : W.IsLimit t) (h : W.IsSucc s t) : False := by
  obtain ⟨r, hsr, hrt⟩ := hl.right s h.left
  have htr : W.le t r := h.right r hsr
  exact W.not_lt_of_le htr hrt

/-- **Predecessors**, part (3) (blueprint `lem:succ-unique`): if `t` is the successor of `s₀` and
`s < t`, then `s ≤ s₀`. Otherwise `s₀ < s` by totality, and the successor property gives `t ≤ s`,
against `s < t`. It is the inequality in the statement of `lem:below-cocone-succ`. -/
theorem IsSucc.le_of_lt {s₀ t s : I} (h : W.IsSucc s₀ t) (hs : W.lt s t) : W.le s s₀ :=
  W.le_of_not_lt (fun hlt => W.not_lt_of_le (h.right s hlt) hs)

end WellOrder

end HomotopyHypothesis.CategoryTheory
