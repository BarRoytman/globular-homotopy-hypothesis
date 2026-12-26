import HomotopyHypothesis.VerticalExtension.Stage

/-!
# Properties of the next stage

This file formalizes the subsection "Properties of the next stage" of the section "A step of vertical fillers"
(`sec:verticalext-step`). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have
the dimension property, `χ` an admissible contraction of `𝓐`, `(E, υ, Φ, V)` a stage for vertical fillers over
`(𝓐, χ)`, `(E', υ', Φ', V')` its next stage and `σ : E → E'` the step. The file proves three facts.

* `lem:vertical-step` (a): for a marked generator `(X, S)` of `E` due for a vertical filler, with
  vertical pair `(y, y')` relative to `Φ`, the output of the new generator `V_new(X, S)` has source
  `σ(y)` and target `σ(y')` (`Stage.src_output_new`, `Stage.tgt_output_new`).
* `lem:vertical-step` (b): `Φ'(X', S) = x` holds exactly when either `σ_!Φ(X', S) = x`, or `σ_!Φ` is
  undefined at `(X', S)`, `V'` is defined there, and `x` is the filler of `(X', S)` through the output
  of `V'(X', S)` and is a filler of `(X', S)` relative to `σ_!Φ` (`Stage.next_fillers_eq_some`).
* `lem:vertical-step-vertical`: `V'(σX, S)` is `σ(V(X, S))` where `V` is defined and `V_new(X, S)`
  where `(X, S)` is due (`Stage.next_verticalFiller_gen`), and `V'` is undefined at every marked
  generator whose generator is new (`Stage.next_verticalFiller_new`).

The proofs are those of the blueprint. Part (a) of `lem:vertical-step` is `lem:adjoin-pairs` (b) at
the index `(X, S)` of the family of due vertical pairs. Part (b) of `lem:vertical-step` and part (a)
of `lem:vertical-step-vertical` unfold the definitions of `Φ'` and `V'` and split into the cases of
`def:vertical-step`; part (b) of `lem:vertical-step-vertical` holds by definition. The formalization
departs from the blueprint statement in two places. Part (a) of `lem:vertical-step` is split into a
theorem for the source and one for the target. The last sentence of part (b), `σ_!Φ ≤ Φ'`, is the
separate theorem `Stage.readFillers_le`, proved from the unfolding lemma `Stage.nextFillers_of_read`
rather than from `Stage.next_fillers_eq_some`; later files cite it under its own name.

## Background

From `VerticalExtension/Stage.lean`: a stage `st : Stage χ` is a quadruple `(E, υ, Φ, V)` (`def:vertical-stage`), with
`st.ext = E`, `st.fromCoherator = υ : 𝓐 → E` from `𝓐`, `st.fillers = Φ`, a filler set on `E` for the operations `𝒪^υ`,
and `st.verticalFiller X S = V(X, S)`, an optional generator of arity table `U_S` (the vertical table of `S`,
`S.verticalTable`) and dimension `n + 1` for `X ∈ Gen_{T,n}`. A marked generator `(X, S)` is due (`Stage.IsDue`,
`def:vertical-due`) when `X` is not a formal coherence, `V` is undefined at `(X, S)`, and the datum of `J_S` is
compatible at the faces of `φ_X` relative to `Φ`. An index `i : st.DueIndex` records a due marked generator, with
`i.gen = X` and `i.marking = S`. In the next stage `st.next` (`def:vertical-step-components`, `def:vertical-step`),
`st.nextExt = E'`, `st.nextHom = σ`, `st.nextFrom = υ'`, `st.readFillers = σ_!Φ`, `st.newVertical i = V_new(X, S)`,
`st.next.fillers = Φ'` and `st.next.verticalFiller = V'`.

A filler set (`FillerSet`, `def:filler-set`) assigns to some marked generators `(X, S)` with
`X ∈ Gen_{T,n}` an `(n+2)`-cell of the chosen relative cylinder `J_S`; the value `some x` means
"defined with value `x`" and `none` means "undefined". The order `Φ ≤ Ψ` (`FillerSet.Le`) says that
`Ψ` agrees with `Φ` wherever `Φ` is defined. With `(β, θ, μ)` the datum of `J_S` and `ξ_S(φ_X)` the
canonical conjugate relative to `Φ`, a filler of `(X, S)` relative to `Φ` (`FillerSet.IsFiller`,
`def:filler-relative`) is an `(n+2)`-cell `x : ξ_S(φ_X) ⇒ θ(φ_X)` of `J_S`, where in addition the
datum of `J_S` is compatible relative to `Φ` at the faces of `φ_X` outside `⟨⟨S⟩⟩`. The vertical
pair of `(X, S)` (`FillerSet.verticalPair`, `def:vertical-pair`) is a pair of `(n+1)`-cells of
`D^{U_S}`, and the filler through an `(n+2)`-cell `w` of `D^{U_S}`
(`FillerSet.fillerThrough`, `def:filler-through`) is an `(n+2)`-cell `F_Φ(X, S; w)` of `J_S`; both
are formed along `υ`. For a morphism of globular extensions `σ` and a cell `z` of `D^U_E`,
`repCompareCell σ U z` is the image `σ(z)`, a cell of `D^U_{E'}` (`def:repcell-image`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
  (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) {χ : AdmissibleContraction 𝓐.ext}

namespace VerticalExt

namespace Stage

/-- **The source of the output of a new vertical filler** (blueprint `lem:vertical-step` (a)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `(E, υ, Φ, V)` a stage for vertical fillers over `(𝓐, χ)` with next stage
`(E', υ', Φ', V')` and step `σ : E → E'`, and `(X, S)` a marked generator of `E` due for a vertical filler, with
`X ∈ Gen_{T,n}` and vertical pair `(y, y')` relative to `Φ`. Then the output of the new generator `V_new(X, S)`, an
`(n+2)`-cell of `D^{U_S}_{E'}`, has source `s(φ_{V_new(X, S)}) = σ(y)`.

The index `i` is the due marked generator `(X, S)`. -/
theorem src_output_new (st : Stage χ) (i : st.DueIndex hΘ) :
    (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val.src ((st.nextExt hΘ hA).output (st.newVertical hΘ hA
        i))
      = repCompareCell (st.nextHom hΘ hA).map _ (FillerSet.verticalPair hΘ hA χ st.fromCoherator st.fillers i.gen
          i.marking).1 :=
  st.ext.adjoinPairs_src_output (st.duePairs hΘ hA) i

/-- **The target of the output of a new vertical filler** (blueprint `lem:vertical-step` (a)). Under
the hypotheses of `src_output_new`, the output of the new generator `V_new(X, S)` has target
`t(φ_{V_new(X, S)}) = σ(y')`, where `y'` is the second cell of the vertical pair of `(X, S)` relative
to `Φ`. -/
theorem tgt_output_new (st : Stage χ) (i : st.DueIndex hΘ) :
    (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val.tgt ((st.nextExt hΘ hA).output (st.newVertical hΘ hA
        i))
      = repCompareCell (st.nextHom hΘ hA).map _ (FillerSet.verticalPair hΘ hA χ st.fromCoherator st.fillers i.gen
          i.marking).2 :=
  st.ext.adjoinPairs_tgt_output (st.duePairs hΘ hA) i

/-- Where `σ_!Φ(X', S) = x`, also `Φ'(X', S) = x`, by the definition of `Φ'`. It is the step from which
`readFillers_le` follows. -/
theorem nextFillers_of_read (st : Stage χ) {T : Table} {n : Nat} (X' : (st.nextExt hΘ hA).Gen T n) (S : T.Marking)
    {x : (relCyl (AraCoherator.extensionOps χ (st.nextFrom hΘ hA)) S).cx.model.val.Cell (n + 2)}
    (hx : (st.readFillers hΘ hA).val X' S = some x) : (st.nextFillers hΘ hA).val X' S = some x := by
  show (match (st.readFillers hΘ hA).val X' S with
    | some x => some x
    | none => _) = some x
  rw [hx]

/-- The filler set of a stage, read along the step, is below the filler set of the next stage:
`σ_!Φ ≤ Φ'`. This is the last sentence of part (b) of `lem:vertical-step`, stated on its own. -/
theorem readFillers_le (st : Stage χ) : (st.readFillers hΘ hA).Le (st.next hΘ hA).fillers :=
  fun X' S _ hx => nextFillers_of_read hΘ hA st X' S hx

open Classical in
/-- **The filler set of the next stage** (blueprint `lem:vertical-step` (b)). Let `Θ` be a globular completion,
`𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝓐`,
`(E, υ, Φ, V)` a stage for vertical fillers over `(𝓐, χ)` with next stage `(E', υ', Φ', V')` and step `σ : E → E'`,
`T` a table, `n ≥ 0`, `X' ∈ Gen^{E'}_{T,n}`, `S` a marking of `T` and `x` an `(n+2)`-cell of `J_S` over `E'`. Then
`Φ'` is defined at `(X', S)` with `Φ'(X', S) = x` if and only if either

(i) `σ_!Φ` is defined at `(X', S)` and `σ_!Φ(X', S) = x`, or

(ii) `σ_!Φ` is undefined at `(X', S)`, `V'` is defined at `(X', S)`, the cell
`F_{σ_!Φ}(X', S; φ_{V'(X', S)})`, formed over `E'` along `υ'`, is a filler of `(X', S)` relative to
`σ_!Φ`, and `x` is that cell.

The bound variable `V` is the generator `V'(X', S)`. -/
theorem next_fillers_eq_some (st : Stage χ) {T : Table} {n : Nat} (X' : (st.nextExt hΘ hA).Gen T n) (S : T.Marking)
    (x : (relCyl (AraCoherator.extensionOps χ (st.nextFrom hΘ hA)) S).cx.model.val.Cell (n + 2)) :
    (st.next hΘ hA).fillers.val X' S = some x ↔
      (st.readFillers hΘ hA).val X' S = some x ∨
        ((st.readFillers hΘ hA).val X' S = none ∧ ∃ V, (st.next hΘ hA).verticalFiller X' S = some V ∧
          FillerSet.IsFiller hΘ (st.readFillers hΘ hA) X' S
            (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ hA).output
                V)) ∧
          x = FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ
              hA).output V)) := by
  show (match (st.readFillers hΘ hA).val X' S with
    | some x => some x
    | none =>
      match (st.nextVertical hΘ hA) X' S with
      | some V =>
        if FillerSet.IsFiller hΘ (st.readFillers hΘ hA) X' S
            (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ hA).output
                V))
        then some (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ
            hA).output V))
        else none
      | none => none) = some x ↔ _
  -- The cases of item (4) of `def:vertical-step`: first whether `σ_!Φ` is defined at `(X', S)`;
  -- where it is, alternative (ii) fails.
  cases hr : (st.readFillers hΘ hA).val X' S with
  | some y =>
    constructor
    · intro h
      exact Or.inl h
    · intro h
      cases h with
      | inl h => exact h
      | inr h => exact absurd h.1 (fun hc => Option.some_ne_none y hc)
  | none =>
    show (match (st.nextVertical hΘ hA) X' S with
      | some V =>
        if FillerSet.IsFiller hΘ (st.readFillers hΘ hA) X' S
            (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ hA).output
                V))
        then some (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ
            hA).output V))
        else none
      | none => none) = some x ↔ _
    -- `σ_!Φ` is undefined at `(X', S)`: next, whether `V'` is defined there.
    cases hv : (st.nextVertical hΘ hA) X' S with
    | none =>
      constructor
      · intro h
        exact absurd h.symm (Option.some_ne_none x)
      · intro h
        cases h with
        | inl h => exact absurd h.symm (Option.some_ne_none x)
        | inr h =>
          obtain ⟨V, hV, _⟩ := h.2
          have hV' : (st.nextVertical hΘ hA) X' S = some V := hV
          rw [hv] at hV'
          exact absurd hV'.symm (Option.some_ne_none V)
    | some V =>
      show (if FillerSet.IsFiller hΘ (st.readFillers hΘ hA) X' S
            (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ hA).output
                V))
          then some (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ
              hA).output V))
          else none) = some x ↔ _
      -- `V'(X', S) = V`: last, whether the filler through `φ_V` is a filler relative to `σ_!Φ`.
      by_cases hf : FillerSet.IsFiller hΘ (st.readFillers hΘ hA) X' S
          (FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ hA).output
              V))
      · rw [ite_eq_left hf]
        constructor
        · intro h
          exact Or.inr ⟨rfl, V, hv, hf, (Option.some.inj h).symm⟩
        · intro h
          cases h with
          | inl h => exact absurd h.symm (Option.some_ne_none x)
          | inr h =>
            obtain ⟨V', hV', _, hx⟩ := h.2
            have hV'' : (st.nextVertical hΘ hA) X' S = some V' := hV'
            rw [hv] at hV''
            have hVV : V = V' := Option.some.inj hV''
            subst hVV
            rw [hx]
      · rw [ite_eq_right hf]
        constructor
        · intro h
          exact absurd h.symm (Option.some_ne_none x)
        · intro h
          cases h with
          | inl h => exact absurd h.symm (Option.some_ne_none x)
          | inr h =>
            obtain ⟨V', hV', hf', _⟩ := h.2
            have hV'' : (st.nextVertical hΘ hA) X' S = some V' := hV'
            rw [hv] at hV''
            have hVV : V = V' := Option.some.inj hV''
            subst hVV
            exact absurd hf' hf

open Classical in
/-- **The vertical fillers of the next stage at the old generators** (blueprint `lem:vertical-step-vertical`
(a)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝓐`, `(E, υ, Φ, V)` a stage for vertical fillers over `(𝓐, χ)` with next
stage `(E', υ', Φ', V')` and step `σ : E → E'`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking of `T` and
`W' ∈ Gen^{E'}_{U_S,n+1}`. Then `V'` is defined at `(σX, S)` with `V'(σX, S) = W'` if and only if either `V` is
defined at `(X, S)` and `σ(V(X, S)) = W'`, or `(X, S)` is due for a vertical filler and `W' = V_new(X, S)`.

The Lean variable `V'` is the generator `W'` of the blueprint, and `st.nextHom.gen` is the map of
generators of `σ`. -/
theorem next_verticalFiller_gen (st : Stage χ) {T : Table} {n : Nat} (X : st.ext.Gen T n) (S : T.Marking)
    (V' : (st.nextExt hΘ hA).Gen S.verticalTable (n + 1)) :
    (st.next hΘ hA).verticalFiller ((st.nextHom hΘ hA).gen X) S = some V' ↔
      (∃ V, st.verticalFiller X S = some V ∧ (st.nextHom hΘ hA).gen V = V') ∨
        ∃ h : (st.IsDue hΘ) X S, (st.newVertical hΘ hA) ⟨T, n, X, S, h⟩ = V' := by
  show (match st.verticalFiller X S with
    | some V => some (PresentedExt.AdjoinGen.old V)
    | none => if h : (st.IsDue hΘ) X S then some (st.newVertical hΘ hA ⟨T, n, X, S, h⟩) else none) = some V' ↔ _
  -- Case split on whether `V` is defined at `(X, S)`. Where it is, `(X, S)` is not due, by condition
  -- (ii) of `def:vertical-due`, so the second alternative fails.
  cases hv : st.verticalFiller X S with
  | some V =>
    constructor
    · intro h
      exact Or.inl ⟨V, rfl, Option.some.inj h⟩
    · intro h
      cases h with
      | inl h =>
        obtain ⟨V₀, hV₀, hV'⟩ := h
        have hVV : V = V₀ := Option.some.inj hV₀
        subst hVV
        rw [← hV']
        rfl
      | inr h =>
        obtain ⟨hd, _⟩ := h
        have hn : st.verticalFiller X S = none := hd.2.1
        rw [hv] at hn
        exact absurd hn (Option.some_ne_none V)
  | none =>
    show (if h : (st.IsDue hΘ) X S then some (st.newVertical hΘ hA ⟨T, n, X, S, h⟩) else none) = some V' ↔ _
    -- `V` is undefined at `(X, S)`, so the first alternative fails: split on whether `(X, S)` is due.
    by_cases hd : (st.IsDue hΘ) X S
    · rw [dite_eq_left hd]
      constructor
      · intro h
        exact Or.inr ⟨hd, Option.some.inj h⟩
      · intro h
        cases h with
        | inl h =>
          obtain ⟨V₀, hV₀, _⟩ := h
          exact absurd hV₀.symm (Option.some_ne_none V₀)
        | inr h =>
          obtain ⟨_, hV'⟩ := h
          rw [← hV']
    · rw [dite_eq_right hd]
      constructor
      · intro h
        exact absurd h.symm (Option.some_ne_none V')
      · intro h
        cases h with
        | inl h =>
          obtain ⟨V₀, hV₀, _⟩ := h
          exact absurd hV₀.symm (Option.some_ne_none V₀)
        | inr h =>
          obtain ⟨hd', _⟩ := h
          exact absurd hd' hd

/-- **The vertical fillers of the next stage at the new generators** (blueprint `lem:vertical-step-vertical`
(b)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝓐`, `(E, υ, Φ, V)` a stage for vertical fillers over `(𝓐, χ)` with next
stage `(E', υ', Φ', V')`, and `(X, S)` a marked generator of `E` due for a vertical filler. Then for every marking
`S'` of `U_S`, the assignment `V'` is undefined at `(V_new(X, S), S')`.

The index `i` is the due marked generator `(X, S)`, and the Lean variable `S` is the marking `S'` of
the blueprint. -/
theorem next_verticalFiller_new (st : Stage χ) (i : st.DueIndex hΘ) (S : i.marking.verticalTable.Marking) :
    (st.next hΘ hA).verticalFiller (st.newVertical hΘ hA i) S = none := rfl

end Stage

end VerticalExt

end HomotopyHypothesis.Globular
