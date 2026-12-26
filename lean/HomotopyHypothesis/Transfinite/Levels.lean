import HomotopyHypothesis.Prerequisites.WellOrder

/-!
# The levels of length `I`

Let `I` be a well-ordered set. This file defines the levels of length `I` and their order, and
proves the three properties of the order that the rounds use. It formalizes the subsection "The
levels" of the blueprint section "The rounds" (`sec:transfinite-rounds`) of the chapter "Towers
and complexes of ordinal length": the definition `def:levels` (`Level`, `Level.le`) and the three
parts of `lem:levels-order` (`Level.le_refl`, `Level.le_trans`, `Level.base_le`).

A presentation of length `I`, of a morphism of globular extensions
(`def:transfinite-rel-cellular`) or of a morphism of models (`def:transfinite-rel-cell-complex`),
has a stage for the base `*` and for every element of `I`, and a target. Its levels are the
stages (`Level.stage s`) and one more level, the top `⊤` (`Level.top`), which stands for the
target. The order is the order of the stages on the stages; every level lies at or below `⊤`; and
`⊤` lies at or below no stage.

The formalization adds the top as a separate constructor, not as the largest element of a
well-ordered set containing `I` (`rem:levels`). A stage `s` is then itself the level
`Level.stage s`, so that an object defined on the levels by cases is, at `Level.stage s`, the
object of the chain of the presentation at `s` by definition, with no identification to
transport.

## Background

Recall from `Prerequisites/WellOrder.lean` that a well-ordered set `I` comes with its well-order
`W : WellOrder I` (`def:well-order`), and that the stages of length `I` are encoded as `Option I`:
the base `*` is `none` and an element `a ∈ I` is `some a`. They are well-ordered by `W.stages`
(`def:stage-order`), with the base below every element of `I`; `W.stages.le s s'` says `s ≤ s'`,
that is, `s < s'` or `s = s'`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- The levels of length `I` (`def:levels`): the stages `stage s`, for `s` a stage of length `I`
(the base `none` or an element `some a` with `a ∈ I`), and the top `top`. -/
inductive Level (I : Type) : Type
  | stage : Option I → Level I
  | top : Level I

namespace Level

variable {I : Type} (W : WellOrder I)

/-- The order of the levels of length `I` (`def:levels`), for a well-ordered set `I` with
well-order `W`: `stage s ≤ stage s'` when `s ≤ s'` as stages of length `I` (`def:stage-order`);
`u ≤ top` for every level `u`; and `top ≤ stage s` for no stage `s`. -/
def le : Level I → Level I → Prop
  | _, top => True
  | top, stage _ => False
  | stage s, stage s' => W.stages.le s s'

/-- The order of the levels is reflexive (`lem:levels-order`, part (1)): `u ≤ u` for every level
`u`. -/
theorem le_refl : ∀ u : Level I, Level.le W u u
  | stage s => W.stages.le_refl s
  | top => trivial

/-- The order of the levels is transitive (`lem:levels-order`, part (2)): for levels `u`, `u'`,
`u''` with `u ≤ u'` and `u' ≤ u''`, `u ≤ u''`. The cases in which a hypothesis reads
`top ≤ stage s` are impossible; when `u''` is the top there is nothing to prove; when all three
levels are stages this is the transitivity of the order of the stages. -/
theorem le_trans : ∀ {u u' u'' : Level I}, Level.le W u u' → Level.le W u' u'' → Level.le W u u''
  | stage _, stage _, stage _, h₁, h₂ => W.stages.le_trans h₁ h₂
  | stage _, stage _, top, _, _ => trivial
  | stage _, top, top, _, _ => trivial
  | top, top, top, _, _ => trivial
  | stage _, top, stage _, _, h₂ => False.elim h₂
  | top, stage _, _, h₁, _ => False.elim h₁
  | top, top, stage _, _, h₂ => False.elim h₂

/-- The base lies at or below every level (`lem:levels-order`, part (3)): `stage * ≤ u` for every
level `u`, where `*` is the base `none`. -/
theorem base_le : ∀ u : Level I, Level.le W (stage none) u
  | stage s => W.stages_none_le s
  | top => trivial

end Level

end HomotopyHypothesis.CategoryTheory
