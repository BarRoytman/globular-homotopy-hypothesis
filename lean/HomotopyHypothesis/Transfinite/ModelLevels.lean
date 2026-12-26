import HomotopyHypothesis.Transfinite.Complexes
import HomotopyHypothesis.Transfinite.Levels
import HomotopyHypothesis.Models.Main

/-!
# Chosen attachments, and the levels of a presentation of a morphism of models

Let `E` be a globular extension, `I` a well-ordered set, `i : X → X'` a morphism of models of `E`
and `P` a presentation of length `I` of `i` as a relative cell complex
(`def:transfinite-rel-cell-complex`), with chain `(X^{(s)}, i_{s,s'})`, where `X^{(*)} = X`, and
legs `λ_s : X^{(s)} → X'`. This file begins the rounds of `P`, the construction inside the proof
that `ω` suffices for relative cell complexes (`thm:omega-suffices-models`,
`Transfinite/ModelOmega.lean`), which nothing outside that proof uses (`rem:rounds-local`). It
formalizes, in the blueprint section "The rounds" (`sec:transfinite-rounds`), the definitions
`def:chosen-attachment` (`chosenAttachModel`, `chosenAttachIncl`, `chosenAttachCell`) and
`def:levels-chain-model` (`levObj`, `levMap`) and the lemma `lem:levels-chain-model`
(`levMap_refl`, `levMap_comp`).

The chosen attachment of cell data `K` on a model `Y` is a model `Y^K`, a morphism of models
`j^K : Y → Y^K` and cells `z^K_a` of `Y^K` such that `j^K` attaches the cells `z^K_a` to `Y` along
`K`; they exist by `thm:attachment-exists` and are chosen once. Only this universal property is
used later, never the construction that proves `thm:attachment-exists`.

The model of `P` at a level `u` is `X^{(s)}` at the level of a stage `s` and `X^{(⊤)} = X'` at the
top. The morphism `i_{u,u'} : X^{(u)} → X^{(u')}` for levels `u ≤ u'` is `i_{s,s'}` between two
stages, the leg `λ_s` from a stage `s` to the top, and the identity of `X'` from the top to itself.
These form a chain indexed by the levels. So the target is treated as one more stage, and the
rounds of `Transfinite/ModelRounds.lean` are defined at all the levels at once. The same levels
for a presentation of a morphism of globular extensions are in `Transfinite/ExtLevels.lean`.

## Background

Recall from `Models/Attach.lean` that cell data `K` on a presheaf `X` (`CellData X`,
`def:cell-data`) consist of an index set `K.Index`, dimensions `K.dim a` and boundary data
`K.bdry a` of dimension `K.dim a`, and that a morphism of models `j : Y → Y'` attaches cells `z_a`
to `Y` along `K` (`IsAttachment j K z`, `def:is-attachment`) when every `z_a` has the boundary
datum `j(K.bdry a)` and, for every model `Z`, every morphism of models `g : Y → Z` and cells `w_a`
of `Z` with boundary datum `g(K.bdry a)`, there is exactly one morphism of models `g' : Y' → Z`
with `g' ∘ j = g` and `g'(z_a) = w_a`.

Recall from `Transfinite/Complexes.lean` that a presentation `P : TRelCellComplex W i` of length
`I` of `i : X → X'` (`def:transfinite-rel-cell-complex`) has a tower of models `P.tower`
(`def:transfinite-model-tower`), whose chain `P.tower.chain` has the model
`X^{(s)} = P.tower.chain.obj s` at a stage `s : Option I` (the base `none`, with `X^{(none)} = X`,
or an element `some a`) and the morphism `i_{s,s'} = P.tower.chain.map h` for a proof `h` of
`s ≤ s'`, with the laws `map_refl` and `map_comp` (`def:transfinite-chain`). For every `a ∈ I` it
has an index set `P.tower.Index a` of the cells attached at `a`; each such index `c` has a source
stage `P.tower.src a c < a` (`P.tower.src_lt`), a dimension `P.tower.dim a c`, a boundary datum
`P.tower.bdry a c` in the source stage and an attached cell `P.tower.newCell a c` of `X^{(a)}`. The
presentation also has a colimit cocone `P.cocone` with legs `λ_s = P.cocone.leg s`, satisfying
`λ_{s'} ∘ i_{s,s'} = λ_s` (`leg_map`, `def:transfinite-chain-cocone`), with `λ_* = i`
(`P.leg_base`). The cells of `P` are the pairs `g = (a, c)` (`P.Idx`,
`def:transfinite-presentation-index`), attached at `st(g) = a`. Recall from
`Transfinite/Levels.lean` the levels `Level I` (`Level.stage s` and `Level.top`, `def:levels`) and
their order `Level.le W`, which is reflexive and transitive (`lem:levels-order`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-! ### Chosen attachments -/

section Chosen

variable {E : GlobularExtension}

/-- The model `Y^K` of the chosen attachment (`def:chosen-attachment`). For a globular extension
`E`, a model `Y` of `E` and cell data `K` on `Y`, the target of a morphism of models out of `Y`
that attaches cells to `Y` along `K`, chosen by `exists_attachment` (`thm:attachment-exists`). -/
noncomputable def chosenAttachModel (Y : Mod E) (K : CellData Y.val) : Mod E :=
  Classical.choose (exists_attachment Y K)

/-- The morphism `j^K : Y → Y^K` of the chosen attachment (`def:chosen-attachment`), for a model `Y`
and cell data `K` on `Y`, chosen by `exists_attachment`. -/
noncomputable def chosenAttachIncl (Y : Mod E) (K : CellData Y.val) :
    (modelCat E).Hom Y (chosenAttachModel Y K) :=
  Classical.choose (Classical.choose_spec (exists_attachment Y K))

/-- The cells `z^K_a` of the chosen attachment (`def:chosen-attachment`). For a model `Y`, cell data
`K` on `Y` and an index `a` of `K`, a cell of `Y^K` of dimension `K.dim a`, chosen by
`exists_attachment`. -/
noncomputable def chosenAttachCell (Y : Mod E) (K : CellData Y.val) (a : K.Index) :
    (chosenAttachModel Y K).val.Cell (K.dim a) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_attachment Y K))) a

/-- The chosen attachment is an attachment: for a model `Y` and cell data `K` on `Y`, the morphism
`j^K : Y → Y^K` attaches the cells `z^K_a` to `Y` along `K` (`def:is-attachment`). This is the
property required in `def:chosen-attachment`; it has no blueprint node of its own. -/
theorem isAttachment_chosen (Y : Mod E) (K : CellData Y.val) :
    IsAttachment (chosenAttachIncl Y K) K (chosenAttachCell Y K) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_attachment Y K)))

end Chosen

/-! ### The levels of a presentation of length `I` -/

section Levels

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'} {I : Type}
  {W : WellOrder I}

/-- The model of a presentation at a level (`def:levels-chain-model`, part (1)). For a presentation
`P` of length `I` of a morphism of models `i : X → X'`, it is the stage `X^{(s)}` of the chain of
`P` at the level of a stage `s`, and `X^{(⊤)} = X'` at the top. -/
def levObj (P : TRelCellComplex W i) : Level I → Mod E
  | .stage s => P.tower.chain.obj s
  | .top => X'

/-- The morphism of a presentation from one level to another (`def:levels-chain-model`, part (2)).
For a presentation `P` of length `I` of a morphism of models `i : X → X'`, with chain
`(X^{(s)}, i_{s,s'})` and legs `λ_s`, and levels `u ≤ u'`, it is the morphism of models
`i_{u,u'} : X^{(u)} → X^{(u')}`: the morphism `i_{s,s'}` of the chain for two stages `s ≤ s'`, the
leg `λ_s` from a stage `s` to the top, and the identity of `X'` from the top to itself. These are
all the cases, since the top lies at or below no stage. -/
def levMap (P : TRelCellComplex W i) :
    {u u' : Level I} → Level.le W u u' → (modelCat E).Hom (levObj P u) (levObj P u')
  | .stage _, .stage _, h => P.tower.chain.map h
  | .stage s, .top, _ => P.cocone.leg s
  | .top, .top, _ => (modelCat E).id X'
  | .top, .stage _, h => False.elim h

/-- The morphism of a presentation of a morphism of models from a level to itself is the identity
(`lem:levels-chain-model`, part (1)): `i_{u,u} = id` for every level `u`. -/
theorem levMap_refl (P : TRelCellComplex W i) :
    ∀ (u : Level I) (h : Level.le W u u), levMap P h = (modelCat E).id (levObj P u)
  | .stage s, h => P.tower.chain.map_refl s h
  | .top, _ => rfl

/-- The morphisms of a presentation of a morphism of models between its levels compose
(`lem:levels-chain-model`, part (2)): `i_{u',u''} ∘ i_{u,u'} = i_{u,u''}` for all levels
`u ≤ u' ≤ u''`. For three stages this is the composition law of the chain; for two stages
`s ≤ s'` and the top it is the cocone equation `λ_{s'} ∘ i_{s,s'} = λ_s`; when `u'` is the top,
both sides are `i_{u,⊤}`; the cases in which a hypothesis reads `⊤ ≤ s` for a stage `s` are
impossible. -/
theorem levMap_comp (P : TRelCellComplex W i) :
    ∀ {u u' u'' : Level I} (h₁ : Level.le W u u') (h₂ : Level.le W u' u'')
      (h₃ : Level.le W u u''), (modelCat E).comp (levMap P h₂) (levMap P h₁) = levMap P h₃
  | .stage _, .stage _, .stage _, h₁, h₂, h₃ => P.tower.chain.map_comp h₁ h₂ h₃
  | .stage _, .stage _, .top, h₁, _, _ => P.cocone.leg_map h₁
  | .stage _, .top, .top, _, _, _ => rfl
  | .top, .top, .top, _, _, _ => rfl
  | .stage _, .top, .stage _, _, h₂, _ => False.elim h₂
  | .top, .stage _, _, h₁, _, _ => False.elim h₁
  | .top, .top, .stage _, _, h₂, _ => False.elim h₂

/-- The source stage of a cell lies at or below every level at or above its stage. For a
presentation `P` of length `I` of a morphism of models `i : X → X'`, a cell `g` of `P` and a level
`u` with `st(g) ≤ u`, the source stage satisfies `src(g) ≤ u`, since `src(g) < st(g)`
(`def:transfinite-model-tower`). It has no blueprint node of its own: it is the first sentence of
the proof of `def:rounds-model-step`. -/
theorem srcLe (P : TRelCellComplex W i) (g : P.Idx) {u : Level I}
    (h : Level.le W (.stage (some g.1)) u) :
    Level.le W (.stage (P.tower.src g.1 g.2)) u := by
  have hsa : Level.le W (.stage (P.tower.src g.1 g.2)) (.stage (some g.1)) :=
    W.stages.le_of_lt (P.tower.src_lt g.1 g.2)
  exact Level.le_trans W hsa h

end Levels

end HomotopyHypothesis.Model
