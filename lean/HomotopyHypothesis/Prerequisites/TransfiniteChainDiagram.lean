import HomotopyHypothesis.Prerequisites.TransfiniteChain
import HomotopyHypothesis.Prerequisites.Directed

/-!
# The diagram of a chain of length `I`

This file formalizes the beginning of the subsection "Colimits of chains of length I of globular
extensions" of the section "Transfinite composites" of the chapter "Towers and complexes of ordinal
length" (blueprint `sec:transfinite-composites`): a nonempty well-ordered set is a directed set
(`def:well-order-directed`), and a chain of length `I` is a diagram over the directed set of its
stages (`def:transfinite-chain-diagram`), with the same cocones and the same colimits
(`lem:transfinite-chain-diagram-colimit`). Nothing in it involves globular extensions.

* `WellOrder.toDirected`: a nonempty well-ordered set with its order `≤` is a directed set; any
  two elements have the larger one as an upper bound. The stages of length `I` contain the base,
  so they form a directed set for every `I` (`WellOrder.stagesDirected`).
* `TChainFrom.toDiagram`: the functor sending the stage `s` to `X_s` and `s → t` to `x_{s,t}`.
  Cocones under the chain and under its diagram are the same families of legs
  (`TChainFrom.CoconeAt.toCocone`, `TChainFrom.CoconeAt.ofCocone`), and a cocone is a colimit of
  the chain exactly when it is a colimit of the diagram
  (`TChainFrom.CoconeAt.isColimit_iff_toCocone`).

These are the counterparts of `def:chain-diagram` and `lem:chain-diagram-colimit`
(`Prerequisites/Directed.lean`) for chains indexed by `ℕ`, and they are simpler: a chain of length
`I` carries all its morphisms `x_{s,t}`, so its diagram needs no composites of steps
(`rem:transfinite-chain-diagram`). They are used for the colimits of chains of length `I` of
globular extensions (`thm:transfinite-chain-ext-colimit`, `Transfinite/ChainColimitExt.lean`).

## Background

Recall from `Prerequisites/WellOrder.lean` that a well-order `W : WellOrder J` (`def:well-order`)
has an order `W.le`, reflexive and transitive, and that the stages of length `I` are `Option I`
with the well-order `W.stages` (`def:stage-order`). Recall from `Prerequisites/Directed.lean` that a
directed set `O : DirectedOrder J` (`def:directed-order`) has a category `O.cat` whose morphisms
`i → j` are the proofs of `i ≤ j`, packaged as `⟨h⟩` (with `h = f.down` for a morphism `f`).
Recall from `Prerequisites/TransfiniteChain.lean` that a chain `c : TChainFrom C W X` of length `I`
has objects `c.obj s` and morphisms `c.map h` for proofs `h` of `s ≤ t`, and that a cocone
`d : c.CoconeAt Z` has legs `d.leg s` with `d.leg t ∘ c.map h = d.leg s`; and from
`Prerequisites/Colimit.lean` that a cocone `γ : Cocone F` under a functor `F` has a vertex `γ.pt`
and legs `γ.leg j`, and that `IsColimit γ` says that it is a colimit (`def:colimit`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

namespace WellOrder

variable {J : Type} (W : WellOrder J)

/-- Two elements of a well-ordered set have an upper bound, the larger of the two, by totality. It
is used for `def:well-order-directed` and has no blueprint node of its own. -/
theorem exists_upper (a b : J) : ∃ c : J, W.le a c ∧ W.le b c := by
  cases W.lt_total a b with
  | inl h => exact ⟨b, W.le_of_lt h, W.le_refl b⟩
  | inr h =>
    cases h with
    | inl e => exact ⟨b, Or.inr e, W.le_refl b⟩
    | inr h' => exact ⟨a, W.le_refl a, W.le_of_lt h'⟩

/-- **The directed set of a well-ordered set** (blueprint `def:well-order-directed` (1)). For a
well-ordered set `J` with an element, the directed set `J` with the order `≤` of `J`. -/
def toDirected (hne : Nonempty J) : DirectedOrder J where
  le := W.le
  le_refl := W.le_refl
  le_trans := W.le_trans
  upper := W.exists_upper
  nonempty := hne

/-- The relation of the directed set of a nonempty well-ordered set is its order `≤`. It holds by
definition and has no blueprint node of its own. -/
theorem toDirected_le (hne : Nonempty J) (a b : J) : (W.toDirected hne).le a b ↔ W.le a b :=
  Iff.rfl

/-- **The directed set of the stages of length `I`** (blueprint `def:well-order-directed` (2)): the
directed set of the well-ordered set of the stages (`def:stage-order`), which has the element `∗`.
-/
def stagesDirected {I : Type} (W : WellOrder I) : DirectedOrder (Option I) :=
  W.stages.toDirected ⟨none⟩

end WellOrder

namespace TChainFrom

variable {C : Category.{u}} {I : Type} {W : WellOrder I} {X : C.Obj}

/-- **The diagram of a chain of length `I`** (blueprint `def:transfinite-chain-diagram` (1)). For a
chain `c` of length `I` with objects `X_s` and morphisms `x_{s,t}`, the functor from the category of
the directed set of the stages to `C` sending `s` to `X_s` and the morphism `s → t` to `x_{s,t}`.
It is a functor by conditions (1) and (2) of `def:transfinite-chain`. -/
def toDiagram (c : TChainFrom C W X) : Functor W.stagesDirected.cat C where
  obj := c.obj
  map f := c.map f.down
  map_id s := c.map_refl s _
  map_comp g f := (c.map_comp f.down g.down _).symm

/-- The diagram of a chain of length `I` at a stage `s` is `X_s`. It holds by definition and has no
blueprint node of its own. -/
theorem toDiagram_obj (c : TChainFrom C W X) (s : Option I) : c.toDiagram.obj s = c.obj s := rfl

/-- The diagram of a chain of length `I` at the morphism `s → t` is `x_{s,t}`. It holds by
definition and has no blueprint node of its own. -/
theorem toDiagram_map (c : TChainFrom C W X) {s t : Option I} (h : W.stages.le s t) :
    c.toDiagram.map (X := s) (Y := t) ⟨h⟩ = c.map h := rfl

/-- **A cocone under a chain of length `I` as a cocone under its diagram** (blueprint
`def:transfinite-chain-diagram` (2)): the cocone with the same vertex and the same legs. The cocone
conditions are the same. -/
def CoconeAt.toCocone {c : TChainFrom C W X} {Z : C.Obj} (d : c.CoconeAt Z) :
    Cocone c.toDiagram where
  pt := Z
  leg := d.leg
  leg_comp f := d.leg_map f.down

/-- The legs of `d.toCocone` are those of `d`. It holds by definition and has no blueprint node of
its own. -/
theorem CoconeAt.toCocone_leg {c : TChainFrom C W X} {Z : C.Obj} (d : c.CoconeAt Z)
    (s : Option I) : d.toCocone.leg s = d.leg s := rfl

/-- **A cocone under the diagram as a cocone under the chain** (blueprint
`def:transfinite-chain-diagram` (3)): for a cocone `e` under the diagram of a chain `c` of length
`I`, the cocone under `c` with the vertex and the legs of `e`. -/
def CoconeAt.ofCocone {c : TChainFrom C W X} (e : Cocone c.toDiagram) : c.CoconeAt e.pt where
  leg := e.leg
  leg_map h := e.leg_comp ⟨h⟩

/-- The legs of `CoconeAt.ofCocone e` are those of `e`. It holds by definition and has no
blueprint node of its own. -/
theorem CoconeAt.ofCocone_leg {c : TChainFrom C W X} (e : Cocone c.toDiagram) (s : Option I) :
    (CoconeAt.ofCocone e).leg s = e.leg s := rfl

/-- **A cocone under a chain of length `I` and under its diagram** (blueprint
`lem:transfinite-chain-diagram-colimit`). A cocone `d` under a chain `c` of length `I` is a colimit
(`def:transfinite-chain-colimit`) if and only if `d.toCocone` is a colimit cocone under the diagram
of `c` (`def:colimit`). The two universal properties quantify over the same cocones and ask the same
equations of the mediating morphism. In the statement, `_root_.…IsColimit` is the colimit notion of
`def:colimit`; inside this namespace the bare name `IsColimit` would denote the chain notion. -/
theorem CoconeAt.isColimit_iff_toCocone {c : TChainFrom C W X} {Z : C.Obj} (d : c.CoconeAt Z) :
    d.IsColimit ↔ _root_.HomotopyHypothesis.CategoryTheory.IsColimit d.toCocone := by
  constructor
  · intro hd e
    exact hd e.pt (CoconeAt.ofCocone e)
  · intro hd V e
    exact hd e.toCocone

end TChainFrom

end HomotopyHypothesis.CategoryTheory
