import HomotopyHypothesis.Globular.ExtColimit
import HomotopyHypothesis.Prerequisites.TransfiniteChainDiagram

/-!
# Colimits of chains of length `I` of globular extensions

Let `I` be a well-ordered set and `(E_s, F_{s,s'})` a chain of length `I` in the category of
globular extensions starting at a globular extension `E` (`def:transfinite-chain`). This file
proves that the chain has a colimit cocone, and that a cocone under it is a colimit exactly when
its underlying functors form a colimit of the underlying categories. It formalizes the subsection
"Colimits of chains of length `I` of globular extensions" of the blueprint section "Transfinite
composites" (`sec:transfinite-composites`): the definition
`def:transfinite-chain-underlying-colimit` (`TChainFrom.CoconeAt.IsUnderlyingColimit`) and the
theorem `thm:transfinite-chain-ext-colimit` (`exists_tchain_isColimit_extCat` for part (1),
`tchain_isColimit_iff_isUnderlyingColimit` for part (2), and
`exists_transfinite_chain_colimit_extCat` for both).

Both parts are the case of the diagram of the chain over the directed set of the stages of length
`I` (`def:well-order-directed`, `def:transfinite-chain-diagram`) of the two theorems on colimits of
directed diagrams of globular extensions (`thm:ext-colimit-exists`, `thm:ext-colimit-underlying`):
a cocone under the chain is a colimit exactly when the cocone under its diagram with the same
vertex and legs is one (`lem:transfinite-chain-diagram-colimit`). Unlike the chains indexed by `ℕ`
(`thm:chain-ext-colimit`, `Globular/ExtColimChain.lean`), the condition on the underlying functors
is the same for the chain and for its diagram by definition, since the diagram of a chain of length
`I` sends `s ≤ s'` to `F_{s,s'}` and needs no composites of steps
(`rem:transfinite-chain-ext-colimit`). Neither the statements nor the proofs use the construction
of the colimits of `sec:ext-colimits`, only its two theorems. The transfinite composites
(`cor:transfinite-composite`, `Transfinite/CompositeExt.lean`) take the colimit cocone as given.

## Background

Recall from `Prerequisites/TransfiniteChain.lean` that a chain `c : TChainFrom extCat W E` of
length `I` in the category of globular extensions starting at `E` has the object `c.obj s` at a
stage `s` and the morphism `c.map h` for a proof `h` of `s ≤ t`, and that a cocone
`d : c.CoconeAt L` has legs `d.leg s` and is a colimit cocone when `d.IsColimit`
(`def:transfinite-chain-colimit`). Recall from `Prerequisites/TransfiniteChainDiagram.lean` that
`c.toDiagram` is the diagram of the chain over the directed set of the stages
(`def:transfinite-chain-diagram`) and `d.toCocone` the cocone under it with the vertex and the legs
of `d`. Recall from `Globular/ExtColimit.lean` that `IsUnderlyingColimit S d'` says that the
underlying functors of a cocone `d'` under a diagram `S` of globular extensions over a directed set
form a colimit of the underlying categories (`def:underlying-colimit`). A morphism of globular
extensions `F` has an underlying functor `F.functor` (`def:globular-functor`,
`Globular/Extension.lean`), and a globular extension `E'` an underlying small category `E'.cat`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {W : WellOrder I}

/-- Underlying functors that form a colimit, for a chain of length `I`
(`def:transfinite-chain-underlying-colimit`). For a chain `(E_s, F_{s,s'})` of length `I` in the
category of globular extensions and a cocone `λ` under it with vertex `L`: for every small category
`D` and all functors `μ_s : E_s → D` with `μ_{s'} ∘ F_{s,s'} = μ_s` for all stages `s ≤ s'`, there
is exactly one functor `u : L → D` with `u ∘ λ_s = μ_s` for every stage `s`. Here `F_{s,s'}` and
`λ_s` stand for their underlying functors. -/
def _root_.HomotopyHypothesis.CategoryTheory.TChainFrom.CoconeAt.IsUnderlyingColimit
    {E L : GlobularExtension} {c : TChainFrom extCat W E} (d : c.CoconeAt L) : Prop :=
  ∀ (D : SmallCategory) (μ : (s : Option I) → Functor (c.obj s).cat D),
    (∀ {s t : Option I} (h : W.stages.le s t), Functor.comp (μ t) (c.map h).functor = μ s) →
      ∃ u : Functor L.cat D, (∀ s : Option I, Functor.comp u (d.leg s).functor = μ s) ∧
        ∀ u' : Functor L.cat D, (∀ s : Option I, Functor.comp u' (d.leg s).functor = μ s) →
          u' = u

/-- The defining condition of `TChainFrom.CoconeAt.IsUnderlyingColimit`, unfolded
(`def:transfinite-chain-underlying-colimit`). It holds by definition and has no blueprint node of
its own. -/
theorem _root_.HomotopyHypothesis.CategoryTheory.TChainFrom.CoconeAt.isUnderlyingColimit_def
    {E L : GlobularExtension} {c : TChainFrom extCat W E} (d : c.CoconeAt L) :
    d.IsUnderlyingColimit ↔ ∀ (D : SmallCategory) (μ : (s : Option I) → Functor (c.obj s).cat D),
      (∀ {s t : Option I} (h : W.stages.le s t), Functor.comp (μ t) (c.map h).functor = μ s) →
        ∃ u : Functor L.cat D, (∀ s : Option I, Functor.comp u (d.leg s).functor = μ s) ∧
          ∀ u' : Functor L.cat D, (∀ s : Option I, Functor.comp u' (d.leg s).functor = μ s) →
            u' = u :=
  Iff.rfl

/-- The condition on the underlying functors of a cocone under a chain of length `I` is the
condition for the cocone under its diagram. For a chain of length `I` in the category of globular
extensions and a cocone `λ` under it, the condition of `def:transfinite-chain-underlying-colimit`
for `λ` is the condition of `def:underlying-colimit` for the cocone under the diagram of the chain
with the same vertex and legs, by definition, since the diagram sends the morphism `s → s'` to
`F_{s,s'}` (`def:transfinite-chain-diagram`). It serves the proof of
`thm:transfinite-chain-ext-colimit` and has no blueprint node of its own. -/
theorem isUnderlyingColimit_tchain_iff {E L : GlobularExtension} {c : TChainFrom extCat W E}
    (d : c.CoconeAt L) : d.IsUnderlyingColimit ↔ IsUnderlyingColimit c.toDiagram d.toCocone :=
  Iff.rfl

/-- Every chain of length `I` of globular extensions has a colimit cocone
(`thm:transfinite-chain-ext-colimit`, part (1)): for a well-ordered set `I` and a chain of length
`I` in the category of globular extensions starting at `E`, there are a globular extension `L` and
a cocone under the chain with vertex `L` that is a colimit (`def:transfinite-chain-colimit`). The
diagram of the chain has a colimit cocone (`thm:ext-colimit-exists`), and the cocone under the
chain with its vertex and legs is a colimit (`lem:transfinite-chain-diagram-colimit`). -/
theorem exists_tchain_isColimit_extCat {E : GlobularExtension} (c : TChainFrom extCat W E) :
    ∃ (L : GlobularExtension) (d : c.CoconeAt L), d.IsColimit := by
  obtain ⟨e, he⟩ := exists_isColimit_extCat c.toDiagram
  have h : (TChainFrom.CoconeAt.ofCocone e).IsColimit :=
    (TChainFrom.CoconeAt.isColimit_iff_toCocone (TChainFrom.CoconeAt.ofCocone e)).mpr he
  exact ⟨e.pt, TChainFrom.CoconeAt.ofCocone e, h⟩

/-- A cocone under a chain of length `I` of globular extensions is a colimit exactly when its
underlying functors form a colimit of the underlying categories
(`thm:transfinite-chain-ext-colimit`, part (2)): for a chain of length `I` in the category of
globular extensions and a cocone `λ` under it, `λ` is a colimit (`def:transfinite-chain-colimit`)
if and only if its underlying functors form a colimit of the underlying categories
(`def:transfinite-chain-underlying-colimit`). Through the cocone under the diagram of the chain:
`lem:transfinite-chain-diagram-colimit`, then `thm:ext-colimit-underlying` for the directed set of
the stages. -/
theorem tchain_isColimit_iff_isUnderlyingColimit {E L : GlobularExtension}
    {c : TChainFrom extCat W E} (d : c.CoconeAt L) : d.IsColimit ↔ d.IsUnderlyingColimit := by
  have h₁ : d.IsColimit ↔ IsColimit d.toCocone := TChainFrom.CoconeAt.isColimit_iff_toCocone d
  have h₂ : IsColimit d.toCocone ↔ IsUnderlyingColimit c.toDiagram d.toCocone :=
    isColimit_iff_isUnderlyingColimit c.toDiagram d.toCocone
  exact h₁.trans (h₂.trans (isUnderlyingColimit_tchain_iff d).symm)

/-- Colimits of chains of length `I` of globular extensions (`thm:transfinite-chain-ext-colimit`).
Let `I` be a well-ordered set and `(E_s, F_{s,s'})` a chain of length `I` in the category of
globular extensions starting at a globular extension `E`. (1) The chain has a colimit cocone: there
are a globular extension `L` and a cocone under the chain with vertex `L` that is a colimit. (2) For
every globular extension `L`, a cocone `λ` under the chain with vertex `L` is a colimit if and only
if its underlying functors form a colimit of the underlying categories
(`def:transfinite-chain-underlying-colimit`). The two parts are `exists_tchain_isColimit_extCat` and
`tchain_isColimit_iff_isUnderlyingColimit`. -/
theorem exists_transfinite_chain_colimit_extCat {E : GlobularExtension}
    (c : TChainFrom extCat W E) :
    (∃ (L : GlobularExtension) (d : c.CoconeAt L), d.IsColimit) ∧
      ∀ (L : GlobularExtension) (d : c.CoconeAt L), d.IsColimit ↔ d.IsUnderlyingColimit :=
  ⟨exists_tchain_isColimit_extCat c, fun _ d => tchain_isColimit_iff_isUnderlyingColimit d⟩

end HomotopyHypothesis.Globular
