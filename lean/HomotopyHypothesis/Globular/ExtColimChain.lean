import HomotopyHypothesis.Globular.ExtColimit
import HomotopyHypothesis.Prerequisites.Directed

/-!
# Colimits of chains of globular extensions

This file formalizes the subsection "Chains of globular extensions" of the blueprint section
"Colimits of diagrams of globular extensions" (`sec:ext-colimits`): blueprint
`lem:chain-functors-composite`, `def:chain-underlying-colimit`, `lem:chain-underlying-colimit` and
`thm:chain-ext-colimit`, which is the statement of blueprint `rem:union-lemma` (blueprint
`rem:chain-ext-colimit`).

Let `E_0 → E_1 → ⋯` be a chain in the category of globular extensions starting at a globular
extension `E`, with steps `F_n : E_n → E_{n+1}`, and let `F_{n,m} : E_n → E_m`, for `n ≤ m`, be the
composite of the steps from `n` to `m` (blueprint `def:chain-composite`). The chain has a colimit
cocone in the category of globular extensions (`exists_chain_isColimit_extCat`), and a cocone `λ`
under the chain with vertex `L` is a colimit cocone if and only if its underlying functors form a
colimit of the underlying categories (`chain_isColimit_iff_isUnderlyingColimit`): for every small
category `D` and all functors `μ_n : E_n → D` with `μ_{n+1} ∘ F_n = μ_n` for every `n`, there is
exactly one functor `u : L → D` with `u ∘ λ_n = μ_n` for every `n`. The two parts together are
`exists_chain_colimit_extCat`, the declaration the blueprint node cites; the parts have no node of
their own.

The proofs are those of the blueprint. Both parts are the case of the directed set ℕ of the theorems
of `Globular/ExtColimit.lean`, applied to the diagram of the chain (blueprint `def:chain-diagram`),
which sends `n ≤ m` to `F_{n,m}`; a cocone under the chain is a colimit cocone exactly when the
cocone under its diagram with the same legs is one (blueprint `lem:chain-diagram-colimit`). The
proofs use only the theorems of `Globular/ExtColimit.lean`, not the construction of the section. As
blueprint `rem:chain-ext-colimit` says, the induction on climbs in the proof of
`functor_comp_chainUp` repeats those of blueprint `lem:chain-cocone-composite` and
`lem:chain-steps-cocone-composite`, which do not apply because the small category `D` is not an
object of a category containing the stages.

## Background

Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom extCat E` in the category of
globular extensions starting at `E` (blueprint `def:chain`) has objects `c.obj n`, with
`c.obj 0 = E`, and steps `c.step n : c.obj n → c.obj (n + 1)`; that a cocone `d : c.CoconeAt L` with
vertex `L` (blueprint `def:chain-cocone`) has legs `d.leg n : c.obj n → L` with
`d.leg (n + 1) ∘ c.step n = d.leg n`, and that `d.IsColimit` says that it is a colimit cocone
(blueprint `def:chain-colimit`); and that `chainUp c.obj c.step h`, for `h : n ≤ m`, is the
composite `F_{n,m}` of the steps from `n` to `m` (blueprint `def:chain-composite`). Recall from
`Prerequisites/Directed.lean` that `c.toDiagram` is the diagram of the chain (blueprint
`def:chain-diagram`), a functor from the category of the directed set ℕ to the category of globular
extensions, and that `d.toCocone` is the cocone under it with the vertex and the legs of `d`. Recall
from `Globular/ExtColimit.lean` that `IsUnderlyingColimit S d'` says that the underlying functors of
a cocone `d'` under a diagram `S` of globular extensions over a directed set form a colimit of the
underlying categories (blueprint `def:underlying-colimit`). A morphism of globular extensions `F`
has an underlying functor `F.functor`, and a globular extension `E'` an underlying small category
`E'.cat`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open HomotopyHypothesis.CategoryTheory

/-- Functors compatible with the steps of a chain are compatible with all composites of steps
(blueprint `lem:chain-functors-composite`): for a chain `E_0 → E_1 → ⋯` of globular extensions with
steps `F_n`, a small category `D` and functors `μ_n : E_n → D` with `μ_{n+1} ∘ F_n = μ_n` for every
`n`, `μ_m ∘ F_{n,m} = μ_n` for all `n ≤ m`, where `F_{n,m}` is the composite of the steps from `n`
to `m` (blueprint `def:chain-composite`) and `F_n`, `F_{n,m}` stand for their underlying functors.
Induction on the climb from `n` to `m`, one equation `μ_{k+1} ∘ F_k = μ_k` per step. -/
theorem functor_comp_chainUp {E : GlobularExtension} (c : ChainFrom extCat E) {D : SmallCategory}
    (μ : (n : Nat) → Functor (c.obj n).cat D)
    (hμ : ∀ n : Nat, Functor.comp (μ (n + 1)) (c.step n).functor = μ n) {n m : Nat} (h : n ≤ m) :
    Functor.comp (μ m) (chainUp (C := extCat) c.obj c.step h).functor = μ n := by
  -- As in the blueprint proof: first `μ_k ∘ F_{[p]} = μ_n` for every climb `p` from `n` to `k`, by
  -- induction on `p`; then `F_{n,m}` is the composite along a climb from `n` to `m`.
  have hclimb : ∀ {k : Nat} (p : Climb n k),
      Functor.comp (μ k) (climbHom (C := extCat) c.obj c.step p).functor = μ n := by
    intro k p
    induction p with
    | refl => rfl
    | @step k p ih =>
      have s : Functor.comp (Functor.comp (μ (k + 1)) (c.step k).functor)
            (climbHom (C := extCat) c.obj c.step p).functor
          = Functor.comp (μ k) (climbHom (C := extCat) c.obj c.step p).functor :=
        congrArg (fun G => Functor.comp G (climbHom (C := extCat) c.obj c.step p).functor) (hμ k)
      exact s.trans ih
  refine Nonempty.elim (Climb.nonempty h) (fun p => ?_)
  rw [chainUp_eq (C := extCat) c.obj c.step p]
  exact hclimb p

/-- The underlying functors of a cocone under a chain of globular extensions form a colimit of the
underlying categories (blueprint `def:chain-underlying-colimit`): for a chain `E_0 → E_1 → ⋯` of
globular extensions with steps `F_n` and a cocone `λ` under it with vertex `L`, the underlying
functors of `λ` form a colimit of the underlying categories if for every small category `D` and all
functors `μ_n : E_n → D` with `μ_{n+1} ∘ F_n = μ_n` for every `n`, there is exactly one functor
`u : L → D` with `u ∘ λ_n = μ_n` for every `n`, where `F_n` and `λ_n` stand for their underlying
functors. No category of small categories enters the definition. -/
def _root_.HomotopyHypothesis.CategoryTheory.ChainFrom.CoconeAt.IsUnderlyingColimit
    {E L : GlobularExtension} {c : ChainFrom extCat E} (d : c.CoconeAt L) : Prop :=
  ∀ (D : SmallCategory) (μ : (n : Nat) → Functor (c.obj n).cat D),
    (∀ n : Nat, Functor.comp (μ (n + 1)) (c.step n).functor = μ n) →
      ∃ u : Functor L.cat D, (∀ n : Nat, Functor.comp u (d.leg n).functor = μ n) ∧
        ∀ u' : Functor L.cat D, (∀ n : Nat, Functor.comp u' (d.leg n).functor = μ n) → u' = u

/-- The definition of an underlying colimit of a chain, unfolded (blueprint
`def:chain-underlying-colimit`): for a chain `E_0 → E_1 → ⋯` of globular extensions with steps `F_n`
and a cocone `λ` under it with vertex `L`, the underlying functors of `λ` form a colimit of the
underlying categories exactly when for every small category `D` and all functors `μ_n : E_n → D`
with `μ_{n+1} ∘ F_n = μ_n` for every `n`, some functor `u : L → D` has `u ∘ λ_n = μ_n` for every
`n`, and every functor with this property is `u` (unfolding equation, by `Iff.rfl`; no blueprint
node of its own). -/
theorem _root_.HomotopyHypothesis.CategoryTheory.ChainFrom.CoconeAt.isUnderlyingColimit_def
    {E L : GlobularExtension} {c : ChainFrom extCat E} (d : c.CoconeAt L) :
    d.IsUnderlyingColimit ↔ ∀ (D : SmallCategory) (μ : (n : Nat) → Functor (c.obj n).cat D),
      (∀ n : Nat, Functor.comp (μ (n + 1)) (c.step n).functor = μ n) →
        ∃ u : Functor L.cat D, (∀ n : Nat, Functor.comp u (d.leg n).functor = μ n) ∧
          ∀ u' : Functor L.cat D, (∀ n : Nat, Functor.comp u' (d.leg n).functor = μ n) → u' = u :=
  Iff.rfl

/-- The chain form and the diagram form of an underlying colimit agree (blueprint
`lem:chain-underlying-colimit`): for a chain `E_0 → E_1 → ⋯` of globular extensions with steps `F_n`
and a cocone `λ` under it, the underlying functors of `λ` form a colimit of the underlying
categories in the sense of blueprint `def:chain-underlying-colimit` if and only if those of the
cocone under the diagram of the chain with the same vertex and legs (blueprint `def:chain-diagram`)
do so in the sense of blueprint `def:underlying-colimit`. The two conditions ask the same of the
mediating functor, and quantify over the same families of functors `μ_n : E_n → D`: those compatible
with the steps are compatible with all the composites of steps (blueprint
`lem:chain-functors-composite`), and the composite from `n` to `n + 1` is the step `F_n` (blueprint
`lem:chain-composite`). -/
theorem isUnderlyingColimit_chain_iff {E L : GlobularExtension} {c : ChainFrom extCat E}
    (d : c.CoconeAt L) : d.IsUnderlyingColimit ↔ IsUnderlyingColimit c.toDiagram d.toCocone := by
  constructor
  · intro h D μ hμ
    refine h D μ (fun n => ?_)
    -- The diagram form at `n ≤ n + 1`, and the composite from `n` to `n + 1` is the step `F_n`
    -- (blueprint `lem:chain-composite`).
    have hs : Functor.comp (μ (n + 1)) (chainUp (C := extCat) c.obj c.step (Nat.le_succ n)).functor
        = μ n :=
      hμ (i := (n : Nat)) (j := (n + 1 : Nat))
        (show DirectedOrder.nat.le n (n + 1) from Nat.le_succ n)
    have hc : chainUp (C := extCat) c.obj c.step (Nat.le_succ n) = c.step n :=
      chainUp_succ (C := extCat) c.obj c.step n
    have s : Functor.comp (μ (n + 1)) (c.step n).functor
        = Functor.comp (μ (n + 1)) (chainUp (C := extCat) c.obj c.step (Nat.le_succ n)).functor :=
      (congrArg (fun G => Functor.comp (μ (n + 1)) (GlobularFunctor.functor G)) hc).symm
    exact s.trans hs
  · intro h D μ hμ
    exact h D μ (fun {n m} hnm => functor_comp_chainUp c μ hμ hnm)

/-- Every chain of globular extensions has a colimit cocone (blueprint `thm:chain-ext-colimit`
(1), whose node cites `exists_chain_colimit_extCat`): for a chain `E_0 → E_1 → ⋯` in the category
of globular extensions starting at a globular extension `E`, there are a globular extension `L`
and a colimit cocone under the chain with vertex `L`. The diagram of the chain over ℕ (blueprint
`def:chain-diagram`) has a colimit cocone (blueprint `thm:ext-colimit-exists`), and the cocone
under the chain with the same vertex and legs is a colimit cocone (blueprint
`lem:chain-diagram-colimit`). -/
theorem exists_chain_isColimit_extCat {E : GlobularExtension} (c : ChainFrom extCat E) :
    ∃ (L : GlobularExtension) (d : c.CoconeAt L), d.IsColimit := by
  obtain ⟨e, he⟩ := exists_isColimit_extCat c.toDiagram
  have h : (ChainFrom.CoconeAt.ofCocone e).IsColimit :=
    (ChainFrom.CoconeAt.isColimit_iff_toCocone (ChainFrom.CoconeAt.ofCocone e)).mpr he
  exact ⟨e.pt, ChainFrom.CoconeAt.ofCocone e, h⟩

/-- A cocone under a chain of globular extensions is a colimit cocone exactly when its underlying
functors form a colimit of the underlying categories (blueprint `thm:chain-ext-colimit` (2), whose
node cites `exists_chain_colimit_extCat`): for a chain `E_0 → E_1 → ⋯` in the category of globular
extensions starting at `E` and a cocone `λ` under it with vertex `L`, `λ` is a colimit cocone
(blueprint `def:chain-colimit`) if and only if its underlying functors form a colimit of the
underlying categories (blueprint `def:chain-underlying-colimit`). Through the cocone under the
diagram of the chain with the same vertex and legs: blueprint `lem:chain-diagram-colimit`, then
blueprint `thm:ext-colimit-underlying` for the directed set ℕ, then blueprint
`lem:chain-underlying-colimit`. -/
theorem chain_isColimit_iff_isUnderlyingColimit {E L : GlobularExtension}
    {c : ChainFrom extCat E} (d : c.CoconeAt L) : d.IsColimit ↔ d.IsUnderlyingColimit := by
  have h₁ : d.IsColimit ↔ IsColimit d.toCocone := ChainFrom.CoconeAt.isColimit_iff_toCocone d
  have h₂ : IsColimit d.toCocone ↔ IsUnderlyingColimit c.toDiagram d.toCocone :=
    isColimit_iff_isUnderlyingColimit c.toDiagram d.toCocone
  have h₃ : d.IsUnderlyingColimit ↔ IsUnderlyingColimit c.toDiagram d.toCocone :=
    isUnderlyingColimit_chain_iff d
  exact h₁.trans (h₂.trans h₃.symm)

/-! ### The headline -/

/-- The colimit of a chain of globular extensions exists and is computed by the colimit of the
underlying categories (blueprint `thm:chain-ext-colimit`; the statement of blueprint
`rem:union-lemma`). Let `E = E_0 → E_1 → ⋯` be a chain in the category of globular extensions
starting at a globular extension `E`, with steps `F_n : E_n → E_{n+1}`. First, the chain has a
colimit cocone in the category of globular extensions. Second, a cocone `λ` under the chain with
vertex `L` is a colimit cocone if and only if, for every small category `D` and all functors
`μ_n : E_n → D` with `μ_{n+1} ∘ F_n = μ_n` for every `n`, there is exactly one functor `u : L → D`
with `u ∘ λ_n = μ_n` for every `n`, where `F_n` and `λ_n` stand for their underlying functors
(blueprint `def:chain-underlying-colimit`). No category of small categories enters the statement.
The two parts are `exists_chain_isColimit_extCat` and `chain_isColimit_iff_isUnderlyingColimit`. -/
theorem exists_chain_colimit_extCat {E : GlobularExtension} (c : ChainFrom extCat E) :
    (∃ (L : GlobularExtension) (d : c.CoconeAt L), d.IsColimit) ∧
      ∀ (L : GlobularExtension) (d : c.CoconeAt L), d.IsColimit ↔ d.IsUnderlyingColimit :=
  ⟨exists_chain_isColimit_extCat c, fun _ d => chain_isColimit_iff_isUnderlyingColimit d⟩

end HomotopyHypothesis.Globular
