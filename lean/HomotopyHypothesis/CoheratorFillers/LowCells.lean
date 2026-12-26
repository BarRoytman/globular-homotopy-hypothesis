import HomotopyHypothesis.RelativeCylinder.PartialEndsCells
import HomotopyHypothesis.AraCoherator.Admissible
import HomotopyHypothesis.PresentedComplexes.Membership
import HomotopyHypothesis.PresentedComplexes.Preimage

/-!
# Low cells lie in the partial ends

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
`E`, `H` a set of generators of `E` with the dimension property, `T` a table, `S` a marking of `T`,
and `J_S` the relative cylinder of `S` over `E` and `O`, with partial ends `E^L_S`. This file proves
the lemma `lem:low-cells` of the section `sec:coheratorfillers-lowcells`. Part (a),
`RelCylinder.mem_partialEnds_of_isOver`: every `k`-cell of `J_S` that is over `H`, with `k ≤ ℓ(S)`,
lies in the partial ends. Part (b), `RelCylinder.leastDim_lt_leastDim_preimage`: for a morphism of
models `f : D^{T'} → J_S` whose values at the cells of `[T']` are over `H`, a marking of `T'` with
the cells of the preimage of the partial ends has least mark dimension at least `ℓ(S) + 1`. Part (b)
is used in `Occurrences.lean` for `lem:occurrence-precedes`.

The proofs are the blueprint proofs. Part (a) runs no induction of its own: Theorem
`thm:membership` (1) reduces it to the attached subterms of the cell, whose dimensions are bounded
above by `lem:subterms-low-dimension` and, outside the partial ends, below by
`lem:partial-ends-attached` (1). Part (b) takes a marking `S'` together with the hypothesis that its
cells are those of the preimage, because the preimage is a marking only when some cell of `[T']` is
sent outside the partial ends (`rem:low-cells-marking`).

## Background

The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion
(`Globular/Completion.lean`, `def:completion`), and `E.isCellular hΘ` proves that `E.ext` is cellular
(`lem:presented-cellular` (3)). A presented extension `E : PresentedExt Θ`
(`PresentedComplexes/Presented.lean`, `def:presented-extension`) has underlying globular extension
`E.ext` and a set `E.Gen T n` of generators of arity table `T` and dimension `n` for every table `T`
and every natural number `n`; a set `H` of generators is the family of predicates `H T n` on these sets.

The set `H` has the dimension property, `E.HasDimensionProperty H`
(`AraCoherator/Admissible.lean`, `def:generator-dimension-property`), if `dim T ≤ n + 1`
for every generator in `H` of arity table `T` and dimension `n`. A cell of a model `Y` of `E.ext` of
unspecified dimension is a pair `⟨k, z⟩` of a number `k` and a `k`-cell `z`. Such a cell is over `H`,
`E.IsOver H ⟨k, z⟩` (`PresentedComplexes/Subterms.lean`, `def:subterm`), if `X ∈ H` for every
generator `X` of arity table `T` and every morphism of models `f : D^T → Y` such that the generated
cell `X[f]` is a subterm of `z`.

The relative cylinder `J_S` of `S` is `relCyl O S` (`def:chosen-relative-cylinder`), with model
`(relCyl O S).cx.model` and presentation `(relCyl O S).cx.pres`. Its partial ends
`(relCyl O S).partialEndsIdx` (`RelativeCylinder/PartialEnds.lean`, `def:partial-ends`) are the set
`E^L_S` of the indices of the attached cells `β(e)`, for the cells `e` of `[T]`, and `θ(u)`, for the
lowest marks `u` of `S`. The pair of complexes `(J_S, E^L_S)` is
`(relCyl O S).partialEndsPair (E.isCellular hΘ)`, and its predicate `Mem z` says that `z` lies in the
partial ends, that is, in the submodel `(relCyl O S).cx.pres.submodelOn (relCyl O S).partialEndsIdx`
of `J_S` on `E^L_S`. The number `S.leastDim` is the least mark dimension `ℓ(S)`
(`Tables/Markings.lean`, `def:marking-least-dim`).

For a table `T'`, the model `tableRep E.ext T'` is the representable `D^{T'}`, and
`(tableGen E.ext T').app k e` is the generating cell of `D^{T'}` at a `k`-cell `e` of `[T']`, so that
`f.app _ ((tableGen E.ext T').app k e)` is `f(e)`. For a sub-presheaf `A` of `Y`, `tablePreimage f A`
is the preimage `f⁻¹A`, the sub-presheaf of `[T']` of the cells `e` with `f(e) ∈ A`
(`PresentedComplexes/Preimage.lean`, `def:table-preimage`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ : GlobularExtension}

/-- **Low cells lie in the partial ends**, part (a) (blueprint `lem:low-cells`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `H` a set
of generators of `E` with the dimension property, `T` a table, `S` a marking of `T`, and `J_S` the
relative cylinder of `S` over `E` and `O`. Let `k ≤ ℓ(S)` and let `z` be a `k`-cell of `J_S` that is
over `H`. Then `z` lies in the partial ends of `J_S`. -/
theorem RelCylinder.mem_partialEnds_of_isOver (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (O : CompositionOps E.ext) {H : (T : Table) → (n : Nat) → E.Gen T n → Prop}
    (hH : E.HasDimensionProperty H) {T : Table} (S : T.Marking) {k : Nat}
    (z : (relCyl O S).cx.model.val.Cell k) (hz : E.IsOver H ⟨k, z⟩) (hk : k ≤ S.leastDim) :
    ((relCyl O S).partialEndsPair (E.isCellular hΘ)).Mem z := by
  -- By `thm:membership` (1) it suffices that every attached subterm `a` of `z` lies in `E^L_S`. If
  -- `a` does not, its attached cell `z_a` has `ℓ(S) + 1 ≤ dim z_a` by `lem:partial-ends-attached` (1)
  -- and `dim z_a ≤ k ≤ ℓ(S)` by `lem:subterms-low-dimension`, a contradiction.
  refine (E.mem_iff_attachedSubterms hΘ ((relCyl O S).partialEndsPair (E.isCellular hΘ)) ⟨k, z⟩).mpr ?_
  intro a ha
  refine Classical.byContradiction (fun hn => ?_)
  have h₁ : S.leastDim + 1 ≤ ((relCyl O S).cx.pres.cellOf a).1 :=
    (relCyl O S).leastDim_lt_dim_of_not_partialEndsIdx a hn
  have h₂ : ((relCyl O S).cx.pres.cellOf a).1 ≤ k := E.dim_le_of_isSubterm hH hz ha
  exact Nat.not_succ_le_self S.leastDim (Nat.le_trans h₁ (Nat.le_trans h₂ hk))

/-- **Low cells lie in the partial ends**, part (b) (blueprint `lem:low-cells`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `H` a set
of generators of `E` with the dimension property, `T` a table, `S` a marking of `T`, and `J_S` the
relative cylinder of `S` over `E` and `O`. Let `T'` be a table and `f : D^{T'} → J_S` a morphism of
models such that `f(e)` is over `H` for every cell `e` of `[T']`. Let `S'` be a marking of `T'` that
contains the preimage `f⁻¹((J_S)_{E^L_S})`: every cell `e` of `[T']` such that `f(e)` lies in the
partial ends of `J_S` lies in `S'`. Then `ℓ(S') ≥ ℓ(S) + 1`. The marking `S'` is an argument, with the
hypothesis `hS'` on its cells, because the preimage need not be a marking (`rem:low-cells-marking`). -/
theorem RelCylinder.leastDim_lt_leastDim_preimage (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (O : CompositionOps E.ext) {H : (T : Table) → (n : Nat) → E.Gen T n → Prop}
    (hH : E.HasDimensionProperty H) {T : Table} (S : T.Marking) {T' : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T') (relCyl O S).cx.model)
    (hf : ∀ (k : Nat) (e : T'.Cells k), E.IsOver H ⟨k, f.app _ ((tableGen E.ext T').app k e)⟩)
    (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      (tablePreimage f ((relCyl O S).cx.pres.submodelOn (relCyl O S).partialEndsIdx)).mem k e → S'.cells.mem k e) :
    S.leastDim + 1 ≤ S'.leastDim := by
  -- By `lem:marking-least-dim` (c) with `m = ℓ(S) + 1` it suffices that every `k`-cell `e` of `[T']`
  -- with `k ≤ ℓ(S)` lies in `S'`. The `k`-cell `f(e)` is over `H`, so it lies in the partial ends by
  -- part (a), and `e` lies in the preimage, hence in `S'`.
  refine S'.le_leastDim_of (fun k e hk => hS' k e ?_)
  refine (mem_tablePreimage f _ e).mpr ?_
  exact mem_partialEnds_of_isOver hΘ E O hH S _ (hf k e) (Nat.le_of_lt_succ hk)

end HomotopyHypothesis.Model
