import HomotopyHypothesis.CoheratorFillers.FillerHypotheses
import HomotopyHypothesis.CoheratorFillers.VerticalCell

/-!
# The filler of an Ara coherator uses only values at smaller keys

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property and `χ` an admissible contraction of `𝒜`, with the composition operations
`𝒪^id` of `𝒜` along its identity. This file proves that, for a consistent filler set `Φ` on `𝒜` and
a marked generator `(X, S)` of `𝒜` such that `Φ` is defined at every marked generator of smaller
key, the filler of `𝒜` `F_Φ(X, S)` is a filler of `(X, S)` relative to `Φ` (blueprint
`prop:coherator-filler`, the second half of the section "The filler uses only values at smaller
keys", `sec:coheratorfillers-earlier`). The first half of that section,
`lem:coherator-filler-hypotheses`, is in `FillerHypotheses.lean`. The file has one declaration,
`isFiller_coheratorFiller`; `FillerSet.lean` applies it to the restriction of the filler set of
`𝒜` to the marked generators of smaller key.

The proof is that of the blueprint. By definition `F_Φ(X, S)` is the filler of `(X, S)` through the
vertical cell `w_Φ(X, S)`, and `prop:filler-through` of the chapter on the vertical table applies,
with `𝒜` itself as the presented extension and the identity of `𝒜` as the morphism out of `𝒜`.
Two points of encoding are recorded here. The hypothesis on smaller keys compares keys through the
dimensions and markings alone (`rem:coherator-filler-hypotheses-encoding`).
Hypothesis (iii) of `prop:filler-through` asks for definedness at the occurrences of `ξ_S(φ_X)` only
when `ξ_S(φ_X)` lies outside the partial ends; the proof discards this condition, because
`lem:coherator-filler-hypotheses` (c) holds without it. Under the hypotheses of the theorem the
vertical pair is admissible, so `w_Φ(X, S)` is the value of `χ` at the vertical pair
(`rem:coherator-filler-vertical`); the proof does not use this, since
`fillsVerticalPair_verticalCell` already states that the vertical cell fills the vertical pair.

## Background

A *globular completion* (`IsCompletion`, in `Globular/Completion.lean`, blueprint `def:completion`)
is a globular extension `Θ` with a morphism of globular extensions to every globular extension and
exactly one two-cell between any two such morphisms. A presented extension `𝒜` over `Θ`
(`PresentedExt`, `def:presented-extension`) has the set `Gen^𝒜_{T,n}` (`𝓐.Gen T n`) of generators of
arity table `T` and dimension `n`, and `𝓐.output X` is the output `φ_X` of `X`, an `(n+1)`-cell of
`D^T`. The hypothesis `hA` says that the set of all generators of `𝒜` has the dimension property
(`def:generator-dimension-property`), and `χ` is an admissible contraction of `𝒜`
(`def:admissible-contraction`). The operations `coheratorOps χ` (in `Occurrences.lean` of this
folder, `def:coherator-ops`) are the operations `𝒪^id` of `𝒜` along its identity.

A *filler set* `Φ` on `𝒜` for `𝒪^id` (`FillerSet`, in `RelativeCylinder/FillerSets.lean`,
`def:filler-set`) assigns to every marked generator `(X, S)`, with `X ∈ Gen^𝒜_{T,n}` and `S` a
marking of `T`, either nothing or an `(n+2)`-cell `Φ(X, S)` of the chosen relative cylinder `J_S`;
the value `Φ.val X S` is `none` or `some x`, so `(Φ.val W S').isSome` says that `Φ` is defined at
`(W, S')`. Let `(β, θ, μ)` be the datum of `J_S`. An `(n+2)`-cell `x` of `J_S` is a *filler* of
`(X, S)` relative to `Φ` (`FillerSet.IsFiller`, in `RelativeCylinder/Fillers.lean`,
`def:filler-relative`) if, for every `i ≤ n`, the datum of `J_S` is compatible relative to `Φ` at
each of the cells `s_i(φ_X)` and `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its faces, and if
`x : ξ_S(φ_X) ⇒ θ(φ_X)`, where `ξ_S(φ_X)` is the canonical conjugate of `β(φ_X)`. The filler set
`Φ` is *consistent* (`FillerSet.IsConsistent`, same file, `def:consistent-filler-set`) if each of
its values `Φ(X, S)` is a filler of `(X, S)` relative to `Φ`.

The *key* of a marked generator `(X, S)` of `𝒜` with `X ∈ Gen^𝒜_{T,n}` (`Key.lean` of this folder,
`def:marked-key` and `rem:marked-key-coherator`) is the pair `key(X, S) = (n + 1, (n + 1) - ℓ(S))`, where `ℓ(S)` is the least
mark dimension of `S`; pairs are ordered lexicographically. For a generator `W` of dimension `n'`,
`S'.KeyLt n' S n` says that `key(W, S') < key(X, S)`. The *filler of `𝒜`* `F_Φ(X, S)`
(`coheratorFiller`, in `VerticalCell.lean` of this folder, `def:coherator-filler`) is the filler of
`(X, S)` through the vertical cell `w_Φ(X, S)` (`def:filler-through`), where `w_Φ(X, S)` is the
value of `χ` at the vertical pair of `(X, S)` relative to `Φ` when that pair is admissible, and the
identity cell of the first cell of the pair otherwise.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.AraCoherator

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The filler of an Ara coherator uses only values at smaller keys** (blueprint
`prop:coherator-filler`). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝒜` and `Φ` a consistent
filler set on `𝒜` for `𝒪^id`. Let `T` be a table, `n` a natural number, `X ∈ Gen^𝒜_{T,n}` a
generator of `𝒜`, `S` a marking of `T`, and `(β, θ, μ)` the datum of `J_S`. Suppose that `Φ` is
defined at every marked generator `(W, S')` of `𝒜` with `key(W, S') < key(X, S)`. Then `F_Φ(X, S)`
is a filler of `(X, S)` relative to `Φ`; in particular `F_Φ(X, S) : ξ_S(φ_X) ⇒ θ(φ_X)`.

The hypothesis `hprec` compares keys through `S'.KeyLt n' S n`, which involves only the dimensions
and the markings, since the key of a marked generator depends on nothing else. -/
theorem isFiller_coheratorFiller (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (Φ : FillerSet 𝓐 (coheratorOps χ)) (hΦ : FillerSet.IsConsistent hΘ Φ) {T : Table} {n : Nat}
    (X : 𝓐.Gen T n) (S : T.Marking)
    (hprec : ∀ {T' : Table} {n' : Nat} (W : 𝓐.Gen T' n') (S' : T'.Marking),
      S'.KeyLt n' S n → (Φ.val W S').isSome) :
    FillerSet.IsFiller hΘ Φ X S (coheratorFiller hΘ hA χ Φ X S) := by
  -- Hypothesis (ii) of `prop:filler-through`, the compatibility of the datum of `J_S` at the proper
  -- faces of `φ_X` outside `⟨⟨S⟩⟩`: `lem:coherator-filler-hypotheses` (a). It is also the hypothesis
  -- of `lem:vertical-cell-fills`, used for hypothesis (v).
  have hc : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel 𝓐.ext T S.cells).mem _ (cellFace _ hi ε (𝓐.output X)) →
        FillerSet.IsCompatibleAtFaces hΘ Φ (relCyl (coheratorOps χ) S).pairDatum
          (cellFace _ hi ε (𝓐.output X)) :=
    fun i hi ε hout => isCompatibleAtFaces_faces_output hΘ hA χ Φ hΦ X S hprec i hi ε hout
  -- Hypothesis (iv): when `S` has a higher mark, `ℓ(S) + 1 ≤ ℓ(B_S)` (`lem:marking-enlarged-proper`
  -- (b)) and `ℓ(B_S) ≤ dim T ≤ n + 1` (`lem:marking-least-dim-bound` and the dimension property of `X`),
  -- so `(X, B_S)` has a smaller key than `(X, S)` (`lem:coherator-key-order` (b)).
  have hB : ∀ h : S.HasHigherMark, (Φ.val X (S.enlargedMarking h)).isSome :=
    fun h => hprec X _ (Table.Marking.keyLt_of_leastDim_lt _ S
      (Nat.lt_of_succ_le (S.leastDim_lt_leastDim_enlarged h))
      (Nat.le_trans (Table.Marking.leastDim_le_dim _) (hA _ _ X True.intro)))
  -- `prop:filler-through` with the identity of `𝒜` and the vertical cell: hypothesis (i) is
  -- `lem:coherator-filler-hypotheses` (b), hypothesis (iii) is part (c) with its condition discarded,
  -- and hypothesis (v) is `lem:vertical-cell-fills`.
  exact FillerSet.isFiller_fillerThrough hΘ hA χ (PresentedExt.Hom.id 𝓐) Φ hΦ X S
    (definedAtFaces_partialEnds hΘ hA χ Φ X S hprec) hc
    (fun _ => definedAtOccurrences_canonicalConj hΘ hA χ Φ X S hprec) hB (verticalCell hΘ hA χ Φ X S)
    (fillsVerticalPair_verticalCell hΘ hA χ Φ X S hc)

end HomotopyHypothesis.Globular.AraCoherator
