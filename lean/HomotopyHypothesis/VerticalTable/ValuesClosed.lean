import HomotopyHypothesis.VerticalTable.Squares
import HomotopyHypothesis.RelativeCylinder.SubPairs
import HomotopyHypothesis.RelativeCylinder.ValuesDefined
import HomotopyHypothesis.RelativeCylinder.PairCylinderSub

/-!
# Values on a closed set

This file formalizes the first subsection of the blueprint section "Elementary expansions and the
straightening homotopy" (`sec:verticaltable-straightening`): the lemma on values on a closed set
(`lem:values-defined-closed`: `isCompatibleAtFaces_of_mem_closed`). The file `Expansion.lean` applies
the lemma in the proof of `lem:expansion`.

Throughout, `(Z, A)` is a pair over a presented extension `E` relative to a model `B` and
`D = (f₀, f₁, x)` is a cylinder datum for it in a model `Y`; the Lean argument is `d`, and the
blueprint writes `D` because `d` is the least mark dimension in this chapter. Its values relative to
a filler set `Φ` are written `D̂(z)`. The lemma `lem:values-defined-closed` is `thm:values-defined`
for a datum that is known to be compatible only at the attached cells `z_a` with `a` in a closed
set `G` of indices, and it is derived from that theorem: the set `H = G ∪ A` is closed and contains
`A`, the restriction `D|_H` to the sub-pair `(Z_H, A|_H)` is compatible (`lem:pair-datum-restrict`
(c)), and `thm:values-defined` for `D|_H` is carried back to `D` by `lem:pair-datum-restrict` (a),
(b). For part (a), `Φ` is defined at the occurrences of a cell `y` of `Z_H` relative to the sub-pair
if and only if it is defined at those of `j_H(y)` relative to `(Z, A)` (`lem:sub-pair-occurrences`,
`definedAtOccurrences_subPair_iff`).

## Background

A *presented extension* `E` over a globular completion `Θ` (`PresentedExt Θ`,
`def:presented-extension`; the hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular
completion, `def:completion`) has an underlying globular extension `E.ext` and, for every table `T`
and `n ≥ 0`, a set `Gen_{T,n}` of generators (`E.Gen T n`). For `W ∈ Gen_{T,n}` and a morphism of
models `u : D^T → Z`, `E.generated W u` is the generated `(n+1)`-cell `W[u] = u(φ_W)`
(`PresentedComplexes/Generated.lean`, `def:generated-cell`), and `E.IsSubterm y z` says that `y` is
a subterm of `z` (`PresentedComplexes/Subterms.lean`, `def:subterm`); `(W, u)` is an occurrence of
`z` when `W[u]` is a subterm of `z`. *Composition operations* `O` on `E.ext` (`CompositionOps`,
`def:composition-operations`) give the composites `m ∗_j x` and `x ∗_j m` and the reversals `m⁻¹`
in the models.

A pair `(Z, A)` over `E` relative to a model `B` (`P : ComplexPair E.ext B`, in
`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is a complex `Z` (`P.cx.model`) relative to
`B`, with base map `i_Z : B → Z` and presentation `Q` (`P.cx.pres`), and a closed set `A` (`P.sub`)
of indices of `Q` (`P.cx.pres.Idx`); a pair of complexes is the case where `B` is the empty model.
The term `P.cx.pres.cellOf a` is the attached cell `z_a` paired with its dimension. A set `G` of
indices is closed (`P.cx.pres.IsClosedSet G`, in `Supports/Closed.lean`, `def:closed-index-set`) if
the source and the target of each `z_a`, `a ∈ G`, lie in the submodel on the members of `G` of
smaller step. The proposition `(P.cx.pres.submodelOn G).mem _ z` says that `z` lies in the
submodel `Z_G` (`Supports/Submodel.lean`, `def:submodel-on`), and `P.Mem z` that `z` lies in `Z_A`.
`P.subPair hE G hG` is the sub-pair `(Z_G, A|_G)` on a closed set `G`, and `P.subPairIncl hE G hG`
its inclusion `j_G : Z_G → Z` (`RelativeCylinder/PairDatum.lean`, `def:sub-pair`); a cell of `Z_G`
is a cell of `Z` together with the proof that it lies in `Z_G`, and `j_G` forgets the proof.

A cylinder datum `D = (f₀, f₁, x)` for `(Z, A)` in `Y` (`PairCylDatum P Y`, in
`RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) has bottom `f₀ = d.bot`, top
`f₁ = d.top`, two morphisms of models `Z → Y` that agree on `i_Z(B)` and on `z_a` for `a ∈ A`, and a
component `x_a` for each `a ∉ A`; `d.restrict hE G hG` is its restriction `D|_G` to the sub-pair
(`def:sub-pair`). A filler set `Φ` on `E` for `O` (`FillerSet E O`, in
`RelativeCylinder/FillerSets.lean`, `def:filler-set`) assigns to some marked generators `(W, S)` a
cell `Φ(W, S)` of the relative cylinder `J_S`; `(Φ.val W S).isSome` says that `Φ` is defined at
`(W, S)`. It is consistent (`IsConsistent`, in `RelativeCylinder/Fillers.lean`,
`def:consistent-filler-set`) if each `Φ(W, S)` is a filler of `(W, S)`. For a generated cell `W[u]`
outside `Z_A`, `E.preimageMarking hΘ P W u hout` is the preimage `u^{-1}Z_A` read as a marking of
`T` (`RelativeCylinder/Values.lean`, `def:preimage-marking`). The filler set `Φ` is defined at the
occurrences of `z` (`DefinedAtOccurrences hΘ Φ P z`, in `RelativeCylinder/ValuesDefined.lean`,
`def:defined-at-occurrences`) if it is defined at `(W, u^{-1}Z_A)` for every occurrence `(W, u)` of
`z` with `W[u]` outside `Z_A`.

The values of `D` (`value hΘ Φ d z`, in `RelativeCylinder/Values.lean`, `def:pair-values` (1)) are
the partial family `z ↦ D̂(z)`; the value at `z` is `none` where `D̂(z)` is undefined, in particular
on `Z_A`. The datum `D` is compatible at `z` and its faces (`IsCompatibleAtFaces`,
`def:pair-compatible` (1)) if its values are compatible with `D` at `z` and at every proper face of
`z` outside `Z_A`, and compatible (`IsCompatible`, `def:pair-compatible` (2)) if this holds at
every `z_a` with `a ∉ A`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-- **Values on a closed set at whose attached cells the datum is compatible** (blueprint
`lem:values-defined-closed`). Let `Θ` be a globular completion, `E` a presented extension over `Θ`
with composition operations `O` on its globular extension, and `Φ` a consistent filler set on `E`
for `O`; values and compatibility are relative to `Φ`. Let `B` be a model of `E`, `(Z, A)` a pair
over `E` relative to `B` with presentation `Q` and attached cells `z_a`, let `Y` be a model of `E`
and `D` a cylinder datum for `(Z, A)` in `Y`. Let `G` be a closed set of indices of `Q` such that
`D` is compatible at `z_a` and its faces for every `a ∈ G` with `a ∉ A`. Let `z` be a cell of `Z`
that lies in `Z_G` and outside `Z_A`. Then:
(a) the value `D̂(z)` is defined if and only if `Φ` is defined at the occurrences of `z`;
(b) if `D̂(z)` is defined, then `D` is compatible at `z` and its faces. -/
theorem isCompatibleAtFaces_of_mem_closed (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    {G : P.cx.pres.Idx → Prop} (hG : P.cx.pres.IsClosedSet G)
    (hd : ∀ a, G a → ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2) {k : Nat}
    (z : P.cx.model.val.Cell k) (hzG : (P.cx.pres.submodelOn G).mem _ z) (hz : ¬ P.Mem z) :
    ((value hΘ Φ d z).isSome ↔ DefinedAtOccurrences hΘ Φ P z) ∧
      ((value hΘ Φ d z).isSome → IsCompatibleAtFaces hΘ Φ d z) := by
  -- Step 1: the set `H = G ∪ A` is closed (`lem:closed-union-truncation` (1)) and contains `A`.
  let H : P.cx.pres.Idx → Prop := fun a => ∃ j : Bool, cond j (G a) (P.sub a)
  have hH : P.cx.pres.IsClosedSet H :=
    P.cx.pres.isClosedSet_iUnion (fun j a => cond j (G a) (P.sub a)) (fun j => by
      cases j with
      | false => exact P.closed
      | true => exact hG)
  have hle : ∀ a, P.sub a → H a := fun a ha => ⟨false, ha⟩
  -- Step 2: the restriction `D|_H` is compatible (`lem:pair-datum-restrict` (c)), since an index of
  -- `H` outside `A` lies in `G`.
  have hdH : IsCompatible hΘ Φ (d.restrict (E.isCellular hΘ) H hH) :=
    (isCompatible_restrict_iff hΘ Φ d H hH hle).mpr (fun a hHa ha => Exists.elim hHa (fun j hj => by
      cases j with
      | false => exact absurd hj ha
      | true => exact hd a hj ha))
  -- Step 3: `z` lies in `Z_G ⊆ Z_H` (`lem:submodel-on-least` (2)), so `z = j_H(y)` for a cell `y` of
  -- `Z_H`, which lies outside the subcomplex of the sub-pair since `z` lies outside `Z_A`
  -- (`lem:complex-subcomplex-closed` (2)).
  have hzH : (P.cx.pres.submodelOn H).mem _ z :=
    P.cx.pres.submodelOn_mono (fun a ha => ⟨true, ha⟩) _ z hzG
  let y : (P.subPair (E.isCellular hΘ) H hH).cx.model.val.Cell k := ⟨z, hzH⟩
  have hy : ¬ (P.subPair (E.isCellular hΘ) H hH).Mem y :=
    fun hm => hz ((mem_subPair_iff hΘ P H hH hle y).mp hm)
  -- Step 4: the value of `D|_H` at `y` is `D̂(z)` (`lem:pair-datum-restrict` (a)).
  have hval : value hΘ Φ (d.restrict (E.isCellular hΘ) H hH) y = value hΘ Φ d z :=
    value_restrict hΘ Φ d H hH hle y
  refine ⟨?_, fun h => ?_⟩
  · -- Part (a): `thm:values-defined` (a) for `D|_H` at `y`, and the correspondence of occurrences.
    rw [← hval, isSome_value_iff hΘ Φ hΦ _ hdH y hy]
    exact definedAtOccurrences_subPair_iff hΘ Φ P H hH hle y
  · -- Part (b): `thm:values-defined` (b) for `D|_H` at `y`, carried to `D` at `z` by
    -- `lem:pair-datum-restrict` (b).
    have h' : (value hΘ Φ (d.restrict (E.isCellular hΘ) H hH) y).isSome := by
      rw [hval]
      exact h
    exact (isCompatibleAtFaces_restrict_iff hΘ Φ d H hH hle y).mp
      (isCompatibleAtFaces_of_isSome hΘ Φ hΦ _ hdH y h')

end HomotopyHypothesis.Globular.FillerSet
