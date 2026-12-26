import HomotopyHypothesis.CoheratorFillers.Key
import HomotopyHypothesis.CoheratorFillers.LowCells
import HomotopyHypothesis.RelativeCylinder.Values
import HomotopyHypothesis.AraCoherator.FormalOps

/-!
# Occurrences in a relative cylinder of an Ara coherator

This file formalizes the second half of the section "Low cells and occurrences in a relative
cylinder" (`sec:coheratorfillers-lowcells`), namely `lem:occurrence-precedes`, and defines the
composition operations `𝒪^id` of a presented extension `𝒜` with an admissible contraction `χ` that
the chapter works with (`def:coherator-ops`).

Part (a) of `lem:occurrence-precedes` is a dimension bound. Let `T` be a table, `S` a marking of
`T` and `R` a relative cylinder of `S`. Every attached cell of `R` has dimension at most
`dim T + 1` (`RelCylinder.dim_cellOf_le`), so every proper face of an attached cell has dimension
at most `dim T` (`RelCylinder.dim_face_cellOf_le`). Part (b) is the comparison of keys
`keyLt_preimageMarking`: over a presented extension `𝒜` whose generators have the dimension
property, a generated cell `W[f]` of the relative cylinder `J_S` that lies outside the partial ends
`E^L_S`, with `W` of dimension at most `n`, gives a marking `S' = f^{-1}(J_S)_{E^L_S}` whose key in
the dimension of `W` is smaller than the key of `S` in dimension `n`. These three theorems are the
results of the file; this chapter uses the second and the third, in `FillerHypotheses.lean`.

The proofs are those of the blueprint. Part (a) is split into two theorems, the bound on the
attached cells and the bound on their proper faces. Part (b) compares the key of a marking in a
dimension with the key of a marking in a dimension (`Table.Marking.KeyLt`), as the blueprint
statement does; for a generator `X ∈ Gen^𝒜_{T,n}` it says that the marked generator `(W, S')` has a
smaller key than `(X, S)` (`rem:marked-key-coherator`).

The operations `𝒪^id` of `𝒜` along its identity are `coheratorOps χ` (`def:coherator-ops`), and
`coheratorOps_image` computes their image along a morphism of presented extensions out of `𝒜`.

## Background

A *relative cylinder* `R` of a marking `S` of `T` over composition operations `O`
(`Model.RelCylinder O S`, `RelativeCylinder/MarkingCylinder.lean`, `def:marking-relative-cylinder`)
is a complex `R.cx` with a cylinder datum `(β, θ, μ)` for `S`, whose presentation `Q = R.cx.pres`
attaches exactly the cells `β(e)`, for the cells `e` of `[T]`, and `θ(v)` and `μ_v`, for the marks
`v` of `S`. For an index `a` of `Q` (an element of `Q.Idx`), `Q.cellOf a` is the attached cell of
`a` together with its dimension (`def:presentation-index`). The relative cylinder `J_S` fixed for
every marking (`Model.relCyl O S`, `RelativeCylinder/MarkingCylinderExists.lean`,
`def:chosen-relative-cylinder`) has the *partial ends* `E^L_S`, the indices of the cells `β(e)` and
of the cells `θ(u)` for the lowest marks `u` of `S`; over a cellular extension they form the pair
of complexes `(J_S, E^L_S)` (`RelCylinder.partialEndsPair`, `RelativeCylinder/PartialEnds.lean`,
`def:partial-ends`), and `P.Mem z` says that the cell `z` lies in the submodel `(J_S)_{E^L_S}` of
this pair. A presented extension over a globular completion is cellular by
`lem:presented-cellular` (3) (`PresentedExt.isCellular`).

For a generator `W ∈ Gen_{T',n'}` of a presented extension and a morphism of models
`f : D^{T'} → Y`, the *generated cell* `W[f]` is the `(n'+1)`-cell `f(φ_W)` of `Y`
(`PresentedExt.generated`, `PresentedComplexes/Generated.lean`, `def:generated-cell`). When `W[f]`
lies outside the submodel of a pair of complexes, the preimage under `f` of that submodel is a
marking of `T'` (`PresentedExt.preimageMarking`, `RelativeCylinder/Values.lean`,
`def:preimage-marking`); its cells are the cells `e` of `[T']` with `f(e)` in the submodel.

The *key of a marking `S` in dimension `n`* is the lexicographic stage
`key_n(S) = (n + 1, (n + 1) - ℓ(S))` of the natural numbers, with truncated subtraction, and
`S'.KeyLt n' S n` says that `key_{n'}(S') < key_n(S)` (`Table.Marking.key`,
`Table.Marking.KeyLt`, `CoheratorFillers/Key.lean`, `def:marked-key`). An *admissible contraction*
`χ` of the globular extension of `𝒜` (`AdmissibleContraction`, `AraCoherator/AdmissibleContraction.lean`,
`def:admissible-contraction`) assigns a filler to every admissible pair of cells of every
representable. For a morphism of presented extensions `ι = (υ, γ) : 𝒜 → E`, the *operations of `E`
along `ι`* are the image `𝒪^υ = υ_♯ O(χ)` along `υ` of the composition operations `O(χ)` generated
by `χ` (`extensionOps χ ι`, `AraCoherator/FormalOps.lean`, `def:extension-ops`; the image is
`CompositionOps.image`, `def:ops-image`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.AraCoherator

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The operations of `𝒜` along its identity** (blueprint `def:coherator-ops`). Let `Θ` be
a globular extension, `𝒜` a presented extension over `Θ` and `χ` an admissible contraction of `𝒜`.
The composition operations `𝒪^id` of `𝒜` are the operations of `𝒜` along its identity morphism of
presented extensions (`def:extension-ops`):

  `𝒪^id = id_♯ O(χ)`.

The composites, reversals and identity cells in the models of `𝒜` throughout this chapter are those
of these operations. They equal the operations `O(χ)` generated by `χ` by `extensionOps_id`
(`lem:extension-ops-functorial` (a)), an equation that is not a definitional unfolding
(`rem:coherator-ops`). -/
noncomputable abbrev coheratorOps {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) :
    CompositionOps 𝓐.ext :=
  extensionOps χ (PresentedExt.Hom.id 𝓐)

/-- **The image of the operations of `𝒜`.** Let `Θ` be a globular extension, `𝒜` and `E`
presented extensions over `Θ`, `χ` an admissible contraction of `𝒜` and `ι = (υ, γ) : 𝒜 → E` a
morphism of presented extensions. The image `υ_♯ 𝒪^id` of the operations of `𝒜` along its identity
is the operations `𝒪^υ` of `E` along `ι`. It follows from `lem:extension-ops-functorial` (a), which
gives `𝒪^id = O(χ)`, and the definition `𝒪^υ = υ_♯ O(χ)` (`def:extension-ops`). The chapter "The vertical extension" uses it to read the filler set of `𝒜` in an
extension of `𝒜` (`VerticalExtension/WellDefined.lean`). -/
theorem coheratorOps_image {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) : (coheratorOps χ).image ι.map = extensionOps χ ι := by
  show (extensionOps χ (PresentedExt.Hom.id 𝓐)).image ι.map = extensionOps χ ι
  rw [extensionOps_id]
  rfl

end HomotopyHypothesis.Globular.AraCoherator

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- **Attached cells of a relative cylinder are low** (blueprint `lem:occurrence-precedes` (a),
first claim). Let `E` be a globular extension with composition operations `O`, `T` a table, `S` a
marking of `T`, and `R` a relative cylinder of `S` over `E` and `O`, with presentation `Q`. For
every index `a` of `Q`, the attached cell of `a` has dimension at most `dim T + 1`. The first
component of `Q.cellOf a` is this dimension. -/
theorem RelCylinder.dim_cellOf_le {E : GlobularExtension} {O : CompositionOps E} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) (a : R.cx.pres.Idx) :
    (R.cx.pres.cellOf a).1 ≤ T.dim + 1 := by
  -- The index `a` is the index of a cylinder cell `c` (`lem:relative-cylinder-cells` (2)), whose
  -- attached cell has dimension `k` for `β e` and `θ v`, and `k + 1` for `μ_v`, where `e` or `v`
  -- is a `k`-cell of `[T]`; and `k ≤ dim T` by `lem:table-cell-dim`.
  refine Exists.elim (R.cellIdx_bijective.right a) (fun c hc => ?_)
  subst hc
  rw [R.cellOf_cellIdx c]
  cases c with
  | bot e => exact Nat.le_succ_of_le (T.le_dim_of_cell e)
  | top v _ => exact Nat.le_succ_of_le (T.le_dim_of_cell v)
  | mid v _ => exact Nat.succ_le_succ (T.le_dim_of_cell v)

/-- **Proper faces of attached cells are low** (blueprint `lem:occurrence-precedes` (a), second
claim). Let `E` be a globular extension with composition operations `O`, `T` a table, `S` a
marking of `T`, and `R` a relative cylinder of `S` over `E` and `O`, with presentation `Q`. For
every index `a` of `Q` and every natural number `i` smaller than the dimension of the attached cell
of `a`, `i ≤ dim T`. Read with `i` the dimension of a proper face, every proper face of an attached
cell of `R` has dimension at most `dim T`. -/
theorem RelCylinder.dim_face_cellOf_le {E : GlobularExtension} {O : CompositionOps E} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) (a : R.cx.pres.Idx) {i : Nat}
    (hi : i < (R.cx.pres.cellOf a).1) : i ≤ T.dim :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (R.dim_cellOf_le a))

end HomotopyHypothesis.Model

namespace HomotopyHypothesis.Globular.AraCoherator

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **Occurrences outside the partial ends have smaller keys** (blueprint
`lem:occurrence-precedes` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `T` a
table, `S` a marking of `T`, `n` a natural number, and `J_S` the relative cylinder of `S` over `𝒜`
and the operations `𝒪^id`. Let `T'` be a table, `n' ≤ n` a natural number, `W ∈ Gen^𝒜_{T',n'}` a
generator of `𝒜`, and `f : D^{T'} → J_S` a morphism of models such that the generated cell `W[f]`
does not lie in the partial ends of `J_S`. Let `S'` be the marking `f^{-1}(J_S)_{E^L_S}` of `T'`.
Then `key_{n'}(S') < key_n(S)`. The hypothesis `hout` is the statement that `W[f]` lies outside the
partial ends, and `PresentedExt.preimageMarking` uses it to make the preimage a marking. -/
theorem keyLt_preimageMarking (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    {T : Table} (S : T.Marking) {n : Nat} {T' : Table} {n' : Nat} (W : 𝓐.Gen T' n')
    (f : (modelCat 𝓐.ext).Hom (tableRep 𝓐.ext T') (relCyl (coheratorOps χ) S).cx.model)
    (hout : ¬ ((relCyl (coheratorOps χ) S).partialEndsPair (𝓐.isCellular hΘ)).Mem (𝓐.generated W f))
    (hdim : n' ≤ n) :
    (𝓐.preimageMarking hΘ ((relCyl (coheratorOps χ) S).partialEndsPair (𝓐.isCellular hΘ)) W f
      hout).KeyLt n' S n := by
  -- Case split on `n' < n` or `n' = n`. If `n' < n`, the first entries of the keys compare
  -- (`lem:coherator-key-order` (a)).
  cases Nat.lt_or_eq_of_le hdim with
  | inl hlt => exact Table.Marking.keyLt_of_lt _ S hlt
  | inr heq =>
    subst heq
    -- If `n' = n`: `lem:low-cells` (b), with `H` the set of all generators of `𝒜` (which has the
    -- dimension property by `hA`; every cell is over it), gives `ℓ(S) + 1 ≤ ℓ(S')`; the cells of
    -- `S'` are those of the preimage by definition.
    have hl : S.leastDim + 1 ≤ (𝓐.preimageMarking hΘ
        ((relCyl (coheratorOps χ) S).partialEndsPair (𝓐.isCellular hΘ)) W f hout).leastDim :=
      RelCylinder.leastDim_lt_leastDim_preimage hΘ 𝓐 (coheratorOps χ) hA S f
        (fun _ _ _ _ _ _ _ => trivial) _ (fun _ _ h => h)
    -- `lem:coherator-key-order` (b) turns the larger least mark dimension into a smaller key; its
    -- bound `ℓ(S') ≤ dim T' ≤ n + 1` is `lem:marking-least-dim-bound` and the dimension property of `W`.
    exact Table.Marking.keyLt_of_leastDim_lt _ S (Nat.lt_of_succ_le hl)
      (Nat.le_trans (Table.Marking.leastDim_le_dim _) (hA _ _ W True.intro))

end HomotopyHypothesis.Globular.AraCoherator
