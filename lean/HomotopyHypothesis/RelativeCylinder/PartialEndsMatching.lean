import HomotopyHypothesis.RelativeCylinder.PersistenceMatching
import HomotopyHypothesis.RelativeCylinder.PartialEnds

/-!
# The matching of the partial ends

Let `Θ` be a globular extension and `σ : E → E'` a morphism of presented extensions over `Θ`. Let
`O` and `O'` be composition operations on `E` and on `E'` with `σ_♯O = O'`. For a marking `S` of a
table `T`, let `J^E_S = relCyl O S` and `J^{E'}_S = relCyl O' S` be the chosen relative cylinders of
`S` over `(E, O)` and over `(E', O')`, and `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` the comparison of relative
cylinders (`def:relative-cylinder-comparison`).

When `Θ` is a globular completion, `Model.RelCylinder.partialEndsMatching` is a matching
(`def:pair-matching`) of the pair of partial ends `(J^E_S, E^L_S)` with the pair of partial ends
`(J^{E'}_S, E^L_S)` (`def:partial-ends`) along `ζ̄^σ_S`: the second of the two matchings of
`rem:matching-instances`. Its bijection `e = partialEndsIdxMap O O' S` sends the index `⌊c⌋` of a
cylinder cell `c` of `S` in `J^E_S` to the index `⌊c⌋` of the same cylinder cell in `J^{E'}_S`
(`def:relative-cylinder-cells`); it does not depend on `σ`. The three conditions of a matching are
proved separately, by the arguments of the remark: `e` is a bijection
(`partialEndsIdxMap_bijective`), it sends attached cells to attached cells along `ζ̄^σ_S`
(`partialEndsIdxMap_cellOf`), and `a ∈ E^L_S` if and only if `e(a) ∈ E^L_S`
(`partialEndsIdxMap_sub`). The remark gives this matching no blueprint node. The first matching of
the remark, of the pairs of representable complexes `(D^T_E, indices(S))` and
`(D^T_{E'}, indices(S))` along `ζ^σ_T`, is `FillerSet.tableSubmodelMatching σ T S.cells` of
`PersistenceRepresentable.lean`.

The chapter "The vertical extension" uses `Model.RelCylinder.partialEndsMatching` (`Reads.lean`,
`ReadsLater.lean`) and its index map with `partialEndsIdxMap_cellOf` (`BoundsStart.lean`,
`Bounds.lean`).

## Background

A *relative cylinder* `R` of `S` (`MarkingCylinder.lean`, `def:marking-relative-cylinder`) is a
complex with a cylinder datum `(β, θ, μ)` whose presentation attaches exactly one cell for each
*cylinder cell* of `S`: a symbol `β e` for every cell `e` of `[T]` and symbols `θ v` and `μ_v` for
every mark `v` of `S` (`CylinderCell S`, `def:marking-cylinder-cells`). The field `R.attaches`
provides a bijection `λ_R` from the indices of the presentation onto the cylinder cells, and the
index of a cylinder cell is `⌊c⌋ = λ_R⁻¹(c)` (`RelCylinder.cellIdx`, `Ends.lean`). The *partial
ends* `E^L_S` of `R` (`PartialEnds.lean`, `def:partial-ends`) are the indices `⌊β e⌋`, for the cells
`e` of `[T]`, and `⌊θ u⌋`, for the lowest marks `u` of `S`; when the extension is cellular,
`R.partialEndsPair` is the pair of complexes `(R, E^L_S)`. Over a presented extension `E` over a
globular completion `Θ`, the proof of cellularity is `E.isCellular hΘ` (`lem:presented-cellular`).
A matching of two pairs of complexes along a morphism of models (`ComplexPair.Matching`,
`PersistenceMatching.lean`, `def:pair-matching`) is a bijection of their indices that sends attached
cells to attached cells and the closed set of the first pair onto that of the second.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ}

/-- The bijection `e` of the matching of the partial ends. It sends an index `a` of the presentation
of `J^E_S` to the index `⌊λ(a)⌋` in `J^{E'}_S` of the cylinder cell `λ(a)` of `a`, where `λ` is the
bijection from the indices of `J^E_S` onto the cylinder cells of `S` chosen from
`(relCyl O S).attaches`. -/
noncomputable def RelCylinder.partialEndsIdxMap (O : CompositionOps E.ext)
    (O' : CompositionOps E'.ext) {T : Table} (S : T.Marking) :
    (relCyl O S).cx.pres.Idx → (relCyl O' S).cx.pres.Idx :=
  fun a => (relCyl O' S).cellIdx (Classical.choose (relCyl O S).attaches a)

/-- The map `e` is a bijection, stated as injective and surjective: the first condition of a
matching. It is `lem:relative-cylinder-cells` (2) for `J^{E'}_S`, composed with the bijection `λ` of
`J^E_S`. -/
theorem RelCylinder.partialEndsIdxMap_bijective (O : CompositionOps E.ext)
    (O' : CompositionOps E'.ext) {T : Table} (S : T.Marking) :
    Function.Injective (RelCylinder.partialEndsIdxMap O O' S) ∧
      Function.Surjective (RelCylinder.partialEndsIdxMap O O' S) := by
  have hπ := Classical.choose_spec (relCyl O S).attaches
  have hc := (relCyl O' S).cellIdx_bijective
  refine ⟨fun a b h => hπ.1 (hc.1 h), fun a' => ?_⟩
  obtain ⟨c, hc'⟩ := hc.2 a'
  obtain ⟨a, ha⟩ := hπ.2.1 c
  refine ⟨a, ?_⟩
  show (relCyl O' S).cellIdx (Classical.choose (relCyl O S).attaches a) = a'
  rw [ha]
  exact hc'

/-- The second condition of a matching: for every index `a` of `J^E_S`, with attached cell `z_a`,
the attached cell of `e(a)` in `J^{E'}_S` is `ζ̄^σ_S(z_a)`, read as a cell of `J^{E'}_S`, with the
same dimension. Both attached cells are the cells of the data of the two relative cylinders at the
cylinder cell `λ(a)` (`lem:relative-cylinder-cells` (1)), and `ζ̄^σ_S` carries the datum of `J^E_S`
to the restriction along `σ` of the datum of `J^{E'}_S` (`def:relative-cylinder-comparison`). -/
theorem RelCylinder.partialEndsIdxMap_cellOf (σ : PresentedExt.Hom E E')
    {O : CompositionOps E.ext} {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {T : Table}
    (S : T.Marking) (a : (relCyl O S).cx.pres.Idx) :
    (relCyl O' S).cx.pres.cellOf (RelCylinder.partialEndsIdxMap O O' S a)
      = ⟨((relCyl O S).cx.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map _
          ((relCylCompare O σ.map hO S).app _ ((relCyl O S).cx.pres.cellOf a).2)⟩ := by
  have hπ := Classical.choose_spec (relCyl O S).attaches
  have hcar := relCylCompare_carries O σ.map hO S
  show (relCyl O' S).cx.pres.cellOf ((relCyl O' S).cellIdx (Classical.choose (relCyl O S).attaches a)) = _
  -- Both attached cells are cells of the data at the cylinder cell `c = λ(a)`
  -- (`lem:relative-cylinder-cells` (1)). Case split on `c`: for `β e` and `θ v` the comparison
  -- satisfies `ζ̄^σ_S ∘ β = σ^*β' ∘ ζ^σ_T` and `ζ̄^σ_S ∘ θ = σ^*θ' ∘ ζ^σ_T`, and `σ^*β' ∘ ζ^σ_T` sends
  -- the generating cell of `e` to `β'(e)` read in `σ^*J^{E'}_S`
  -- (`restrictModelHom_repCompare_tableGen`), likewise for `θ'`; for `μ_v` it sends `μ_v` to `μ'_v`.
  rw [(relCyl O' S).cellOf_cellIdx, ← (hπ.2.2 a).1]
  generalize Classical.choose (relCyl O S).attaches a = c
  cases c with
  | bot e =>
    have h := congrArg (fun g : (modelCat E.ext).Hom (tableRep E.ext T)
      (restrictModel σ.map (relCyl O' S).cx.model) => g.app _ ((tableGen E.ext T).app _ e)) hcar.1
    have h' := Eq.trans h (restrictModelHom_repCompare_tableGen σ.map (relCyl O' S).datum.bot e)
    exact congrArg (Sigma.mk _) (Eq.trans (Presheaf.cellOfRestrict_cellToRestrict σ.map _ _).symm
      (congrArg (Presheaf.cellOfRestrict σ.map _) h'.symm))
  | top v hv =>
    have h := congrArg (fun g : (modelCat E.ext).Hom (tableRep E.ext T)
      (restrictModel σ.map (relCyl O' S).cx.model) => g.app _ ((tableGen E.ext T).app _ v)) hcar.2.1
    have h' := Eq.trans h (restrictModelHom_repCompare_tableGen σ.map (relCyl O' S).datum.top v)
    exact congrArg (Sigma.mk _) (Eq.trans (Presheaf.cellOfRestrict_cellToRestrict σ.map _ _).symm
      (congrArg (Presheaf.cellOfRestrict σ.map _) h'.symm))
  | mid v hv =>
    have h := hcar.2.2 v hv
    exact congrArg (Sigma.mk _) (Eq.trans (Presheaf.cellOfRestrict_cellToRestrict σ.map _ _).symm
      (congrArg (Presheaf.cellOfRestrict σ.map _) h.symm))

/-- The third condition of a matching: for a globular completion `Θ` and every index `a` of
`J^E_S`, the index `a` lies in the partial ends `E^L_S` of `J^E_S` if and only if `e(a)` lies in the
partial ends of `J^{E'}_S`. Both say that the cylinder cell `λ(a)` is a symbol `β e`, for a cell `e`
of `[T]`, or a symbol `θ u`, for a lowest mark `u` of `S` (`RelCylinder.partialEndsIdx_cellIdx_iff`,
`def:partial-ends`). The hypothesis `hΘ` only provides the cellularity of `E` and `E'` on which the
pairs of partial ends are defined. -/
theorem RelCylinder.partialEndsIdxMap_sub (hΘ : IsCompletion Θ)
    (O : CompositionOps E.ext) (O' : CompositionOps E'.ext) {T : Table} (S : T.Marking)
    (a : (relCyl O S).cx.pres.Idx) :
    ((relCyl O S).partialEndsPair (E.isCellular hΘ)).sub a ↔
      ((relCyl O' S).partialEndsPair (E'.isCellular hΘ)).sub (RelCylinder.partialEndsIdxMap O O' S a) := by
  have hπ := Classical.choose_spec (relCyl O S).attaches
  have hca : (relCyl O S).cellIdx (Classical.choose (relCyl O S).attaches a) = a :=
    hπ.1 ((relCyl O S).choose_cellIdx _)
  have h := (relCyl O S).partialEndsIdx_cellIdx_iff (Classical.choose (relCyl O S).attaches a)
  rw [hca] at h
  exact Iff.trans h ((relCyl O' S).partialEndsIdx_cellIdx_iff _).symm

/-- **The matching of the partial ends** (the second matching of blueprint
`rem:matching-instances`). Let `Θ` be a globular completion, `σ : E → E'` a morphism of presented
extensions over `Θ`, `O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, and
`S` a marking of a table `T`. Then the bijection `e`, which sends the index `⌊c⌋` of a cylinder cell
`c` of `S` in `J^E_S` to the index `⌊c⌋` of `c` in `J^{E'}_S`, is a matching (`def:pair-matching`)
of the pair of partial ends `(J^E_S, E^L_S)` with the pair of partial ends `(J^{E'}_S, E^L_S)` along
the comparison `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S`. The matching has no blueprint node of its own; the
remark describes it, and the chapter "The vertical extension" applies `lem:matching-occurrences` to
it. -/
noncomputable def RelCylinder.partialEndsMatching (hΘ : IsCompletion Θ) (σ :
    PresentedExt.Hom E E')
    {O : CompositionOps E.ext} {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {T : Table}
    (S : T.Marking) :
    ComplexPair.Matching σ.map ((relCyl O S).partialEndsPair (E.isCellular hΘ))
      ((relCyl O' S).partialEndsPair (E'.isCellular hΘ)) (relCylCompare O σ.map hO S) where
  idx := RelCylinder.partialEndsIdxMap O O' S
  bijective := RelCylinder.partialEndsIdxMap_bijective O O' S
  cellOf_idx := RelCylinder.partialEndsIdxMap_cellOf σ hO S
  sub_iff := RelCylinder.partialEndsIdxMap_sub hΘ O O' S

/-- The bijection of the matching of the partial ends is `partialEndsIdxMap O O' S`, for
rewriting. -/
theorem RelCylinder.partialEndsMatching_idx (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom
    E E')
    {O : CompositionOps E.ext} {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {T : Table}
    (S : T.Marking) :
    (RelCylinder.partialEndsMatching hΘ σ hO S).idx = RelCylinder.partialEndsIdxMap O O' S := rfl

end HomotopyHypothesis.Model
