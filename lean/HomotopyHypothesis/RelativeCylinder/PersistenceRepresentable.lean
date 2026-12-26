import HomotopyHypothesis.RelativeCylinder.Persistence
import HomotopyHypothesis.PresentedComplexes.EnlargeTables
import HomotopyHypothesis.PresentedComplexes.RepCellImage

/-!
# The matching of the representable pairs

Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, and
`O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`. For a marking `S` of a
table `T`, let `δ_{J^E_S}` and `δ_{J^{E'}_S}` be the data of the chosen relative cylinders `J^E_S`
and `J^{E'}_S`, read as cylinder data for the pairs `(D^T_E, indices(S))` and
`(D^T_{E'}, indices(S))`, and let `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` be the comparison of relative
cylinders. This file holds the two constructions of the blueprint proof of `lem:persist-canonical`:
the matching of the representable pairs along `ζ^σ_T` of its Step 1 (`tableSubmodelMatching`), and
the equation `ζ̄^σ_S_* δ_{J^E_S} = (ζ^σ_T)^* δ_{J^{E'}_S}` of its Step 2
(`pairDatum_map_relCylCompare`), which says that the image of `δ_{J^E_S}` under the comparison is
the restriction of `δ_{J^{E'}_S}` along that matching. The attached-cell condition of the matching
is proved through the presentation `σ_!Q_T` of `D^T_{E'}` as a free model on `D^T_E`
(`thm:free-complex` (a) and the computation in the proof of `lem:enlarge-representable` (a)), not
from `thm:representable-comparison-free` (a) directly. The other declarations serve these two;
`restrictModelHom_app_cell` is `restrictModelHom_app_eq` for the morphism `σ.map`. The results that
use them are in PersistenceFillers.lean.

## Background

The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A
morphism of presented extensions `σ : PresentedExt.Hom E E'`
(`PresentedComplexes/PresentedHom.lean`, `def:presented-hom`) consists of a morphism of globular
extensions `σ.map`, written `σ` below, and an injective map of generators `σ.gen = γ` with
`φ_{γ(X)} = σ(φ_X)` (`σ.output_gen`). The image `σ_♯O` of composition operations is `O.image σ.map`
(`def:ops-image`). The restriction `σ^*Y` of a model `Y` of `E'` is `restrictModel σ.map Y`, and
`σ^*f` is `restrictModelHom σ.map f` (`def:restrict-model`). A `k`-cell `y` of `Y` is read as a
`k`-cell of `σ^*Y` by `Presheaf.cellToRestrict`, and a `k`-cell of `σ^*Y` as one of `Y` by
`Presheaf.cellOfRestrict` (`Globular/RestrictCell.lean`, `def:cell-to-restrict`); the two readings
are inverse (`lem:cell-to-restrict-inv`). The representable `D^T_E` is `tableRep E.ext T`, the
comparison morphism `ζ^σ_T : D^T_E → σ^*D^T_{E'}` is `repCompare σ.map T`
(`def:representable-comparison`), and the image `σ(ψ)` of a cell `ψ` of `D^T_E`, the cell `ζ^σ_T(ψ)`
read in `D^T_{E'}`, is `repCompareCell σ.map T ψ` (`PresentedComplexes/RepCellImage.lean`,
`def:repcell-image`).

A pair of complexes `P = (Z, A)` (`ComplexPair E.ext (emptyModel E.ext)`, `def:complex-pair`: a
pair relative to the empty model) is a complex `P.cx`, with model
`Z = P.cx.model` and presentation `P.cx.pres`, and a closed set `A = P.sub` of indices; `P.Mem z`
says that the cell `z` lies in the subcomplex `Z_A`. For a sub-presheaf `V` of `[T]`, the pair
`(D^T, indices(V))` is `tableSubmodelPair E T V` and its subcomplex `⟨⟨V⟩⟩` is `tableSubmodel E T V`
(`def:table-generated-submodel`); for a marking `S` the sub-presheaf is `S.cells`. A matching
`M : ComplexPair.Matching σ P P' η` along `η : Z → σ^*Z'` (`Persistence.lean`, `def:pair-matching`)
is a bijection `e = M.idx` of indices with `η(z_a) = z'_{e(a)}` read in `Z'` and `a ∈ A` if and only
if `e(a) ∈ A'`. For a cylinder datum `d' = (f'_0, f'_1, x')` for `(Z', A')` in `Y` (`PairCylDatum`,
`def:pair-cylinder-datum`), its restriction `η^*d' = d'.restrictAlong M` along the matching
(`def:matching-restriction`) is the datum `(σ^*f'_0 ∘ η, σ^*f'_1 ∘ η, (x'_{e(a)})_{a ∉ A})` for
`(Z, A)` in `σ^*Y`, and the image `g_*d` of a datum `d` under a morphism of models `g` is `d.map g`.

The value `d̂(z) = value hΘ Φ d z` (`Values.lean`, `def:pair-values`) is an optional cell, `none`
where it is undefined; `conjByValues` forms conjugates by the values, and
`d.IsCompatibleAt O V y hy` and `IsCompatibleAtFaces hΘ Φ d z` are compatibility at one cell and at
a cell and its faces (`def:pair-compatible`). The datum of a relative cylinder `R` read as a datum
for the pair `(D^T, indices(S))` is `R.pairDatum`; for `R = J_S = relCyl O S` it is `δ_{J^E_S}`, the
canonical cell `μ^S_ψ` is `canonicalCell hΘ Φ S ψ` and the canonical conjugate `ξ_S(ψ)` is
`canonicalConj hΘ Φ S ψ` (`CanonicalCells.lean`, `def:canonical-cells`). The comparison `ζ̄^σ_S` is
`relCylCompare O σ.map hO S` (`BaseChange.lean`, `def:relative-cylinder-comparison`), for a proof
`hO` of `σ_♯O = O'`; its values lie in `σ^*J^{E'}_S` and the statements read them in `J^{E'}_S` by
`Presheaf.cellOfRestrict`. A filler set `Φ` (`FillerSets.lean`, `def:filler-set`) has the value
`Φ.val X S`, `some x` when `Φ` is defined at `(X, S)` with `Φ(X, S) = x`; `Extends σ hO Φ Φ'` says
that `Φ'` extends `Φ` along `(σ, γ)`, and `read Φ σ hO` is `σ_!Φ` (`def:filler-set-read`). The
predicates `IsFiller` and `IsConsistent` define fillers relative to a filler set and consistent
filler sets (`Fillers.lean`, `def:filler-relative`, `def:consistent-filler-set`). For `i < k`, a
label `ε` and a `k`-cell `z`, the cell `cellFace _ hi ε z` is the face `s_i(z)` for the label
`Globe.Face.sigma` and `t_i(z)` for the label `Globe.Face.tau`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The matching of the representable pairs along `ζ^σ_T` (Step 1 of the blueprint proof of
`lem:persist-canonical`; the second kind of matching of `rem:pair-matching`). Let `(σ, γ) : E → E'`
be a morphism of presented extensions, `T` a table and `V` a sub-presheaf of `[T]` (the argument
`Q`). Let `π_T` and `π'_T` be the bijections from the indices of the representable complexes of `T`
over `E` and over `E'` onto the cells of `[T]`. Then `e = (π'_T)^{-1} ∘ π_T` is a matching of
`(D^T_E, indices(V))` with `(D^T_{E'}, indices(V))` along `ζ^σ_T`. -/
noncomputable def tableSubmodelMatching (σ : PresentedExt.Hom E E') (T : Table)
    (Q : SubPresheaf T.cellSet) :
    ComplexPair.Matching σ.map (tableSubmodelPair E.ext T Q) (tableSubmodelPair E'.ext T Q)
      (repCompare σ.map T) where
  idx a := tableRepIdx E'.ext T (tableRepCell E.ext T a)
  bijective := by
    constructor
    · intro a b hab
      have h : tableRepCell E.ext T a = tableRepCell E.ext T b :=
        Eq.trans (tableRepCell_idx (E := E'.ext) T (tableRepCell E.ext T a)).symm
          (Eq.trans (congrArg (tableRepCell E'.ext T) hab)
            (tableRepCell_idx (E := E'.ext) T (tableRepCell E.ext T b)))
      exact (tableRepCell_spec E.ext T).1 h
    · intro a'
      refine ⟨tableRepIdx E.ext T (tableRepCell E'.ext T a'), ?_⟩
      show tableRepIdx E'.ext T (tableRepCell E.ext T (tableRepIdx E.ext T (tableRepCell E'.ext T a')))
        = a'
      rw [tableRepCell_idx (E := E.ext) T (tableRepCell E'.ext T a')]
      exact tableRepIdx_cell (E := E'.ext) T a'
  cellOf_idx a := by
    -- Both sides are the generating cell of `π_T(a)` in `D^T_{E'}`: the left side by
    -- `cor:representable-complex-index` (3); the right side because it is the attached cell of `a`
    -- for the presentation `σ_!Q_T` of `D^T_{E'}` as a free model on `D^T_E`, by the computation in
    -- the proof of `lem:enlarge-representable` (a) and by `thm:free-complex` (a).
    refine Eq.trans (cellOf_tableRepIdx (E := E'.ext) T (tableRepCell E.ext T a).2) ?_
    refine Eq.trans (freeAlong_tableRep_cellOf σ.map T a).symm ?_
    exact RelComplex.freeAlong_cellOf _ σ.map (isFreeModel_emptyHom _) (isFreeModel_repCompare σ.map T) a
  sub_iff a := by
    show Q.mem _ (tableRepCell E.ext T a).2
      ↔ Q.mem _ (tableRepCell E'.ext T (tableRepIdx E'.ext T (tableRepCell E.ext T a))).2
    rw [tableRepCell_idx (E := E'.ext) T (tableRepCell E.ext T a)]

/-- For a morphism of models `f : Z' → Y'` of `E'` and a cell `x` of `σ^*Z'`, the cell `(σ^*f)(x)`
is `f` applied to `x` read in `Z'`, read back in `σ^*Y'` (`lem:cell-to-restrict-map` (1) and
`lem:cell-to-restrict-inv`). It is `restrictModelHom_app_eq` of `Persistence.lean` for `σ.map`. -/
theorem restrictModelHom_app_cell (σ : PresentedExt.Hom E E') {Z' Y' : Mod E'.ext}
    (f : (modelCat E'.ext).Hom Z' Y') {k : Nat} (x : (restrictModel σ.map Z').val.Cell k) :
    (restrictModelHom σ.map f).app _ x
      = Presheaf.cellToRestrict σ.map Y'.val (f.app _ (Presheaf.cellOfRestrict σ.map Z'.val x)) :=
  Eq.trans (congrArg ((restrictModelHom σ.map f).app _)
    (Presheaf.cellToRestrict_cellOfRestrict σ.map Z'.val x).symm)
    (Presheaf.cellToRestrict_map σ.map f _)

/-- A family of maps `f_k : A_k → B_k` commutes, up to heterogeneous equality, with the transport
of an element of `A_k` along an equation `k = k'`. It compares the components of two cylinder data,
which are transported along equations of dimensions (`rem:matching-restriction-encoding`). -/
theorem heq_app_cast {A B : Nat → Type} (f : (k : Nat) → A k → B k) {k k' : Nat} (hk : k = k')
    (h : A k = A k') (y : A k) : HEq (f k' (cast h y)) (f k y) := by
  subst hk
  exact heq_of_eq (congrArg (f k) (cast_eq h y))

/-- For a cylinder datum `d` for a marking `S` of `T` and a family of maps `f`, the images under `f`
of the middle cells of `d` at two equal cells `x = x'` of `[T]` are heterogeneously equal; the
cells carry their dimensions, so the two middle cells have types that are equal only through
`x = x'`. -/
theorem heq_mid_of_eq {E₀ : GlobularExtension} {O₀ : CompositionOps E₀} {T : Table} {S : T.Marking}
    {Y : Mod E₀} (d : MarkingCylDatum O₀ S Y) {B : Nat → Type} (f : (k : Nat) → Y.val.Cell (k + 1) → B k)
    {x x' : Σ n : Nat, T.Cells n} (h : x = x') (hm : S.IsMark x.2) (hm' : S.IsMark x'.2) :
    HEq (f x.1 (d.mid x.2 hm)) (f x'.1 (d.mid x'.2 hm')) := by
  subst h
  exact HEq.rfl

/-- The image of `δ_{J^E_S}` under the comparison is the restriction of `δ_{J^{E'}_S}` along the
matching of the representable pairs (Step 2 of the blueprint proof of `lem:persist-canonical`). Let
`(σ, γ) : E → E'` be a morphism of presented extensions, `O` and `O'` composition operations on `E`
and on `E'` with `σ_♯O = O'`, and `S` a marking of a table `T`. Then

  `ζ̄^σ_S_* δ_{J^E_S} = (ζ^σ_T)^* δ_{J^{E'}_S}`,

the restriction being along `tableSubmodelMatching σ T S.cells`. The bottoms and the tops agree by
`def:relative-cylinder-comparison`; the components at the index of a mark `v` are `ζ̄^σ_S(μ_v)` and
`μ'_v`, which that definition also identifies, but each is transported along an equation of
dimensions and they are compared by heterogeneous equality. -/
theorem pairDatum_map_relCylCompare (σ : PresentedExt.Hom E E') {O' : CompositionOps E'.ext}
    (hO : O.image σ.map = O') {T : Table} (S : T.Marking) :
    (relCyl O S).pairDatum.map (relCylCompare O σ.map hO S)
      = (relCyl O' S).pairDatum.restrictAlong (tableSubmodelMatching σ T S.cells) := by
  have hc := relCylCompare_carries O σ.map hO S
  refine PairCylDatum.ext hc.1 hc.2.1 (fun a ha => ?_)
  -- The component at an index `a ∉ indices(S)` with `π_T(a) = v` is `ζ̄^σ_S(μ_v)` on the left and `μ'_v`,
  -- read in `σ^*J^{E'}_S`, on the right; the chain of heterogeneous equalities removes the transports
  -- of dimension on both sides.
  have h₁ := heq_app_cast (A := fun k => (relCyl O S).cx.model.val.Cell (k + 1))
    (B := fun k => (restrictModel σ.map (relCyl O' S).cx.model).val.Cell (k + 1))
    (fun _ y => (relCylCompare O σ.map hO S).app _ y)
    (congrArg Sigma.fst ((tableRepCell_spec E.ext T).2.2 a).1).symm
    (congrArg (fun k => (relCyl O S).cx.model.val.Cell (k + 1))
      (congrArg Sigma.fst ((tableRepCell_spec E.ext T).2.2 a).1).symm)
    ((relCyl O S).datum.mid (tableRepCell E.ext T a).2 ha)
  have h₂ : (relCylCompare O σ.map hO S).app _ ((relCyl O S).datum.mid (tableRepCell E.ext T a).2 ha)
      = Presheaf.cellToRestrict σ.map (relCyl O' S).cx.model.val
          ((relCyl O' S).datum.mid (tableRepCell E.ext T a).2 ha) :=
    hc.2.2 _ ha
  have h₃ := heq_mid_of_eq (relCyl O' S).datum
    (B := fun k => (restrictModel σ.map (relCyl O' S).cx.model).val.Cell (k + 1))
    (fun _ y => Presheaf.cellToRestrict σ.map (relCyl O' S).cx.model.val y)
    (tableRepCell_idx (E := E'.ext) T (tableRepCell E.ext T a)).symm ha
    (fun h => ha ((((tableSubmodelMatching σ T S.cells).sub_iff a).mpr h)))
  have h₄ := heq_app_cast (A := fun k => (relCyl O' S).cx.model.val.Cell (k + 1))
    (B := fun k => (restrictModel σ.map (relCyl O' S).cx.model).val.Cell (k + 1))
    (fun _ y => Presheaf.cellToRestrict σ.map (relCyl O' S).cx.model.val y)
    (congrArg Sigma.fst ((tableRepCell_spec E'.ext T).2.2
      ((tableSubmodelMatching σ T S.cells).idx a)).1).symm
    (congrArg (fun k => (relCyl O' S).cx.model.val.Cell (k + 1))
      (congrArg Sigma.fst ((tableRepCell_spec E'.ext T).2.2
        ((tableSubmodelMatching σ T S.cells).idx a)).1).symm)
    ((relCyl O' S).datum.mid (tableRepCell E'.ext T ((tableSubmodelMatching σ T S.cells).idx a)).2
      (fun h => ha ((((tableSubmodelMatching σ T S.cells).sub_iff a).mpr h))))
  have h₅ := cast_heq (congrArg (fun s : Σ k : Nat, (tableRep E'.ext T).val.Cell k =>
      (restrictModel σ.map (relCyl O' S).cx.model).val.Cell (s.1 + 1))
      ((tableSubmodelMatching σ T S.cells).cellOf_idx a))
    (Presheaf.cellToRestrict σ.map (relCyl O' S).cx.model.val
      ((relCyl O' S).pairDatum.comp ((tableSubmodelMatching σ T S.cells).idx a)
        (fun h => ha ((((tableSubmodelMatching σ T S.cells).sub_iff a).mpr h)))))
  exact eq_of_heq (HEq.trans h₁ (HEq.trans (heq_of_eq h₂) (HEq.trans h₃ (HEq.trans h₄.symm h₅.symm))))

end HomotopyHypothesis.Globular.FillerSet
