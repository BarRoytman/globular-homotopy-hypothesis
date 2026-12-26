import HomotopyHypothesis.AraCoherator.Images
import HomotopyHypothesis.AraCoherator.GeneratedOps

/-!
# Composites of image operations, and images of generated operations

Let `σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E` and `Y` a
model of `E'`. This file proves that the composites, reversals and identity cells computed with
the image `σ_♯O` in `Y` are those computed with `O` in the restriction `σ^*Y`, read back in `Y`
(blueprint `lem:ops-image-composites` and `lem:ops-image-reversal`). It also proves that if `σ`
carries the fillers of an admissible contraction `χ` of `E` to those of an admissible contraction
`χ'` of `E'`, then `σ_♯O(χ) = O(χ')` (`lem:ops-image-contraction`). The three labels belong to the
section "Operations along a morphism of globular extensions" (`sec:aracoherators-images`).

The proofs follow the blueprint, with three differences. First, on paper a cell `c` of `Y` is also
the cell `c̄` of `σ^*Y`; in Lean the two are elements of different types, related by
`Presheaf.cellToRestrict` and its inverse `Presheaf.cellOfRestrict`, so the statements read the
cells of `Y` in `σ^*Y` and the result back in `Y` (`rem:ops-image-composites-encoding`). The
composites of the formalization are defined for every two cells, so the condition on faces in `Y`
is a hypothesis of `CompositionOps.image_whiskerL` and `CompositionOps.image_whiskerR`, and the
same condition in `σ^*Y` is `Model.composable_cellToRestrict` (`lem:composable-restrict`), stated
for cells of arbitrary dimensions `p` and `q`.
Second, the steps of the blueprint proofs that compare morphisms of models out of a representable
are lemmas of their own: `Model.restrict_globeMap` is Step 1 of the proof of
`lem:ops-image-reversal`, `Model.restrictModelHom_pairMap` is Step 3 of the proof of
`lem:ops-image-composites`, `Model.restrictModelHom_globeMap` is Step 3 of the proof of
`lem:ops-image-reversal`, and `restrict_repCompareCell_point` is the claim from which that proof
derives both parts of the lemma. Third, a pair to which an admissible contraction assigns a filler
carries the proof that it is admissible, so the proof of `lem:ops-image-contraction` uses the
congruence `AdmissibleContraction.cell_congr`; its two inductions on `b` are the theorems
`AdmissibleContraction.image_whiskerStepL` and `AdmissibleContraction.image_whiskerStepR`.

The main declarations are `CompositionOps.image_whiskerL`, `CompositionOps.image_whiskerR`,
`CompositionOps.image_reversal`, `CompositionOps.image_identity` and
`AdmissibleContraction.image_compositionOps`.

## Background

For a morphism of globular extensions `σ : E → E'`, the restriction of a model `Y` of `E'` is the
model `σ^*Y` of `E` (`restrictModel σ Y`, `def:restrict-model`), and a morphism of models
`u : Y → W` restricts to `σ^*u : σ^*Y → σ^*W` (`restrictModelHom σ u`); both are defined in
`Restriction/Restrict.lean`. An `n`-cell `c` of `Y` is read as the `n`-cell `c̄` of `σ^*Y` by
`Presheaf.cellToRestrict σ Y.val`, and an `n`-cell of `σ^*Y` is read back as an `n`-cell of `Y` by
`Presheaf.cellOfRestrict σ Y.val` (`Globular/RestrictCell.lean`, `def:cell-to-restrict`); the two
readings are mutually inverse.

The comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}` of a table `T` (`repCompare σ T`,
`def:representable-comparison`) sends each main disk of `D^T_E` to the main disk of `D^T_{E'}` at
the same position, read in the restriction. The image `σ(z)` of a cell `z` of `D^T_E`
(`repCompareCell σ T z`, in `PresentedComplexes/RepCellImage.lean`, `def:repcell-image`) is `ζ^σ_T(z)`
read back as a cell of `D^T_{E'}`. The image `σ_♯O` of composition operations `O` on `E`
(`CompositionOps.image O σ`, in `AraCoherator/Images.lean`, `def:ops-image`) has as its
operations the images `σ(w)` of the operations `w` of `O`.

For an `n`-cell `x` of a model `Y` of `E`, the morphism of models `⟨x⟩ : D^{⟨n⟩}_E → Y` named by
`x` (`globeMap Y x`, `def:family-morphism`) sends the main disk of `D^{⟨n⟩}_E` to `x`. For cells
`u ∈ Y_p` and `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`, the morphism
`⟨u, v⟩ : D^{T^{p,q}_j}_E → Y` named by `u` and `v` (`pairMap`, `def:pair-morphism`) sends the legs
`ℓ₀` and `ℓ₁` to `u` and `v`, and the element `⟨u, v⟩` of `Y(D_p ⨿_j D_q)` (`pairElt`,
`def:pair-element`) has the components `u` and `v`. For `a < b`, the face `ε_{a,b}^* x` of label
`ε` in dimension `a` of a `b`-cell `x` of a presheaf `X` is `cellFace X h ε x`, with `h : a < b`
(`Coherator/FacesAndElements.lean`); for a `(j+1)`-cell `m`, `Y.val.src m` and `Y.val.tgt m` are the
source `s m = σ_{j,j+1}^* m` and the target `t m = τ_{j,j+1}^* m`.

The composites `m ∗_j x` and `x ∗_j m`, the reversal `m⁻¹` and the identity cell `1_y` computed with
composition operations `O` on `E` in a model `Y` of `E` (`CompositionOps.whiskerL`,
`CompositionOps.whiskerR`, `CompositionOps.reversal`, `CompositionOps.identity`;
`def:ops-composites`, `def:ops-identity-cells`) are the restrictions of `⟨m, x⟩`, `⟨x, m⟩`, `m` and
`y` along the operations `w^L_{j,b}`, `w^R_{j,b}`, `r_j` and `e_j` of `O`. An admissible
contraction `χ` of `E` (`AdmissibleContraction`, `def:admissible-contraction`) assigns to every
table `U`, every natural number `n` and every admissible pair `(y, y')` of `n`-cells of `D^U_E`
(the cells are parallel and `dim U ≤ n + 1`) a filler `χ_U(y, y')`. The composition operations
`O(χ)` that `χ` generates (`AdmissibleContraction.compositionOps`, `def:ops-of-contraction`) are
values of `χ`: the whiskering
operations at the pairs of a recursion on `b`, carried out by `AdmissibleContraction.whiskerStepL`
and `AdmissibleContraction.whiskerStepR`, the reversal operation `r_j` at the pair
`(ι(τ_{j,j+1}), ι(σ_{j,j+1}))`, and the identity operation `e_j` at the pair formed by the identity
of `ι(D_j)` twice.
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Model

variable {E E' : GlobularExtension}

/-- Step 1 of the proof of blueprint `lem:ops-image-reversal`: for an `n`-cell `x` of a model `Y`
of `E` and a `k`-cell `w` of `E` at `ι(D_n)`, that is, a `k`-cell of `D^{⟨n⟩}_E`, the restriction
`w^* x` is the value `⟨x⟩(w)` of the morphism named by `x`. -/
theorem restrict_globeMap (Y : Mod E) {n k : Nat} (x : Y.val.Cell n) (w : E.Cell k (E.incl.obj n)) :
    Y.val.restrict w x = (globeMap Y x).app _ w := by
  -- The main disk of `D^{⟨n⟩}_E` is the identity of `ι(D_n)` (`lem:chosen-cocone-point`), so the
  -- morphism named by the element `x` sends it to `x` and is `⟨x⟩` (`lem:family-morphism-point` (b)).
  have hd : Y.val.restrict (tableDisk E (Table.point n) ⟨0, Nat.zero_lt_succ 0⟩) x = x := by
    show Y.val.restrict (E.incl.map (Globe.category.id n)) x = x
    rw [E.incl.map_id n]
    exact Y.val.restrict_id _ x
  have h : (yonedaElt (X := Y.val) x : (modelCat E).Hom (tableRep E (Table.point n)) Y)
      = globeMap Y x := by
    refine Eq.trans (eq_globeMap (yonedaElt (X := Y.val) x)) ?_
    exact congrArg (globeMap Y) hd
  exact PresheafHom.congr_app h _ w

/-- **Composability in the restriction** (blueprint `lem:composable-restrict`). Let `σ : E → E'` be
a morphism of globular extensions, `Y` a model of `E'`, `p`, `j`, `q` natural numbers with `j < p`
and `j < q`, and `u ∈ Y_p`, `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`. Then
`σ_{j,p}^* ū = τ_{j,q}^* v̄` in `σ^*Y`. The proof is `lem:cell-to-restrict-globe` on both sides;
`lem:ops-image-composites` uses the instances `(p, q) = (j + 1, b)` and `(p, q) = (b, j + 1)`. -/
theorem composable_cellToRestrict (σ : GlobularFunctor E E') (Y : Mod E') {p j q : Nat} (hp : j < p)
    (hq : j < q) {u : Y.val.Cell p} {v : Y.val.Cell q}
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    cellFace (restrictModel σ Y).val hp Globe.Face.sigma (Presheaf.cellToRestrict σ Y.val u)
      = cellFace (restrictModel σ Y).val hq Globe.Face.tau (Presheaf.cellToRestrict σ Y.val v) :=
  Eq.trans (Presheaf.cellToRestrict_restrict_incl σ Y.val _ u)
    (Eq.trans (congrArg (Presheaf.cellToRestrict σ Y.val) hc)
      (Presheaf.cellToRestrict_restrict_incl σ Y.val _ v).symm)

/-- Step 3 of the proof of blueprint `lem:ops-image-composites`: for cells `u ∈ Y_p` and `v ∈ Y_q`
of a model `Y` of `E'` with `σ_{j,p}^* u = τ_{j,q}^* v`, and `T = T^{p,q}_j`, the morphisms of
models `σ^*⟨u, v⟩ ∘ ζ^σ_T` and `⟨ū, v̄⟩` from `D^T_E` to `σ^*Y` are equal. -/
theorem restrictModelHom_pairMap (σ : GlobularFunctor E E') (Y : Mod E') {p j q : Nat}
    (hp : j < p) (hq : j < q) (u : Y.val.Cell p) (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    (modelCat E).comp (restrictModelHom σ (pairMap Y hp hq u v hc)) (repCompare σ (Table.pair p j q hp hq))
      = pairMap (restrictModel σ Y) hp hq (Presheaf.cellToRestrict σ Y.val u)
          (Presheaf.cellToRestrict σ Y.val v) (composable_cellToRestrict σ Y hp hq hc) := by
  -- Compare the two morphisms at the legs (`thm:table-representable-families` (c)): `ζ^σ_T` sends
  -- each leg of `D^T_E` to the leg of `D^T_{E'}` read in the restriction, which `σ^*⟨u, v⟩`
  -- sends to `ū` or `v̄` (`lem:cell-to-restrict-map`).
  refine pairHom_ext _ _ ?_ ?_
  · show (restrictModelHom σ (pairMap Y hp hq u v hc)).app _
        ((repCompare σ _).app _ (tableDisk E (Table.pair p j q hp hq) ⟨0, Nat.zero_lt_succ 1⟩)) = _
    rw [repCompare_disk]
    exact Eq.trans (Eq.trans (Presheaf.cellToRestrict_map σ (pairMap Y hp hq u v hc) _)
      (congrArg (Presheaf.cellToRestrict σ Y.val) (pairMap_leg0 Y hp hq u v hc)))
      (pairMap_leg0 (restrictModel σ Y) hp hq _ _ (composable_cellToRestrict σ Y hp hq hc)).symm
  · show (restrictModelHom σ (pairMap Y hp hq u v hc)).app _
        ((repCompare σ _).app _ (tableDisk E (Table.pair p j q hp hq) ⟨1, Nat.lt_succ_self 1⟩)) = _
    rw [repCompare_disk]
    exact Eq.trans (Eq.trans (Presheaf.cellToRestrict_map σ (pairMap Y hp hq u v hc) _)
      (congrArg (Presheaf.cellToRestrict σ Y.val) (pairMap_leg1 Y hp hq u v hc)))
      (pairMap_leg1 (restrictModel σ Y) hp hq _ _ (composable_cellToRestrict σ Y hp hq hc)).symm

/-- Step 3 of the proof of blueprint `lem:ops-image-reversal`: for an `n`-cell `x` of a model `Y`
of `E'`, the morphisms of models `σ^*⟨x⟩ ∘ ζ^σ_{⟨n⟩}` and `⟨x̄⟩` from `D^{⟨n⟩}_E` to `σ^*Y` are
equal. -/
theorem restrictModelHom_globeMap (σ : GlobularFunctor E E') (Y : Mod E') {n : Nat}
    (x : Y.val.Cell n) :
    (modelCat E).comp (restrictModelHom σ (globeMap Y x)) (repCompare σ (Table.point n))
      = globeMap (restrictModel σ Y) (Presheaf.cellToRestrict σ Y.val x) := by
  -- A morphism out of `D^{⟨n⟩}_E` is the morphism named by its value at the main disk
  -- (`lem:family-morphism-point` (b)); here that value is `x̄`.
  refine Eq.trans (eq_globeMap _) (congrArg (globeMap (restrictModel σ Y)) ?_)
  show (restrictModelHom σ (globeMap Y x)).app _
      ((repCompare σ _).app _ (tableDisk E (Table.point n) ⟨0, Nat.zero_lt_succ 0⟩)) = _
  rw [repCompare_disk]
  exact Eq.trans (Presheaf.cellToRestrict_map σ (globeMap Y x) _)
    (congrArg (Presheaf.cellToRestrict σ Y.val) (globeMap_disk Y x))

end Model

namespace Globular

variable {E E' : GlobularExtension}

/-! ### Composites of image operations -/

/-- **Composites of image operations**, part (a) (blueprint `lem:ops-image-composites`). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E`, `Y` a model
of `E'`, `j < b` natural numbers, and `m ∈ Y_{j+1}`, `x ∈ Y_b` with `s m = τ_{j,b}^* x`. Then the
composite `m ∗_j x` computed with `σ_♯O` in `Y` is the composite `m̄ ∗_j x̄` computed with `O` in
`σ^*Y`, read back as a cell of `Y`. The composites of the formalization are defined for every two
cells, so the condition on faces in `Y` is the hypothesis `hc`; the same condition for `m̄` and `x̄`
follows from it by `Model.composable_cellToRestrict`. -/
theorem CompositionOps.image_whiskerL (O : CompositionOps E) (σ : GlobularFunctor E E') (Y : Mod E')
    {j b : Nat} (h : j < b) (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    (O.image σ).whiskerL Y h m x
      = Presheaf.cellOfRestrict σ Y.val (O.whiskerL (restrictModel σ Y) h
          (Presheaf.cellToRestrict σ Y.val m) (Presheaf.cellToRestrict σ Y.val x)) := by
  -- Step 1: the condition on faces in `σ^*Y`.
  have hc' := composable_cellToRestrict σ Y (Nat.lt_succ_self j) h hc
  -- Step 2: with `w = w^L_{j,b}` of `O` and `T = T^{j+1,b}_j`,
  -- `m ∗_j x = σ(w)^*⟨m, x⟩ = ⟨m, x⟩(σ(w))`, which is `(σ^*⟨m, x⟩ ∘ ζ^σ_T)(w)` read in `Y`.
  have h1 := (O.image σ).whiskerL_of_comp Y h m x hc
  have h2 := restrict_pairElt Y (Nat.lt_succ_self j) h m x hc ((O.image σ).whiskerOpL j b h)
  have h3 := Presheaf.cellOfRestrict_map σ (pairMap Y (Nat.lt_succ_self j) h m x hc)
    ((repCompare σ (Table.pair (j + 1) j b (Nat.lt_succ_self j) h)).app _ (O.whiskerOpL j b h))
  -- Steps 3 and 4: `σ^*⟨m, x⟩ ∘ ζ^σ_T = ⟨m̄, x̄⟩`, and `⟨m̄, x̄⟩(w) = w^*⟨m̄, x̄⟩ = m̄ ∗_j x̄`.
  have h4 := PresheafHom.congr_app (restrictModelHom_pairMap σ Y (Nat.lt_succ_self j) h m x hc) _
    (O.whiskerOpL j b h)
  have h5 := restrict_pairElt (restrictModel σ Y) (Nat.lt_succ_self j) h _ _ hc' (O.whiskerOpL j b h)
  have h6 := O.whiskerL_of_comp (restrictModel σ Y) h _ _ hc'
  refine Eq.trans h1 (Eq.trans h2 (Eq.trans h3 ?_))
  refine congrArg (Presheaf.cellOfRestrict σ Y.val) ?_
  exact Eq.trans h4 (Eq.trans h5.symm h6.symm)

/-- **Composites of image operations**, part (b) (blueprint `lem:ops-image-composites`). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E`, `Y` a model
of `E'`, `j < b` natural numbers, and `x ∈ Y_b`, `m ∈ Y_{j+1}` with `σ_{j,b}^* x = t m`. Then the
composite `x ∗_j m` computed with `σ_♯O` in `Y` is the composite `x̄ ∗_j m̄` computed with `O` in
`σ^*Y`, read back as a cell of `Y`. As in part (a), the condition on faces in `Y` is the
hypothesis `hc`. -/
theorem CompositionOps.image_whiskerR (O : CompositionOps E) (σ : GlobularFunctor E E') (Y : Mod E')
    {j b : Nat} (h : j < b) (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m) :
    (O.image σ).whiskerR Y h x m
      = Presheaf.cellOfRestrict σ Y.val (O.whiskerR (restrictModel σ Y) h
          (Presheaf.cellToRestrict σ Y.val x) (Presheaf.cellToRestrict σ Y.val m)) := by
  -- The four steps of `image_whiskerL`, with the element `⟨x, m⟩` and `w = w^R_{j,b}` of `O`.
  have hc' := composable_cellToRestrict σ Y h (Nat.lt_succ_self j) hc
  have h1 := (O.image σ).whiskerR_of_comp Y h x m hc
  have h2 := restrict_pairElt Y h (Nat.lt_succ_self j) x m hc ((O.image σ).whiskerOpR j b h)
  have h3 := Presheaf.cellOfRestrict_map σ (pairMap Y h (Nat.lt_succ_self j) x m hc)
    ((repCompare σ (Table.pair b j (j + 1) h (Nat.lt_succ_self j))).app _ (O.whiskerOpR j b h))
  have h4 := PresheafHom.congr_app (restrictModelHom_pairMap σ Y h (Nat.lt_succ_self j) x m hc) _
    (O.whiskerOpR j b h)
  have h5 := restrict_pairElt (restrictModel σ Y) h (Nat.lt_succ_self j) _ _ hc' (O.whiskerOpR j b h)
  have h6 := O.whiskerR_of_comp (restrictModel σ Y) h _ _ hc'
  refine Eq.trans h1 (Eq.trans h2 (Eq.trans h3 ?_))
  refine congrArg (Presheaf.cellOfRestrict σ Y.val) ?_
  exact Eq.trans h4 (Eq.trans h5.symm h6.symm)

/-- The claim in the proof of blueprint `lem:ops-image-reversal`, of which both parts of that lemma
are instances: for a `k`-cell `w` of `E` at `ι(D_n)` and an `n`-cell `x` of a model `Y` of `E'`,
the restriction `σ(w)^* x` is `w^* x̄` read back as a cell of `Y`. -/
theorem restrict_repCompareCell_point (σ : GlobularFunctor E E') (Y : Mod E') {n k : Nat}
    (w : E.Cell k (E.incl.obj n)) (x : Y.val.Cell n) :
    Y.val.restrict (repCompareCell σ (Table.point n) w) x
      = Presheaf.cellOfRestrict σ Y.val
          ((restrictModel σ Y).val.restrict w (Presheaf.cellToRestrict σ Y.val x)) := by
  -- Steps 1 and 2: `σ(w)^* x = ⟨x⟩(σ(w))`, which is `(σ^*⟨x⟩ ∘ ζ^σ_{⟨n⟩})(w)` read in `Y`.
  have h1 := restrict_globeMap Y x (repCompareCell σ (Table.point n) w)
  have h2 := Presheaf.cellOfRestrict_map σ (globeMap Y x) ((repCompare σ (Table.point n)).app _ w)
  -- Steps 3 and 4: `σ^*⟨x⟩ ∘ ζ^σ_{⟨n⟩} = ⟨x̄⟩`, and `⟨x̄⟩(w) = w^* x̄` by Step 1 in `σ^*Y`.
  have h3 := PresheafHom.congr_app (restrictModelHom_globeMap σ Y x) _ w
  have h4 := restrict_globeMap (restrictModel σ Y) (Presheaf.cellToRestrict σ Y.val x) w
  refine Eq.trans h1 (Eq.trans h2 ?_)
  exact congrArg (Presheaf.cellOfRestrict σ Y.val) (Eq.trans h3 h4.symm)

/-- **Reversals of image operations** (blueprint `lem:ops-image-reversal` (a)). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E`, `Y` a model
of `E'`, `j` a natural number and `m ∈ Y_{j+1}`. Then the reversal `m⁻¹` computed with `σ_♯O` in
`Y` is the reversal `m̄⁻¹` computed with `O` in `σ^*Y`, read back as a cell of `Y`. -/
theorem CompositionOps.image_reversal (O : CompositionOps E) (σ : GlobularFunctor E E') (Y : Mod E')
    {j : Nat} (m : Y.val.Cell (j + 1)) :
    (O.image σ).reversal Y m
      = Presheaf.cellOfRestrict σ Y.val (O.reversal (restrictModel σ Y) (Presheaf.cellToRestrict σ Y.val m)) :=
  restrict_repCompareCell_point σ Y (O.reversalOp j) m

/-- **Identity cells of image operations** (blueprint `lem:ops-image-reversal` (b)). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E`, `Y` a model
of `E'`, `j` a natural number and `y ∈ Y_j`. Then the identity cell `1_y` computed with `σ_♯O` in
`Y` is the identity cell `1_ȳ` computed with `O` in `σ^*Y`, read back as a cell of `Y`. -/
theorem CompositionOps.image_identity (O : CompositionOps E) (σ : GlobularFunctor E E') (Y : Mod E')
    {j : Nat} (y : Y.val.Cell j) :
    (O.image σ).identity Y y
      = Presheaf.cellOfRestrict σ Y.val (O.identity (restrictModel σ Y) (Presheaf.cellToRestrict σ Y.val y)) :=
  restrict_repCompareCell_point σ Y (O.identityOp j) y

/-! ### Images of generated operations -/

/-- The induction for the left whiskering operations in the proof of blueprint
`lem:ops-image-contraction`: under the hypothesis `hχ` of `image_compositionOps`, for every `b > j`
the image under `σ` of the operation `w^L_{j,b}` of `O(χ)` is the operation `w^L_{j,b}` of `O(χ')`.
The induction on `b` follows the recursion `AdmissibleContraction.whiskerStepL`. -/
theorem AdmissibleContraction.image_whiskerStepL (σ : GlobularFunctor E E')
    (χ : AdmissibleContraction E) (χ' : AdmissibleContraction E')
    (hχ : ∀ (U : Table) (m : Nat) (y y' : (tableRep E U).val.Cell m)
      (h : IsAdmissiblePair E U y y'),
      repCompareCell σ U (χ U m y y' h).cell
        = (χ' U m (repCompareCell σ U y) (repCompareCell σ U y') (h.repCompareCell σ)).cell)
    (j : Nat) : ∀ (b : Nat) (h : j < b),
      repCompareCell σ (Table.pair (j + 1) j b (Nat.lt_succ_self j) h) (χ.whiskerStepL j b h).val
        = (χ'.whiskerStepL j b h).val
  | 0, h => absurd h (Nat.not_lt_zero j)
  | b + 1, h => by
    cases Classical.em (j < b) with
    | inl hb =>
      -- Case `j < b`: the operation fills `(ext₁(σ) ∘ w^L_{j,b}, ext₁(τ) ∘ w^L_{j,b})`. By `hχ`
      -- its image fills the image pair under `χ'`, and that pair is the one of `O(χ')` by
      -- `lem:repcell-image-extend` (b) and the induction hypothesis.
      show repCompareCell σ _ (χ.whiskerStepL j (b + 1) (Nat.lt_succ_of_lt hb)).val
        = (χ'.whiskerStepL j (b + 1) (Nat.lt_succ_of_lt hb)).val
      rw [χ.whiskerStepL_succ_of_lt j b hb, χ'.whiskerStepL_succ_of_lt j b hb]
      refine Eq.trans (hχ _ b _ _ _) (χ'.cell_congr _ b ?_ ?_ _ _)
      · refine Eq.trans (repCompareCell_pairExt1 σ (j + 1) j b _ hb Globe.Face.sigma _) ?_
        exact congrArg (fun t => E'.cat.comp (pairExt1 E' (j + 1) j b _ hb Globe.Face.sigma) t)
          (AdmissibleContraction.image_whiskerStepL σ χ χ' hχ j b hb)
      · refine Eq.trans (repCompareCell_pairExt1 σ (j + 1) j b _ hb Globe.Face.tau _) ?_
        exact congrArg (fun t => E'.cat.comp (pairExt1 E' (j + 1) j b _ hb Globe.Face.tau) t)
          (AdmissibleContraction.image_whiskerStepL σ χ χ' hχ j b hb)
    | inr hb =>
      -- Case `b = j`: the operation fills `(ℓ₁ ∘ ι(σ_{j,j+1}), ℓ₀ ∘ ι(τ_{j,j+1}))`, a pair that `σ`
      -- sends to the same pair over `E'` (`lem:repcell-image-disks` (a)).
      rw [χ.whiskerStepL_succ_of_not_lt j b h hb, χ'.whiskerStepL_succ_of_not_lt j b h hb]
      exact Eq.trans (hχ _ b _ _ _) (χ'.cell_congr _ b
        (repCompareCell_tableDisk_comp σ _ ⟨1, Nat.lt_succ_self 1⟩ _)
        (repCompareCell_tableDisk_comp σ _ ⟨0, Nat.zero_lt_succ 1⟩ _) _ _)

/-- The induction for the right whiskering operations in the proof of blueprint
`lem:ops-image-contraction`, the analogue of `image_whiskerStepL` with the extensions `ext₀(ε)` in
place of `ext₁(ε)`: under the hypothesis `hχ`, for every `b > j` the image under `σ` of the
operation `w^R_{j,b}` of `O(χ)` is the operation `w^R_{j,b}` of `O(χ')`. -/
theorem AdmissibleContraction.image_whiskerStepR (σ : GlobularFunctor E E')
    (χ : AdmissibleContraction E) (χ' : AdmissibleContraction E')
    (hχ : ∀ (U : Table) (m : Nat) (y y' : (tableRep E U).val.Cell m)
      (h : IsAdmissiblePair E U y y'),
      repCompareCell σ U (χ U m y y' h).cell
        = (χ' U m (repCompareCell σ U y) (repCompareCell σ U y') (h.repCompareCell σ)).cell)
    (j : Nat) : ∀ (b : Nat) (h : j < b),
      repCompareCell σ (Table.pair b j (j + 1) h (Nat.lt_succ_self j)) (χ.whiskerStepR j b h).val
        = (χ'.whiskerStepR j b h).val
  | 0, h => absurd h (Nat.not_lt_zero j)
  | b + 1, h => by
    cases Classical.em (j < b) with
    | inl hb =>
      show repCompareCell σ _ (χ.whiskerStepR j (b + 1) (Nat.lt_succ_of_lt hb)).val
        = (χ'.whiskerStepR j (b + 1) (Nat.lt_succ_of_lt hb)).val
      rw [χ.whiskerStepR_succ_of_lt j b hb, χ'.whiskerStepR_succ_of_lt j b hb]
      refine Eq.trans (hχ _ b _ _ _) (χ'.cell_congr _ b ?_ ?_ _ _)
      · refine Eq.trans (repCompareCell_pairExt0 σ b j (j + 1) hb _ Globe.Face.sigma _) ?_
        exact congrArg (fun t => E'.cat.comp (pairExt0 E' b j (j + 1) hb _ Globe.Face.sigma) t)
          (AdmissibleContraction.image_whiskerStepR σ χ χ' hχ j b hb)
      · refine Eq.trans (repCompareCell_pairExt0 σ b j (j + 1) hb _ Globe.Face.tau _) ?_
        exact congrArg (fun t => E'.cat.comp (pairExt0 E' b j (j + 1) hb _ Globe.Face.tau) t)
          (AdmissibleContraction.image_whiskerStepR σ χ χ' hχ j b hb)
    | inr hb =>
      rw [χ.whiskerStepR_succ_of_not_lt j b h hb, χ'.whiskerStepR_succ_of_not_lt j b h hb]
      exact Eq.trans (hχ _ b _ _ _) (χ'.cell_congr _ b
        (repCompareCell_tableDisk_comp σ _ ⟨1, Nat.lt_succ_self 1⟩ _)
        (repCompareCell_tableDisk_comp σ _ ⟨0, Nat.zero_lt_succ 1⟩ _) _ _)

/-- **Images of the operations generated by an admissible contraction** (blueprint
`lem:ops-image-contraction`). Let `σ : E → E'` be a morphism of globular extensions, `χ` an
admissible contraction of `E` and `χ'` an admissible contraction of `E'`. Suppose that
`σ(χ_U(y, y')) = χ'_U(σ(y), σ(y'))` for every table `U`, every natural number `m` and every
admissible pair `(y, y')` of `m`-cells of `D^U_E`. Then `σ_♯O(χ) = O(χ')`. In the hypothesis `hχ`
the pair `(σ(y), σ(y'))` is passed to `χ'` with the proof `IsAdmissiblePair.repCompareCell` that it
is admissible (`lem:repcell-image-faces` (b)). -/
theorem AdmissibleContraction.image_compositionOps (σ : GlobularFunctor E E')
    (χ : AdmissibleContraction E) (χ' : AdmissibleContraction E')
    (hχ : ∀ (U : Table) (m : Nat) (y y' : (tableRep E U).val.Cell m)
      (h : IsAdmissiblePair E U y y'),
      repCompareCell σ U (χ U m y y' h).cell
        = (χ' U m (repCompareCell σ U y) (repCompareCell σ U y') (h.repCompareCell σ)).cell) :
    χ.compositionOps.image σ = χ'.compositionOps :=
  -- Compare the operations one family at a time (`lem:composition-ops-ext`); the whiskering
  -- operations are the two inductions.
  CompositionOps.ext (fun j b h => AdmissibleContraction.image_whiskerStepL σ χ χ' hχ j b h)
    (fun j b h => AdmissibleContraction.image_whiskerStepR σ χ χ' hχ j b h)
    -- Reversal operations: `σ` sends the pair `(ι(τ_{j,j+1}), ι(σ_{j,j+1}))` to the same pair
    -- over `E'`, and identity operations: `σ` fixes the identity of `ι(D_j)`
    -- (`lem:repcell-image-disks` (b)).
    (fun j => Eq.trans (hχ _ j _ _ _) (χ'.cell_congr _ j
      (repCompareCell_incl_map σ (Globe.face j (j + 1) (Nat.lt_succ_self j) Globe.Face.tau))
      (repCompareCell_incl_map σ (Globe.face j (j + 1) (Nat.lt_succ_self j) Globe.Face.sigma))
      _ _))
    (fun j => Eq.trans (hχ _ j _ _ _) (χ'.cell_congr _ j (repCompareCell_catId σ j)
      (repCompareCell_catId σ j) _ _))

end Globular

end HomotopyHypothesis
