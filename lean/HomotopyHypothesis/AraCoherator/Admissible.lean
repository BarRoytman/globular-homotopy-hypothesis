import HomotopyHypothesis.PresentedComplexes.Subterms
import HomotopyHypothesis.Globular.TableLabels
import HomotopyHypothesis.PresentedComplexes.RepCellImage

/-!
# Admissible pairs, the dimension property and Ara coherators

This file formalizes the subsection "Admissible pairs, the dimension property and Ara
coherators" of the blueprint section `sec:aracoherators-construction`: admissible pairs and the set
of admissible pairs of a globular extension (`def:admissible-pair`: `IsAdmissiblePair`,
`AdmissiblePair`), globular extensions with admissible fillers (`def:has-admissible-fillers`:
`HasAdmissibleFillers`), the dimension property of a set of generators
(`def:generator-dimension-property`), its transport along a morphism of presented extensions
(`lem:dimension-property-image`), Ara coherators (`def:ara-coherator`:
`PresentedExt.IsAraCoherator`), and the bound on the dimensions of subterms of a cell over a set
with the dimension property (`lem:subterms-low-dimension`).

A pair `(y, y')` of `m`-cells of the representable `D^U_E` of a table `U` is admissible when `y` and
`y'` are parallel and `dim U ≤ m + 1`. An admissible pair of `E` is a quadruple `(U, m, y, y')`
formed by a table, a number and an admissible pair of `m`-cells of `D^U_E`. The globular extension
`E` has admissible fillers when every admissible pair of every representable `D^U_E` has a filler.
An Ara coherator over `Θ` is a presented extension over `Θ` whose generators all have the dimension
property and whose globular extension has admissible fillers. The image of an admissible pair under
a morphism of globular extensions is admissible (`IsAdmissiblePair.repCompareCell`, from
`lem:repcell-image-faces` (b)). The proof of `lem:subterms-low-dimension` runs by induction on the
subterm relation, as in the blueprint, and needs no globular completion.

## Background

The *dimension* `dim T` of a table `T` of width `k` with long labels `a_0, …, a_k` is the largest
long label, `dim T = max {a_i : i ≤ k}` (`Table.dim`, in `Globular/TableLabels.lean`,
`def:table-dim`). The representable `D^U_E` of a table `U` (`tableRep E U`,
`def:table-representable`) is the representable model on the vertex `|U|_E` of the chosen cocone
of `U`, so its `m`-cells are the `m`-cells of `E` at `|U|_E`; two of them are
parallel (`Parallel`, `def:parallel-pair`) when `m = 0` or when they have the same source and the
same target, and a filler of a parallel pair (`Filler`, `def:filler`) is an `(m+1)`-cell with that
source and that target. For a morphism of globular extensions `σ`, `repCompareCell σ U z` is the
image `σ(z)` of a cell `z` of `D^U_E` (`def:repcell-image`, in `PresentedComplexes/RepCellImage.lean`).

A presented extension `E` over `Θ` (`PresentedExt Θ`, in `PresentedComplexes/Presented.lean`,
`def:presented-extension`) is a globular extension with a base `λ : Θ → E`, sets `Gen_{T,n}` of
generators of arity table `T` and dimension `n`, and for each generator `X` an output `φ_X`, an
`(n+1)`-cell of `D^T_E`, such that the outputs present `λ`. A morphism of presented extensions
`(σ, γ) : E → E'` (`PresentedExt.Hom`, in `PresentedComplexes/PresentedHom.lean`,
`def:presented-hom`) is a morphism `σ` of globular extensions compatible with the bases together
with injective maps `γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` compatible with the outputs; in Lean the
whole morphism is one variable, and `γ` is its field `gen`.

For a model `Y` of `E`, the subterm relation on the cells of `Y` (`PresentedExt.IsSubterm`, in
`PresentedComplexes/Subterms.lean`, `def:subterm` (1)) is the least relation in which every cell is
a subterm of itself and, whenever a generated cell `X[f]` is a subterm of `x`, every member `f(e)`
of `X[f]` is a subterm of `x`. A cell `x` is over a set `H` of generators (`PresentedExt.IsOver`,
`def:subterm` (3)) if `X ∈ H` for every generator `X` and morphism of models `f : D^T → Y` such that
`X[f]` is a subterm of `x`. A set `H` of generators is encoded as a family of predicates `H T n` on
the sets `Gen_{T,n}`, with `H T n X` meaning `X ∈ H` (`rem:subterm-encoding`); the set of all
generators is the family of predicates that are constantly true.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-! ### Admissible pairs -/

/-- **Admissible pairs** (blueprint `def:admissible-pair` (1)). Let `E` be a globular
extension, `U` a table and `m ≥ 0`. A pair `(y, y')` of `m`-cells of the representable `D^U_E` is
admissible if `y` and `y'` are parallel and `dim U ≤ m + 1`. -/
def IsAdmissiblePair (E : GlobularExtension) (U : Table) {m : Nat}
    (y y' : (tableRep E U).val.Cell m) : Prop :=
  Parallel E m y y' ∧ U.dim ≤ m + 1

/-- Unfolding equation of `IsAdmissiblePair`, for rewriting. -/
theorem isAdmissiblePair_def (E : GlobularExtension) (U : Table) {m : Nat}
    (y y' : (tableRep E U).val.Cell m) :
    IsAdmissiblePair E U y y' ↔ Parallel E m y y' ∧ U.dim ≤ m + 1 := Iff.rfl

/-- **Images of admissible pairs are admissible.** Let `σ : E → E'` be a morphism of globular
extensions, `U` a table, `m ≥ 0` and `(y, y')` an admissible pair of `m`-cells of `D^U_E`. Then
`(σ(y), σ(y'))` is an admissible pair of `m`-cells of `D^U_{E'}`: the images are parallel by
`lem:repcell-image-faces` (b), and the table is the same. -/
theorem IsAdmissiblePair.repCompareCell {E E' : GlobularExtension} (σ : GlobularFunctor E E')
    {U : Table} {m : Nat} {y y' : (tableRep E U).val.Cell m} (h : IsAdmissiblePair E U y y') :
    IsAdmissiblePair E' U (Model.repCompareCell σ U y) (Model.repCompareCell σ U y') :=
  ⟨parallel_repCompareCell σ U h.1, h.2⟩

/-- **The admissible pairs of a globular extension** (blueprint `def:admissible-pair` (2)).
For a globular extension `E`, an admissible pair of `E` is a quadruple `(U, m, y, y')` of a table
`U`, a number `m ≥ 0` and an admissible pair `(y, y')` of `m`-cells of `D^U_E`. The type
`AdmissiblePair E` is the set `Adm(E)` of the admissible pairs of `E`. -/
structure AdmissiblePair (E : GlobularExtension) : Type where
  /-- The table `U`. -/
  table : Table
  /-- The dimension `m` of the two cells. -/
  dim : Nat
  /-- The first cell `y`. -/
  src : (tableRep E table).val.Cell dim
  /-- The second cell `y'`. -/
  tgt : (tableRep E table).val.Cell dim
  /-- The pair `(y, y')` is admissible. -/
  admissible : IsAdmissiblePair E table src tgt

/-! ### Admissible fillers -/

/-- **Admissible fillers** (blueprint `def:has-admissible-fillers`). A globular extension `E`
has admissible fillers if every admissible pair `(y, y')` of `m`-cells of every representable
`D^U_E` has a filler, an `(m+1)`-cell of `D^U_E` with source `y` and target `y'`. -/
def HasAdmissibleFillers (E : GlobularExtension) : Prop :=
  ∀ (U : Table) (m : Nat) (y y' : (tableRep E U).val.Cell m) (h : IsAdmissiblePair E U y y'),
    Nonempty (Filler E ⟨m, (chosenCocone E U).pt, y, y', h.1⟩)

/-- Unfolding equation of `HasAdmissibleFillers`, for rewriting. -/
theorem hasAdmissibleFillers_def (E : GlobularExtension) :
    HasAdmissibleFillers E ↔ ∀ (U : Table) (m : Nat) (y y' : (tableRep E U).val.Cell m)
      (h : IsAdmissiblePair E U y y'), Nonempty (Filler E ⟨m, (chosenCocone E U).pt, y, y', h.1⟩) :=
  Iff.rfl

/-! ### The dimension property -/

/-- **The dimension property** (blueprint `def:generator-dimension-property`). Let `E` be a
presented extension over `Θ` and `H` a set of generators of `E`. The set `H` has the dimension
property if `dim T ≤ n + 1` for every table `T`, every `n ≥ 0` and every `X ∈ H` of arity table `T`
and dimension `n`. -/
def PresentedExt.HasDimensionProperty (E : PresentedExt Θ)
    (H : (T : Table) → (n : Nat) → E.Gen T n → Prop) : Prop :=
  ∀ (T : Table) (n : Nat) (X : E.Gen T n), H T n X → T.dim ≤ n + 1

/-- Unfolding equation of `PresentedExt.HasDimensionProperty`, for rewriting. -/
theorem PresentedExt.hasDimensionProperty_def (E : PresentedExt Θ)
    (H : (T : Table) → (n : Nat) → E.Gen T n → Prop) :
    E.HasDimensionProperty H ↔ ∀ (T : Table) (n : Nat) (X : E.Gen T n), H T n X → T.dim ≤ n + 1 :=
  Iff.rfl

/-- **Images of sets with the dimension property** (blueprint `lem:dimension-property-image`). Let
`E` and `E'` be presented extensions over `Θ`, `(σ, γ) : E → E'` a morphism of presented extensions
and `H` a set of generators of `E` with the dimension property. Then the set
`γ(H)_{T,n} = {γ(X) : X ∈ H_{T,n}}` of generators of `E'` has the dimension property. In Lean the
morphism is the single variable `σ`, its map of generators `γ` is `σ.gen`, and `γ(H)` is the
predicate that holds at `X'` when `X' = γ(X)` for some `X ∈ H`. -/
theorem PresentedExt.HasDimensionProperty.image {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') {H : (T : Table) → (n : Nat) → E.Gen T n → Prop}
    (hH : E.HasDimensionProperty H) :
    E'.HasDimensionProperty (fun T n X' => ∃ X : E.Gen T n, H T n X ∧ σ.gen X = X') :=
  fun T n _ hX' => Exists.elim hX' (fun X hX => hH T n X hX.left)

/-! ### Ara coherators -/

/-- **Ara coherators** (blueprint `def:ara-coherator`). Let `Θ` be a globular extension. An
Ara coherator over `Θ` is a presented extension `𝒜` over `Θ` such that (i) the set of all
generators of `𝒜` has the dimension property, that is, `dim T ≤ n + 1` for every generator of
arity table `T` and dimension `n`; and (ii) the globular extension of `𝒜` has admissible
fillers. -/
def PresentedExt.IsAraCoherator (𝓐 : PresentedExt Θ) : Prop :=
  𝓐.HasDimensionProperty (fun _ _ _ => True) ∧ HasAdmissibleFillers 𝓐.ext

/-- Unfolding equation of `PresentedExt.IsAraCoherator`, for rewriting. -/
theorem PresentedExt.isAraCoherator_def (𝓐 : PresentedExt Θ) :
    𝓐.IsAraCoherator ↔ 𝓐.HasDimensionProperty (fun _ _ _ => True) ∧ HasAdmissibleFillers 𝓐.ext :=
  Iff.rfl

/-! ### Subterms of low dimension -/

/-- **Subterms of cells over generators with the dimension property** (blueprint
`lem:subterms-low-dimension`). Let `Θ` be a globular extension, `E` a presented extension over `Θ`,
`H` a set of generators of `E` with the dimension property and `Y` a model of `E`. Let `k ≥ 0` and
let `x` be a `k`-cell of `Y` over `H`. Then every subterm of `x` has dimension at most `k`. A cell
of `Y` of unspecified dimension is a pair `⟨k, c⟩` of a number `k` and a `k`-cell `c`, so `x.1` and
`y.1` are the dimensions of `x` and `y`. -/
theorem PresentedExt.dim_le_of_isSubterm (E : PresentedExt Θ)
    {H : (T : Table) → (n : Nat) → E.Gen T n → Prop} (hH : E.HasDimensionProperty H)
    {Y : Mod E.ext} {x y : Σ k : Nat, Y.val.Cell k} (hx : E.IsOver H x) (h : E.IsSubterm y x) :
    y.1 ≤ x.1 := by
  -- Induction on the subterm relation `def:subterm` (1).
  induction h with
  -- Rule (i): the subterm is `x` itself.
  | refl => exact Nat.le_refl _
  -- Rule (ii): the subterm is a member `f(e)` of a generated cell `X[f]` that is a subterm of
  -- `x`. The pair `(X, f)` is an occurrence of `x`, so `X ∈ H`; then `lem:table-cell-dim`, the
  -- dimension property of `H` and the induction hypothesis give `k' ≤ dim T ≤ n + 1 ≤ k`.
  | member X f h' e ih =>
    have hX : H _ _ X := hx _ _ X f h'
    exact Nat.le_trans (Table.le_dim_of_cell _ e) (Nat.le_trans (hH _ _ X hX) (ih hx))

end HomotopyHypothesis.Globular
