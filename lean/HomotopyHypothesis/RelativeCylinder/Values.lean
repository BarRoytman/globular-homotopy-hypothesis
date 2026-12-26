import HomotopyHypothesis.RelativeCylinder.FillerSets
import HomotopyHypothesis.RelativeCylinder.PairDatum
import HomotopyHypothesis.PresentedComplexes.CellNormalForm
import HomotopyHypothesis.PresentedComplexes.Preimage
import HomotopyHypothesis.PresentedComplexes.Subterms

/-!
# The values of a cylinder datum for a pair

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations
on `E`, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to
`B` with base map `i : B → Z` and attached cells `z_a`, `Y` a model of `E` and `d = (f₀, f₁, x)` a
cylinder datum for `(Z, A)` in `Y`. This file defines the values `d̂(z)` of `d` relative to `Φ` and
the conjugates by the values (`value`, `conjByValues`; blueprint `def:pair-values`), the cylinder
data compatible relative to `Φ` with the lift `Cyl(u)` that compatibility makes available
(`IsCompatibleAtFaces`, `IsCompatible`, `cylMor`; `def:pair-compatible`), and the cylinder data
compatible at their attached cells (`IsCompatibleAtAttached`, `def:relative-compatible`). These
items are in the subsection "Values" of the section "Filler sets and the values of a cylinder
datum" (`sec:relcylinders-fillersets`). The three clauses of the values are proved as equations in
`ValuesUnfold.lean` (`lem:pair-values-unfold`).

The values form a partial family on the cells of `Z`. The value `d̂(z)` is undefined when `z` lies
in `Z_A`, in particular at every old cell `i(b)`, and `d̂(z_a) = x_a` for an index `a ∉ A`. At a
generated cell `X[u]` outside `Z_A`, with `X ∈ Gen_{T,n}`, `u : D^T → Z` and `S' = u^{-1}Z_A`, it
is defined exactly when `Φ` is defined at `(X, S')` and the values of `d` are compatible with `d`
at `u(e)` for every mark `e` of `S'`, and then `d̂(X[u]) = Cyl(u)(Φ(X, S'))`. By the normal form of
cells relative to the base, exactly one of the three clauses applies to each cell.

The formalization departs from the blueprint in the form of the recursion on the rank
(`rem:pair-values`). Definitions in this library are not given by well-founded recursion, so
`valueAux` recurses on a natural number `N` that bounds the rank: with the bound `0` nothing is
defined, and with the bound `N + 1` no value is defined on `Z_A` and one clause is applied at a
cell outside it (`valueStep`), reading the values computed with the bound `N`. The value at `z` is
the one computed with the bound `ρ(z) + 1`; that all bounds above `ρ(z)` give the same value is
proved in `ValuesUnfold.lean`. The normal form of a cell relative to the base is chosen by the axiom
of choice (`PresentedExt.relNfOf`, `def:relative-cell-normal-form`, in
`PresentedComplexes/RelRank.lean`), and the equation between the dimension of a cell and that of its
normal form is transported by `cast` inside `valueStep` only. The clause gives no value at an old
cell; it is never reached there, since old cells lie in `Z_A`. A value is an element of `Option`,
`none` where the value is undefined. In the conjugates by the values, the identity cell `1_{f₀(v)}`
stands in at a cell `v` at which no value is defined.

The main declarations are `value`, `conjByValues`, `IsCompatibleAtFaces`, `IsCompatible`,
`cylMor` and `IsCompatibleAtAttached`. The clause `valueStep` and the bounded recursion `valueAux`
belong to `def:pair-values`. The lemmas `ComplexPair.not_mem_of_eq`,
`ComplexPair.not_mem_range_of_not_mem` (a cell outside `Z_A` lies outside the base) and
`ComplexPair.not_factors_of_generated_not_mem` (a generated cell `X[u]` outside `Z_A` has `u` not
factoring through `i`), the unfolding equation `value_def` and the implication
`IsCompatible.isCompatibleAtAttached` (the last sentence of `def:relative-compatible`) have no
blueprint node of their own. The marking `u^{-1}Z_A` of a
generated cell `X[u]` outside `Z_A` (`PresentedExt.preimageMarking`, `def:preimage-marking`) is
defined in `PresentedComplexes/Preimage.lean`.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`, and `g.app _ y`
is the cell `g(y)`. The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion
(`def:completion`).

A presented extension `E` over `Θ` (`PresentedExt`, in `PresentedComplexes/Presented.lean`,
`def:presented-extension`) has an underlying globular extension `E.ext` and sets `Gen_{T,n}` of
generators (`E.Gen T n`). A generator `X ∈ Gen_{T,n}` has an output `φ_X`, an `(n+1)`-cell of the
representable `D^T` (`tableRep E.ext T`). For a morphism of models `u : D^T → Z`, the generated cell
`X[u] = u(φ_X)` (`E.generated X u`, `def:generated-cell`) has the members `u(e)`, written
`u.app _ ((tableGen E.ext T).app k e)`, for the `k`-cells `e` of `[T]`.

A pair `(Z, A)` over `E` relative to `B` (`ComplexPair E.ext B`, in
`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is a complex `Z` relative to `B` (`P.cx`), with
base map `i` (`P.cx.base`) and presentation `Q` (`P.cx.pres`), together with a closed set `A`
(`P.sub`) of indices of `Q`. The attached cell `z_a` with its dimension is `P.cx.pres.cellOf a`,
the subcomplex `Z_A` is `P.cx.pres.submodelOn P.sub` (`def:submodel-on`), which contains `i(B)`,
and `P.Mem z` says that the cell `z` lies in `Z_A`. The value map relative to the base
`PresentedExt.relNfMap` (in `PresentedComplexes/RelNormalForm.lean`,
`def:relative-normal-form-map`) sends a cell `b` of `B` to `i(b)`, an index `a` to `z_a` and a
quadruple `(T, n, X, u)`, with `u` not factoring through `i`, to `X[u]`; it is a bijection onto the
cells of `Z` (`thm:relative-normal-form` (a), `PresentedExt.relNfMap_bijective`). The rank `ρ`
relative to the base (`PresentedExt.relRank`, `def:relative-rank`) is a function from the cells of
`Z` to the natural numbers, chosen once, that vanishes exactly on the old cells and decreases from
an attached cell to its source and target and from a generated cell `X[u]`, `u` not factoring
through `i`, to its members, its source and its target.

A marking `S` of a table `T` (`Table.Marking`, in `Tables/Markings.lean`, `def:table-marking`) is
a sub-presheaf `S.cells` of `[T]` that misses some cell; its marks (`S.IsMark e`) are the cells
outside it. For `u : D^T → Z`, the preimage `u^{-1}Z_A` (`tablePreimage`, in
`PresentedComplexes/Preimage.lean`, `def:table-preimage`) is the sub-presheaf of `[T]` of the
cells `e` with `u(e)` in `Z_A`.

A filler set `Φ` on `E` for `O` (`FillerSet`, in `FillerSets.lean`, `def:filler-set`) assigns to
some marked generators `(X, S)`, with `X ∈ Gen_{T,n}`, an `(n+2)`-cell `Φ(X, S)` of the chosen
relative cylinder `J_S` (`relCyl O S`, in `MarkingCylinderExists.lean`,
`def:chosen-relative-cylinder`); `Φ.val X S` is `none` where `Φ` is undefined.

A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)` in `Y` (`PairCylDatum`, in `PairDatum.lean`,
`def:pair-cylinder-datum`) consists of two morphisms of models `f₀ = d.bot` and `f₁ = d.top` from
`Z` to `Y` with `f₀ ∘ i = f₁ ∘ i` and `f₀(z_a) = f₁(z_a)` for every `a ∈ A`, and of a `(k+1)`-cell
`x_a = d.comp a ha` of `Y` for every attached `k`-cell `z_a` with `a ∉ A`. A partial family `V`
assigns to some `k`-cells `y` of `Z` a `(k+1)`-cell `V(y)` of `Y`; in Lean it is a function with
values in `Option`. Its extension `Ṽ` of `V` by identity cells puts the identity cell `1_{f₀(y)}`
(`O.identity Y _`, `def:ops-identity-cells`) at the cells `y` where `V` is undefined. For a cell `y` of `Z` outside `Z_A`, the family `V` is
compatible with `d` at `y` (`PairCylDatum.IsCompatibleAt`, in `PairDatum.lean`,
`def:family-compatible-at`) if `V(y)` is defined and runs from the conjugate `(f₀(y))^{Ṽ}` of
`f₀(y)` along `y` by `Ṽ`, relative to the cells of `Z_A`, to `f₁(y)`. For a morphism of models
`u : D^{T'} → Z`, a marking `S'` of `T'` with the same cells as `u^{-1}Z_A`, and a partial family
`V` compatible with `d` at `u(e)` for every mark `e` of `S'`, `PairCylDatum.pullMor` is the lift
`Cyl(u) : J_{T',S'} → Y` of the datum `u^*d = (f₀ ∘ u, f₁ ∘ u, e ↦ V(u(e)))` pulled back along `u`
(`def:datum-pullback`).

The partial conjugate `y^{h,z}_{<j}` (`Model.conjugateUpTo`, in `ConjugateDefs.lean`,
`def:conjugate-along`) is formed here in the globular set `globCells Z` underlying `Z`
(`def:underlying-globular-set`), relative to the sub-presheaf `globSub Z_A` of the cells of
`Z_A`. For `i < k` and a label `ε ∈ {σ, τ}`, `cellFace Z hi ε z` (in
`Coherator/FacesAndElements.lean`, `def:iterated-face`) is the face `s_i(z)` or `t_i(z)` of a
`k`-cell `z`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- If two cells of `Z`, each given with its dimension, are equal and the second lies outside `Z_A`,
then so does the first. It carries non-membership across the equation between a cell and the image
of its normal form under the value map, whose two sides have dimensions that are equal but not
equal by definition. -/
theorem _root_.HomotopyHypothesis.Model.ComplexPair.not_mem_of_eq {E : GlobularExtension}
    {B : Mod E} (P : ComplexPair E B)
    {s t : Σ k : Nat, P.cx.model.val.Cell k} (h : s = t) (ht : ¬ P.Mem t.2) : ¬ P.Mem s.2 := by
  subst h
  exact ht

/-- A cell outside the subcomplex of a pair lies outside the base: for a pair `(Z, A)` relative to
`B` with base map `i : B → Z` and a cell `y` of `Z` outside `Z_A`, the cell `y` is not `i(b)` for any
cell `b` of `B`, since `Z_A` contains `i(B)` (`lem:submodel-on-generators` (2)). No node of its
own. -/
theorem _root_.HomotopyHypothesis.Model.ComplexPair.not_mem_range_of_not_mem
    {E : GlobularExtension} {B : Mod E} (P : ComplexPair E B) {k : Nat}
    {y : P.cx.model.val.Cell k} (hy : ¬ P.Mem y) : ¬ (SubPresheaf.range P.cx.base).mem _ y :=
  fun h => Exists.elim h (fun b hb => hy (Eq.subst (motive := fun t => P.Mem t) hb
    (P.cx.pres.base_mem_submodelOn P.sub b)))

/-- A generated cell outside the subcomplex has a morphism that does not factor through the base:
for a pair `(Z, A)` relative to `B` with base map `i : B → Z`, a generator `X ∈ Gen_{T,n}` and a
morphism of models `u : D^T → Z` such that `X[u]` lies outside `Z_A`, the morphism `u` does not
factor through `i`. If `u = i ∘ v`, then `X[u] = i(X[v])` (`lem:generated-cell-natural` (a)) lies in
`Z_A`, which contains `i(B)`. No node of its own. -/
theorem _root_.HomotopyHypothesis.Model.ComplexPair.not_factors_of_generated_not_mem
    {E : PresentedExt Θ} {B : Mod E.ext} (P : ComplexPair E.ext B) {T : Table} {n : Nat}
    (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model)
    (hout : ¬ P.Mem (E.generated W u)) : ¬ FactorsThrough P.cx.base u := by
  intro h
  refine Exists.elim h (fun v hv => hout ?_)
  subst hv
  rw [← E.app_generated W P.cx.base v]
  exact P.cx.pres.base_mem_submodelOn P.sub _

namespace FillerSet

variable {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### Values -/

open Classical in
/-- One clause of the recursion of `def:pair-values` (1). Given a partial family `V`, which stands
for the values at the cells of smaller rank, a `k`-cell `z` of `Z` outside `Z_A` and a normal form
`c` of `z` relative to the base: if `c` is a cell `b` of `B`, there is no result (this case does not
occur, since `i(b)` lies in `Z_A`); if `c` is an index `a ∉ A`, the result is the component `x_a`;
if `c` is an index of `A`, there is no result (this case does not occur, since `z_a` then lies in
`Z_A`); if `c` is a quadruple `(T, n, X, u)`, with `u` not factoring through `i`, the result is
`Cyl(u)(Φ(X, S'))`, with `S' = u^{-1}Z_A` and `Cyl(u)` formed with `V`, when `Φ` is defined at
`(X, S')` and `V` is compatible with `d` at `u(e)` for every mark `e` of `S'`, and there is no
result otherwise. The equation `hc` between the dimension of `c` and `k` is transported by
`cast`. -/
noncomputable def valueStep (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))) {k : Nat}
    (z : P.cx.model.val.Cell k) (hz : ¬ P.Mem z) :
    (c : Sum (Σ k : Nat, B.val.Cell k) (Sum P.cx.pres.Idx (E.RelGenIdx P.cx.base))) →
      E.relNfMap P.cx.pres c = ⟨k, z⟩ → Option (Y.val.Cell (k + 1))
  | Sum.inl _, _ => none
  | Sum.inr (Sum.inl a), hc =>
    if ha : P.sub a then none
    else some (cast (congrArg (fun s : Σ k : Nat, P.cx.model.val.Cell k => Y.val.Cell (s.1 + 1)) hc)
      (d.comp a ha))
  | Sum.inr (Sum.inr ⟨T, n, W, u⟩), hc =>
    (Φ.val W (E.preimageMarking hΘ P W u.val
      (P.not_mem_of_eq (s := ⟨n + 1, E.generated W u.val⟩) hc hz))).bind fun x =>
      if hV : ∀ {k' : Nat} (e : T.Cells k')
          (he : (E.preimageMarking hΘ P W u.val
            (P.not_mem_of_eq (s := ⟨n + 1, E.generated W u.val⟩) hc hz)).IsMark e),
          d.IsCompatibleAt O V (u.val.app _ ((tableGen E.ext T).app k' e)) he then
        some (cast (congrArg (fun s : Σ k : Nat, P.cx.model.val.Cell k => Y.val.Cell (s.1 + 1)) hc)
          ((d.pullMor O u.val _ (fun _ _ => Iff.rfl) V hV).app _ x))
      else none

open Classical in
/-- The values of `d` computed with the bound `N` on the rank (`rem:pair-values`). With the bound
`0` no value is defined. With the bound `N + 1` no value is defined at a cell of `Z_A`, and at a
cell outside `Z_A` the clause `valueStep` is applied to its normal form relative to the base
(`relNfOf`, `def:relative-cell-normal-form`), with the values computed with the bound `N` in place
of `V`. Written with the recursor `Nat.rec`, so that its value names the clause and the normal
form. -/
noncomputable def valueAux (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (N : Nat) :
    {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1)) :=
  Nat.rec (motive := fun _ => {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1)))
    (fun _ => none)
    (fun _ V {k} z =>
      if hz : P.Mem z then none
      else valueStep hΘ Φ d (fun z' => V z') z hz (E.relNfOf hΘ P.cx.pres ⟨k, z⟩)
        (E.relNfMap_relNfOf hΘ P.cx.pres ⟨k, z⟩))
    N

/-- **The values of a cylinder datum** (`def:pair-values` (1)). Let `Θ` be a globular completion,
`E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a filler set on `E` for
`O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B` with base map `i : B → Z` and
attached cells `z_a`, `Y` a model of `E` and `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`.
The values of `d` relative to `Φ` form the partial family `z ↦ d̂(z)` defined by recursion on the
rank `ρ(z)` relative to the base, reading `z` through its normal form relative to the base:
1. if `z` lies in `Z_A`, then `d̂(z)` is undefined (in particular at every old cell `i(b)`);
2. if `z = z_a` with `a ∉ A`, then `d̂(z_a) = x_a`;
3. if `z = X[u]` lies outside `Z_A`, with `X ∈ Gen_{T,n}` and `u : D^T → Z` not factoring through
   `i`, and `S' = u^{-1}Z_A`, then `d̂(X[u])` is defined exactly when `Φ` is defined at `(X, S')` and the values of `d` are
   compatible with `d` at `u(e)` for every mark `e` of `S'`, and in that case
   `d̂(X[u]) = Cyl(u)(Φ(X, S'))`, where `Cyl(u) : J_{T,S'} → Y` is the lift of the datum pulled back
   along `u` with the values of `d`.

For a `k`-cell `z`, the result is `some` of the `(k+1)`-cell `d̂(z)` of `Y` where the value is
defined and `none` elsewhere. It is the value computed by `valueAux` with the bound `ρ(z) + 1`. -/
noncomputable def value (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    (z : P.cx.model.val.Cell k) : Option (Y.val.Cell (k + 1)) :=
  valueAux hΘ Φ d (E.relRank hΘ P.cx.pres ⟨k, z⟩ + 1) z

/-- The value at `z` is the one computed with the bound `ρ(z) + 1`; stated for rewriting. -/
theorem value_def (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    (z : P.cx.model.val.Cell k) :
    value hΘ Φ d z = valueAux hΘ Φ d (E.relRank hΘ P.cx.pres ⟨k, z⟩ + 1) z := rfl

/-- **The conjugate by the values** (`def:pair-values` (2)). Let `Θ`, `E`, `O`, `Φ`, `(Z, A)`, `Y`
and `d = (f₀, f₁, x)` be as in `value`, let `k ≤ b`, `z` a `k`-cell of `Z`, `y` a `b`-cell of `Y` and
`j ≤ k`. This is the partial conjugate `y^{d̂,z}_{<j}` of `y` along `z` by the values below `j`
(`def:conjugate-along`), formed relative to the cells of `Z_A`. Here `d̂` is the extension by
identity cells of the values: it assigns to a cell `v` of `Z` outside `Z_A` the value `d̂(v)` where
it is defined and the identity cell `1_{f₀(v)}` otherwise. -/
noncomputable def conjByValues (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k b : Nat} (hkb : k ≤ b)
    (z : P.cx.model.val.Cell k) (y : Y.val.Cell b) (j : Nat) (hj : j ≤ k) : Y.val.Cell b :=
  Model.conjugateUpTo O (globCells P.cx.model.val) (globSub (P.cx.pres.submodelOn P.sub)) Y hkb z y
    (fun _ _ v _ => (value hΘ Φ d v).getD (O.identity Y (d.bot.app _ v))) j hj

/-! ### Compatible data -/

/-- **Compatibility at a cell and its faces** (`def:pair-compatible` (1)). Let `Θ`, `E`, `O`, `Φ`,
`(Z, A)`, `Y` and `d` be as in `value`, and let `z` be a `k`-cell of `Z`. The datum `d` is compatible
at `z` and its faces relative to `Φ` if the values of `d` are compatible with `d` at `z` when `z`
lies outside `Z_A`, and at every proper face of `z` that lies outside `Z_A`
(`def:family-compatible-at`). The proper faces of `z` are the cells `s_i(z)` and `t_i(z)` for
`i < k`, written `cellFace _ hi ε z` for the label `ε`. -/
def IsCompatibleAtFaces (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    (z : P.cx.model.val.Cell k) : Prop :=
  (∀ hz : ¬ P.Mem z, d.IsCompatibleAt O (value hΘ Φ d) z hz) ∧
    ∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (hy : ¬ P.Mem (cellFace P.cx.model.val hi ε z)),
      d.IsCompatibleAt O (value hΘ Φ d) _ hy

/-- **Compatible cylinder data** (`def:pair-compatible` (2)). Let `Θ`, `E`, `O`, `Φ`, `(Z, A)`, `Y`
and `d` be as in `value`. The datum `d` is compatible relative to `Φ` if it is compatible at `z_a`
and its faces for every index `a ∉ A`. -/
def IsCompatible (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) : Prop :=
  ∀ a : P.cx.pres.Idx, ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2

/-- **The lift along a morphism out of a representable** (`def:pair-compatible` (3)). Let `Θ`, `E`,
`O`, `Φ`, `(Z, A)`, `Y` and `d` be as in `value`. Let `T'` be a table, `u : D^{T'} → Z` a morphism of
models and `S'` a marking of `T'` such that, for every cell `e` of `[T']`, `e ∈ S'` if and only if
`u(e)` lies in `Z_A`, and suppose that `d` is compatible at `u(e)` and its faces for every mark `e`
of `S'`. Then `Cyl(u) : J_{T',S'} → Y` is the lift of the datum pulled back along `u` with the
values of `d` (`def:datum-pullback`). The hypothesis `hS'` compares `S'` with the preimage
`u^{-1}Z_A` cell by cell (`rem:datum-pullback`). The definition reads only the compatibility at the
cells `u(e)` themselves. A proper face of `u(e)` outside `Z_A` is `u(e')` for a proper face `e'` of
`e` that is a mark, so the compatibility at the faces is also part of the compatibility at the
marks. -/
noncomputable def cylMor (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e))) :
    (modelCat E.ext).Hom (relCyl O S').cx.model Y :=
  d.pullMor O u S' hS' (value hΘ Φ d) (fun e he => (hc e he).1 _)

/-- **Data compatible at their attached cells** (`def:relative-compatible`). Let `Θ`, `E`, `O`,
`Φ`, `(Z, A)`, `Y` and `d` be as in `value`. The datum `d` is compatible at its attached cells
(relative to `Φ`) if, for every index `a` whose attached cell `z_a` lies outside `Z_A` (the proof
`ha`), the values of `d` are compatible with `d` at `z_a` (`def:family-compatible-at`). Over a
cellular `E` these are the indices `a ∉ A` (`cor:cell-in-submodel-on`). Unlike `IsCompatible`, the
definition asks nothing at the proper faces of the attached cells. -/
def IsCompatibleAtAttached (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) : Prop :=
  ∀ (a : P.cx.pres.Idx) (ha : ¬ P.Mem (P.cx.pres.cellOf a).2),
    d.IsCompatibleAt O (value hΘ Φ d) (P.cx.pres.cellOf a).2 ha

/-- A compatible datum is compatible at its attached cells (the last sentence of
`def:relative-compatible`; no node of its own). Let `Θ`, `E`, `O`, `Φ`, `(Z, A)`, `Y` and `d` be as
in `value`. If `d` is compatible relative to `Φ`, it is compatible at its attached cells relative
to `Φ`: an attached cell `z_a` outside `Z_A` has `a ∉ A`, since `z_a ∈ Z_A` for `a ∈ A`. -/
theorem IsCompatible.isCompatibleAtAttached {hΘ : IsCompletion Θ} {Φ : FillerSet E O}
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} {d : PairCylDatum P Y}
    (hd : IsCompatible hΘ Φ d) : IsCompatibleAtAttached hΘ Φ d :=
  fun a ha => (hd a (fun hs => ha (P.cx.pres.cellOf_mem_submodelOn hs))).1 ha

end FillerSet

end HomotopyHypothesis.Globular
