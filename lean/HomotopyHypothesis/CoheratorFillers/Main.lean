import HomotopyHypothesis.CoheratorFillers.Functor

/-!
# Relative cylinders over Ara coherators

This is the front file of the chapter "Relative cylinders over Ara coherators" (blueprint
chapter `ch:coheratorfillers`). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property and `χ` an admissible contraction of `𝒜`, with the
composition operations `𝒪^id` of `𝒜` along its identity. By `lem:admissible-contraction-exists`,
such pairs `(𝒜, χ)` are exactly the Ara coherators over `Θ` (`def:ara-coherator`) together with a
choice of fillers for their admissible pairs. The chapter compares the marked generators of `𝒜` by
their keys, forms for every filler set `Φ` on `𝒜` and every marked generator `(X, S)` the filler
`F_Φ(X, S)` of `𝒜` through the vertical cell, which is the value of `χ` at the vertical pair when
that pair is admissible, and defines by recursion on keys the filler set `Φ^𝒜`, whose value at
`(X, S)` is the filler of `𝒜` relative to the values of `Φ^𝒜` at the marked generators of smaller
key. It proves that `Φ^𝒜` is defined at every marked generator and consistent. With the results of
the chapter "Relative cylinders" it deduces that every pair over `𝒜`, relative to any model, has a
cylinder relative to `Φ^𝒜`, and that the chosen relative cylinders over `𝒜` carry a relative cylinder
functor. Together these results are Theorem A. Through `Functor.lean` the file imports the whole
chapter.

The file restates ten declarations of the chapter: induction on keys (`lem:coherator-key-induction`
(b)); the vertical cell at an admissible vertical pair (`lem:vertical-cell-admissible`); the filler
property of the filler of `𝒜` (`prop:coherator-filler`); the recursion equation of `Φ^𝒜` and its
uniqueness (`lem:coherator-filler-set-recursion` (b) and (c)); that `Φ^𝒜` is defined at every
marked generator and is consistent (`thm:coherator-filler-set` (a) and (c)); the cylinder of a pair
over `𝒜` (`def:coherator-pair-cylinder`); and the two parts of
`thm:coherator-relative-cylinder-functor`, namely the compatibility at every cell of cylinder data
that are compatible at their attached cells (part (a)) and the relative cylinder functor (`def:coherator-relative-cylinder-functor`,
part (b)). Each restatement lies in the namespace `HomotopyHypothesis.CoheratorFillers` and is
proved by its working form, the declaration with the same last name component in the namespace
`HomotopyHypothesis.Globular.AraCoherator`. For instance `CoheratorFillers.eq_coheratorFillerSet`
is proved by `Globular.AraCoherator.eq_coheratorFillerSet`. Each restatement has the same
hypotheses and the same conclusion as its working form.

A cylinder of a pair and a relative cylinder functor are data. They are therefore the definitions
`coheratorPairCyl` and `coheratorRelCylFunctor` (`rem:coherator-relative-cylinder-functor-formal`),
and the existence of a cylinder is not stated separately as a proposition. The formula for the
morphisms `Cyl(w)` of the functor, and the compatibility of the datum of `J_S` under which they are
formed, are recorded in that remark and are not restated here.

The sections of the chapter are formalized in the following files. "The order on marked
generators" (`sec:coheratorfillers-order`) is Key.lean. "Low cells and occurrences in a relative
cylinder" (`sec:coheratorfillers-lowcells`) is LowCells.lean (`lem:low-cells`) and Occurrences.lean
(`lem:occurrence-precedes`); Occurrences.lean also defines the operations `𝒪^id`
(`def:coherator-ops`). The section on the vertical cell and the filler of `𝒜`
(`sec:coheratorfillers-vertical`) is VerticalCell.lean. "The filler uses only values at smaller
keys" (`sec:coheratorfillers-earlier`) is FillerHypotheses.lean and FillerEarlier.lean. The section
on the filler set of `𝒜` (`sec:coheratorfillers-fillerset`) is Recursion.lean and FillerSet.lean. The
section on the relative cylinder functor (`sec:coheratorfillers-functor`) is Functor.lean.

The principal definitions of the chapter lie in the namespace `HomotopyHypothesis.Globular`: the
key `Table.Marking.key` of a marking in a dimension and the comparison of keys
`Table.Marking.KeyLt`; the operations `AraCoherator.coheratorOps`; the vertical cell
`AraCoherator.verticalCell` and the filler of `𝒜` `AraCoherator.coheratorFiller`; the restriction
`FillerSet.restrictBefore` to the marked generators of smaller key, the filler sets below a pair
`AraCoherator.fillersBelow` and the filler set `AraCoherator.coheratorFillerSet`; and the cylinders
of pairs `AraCoherator.coheratorPairCyl` and the relative cylinder functor
`AraCoherator.coheratorRelCylFunctor`.

## Background

The following notions of other files appear in the statements below.

A globular completion (`IsCompletion Θ`, in Globular/Completion.lean, `def:completion`) is a
globular extension `Θ` with a morphism of globular extensions to every globular extension and
exactly one two-cell between any two such morphisms; the argument `hΘ` is the proof that `Θ` is
one. A presented extension `𝒜` over `Θ` (`PresentedExt Θ`, in PresentedComplexes/Presented.lean,
`def:presented-extension`) is a globular extension `𝓐.ext` with sets `Gen^𝒜_{T,n}` of generators of
arity table `T` and dimension `n` (`𝓐.Gen T n`), where every generator `X ∈ Gen^𝒜_{T,n}` has an
output `φ_X`, an `(n+1)`-cell of the representable `D^T`. A marked generator `(X, S)` consists of a
generator `X ∈ Gen^𝒜_{T,n}` and a marking `S` of `T`. The argument
`hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)` says that the set of all generators of `𝒜` has
the dimension property: `dim T ≤ n + 1` for every generator of arity table `T` and dimension `n`
(AraCoherator/Admissible.lean, `def:generator-dimension-property`). A pair `(y, y')` of `m`-cells of
`D^U` is admissible (`IsAdmissiblePair 𝓐.ext U y y'`, same file, `def:admissible-pair`) if `y` and
`y'` are parallel and `dim U ≤ m + 1`. An admissible contraction `χ` of `𝒜`
(`AdmissibleContraction 𝓐.ext`, AraCoherator/AdmissibleContraction.lean,
`def:admissible-contraction`) assigns to every admissible pair `(y, y')` of `m`-cells of every `D^U`
a filler `χ_U(y, y')`, an `(m+1)`-cell of `D^U` from `y` to `y'`. The operations `𝒪^id`
(`coheratorOps χ`, in Occurrences.lean, `def:coherator-ops`) are the composition operations of `𝒜`
along its identity; they equal the operations generated by `χ` (`lem:extension-ops-functorial`
(a)).

For a marking `S` of a table and a natural number `n`, the key of `S` in dimension `n` (`S.key n`,
in Key.lean, `def:marked-key` (1)) is the pair `key_n(S) = (n + 1, (n + 1) - ℓ(S))`, where `ℓ(S)` is the
least mark dimension of `S` and the difference is `0` when `ℓ(S) > n + 1`; pairs are compared
lexicographically. A marked generator `(X, S)` with `X ∈ Gen^𝒜_{T,n}` has the key
`key(X, S) = key_n(S)` (`rem:marked-key-coherator`). The proposition `S'.KeyLt n' S n` says that `key_{n'}(S') < key_n(S)`, that
is, that a marked generator `(X', S')` with `X'` of dimension `n'` has a smaller key than `(X, S)`.

For a marking `S` of a table `T`, the chosen relative cylinder `J_S = J_{T,S}` (`relCyl O S`, in
RelativeCylinder/MarkingCylinderExists.lean, `def:chosen-relative-cylinder`) is one relative
cylinder of `S` over `𝒜` and `𝒪^id`, picked by the axiom of choice. Its datum `(β, θ, μ)` consists
of morphisms of models `β, θ : D^T → J_S`, the bottom and the top, and of a middle cell `μ_v` at
every mark `v` of `S`. The submodel of `D^T` generated by `S` is written `⟨⟨S⟩⟩`.

A filler set `Φ` on `𝒜` for `𝒪^id` (`FillerSet`, in RelativeCylinder/FillerSets.lean,
`def:filler-set`) assigns to every marked generator `(X, S)`, with `X ∈ Gen^𝒜_{T,n}`, either nothing
or an `(n+2)`-cell `Φ(X, S)` of `J_S`. In Lean the value is the optional cell `Φ.val X S`, and the
statement that `Φ` is defined at `(X, S)` reads `(Φ.val X S).isSome`; `Φ.IsTotal` says that `Φ` is
defined at every marked generator (`FillerSet.IsTotal`, same file,
`def:filler-set-defined-everywhere`). An `(n+2)`-cell `x` of `J_S`
is a filler of `(X, S)` relative to `Φ` (`FillerSet.IsFiller`, in RelativeCylinder/Fillers.lean,
`def:filler-relative`) if, for every `i ≤ n`, the datum of `J_S` is compatible relative to `Φ` at
each of the cells `s_i(φ_X)` and `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its faces, and if
`x : ξ_S(φ_X) ⇒ θ(φ_X)`, where `ξ_S(φ_X)` is the canonical conjugate of `β(φ_X)`. The filler set
`Φ` is consistent (`FillerSet.IsConsistent`, same file, `def:consistent-filler-set`) if each of its
values `Φ(X, S)` is a filler of `(X, S)` relative to `Φ`.

The vertical table `U_S` of `S` is `S.verticalTable` (VerticalTable/Table.lean,
`def:vertical-table`), and the vertical pair `(y, y')` of `(X, S)` relative to `Φ`
(`FillerSet.verticalPair`, VerticalTable/VerticalPair.lean, `def:vertical-pair`) is a pair of
`(n+1)`-cells of `D^{U_S}`; it is formed here for `E = 𝒜` and the identity of `𝒜`. For a filler set
`Φ` on `𝒜`, the vertical cell `w_Φ(X, S)` (`verticalCell hΘ hA χ Φ X S`, in VerticalCell.lean,
`def:coherator-filler` (1)) is `χ_{U_S}(y, y')` when `(y, y')` is admissible and the identity cell
`1_y` otherwise, and the filler of `𝒜` `F_Φ(X, S)` (`coheratorFiller hΘ hA χ Φ X S`, same file,
`def:coherator-filler` (2)) is the filler of `(X, S)` through `w_Φ(X, S)` (`def:filler-through`).
The restriction `Φ_{<(X,S)}` (`Φ.restrictBefore S n`, in Recursion.lean, `def:filler-set-before`)
is the restriction of `Φ` to the marked generators of smaller key than `(X, S)`; it depends on
`X` only through its dimension `n`. The filler set `Φ^𝒜` (`coheratorFillerSet hΘ hA χ`, in
Recursion.lean, `def:coherator-filler-set`) is defined at every marked generator, and its value
at `(X, S)` is `F_Ψ(X, S)`, where `Ψ` is the filler set below the key `key(X, S)`
(`def:fillers-below`), which holds the values of `Φ^𝒜` at the marked generators of smaller key (`lem:coherator-filler-set-recursion` (a)).

A pair `(Z, A)` over `𝒜` relative to a model `B` (`ComplexPair 𝓐.ext B`, in
PresentedComplexes/Pairs.lean, `def:complex-pair`) is a complex `Z` relative to `B` (the field `cx`,
with model `P.cx.model` and base map `i_Z : B → Z`) together with a closed set `A` of indices of its
presentation (the field `sub`); its subcomplex is the submodel `Z_A` on `A`, which contains
`i_Z(B)`. A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)` in a model `Y` (`PairCylDatum P Y`, in
RelativeCylinder/PairDatum.lean, `def:pair-cylinder-datum`) consists of morphisms of models
`f₀, f₁ : Z → Y` that agree on `i_Z(B)` and on the attached cells `z_a` with `a ∈ A`, and of a
component `x_a`, a cell of `Y` of dimension one more than `z_a`, for every index `a ∉ A`. The datum
`d` is compatible relative to `Φ` at a cell `z` of `Z` and its faces
(`FillerSet.IsCompatibleAtFaces hΘ Φ d z`, in RelativeCylinder/Values.lean, `def:pair-compatible`
(1)) if the values of `d` relative to `Φ` (`def:pair-values`) are compatible with `d` at `z`, when
`z` lies outside `Z_A`, and at every proper face of `z` that lies outside `Z_A`. It is compatible
relative to `Φ` (`FillerSet.IsCompatible`, same file, `def:pair-compatible` (2)) if it is compatible at
`z_a` and its faces for every index `a ∉ A`, and compatible at its attached cells relative to `Φ`
(`FillerSet.IsCompatibleAtAttached`, same file, `def:relative-compatible`) if the values are compatible
with `d` at every attached cell `z_a` outside `Z_A`; a compatible datum is compatible at its attached
cells. A cylinder of `(Z, A)` relative to `Φ` (`FillerSet.PairCylinder hΘ Φ P`, in
RelativeCylinder/PairCylinder.lean, `def:pair-cylinder`) is a complex `C` relative to `B`, whose
base map is `β' ∘ i_Z` for the bottom `β'` of its datum, with a compatible cylinder datum for
`(Z, A)` that is universal among the compatible cylinder data and whose presentation
attaches exactly the cells of that datum.

A relative cylinder functor for the family of the chosen relative cylinders `J_{T,S}`
(`Model.RelCylFunctor`, in RelativeCylinder/Functors.lean, `def:relative-cylinder-functor`)
assigns to all tables `T` and `T'`, markings `S` of `T` and `S'` of `T'` and every morphism of
models `w : D^{T'} → D^T` with `S' = w^{-1}⟨⟨S⟩⟩` a morphism of models
`Cyl(w) : J_{T',S'} → J_{T,S}`. These morphisms commute with the bottoms and with the tops, send
identities to identities and composites to composites, and send, for a mark `v` of `S` of
dimension `k`, the middle cell at the generating cell of the point table `⟨k⟩` to `μ_v` along the
morphism `⟨v⟩ : D^{⟨k⟩} → D^T` that picks `v`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CoheratorFillers

open CategoryTheory Globular Model AraCoherator

/-- **Induction on keys** (blueprint `lem:coherator-key-induction` (b)). Let `Θ` be a globular
extension, `𝒜` a presented extension over `Θ`, and `P` a property of the pairs `(X, S)` of a
generator `X ∈ Gen^𝒜_{T,n}` and a marking `S` of its arity table `T`. Suppose that for all `T`, `n`,
`X ∈ Gen^𝒜_{T,n}` and markings `S` of `T`, if `P` holds at every pair `(X', S')` with
`X' ∈ Gen^𝒜_{T',n'}` and `key_{n'}(S') < key_n(S)`, then `P` holds at `(X, S)`. Then `P` holds at
every such pair.

These pairs are the marked generators of `𝒜`, passed as the generator `X` and the marking `S`, and
`S'.KeyLt n' S n` says that `(X', S')` has a smaller key than `(X, S)`. -/
theorem keyLt_induction {Θ : GlobularExtension} {𝓐 : PresentedExt Θ}
    (P : {T : Table} → {n : Nat} → 𝓐.Gen T n → T.Marking → Prop)
    (h : ∀ {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking),
      (∀ {T' : Table} {n' : Nat} (X' : 𝓐.Gen T' n') (S' : T'.Marking),
        S'.KeyLt n' S n → P X' S') → P X S)
    {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking) : P X S :=
  AraCoherator.keyLt_induction P h X S

/-- **The vertical cell at an admissible vertical pair** (blueprint
`lem:vertical-cell-admissible`). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝒜`, `Φ` a filler set on
`𝒜` for `𝒪^id`, `T` a table, `n` a natural number, `X ∈ Gen^𝒜_{T,n}` and `S` a marking of `T`.
If the vertical pair `(y, y')` of `(X, S)` relative to `Φ` is admissible, then the vertical cell is
the value of `χ` at it: `w_Φ(X, S) = χ_{U_S}(y, y')`. -/
theorem verticalCell_of_admissible {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (Φ : FillerSet 𝓐 (coheratorOps χ)) {T : Table} {n : Nat}
    (X : 𝓐.Gen T n) (S : T.Marking)
    (h : IsAdmissiblePair 𝓐.ext S.verticalTable
      (FillerSet.verticalPair hΘ hA χ (PresentedExt.Hom.id 𝓐) Φ X S).1
      (FillerSet.verticalPair hΘ hA χ (PresentedExt.Hom.id 𝓐) Φ X S).2) :
    verticalCell hΘ hA χ Φ X S = (χ S.verticalTable (n + 1) _ _ h).cell :=
  AraCoherator.verticalCell_of_admissible hΘ hA χ Φ X S h

/-- **The filler of an Ara coherator uses only values at smaller keys** (blueprint
`prop:coherator-filler`). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝒜` and `Φ` a
consistent filler set on `𝒜` for `𝒪^id`. Let `T` be a table, `n` a natural number,
`X ∈ Gen^𝒜_{T,n}` a generator of `𝒜`, `S` a marking of `T`, and `(β, θ, μ)` the datum of `J_S`.
Suppose that `Φ` is defined at every marked generator `(W, S')` of `𝒜` with
`key(W, S') < key(X, S)`. Then `F_Φ(X, S)` is a filler of `(X, S)` relative to `Φ`; in particular
`F_Φ(X, S) : ξ_S(φ_X) ⇒ θ(φ_X)`. -/
theorem isFiller_coheratorFiller {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (Φ : FillerSet 𝓐 (coheratorOps χ))
    (hΦ : FillerSet.IsConsistent hΘ Φ) {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking)
    (hprec : ∀ {T' : Table} {n' : Nat} (W : 𝓐.Gen T' n') (S' : T'.Marking),
      S'.KeyLt n' S n → (Φ.val W S').isSome) :
    FillerSet.IsFiller hΘ Φ X S (coheratorFiller hΘ hA χ Φ X S) :=
  AraCoherator.isFiller_coheratorFiller hΘ hA χ Φ hΦ X S hprec

/-- **The recursion equation** (blueprint `lem:coherator-filler-set-recursion` (b)). Let `Θ`
be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property and `χ` an admissible contraction of `𝒜`. For every marked generator `(X, S)` of `𝒜`,

  `Φ^𝒜(X, S) = F_{Φ^𝒜_{<(X,S)}}(X, S)`.

The equation of optional cells says also that `Φ^𝒜` is defined at `(X, S)`. -/
theorem coheratorFillerSet_recursion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking) :
    (coheratorFillerSet hΘ hA χ).val X S
      = some (coheratorFiller hΘ hA χ ((coheratorFillerSet hΘ hA χ).restrictBefore S n) X S) :=
  AraCoherator.coheratorFillerSet_recursion hΘ hA χ X S

/-- **Uniqueness of the filler set of an Ara coherator** (blueprint
`lem:coherator-filler-set-recursion` (c)). Let `Θ` be a globular completion, `𝒜` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of
`𝒜` and `Φ` a filler set on `𝒜` for `𝒪^id` such that, for every marked generator `(X, S)` of `𝒜`,
the filler set `Φ` is defined at `(X, S)` and `Φ(X, S) = F_{Φ_{<(X,S)}}(X, S)`. Then `Φ = Φ^𝒜`.

The hypothesis `h`, an equation of optional cells, states both that `Φ` is defined at `(X, S)` and
the equation. -/
theorem eq_coheratorFillerSet {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (Φ : FillerSet 𝓐 (coheratorOps χ))
    (h : ∀ {T : Table} {n : Nat} (X : 𝓐.Gen T n) (S : T.Marking),
      Φ.val X S = some (coheratorFiller hΘ hA χ (Φ.restrictBefore S n) X S)) :
    Φ = coheratorFillerSet hΘ hA χ :=
  AraCoherator.eq_coheratorFillerSet hΘ hA χ Φ h

/-- **The filler set of an Ara coherator is defined everywhere** (blueprint
`thm:coherator-filler-set` (a)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property and `χ` an admissible contraction of `𝒜`. The
filler set `Φ^𝒜` is defined at every marked generator `(X, S)` of `𝒜`. -/
theorem coheratorFillerSet_isSome {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) : (coheratorFillerSet hΘ hA χ).IsTotal :=
  AraCoherator.coheratorFillerSet_isSome hΘ hA χ

/-- **The filler set of an Ara coherator is consistent** (blueprint
`thm:coherator-filler-set` (c)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property and `χ` an admissible contraction of `𝒜`. For
every marked generator `(X, S)` of `𝒜`, the cell `Φ^𝒜(X, S)` is a filler of `(X, S)` relative to
`Φ^𝒜`. -/
theorem isConsistent_coheratorFillerSet {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) :
    FillerSet.IsConsistent hΘ (coheratorFillerSet hΘ hA χ) :=
  AraCoherator.isConsistent_coheratorFillerSet hΘ hA χ

/-- **Cylinder data over an Ara coherator are compatible at every cell** (blueprint
`thm:coherator-relative-cylinder-functor` (a)). Let `Θ` be a globular completion, `𝒜` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of
`𝒜`, `B` a model of `𝒜`, `(Z, A)` a pair over `𝒜` relative to `B`, `Y` a model of `𝒜`, and `d` a
cylinder datum for `(Z, A)` in `Y` that is compatible at its attached cells relative to `Φ^𝒜`. Then,
for every cell `z` of `Z`, the datum `d` is compatible relative to `Φ^𝒜` at `z` and its faces.

The pair `(Z, A)` is `P`, and a `k`-cell of `Z` is a `k`-cell of the model `P.cx.model`. -/
theorem isCompatibleAtFaces_coheratorFillerSet {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) {B : Mod 𝓐.ext} {P : ComplexPair 𝓐.ext B} {Y : Mod 𝓐.ext}
    (d : PairCylDatum P Y)
    (hd : FillerSet.IsCompatibleAtAttached hΘ (coheratorFillerSet hΘ hA χ) d)
    {k : Nat} (z : P.cx.model.val.Cell k) :
    FillerSet.IsCompatibleAtFaces hΘ (coheratorFillerSet hΘ hA χ) d z :=
  AraCoherator.isCompatibleAtFaces_coheratorFillerSet hΘ hA χ d hd z

/-- **The cylinders of pairs over an Ara coherator** (blueprint `def:coherator-pair-cylinder`). Let `Θ` be a globular completion, `𝒜` a presented extension
over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `B` a
model of `𝒜` and `(Z, A)` a pair over `𝒜` relative to `B`. This is the cylinder `Cyl(Z, A)` of
`(Z, A)` relative to `Φ^𝒜`, the cylinder chosen by `FillerSet.pairCyl` (`def:chosen-pair-cylinder`). -/
noncomputable def coheratorPairCyl {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) {B : Mod 𝓐.ext} (P : ComplexPair 𝓐.ext B) :
    FillerSet.PairCylinder hΘ (coheratorFillerSet hΘ hA χ) P :=
  AraCoherator.coheratorPairCyl hΘ hA χ P

/-- **The relative cylinder functor of an Ara coherator** (blueprint
`def:coherator-relative-cylinder-functor`; the formula for its morphisms is
`rem:coherator-relative-cylinder-functor-formal`).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property and `χ` an admissible contraction of `𝒜`. This is a relative cylinder functor for
the family of the chosen relative cylinders `J_{T,S}` over `𝒜` and `𝒪^id`, namely the functor
`FillerSet.relCylFunctor` of the filler set `Φ^𝒜` (`def:filler-set-relative-cylinder-functor`). Its morphism
at `w : D^{T'} → D^T`, for markings `S` of `T` and `S'` of `T'` with `S' = w^{-1}⟨⟨S⟩⟩`, is

  `Cyl(w) = lift_{J_{T',S'}}(β ∘ w, θ ∘ w, e ↦ μ^S_{w(e)}) : J_{T',S'} → J_{T,S}`,

where `(β, θ, μ)` is the datum of `J_{T,S}` and `μ^S_ψ` is the canonical cell of `J_{T,S}` at `ψ`
relative to `Φ^𝒜`. -/
noncomputable def coheratorRelCylFunctor {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) :
    Model.RelCylFunctor (coheratorOps χ) (fun _ S => relCyl (coheratorOps χ) S) :=
  AraCoherator.coheratorRelCylFunctor hΘ hA χ

end HomotopyHypothesis.CoheratorFillers
