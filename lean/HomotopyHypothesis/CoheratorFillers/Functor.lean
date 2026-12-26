import HomotopyHypothesis.CoheratorFillers.FillerSet
import HomotopyHypothesis.RelativeCylinder.Functors
import HomotopyHypothesis.RelativeCylinder.PairCylinderExists

/-!
# Relative cylinders over Ara coherators

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property and `χ` an admissible contraction of `𝒜`, with the composition operations
`𝒪^id` of `𝒜` along its identity, and `Φ^𝒜` the filler set of `𝒜`. This file formalizes the section
"A relative cylinder functor over 𝒜" (`sec:coheratorfillers-functor`). The corollary
`cor:coherator-pair-cylinder` says that every pair `(Z, A)` over `𝒜` relative to a model `B` has a
cylinder `Cyl(Z, A)` relative to `Φ^𝒜`. Part (a) of the theorem
`thm:coherator-relative-cylinder-functor` says that every cylinder datum for `(Z, A)` that is
compatible at its attached cells relative to `Φ^𝒜` is compatible at every cell of `Z` and its
faces. Its part (b) says that the morphisms `Cyl(w)` formed with the data
of the chosen relative cylinders `J_{T,S}` over `𝒜` and `𝒪^id` form a relative cylinder functor for
these relative cylinders.

The proof is that of the blueprint. By `thm:coherator-filler-set` (a) and (c)
(`coheratorFillerSet_isSome` and `isConsistent_coheratorFillerSet`, in `FillerSet.lean`), the
filler set `Φ^𝒜` is defined at every marked generator of `𝒜` and is consistent. These are the two
hypotheses of the results of the chapter "Relative cylinders" that the declarations below apply to
`Φ^𝒜`: `lem:filler-set-defined-everywhere` (a) and (c), `thm:pair-cylinder-exists` through
`def:chosen-pair-cylinder`, and `def:filler-set-relative-cylinder-functor`.

A cylinder of a pair and a relative cylinder functor are data, so the cylinders of the pairs
(`def:coherator-pair-cylinder`) and the relative cylinder functor
(`def:coherator-relative-cylinder-functor`) are the definitions `coheratorPairCyl` and
`coheratorRelCylFunctor` (`rem:coherator-relative-cylinder-functor-formal`); the existence of a
cylinder is not stated as a separate proposition. The equations `coheratorPairCyl_def`
(`cor:coherator-pair-cylinder`) and `coheratorRelCylFunctor_def`
(`thm:coherator-relative-cylinder-functor` (b)) hold by definition and identify these with the
cylinder of a pair and the relative cylinder functor of the chapter "Relative cylinders" for
`Φ^𝒜`. The compatibility in
part (a) is `isCompatibleAtFaces_coheratorFillerSet`, stated for every cell `z` of `Z`; for `z` in
the subcomplex `Z_A` the condition is empty, because the proper faces of `z` also lie in `Z_A`.

The main declarations are `coheratorPairCyl`, `isCompatibleAtFaces_coheratorFillerSet` and
`coheratorRelCylFunctor`.

## Background

A globular completion (`IsCompletion Θ`, in `Globular/Completion.lean`, blueprint
`def:completion`) is a globular extension `Θ` with a morphism of globular extensions to every
globular extension and exactly one two-cell between any two such morphisms. A presented extension
`𝒜` over `Θ` (`PresentedExt`, `def:presented-extension`) has the globular extension `𝓐.ext`; the
hypothesis `hA` says that every generator of `𝒜` of arity table `T` and dimension `n` satisfies
`dim T ≤ n + 1` (`def:generator-dimension-property`), and `χ` is an admissible contraction of `𝒜`
(`def:admissible-contraction`). The operations `𝒪^id` (`coheratorOps χ`, in `Occurrences.lean`,
`def:coherator-ops`) are its composition operations along its identity. The filler set `Φ^𝒜`
(`coheratorFillerSet hΘ hA χ`, in `Recursion.lean`, blueprint `def:coherator-filler-set`) is the
filler set on `𝒜` for `𝒪^id` defined by recursion on keys, whose value at a marked generator
`(X, S)` is the filler of `𝒜` at `(X, S)` relative to the values of `Φ^𝒜` at the marked generators
of smaller key.

A pair `(Z, A)` over `𝒜` relative to a model `B` (`ComplexPair 𝓐.ext B`, in
`PresentedComplexes/Pairs.lean`, blueprint `def:complex-pair`) is a complex `Z` (`P.cx`) relative
to `B`, with base map `i_Z : B → Z` and a presentation of it, together with a closed set `A`
(`P.sub`) of indices of the presentation; `Z_A` is the subcomplex on `A`, which contains `i_Z(B)`,
and `P.cx.model.val.Cell k` is the set of `k`-cells of `Z`. A pair of complexes is the case where
`B` is the empty model. A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)` in a model `Y`
(`PairCylDatum P Y`, in `RelativeCylinder/PairDatum.lean`, blueprint `def:pair-cylinder-datum`)
consists of a bottom and a top `f₀, f₁ : Z → Y` that agree on `i_Z(B)` and on the attached cells
`z_a` with `a ∈ A`, and of a `(k+1)`-cell `x_a` of `Y` for every index `a ∉ A` with `z_a` of
dimension `k`. Relative to a filler set `Φ`, the datum `d` is compatible at a cell `z` and its
faces (`IsCompatibleAtFaces`, in `RelativeCylinder/Values.lean`, blueprint `def:pair-compatible`
(1)) if the values `d̂` of `d` are defined and compatible with `d` at `z`, when `z` lies outside
`Z_A`, and at every proper face of `z` outside `Z_A`; it is compatible (`IsCompatible`,
`def:pair-compatible` (2)) if this holds at every attached cell `z_a` with `a ∉ A`. It is compatible at
its attached cells (`IsCompatibleAtAttached`, same file, `def:relative-compatible`) if its values are
compatible with `d` at every attached cell `z_a` outside `Z_A`; a compatible datum is compatible at its
attached cells. A cylinder of `(Z, A)` relative to `Φ` (`PairCylinder`, in
`RelativeCylinder/PairCylinder.lean`, blueprint `def:pair-cylinder`) is a complex `C` relative to
`B`, whose base map is `β' ∘ i_Z` for the bottom `β'` of its datum, with a compatible cylinder datum
for `(Z, A)` through which every compatible cylinder datum for `(Z, A)` factors by
exactly one morphism of models, and whose presentation attaches exactly the cells of that datum.

For a table `T` and a marking `S` of `T`, the chosen relative cylinder `J_S = J_{T,S}` over `𝒜`
and `𝒪^id` is `relCyl (coheratorOps χ) S` (`RelativeCylinder/MarkingCylinderExists.lean`,
blueprint `def:chosen-relative-cylinder`), with datum `(β, θ, μ)`. A relative cylinder functor for
the family of the `J_{T,S}` (`Model.RelCylFunctor`, in `RelativeCylinder/Functors.lean`, blueprint
`def:relative-cylinder-functor`) assigns to every morphism of models `w : D^{T'} → D^T` and
markings `S` of `T` and `S'` of `T'` with `S' = w^{-1}⟨⟨S⟩⟩` a morphism of models
`Cyl(w) : J_{T',S'} → J_{T,S}` that commutes with the bottoms and the tops, preserves identities
and composites, and sends the middle cell at the main disk of a point table to the middle cell at
the corresponding mark.
-/
set_option autoImplicit false

namespace HomotopyHypothesis.Globular.AraCoherator

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The cylinders of pairs over an Ara coherator** (blueprint `def:coherator-pair-cylinder`).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `B` a model of `𝒜` and `(Z, A)` a pair
over `𝒜` relative to `B`. The cylinder of `(Z, A)` over `𝒜` is the cylinder `Cyl(Z, A)` of `(Z, A)` relative to the filler
set `Φ^𝒜` (`def:chosen-pair-cylinder`), a cylinder of `(Z, A)` relative to `Φ^𝒜`. The two
conditions of `FillerSet.pairCyl` hold: `Φ^𝒜` is consistent (`thm:coherator-filler-set` (c)), and
it is defined at the faces of `(Z, A)` by `lem:filler-set-defined-everywhere` (a), since it is
defined at every marked generator (`thm:coherator-filler-set` (a)). -/
noncomputable def coheratorPairCyl (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    {B : Mod 𝓐.ext} (P : ComplexPair 𝓐.ext B) :
    FillerSet.PairCylinder hΘ (coheratorFillerSet hΘ hA χ) P :=
  FillerSet.pairCyl hΘ (coheratorFillerSet hΘ hA χ) (isConsistent_coheratorFillerSet hΘ hA χ) P
    (FillerSet.definedAtFaces_of_total hΘ (coheratorFillerSet hΘ hA χ)
      (coheratorFillerSet_isSome hΘ hA χ) P)

/-- **Cylinders of pairs over an Ara coherator** (blueprint `cor:coherator-pair-cylinder`). Under
the hypotheses of `coheratorPairCyl`, the cylinder of `(Z, A)` over `𝒜` is, by definition, the
cylinder `Cyl(Z, A)` of `(Z, A)` relative to `Φ^𝒜` of the chapter "Relative cylinders"
(`def:chosen-pair-cylinder`). -/
theorem coheratorPairCyl_def (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    {B : Mod 𝓐.ext} (P : ComplexPair 𝓐.ext B) :
    coheratorPairCyl hΘ hA χ P
      = FillerSet.pairCyl hΘ (coheratorFillerSet hΘ hA χ) (isConsistent_coheratorFillerSet hΘ hA χ) P
        (FillerSet.definedAtFaces_of_total hΘ (coheratorFillerSet hΘ hA χ)
          (coheratorFillerSet_isSome hΘ hA χ) P) :=
  rfl

/-- **Relative cylinders over Ara coherators**, part (a) (blueprint
`thm:coherator-relative-cylinder-functor` (a)). Let `Θ` be a globular completion, `𝒜` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of
`𝒜`, `B` a model of `𝒜`, `(Z, A)` a pair over `𝒜` relative to `B`, `Y` a model of `𝒜` and `d` a
cylinder datum for `(Z, A)` in `Y` that is compatible at its attached cells relative to `Φ^𝒜`
(`def:relative-compatible`). Then, for every cell `z` of `Z`, the datum `d` is compatible relative
to `Φ^𝒜` at `z` and its faces. In particular `d` is compatible, and the value `d̂(z)` is defined at
every cell `z` outside `Z_A`. This is `lem:filler-set-defined-everywhere` (c) for `Φ^𝒜`. -/
theorem isCompatibleAtFaces_coheratorFillerSet (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    {B : Mod 𝓐.ext} {P : ComplexPair 𝓐.ext B} {Y : Mod 𝓐.ext} (d : PairCylDatum P Y)
    (hd : FillerSet.IsCompatibleAtAttached hΘ (coheratorFillerSet hΘ hA χ) d) {k : Nat}
    (z : P.cx.model.val.Cell k) :
    FillerSet.IsCompatibleAtFaces hΘ (coheratorFillerSet hΘ hA χ) d z :=
  FillerSet.isCompatibleAtFaces_of_total hΘ (coheratorFillerSet hΘ hA χ)
    (isConsistent_coheratorFillerSet hΘ hA χ) (coheratorFillerSet_isSome hΘ hA χ) d hd z

/-- **The relative cylinder functor of an Ara coherator** (blueprint
`def:coherator-relative-cylinder-functor`; its morphisms are described in
`rem:coherator-relative-cylinder-functor-formal`).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property and `χ` an admissible contraction of `𝒜`. For tables `T` and `T'`, markings `S`
of `T` and `S'` of `T'` and a morphism of models `w : D^{T'} → D^T` with `S' = w^{-1}⟨⟨S⟩⟩`, let
`(β, θ, μ)` be the datum of the chosen relative cylinder `J_{T,S}` over `𝒜` and `𝒪^id`. The datum
`δ_{J_S}` is compatible relative to `Φ^𝒜` at `w(e)` and its faces for every mark `e` of `S'`, and
the morphisms

  `Cyl(w) = lift_{J_{T',S'}}(β ∘ w, θ ∘ w, e ↦ μ^S_{w(e)}) : J_{T',S'} → J_{T,S}`,

where `μ^S_ψ` is the canonical cell of `J_S` at `ψ` relative to `Φ^𝒜`, form a relative cylinder
functor for the family of the `J_{T,S}`. This is the relative cylinder functor of the filler set
`Φ^𝒜` (`def:filler-set-relative-cylinder-functor`, `prop:relative-cylinder-functor`). The
family is `fun _ S => relCyl (coheratorOps χ) S`, and the morphism `Cyl(w)` takes the markings and
a proof of `S' = w^{-1}⟨⟨S⟩⟩` as arguments (`rem:relative-cylinder-functor-markings`). -/
noncomputable def coheratorRelCylFunctor (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) :
    Model.RelCylFunctor (coheratorOps χ) (fun _ S => relCyl (coheratorOps χ) S) :=
  FillerSet.relCylFunctor hΘ (coheratorFillerSet hΘ hA χ) (isConsistent_coheratorFillerSet hΘ hA χ)
    (coheratorFillerSet_isSome hΘ hA χ)

/-- **Relative cylinders over Ara coherators**, part (b) (blueprint
`thm:coherator-relative-cylinder-functor` (b)). Under the hypotheses of `coheratorRelCylFunctor`,
the relative cylinder functor of `𝒜` is, by definition, the relative cylinder functor of the
consistent filler set `Φ^𝒜`, which is defined at every marked generator of `𝒜`
(`def:filler-set-relative-cylinder-functor`). -/
theorem coheratorRelCylFunctor_def (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) :
    coheratorRelCylFunctor hΘ hA χ = FillerSet.relCylFunctor hΘ (coheratorFillerSet hΘ hA χ)
      (isConsistent_coheratorFillerSet hΘ hA χ) (coheratorFillerSet_isSome hΘ hA χ) := rfl

end HomotopyHypothesis.Globular.AraCoherator
