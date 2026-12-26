import HomotopyHypothesis.VerticalExtension.Totality
import HomotopyHypothesis.RelativeCylinder.Functors

/-!
# A relative cylinder functor on the vertical extension

This file formalizes the relative cylinder functor of the vertical extension (`def:vertical-relative-cylinder-functor`)
and the corollary `cor:vertical-relative-cylinder-functor` of the section "Every marked generator receives a filler"
(`sec:verticalext-totality`). Throughout, `Θ` is a globular completion, `𝓐` is a presented extension over `Θ` whose
generators have the dimension property (`hA`), `χ` is an admissible contraction of `𝓐`, `P` is a presentation of a
morphism of globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` assigns a globular
sum structure to the arity of every generator of `P`, and `𝓜` is the presented extension of `(P, s)`. The vertical
extension `𝓝(𝓜)` carries the composition operations `𝒪^{υ_∞}` and the filler set `Φ_∞`. Part (a) of the corollary says
that every pair `(Z, A)` over `𝓝(𝓜)` relative to a model `B` has a cylinder relative to `Φ_∞`, and that every cylinder
datum for `(Z, A)` that is compatible at its attached cells relative to `Φ_∞` is compatible at every cell of `Z` and its
faces. Part (b) says that the
morphisms `Cyl(w)` formed with the data of the chosen relative cylinders `J_{T,S}` over `𝓝(𝓜)` and `𝒪^{υ_∞}` form a
relative cylinder functor for these relative cylinders.

The proof is that of the blueprint. The filler set `Φ_∞` is consistent by `thm:vertical-extension` (b)
(`isConsistent_fillers`, in `WellDefined.lean`), and it is defined at every marked generator of `𝓝(𝓜)` by
`thm:vertical-total` (a) (`fillers_isSome`, in `Totality.lean`). These are the two hypotheses of the results of the
chapter "Relative cylinders" that the declarations below apply to `Φ_∞`: `lem:filler-set-defined-everywhere` (a) and
(c), `thm:pair-cylinder-exists` and `def:filler-set-relative-cylinder-functor`.

The form of the statements is recorded in `rem:vertical-relative-cylinder-functor-formal`. The existence of a
cylinder in part (a) is the proposition `nonempty_pairCylinder`; no cylinder is chosen. A relative cylinder functor is
data, so it is the definition `relCylFunctor` (`def:vertical-relative-cylinder-functor`), and part (b) is the equation
`relCylFunctor_def`, which holds by definition and identifies it with the relative cylinder functor of `Φ_∞`
(`def:filler-set-relative-cylinder-functor`). The compatibility in
part (a) is `isCompatibleAtFaces_fillers`, stated for every cell `z` of `Z`; for `z` in the subcomplex `Z_A` the
condition is empty, because the proper faces of `z` also lie in `Z_A`.

No declaration of this file depends on `sorry`. The theorem `nonempty_pairCylinder` is
`FillerSet.nonempty_pairCylinder_of_total` (`lem:filler-set-defined-everywhere` (b)), which rests on the "if" half of
`thm:pair-cylinder-exists`.

The main declarations are `nonempty_pairCylinder`, `isCompatibleAtFaces_fillers` and `relCylFunctor`.

## Background

The variables are those of the blueprint: `hΘ : IsCompletion Θ` says that `Θ` is a globular completion
(`Globular/Completion.lean`, `def:completion`), `P : RelCellular base` is a presentation of `λ = base` as a relative
cellular morphism (`Cellular/Tower.lean`, `def:rel-cellular`), and `s r` is a globular sum structure on the arity of
the generator `r` of `P` (`def:globular-sum-structure`).

The vertical extension `extension hΘ hA χ P s` (`VerticalExtension/Stages.lean`, `def:vertical-extension`) is the
chosen colimit `𝓝(𝓜)` of the stages `𝓝_r` along the steps, a presented extension over `Θ`, and
`fromCoherator hΘ hA χ P s` is the morphism of presented extensions `υ_∞ : 𝓐 → 𝓝(𝓜)` from `𝓐`
(`def:vertical-extension-morphisms`). The operations
`AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)` are the composition operations `𝒪^{υ_∞} = (υ_∞)_♯O(χ)` of
`𝓝(𝓜)` along `υ_∞` (`AraCoherator/FormalOps.lean`, `def:extension-ops`). The filler set `fillers hΘ hA χ P s`
(`VerticalExtension/UnionFillers.lean`, `def:vertical-fillers`) is `Φ_∞`, on `𝓝(𝓜)` for `𝒪^{υ_∞}`: it is defined at a
marked generator `(Y, S)` exactly when some stage `𝓝_r` has a generator `X` with `ϖ_{r,∞} X = Y` at which the filler
set `Φ_r` of that stage is defined, and its value there is the image of `Φ_r(X, S)` along the leg `ϖ_{r,∞}`.

A pair `(Z, A)` over `𝓝(𝓜)` relative to a model `B` (`ComplexPair _ B`, in `PresentedComplexes/Pairs.lean`,
`def:complex-pair`) is a complex `Z` (`Q.cx`) relative to `B`, with base map `i_Z : B → Z` and a presentation of it,
and a closed set `A` (`Q.sub`) of indices of the presentation; `Z_A` is the subcomplex on `A`, which contains
`i_Z(B)`, and `Q.cx.model.val.Cell k` is the set of `k`-cells of `Z`. A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)`
in a model `Y` (`PairCylDatum Q Y`, in `RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) consists of a
bottom and a top `f₀, f₁ : Z → Y` that agree on `i_Z(B)` and on the attached cells `z_a` with `a ∈ A`, and of a
`(k+1)`-cell `x_a` of `Y` for every index `a ∉ A` with `z_a` of dimension `k`. Relative to a filler set `Φ`, the datum
`d` is compatible at a cell `z` and its faces (`FillerSet.IsCompatibleAtFaces`, in `RelativeCylinder/Values.lean`,
`def:pair-compatible` (1)) if the values `d̂` of `d` are defined and compatible with `d` at `z`, when `z` lies outside
`Z_A`, and at every proper face of `z` outside `Z_A`; it is compatible (`FillerSet.IsCompatible`,
`def:pair-compatible` (2)) if this holds at every attached cell `z_a` with `a ∉ A`, and compatible at its attached
cells (`FillerSet.IsCompatibleAtAttached`, same file, `def:relative-compatible`) if its values are compatible with `d`
at every attached cell `z_a` outside `Z_A`; a compatible datum is compatible at its attached cells. A cylinder of
`(Z, A)` relative to `Φ` (`FillerSet.PairCylinder`, in `RelativeCylinder/PairCylinder.lean`, `def:pair-cylinder`) is
a complex `C` relative to `B`, whose base map is `β' ∘ i_Z` for the bottom `β'` of its datum, with a compatible
cylinder datum for `(Z, A)`
through which every compatible cylinder datum for `(Z, A)` factors by exactly one morphism of models, and whose
presentation attaches exactly the cells of that datum.

For a table `T` and a marking `S` of `T`, the chosen relative cylinder `J_S = J_{T,S}` over `𝓝(𝓜)` and `𝒪^{υ_∞}` is
`relCyl (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)) S` (`RelativeCylinder/MarkingCylinderExists.lean`,
`def:chosen-relative-cylinder`), with datum `(β, θ, μ)`. A relative cylinder functor for the family of the `J_{T,S}`
(`Model.RelCylFunctor`, in `RelativeCylinder/Functors.lean`, `def:relative-cylinder-functor`) assigns to every
morphism of models `w : D^{T'} → D^T` and markings `S` of `T` and `S'` of `T'` with `S' = w^{-1}⟨⟨S⟩⟩` a morphism of
models `Cyl(w) : J_{T',S'} → J_{T,S}` that commutes with the bottoms and the tops, preserves identities and
composites, and sends the middle cell at the main disk of a point table to the middle cell at the corresponding mark. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **A relative cylinder functor on the vertical extension**, part (a), the cylinder (blueprint
`cor:vertical-relative-cylinder-functor` (a)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism
of globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower, and `s` an assignment of a
globular sum structure to the arity of every generator of `P`. Then, for every model `B` of the vertical extension
`𝓝(𝓜)`, every pair `(Z, A)` over `𝓝(𝓜)` relative to `B` has a cylinder relative to the filler set `Φ_∞`. This is
`lem:filler-set-defined-everywhere` (b) for `Φ_∞`, which is consistent and defined at every marked generator. The pair
`(Z, A)` is `Q`. -/
theorem nonempty_pairCylinder {B : Mod (extension hΘ hA χ P s).ext}
    (Q : ComplexPair (extension hΘ hA χ P s).ext B) :
    Nonempty (FillerSet.PairCylinder hΘ (fillers hΘ hA χ P s) Q) :=
  FillerSet.nonempty_pairCylinder_of_total hΘ (fillers hΘ hA χ P s) (isConsistent_fillers hΘ hA χ P s)
    (fillers_isSome hΘ hA χ P s) Q

/-- **A relative cylinder functor on the vertical extension**, part (a), compatibility (blueprint
`cor:vertical-relative-cylinder-functor` (a)). Let `Θ`, `P` and `s` be as in `nonempty_pairCylinder`, let `B` be a
model of `𝓝(𝓜)`, `(Z, A)` a pair over `𝓝(𝓜)` relative to `B`, `Y` a model of `𝓝(𝓜)` and `d` a cylinder datum for
`(Z, A)` in `Y` that is compatible at its attached cells relative to `Φ_∞` (`def:relative-compatible`). Then, for every
cell `z` of `Z`, the datum `d` is compatible relative to `Φ_∞` at `z` and its faces. This is
`lem:filler-set-defined-everywhere` (c) for `Φ_∞`. The pair `(Z, A)` is `Q`, and a `k`-cell of `Z` is a `k`-cell of the
model `Q.cx.model`. -/
theorem isCompatibleAtFaces_fillers {B : Mod (extension hΘ hA χ P s).ext}
    {Q : ComplexPair (extension hΘ hA χ P s).ext B} {Y : Mod (extension hΘ hA χ P s).ext}
    (d : PairCylDatum Q Y) (hd : FillerSet.IsCompatibleAtAttached hΘ (fillers hΘ hA χ P s) d) {k : Nat}
    (z : Q.cx.model.val.Cell k) : FillerSet.IsCompatibleAtFaces hΘ (fillers hΘ hA χ P s) d z :=
  FillerSet.isCompatibleAtFaces_of_total hΘ (fillers hΘ hA χ P s) (isConsistent_fillers hΘ hA χ P s) (fillers_isSome hΘ
      hA χ P s)
    d hd z

/-- **The relative cylinder functor of the vertical extension** (blueprint `def:vertical-relative-cylinder-functor`;
its morphisms are described in `cor:vertical-relative-cylinder-functor` (b)). Let `Θ`, `𝓐`, `χ`, `P` and `s` be as in
`nonempty_pairCylinder`. For tables
`T` and `T'`, markings `S` of `T` and `S'` of `T'` and a morphism of models `w : D^{T'} → D^T` of `𝓝(𝓜)` with
`S' = w^{-1}⟨⟨S⟩⟩`, let `(β, θ, μ)` be the datum of the chosen relative cylinder `J_{T,S}` over `𝓝(𝓜)` and
`𝒪^{υ_∞}`. The datum `δ_{J_S}` is compatible relative to `Φ_∞` at `w(e)` and its faces for every mark `e` of `S'`,
and the morphisms

  `Cyl(w) = lift_{J_{T',S'}}(β ∘ w, θ ∘ w, e ↦ μ^S_{w(e)}) : J_{T',S'} → J_{T,S}`,

where `μ^S_ψ` is the canonical cell of `J_S` at `ψ` relative to `Φ_∞`, form a relative cylinder functor for the family
of the `J_{T,S}`. It is the relative cylinder functor of the consistent filler set `Φ_∞`, which is defined at every
marked generator (`def:filler-set-relative-cylinder-functor`, `prop:relative-cylinder-functor`). The family is
`fun _ S => relCyl (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)) S`, and the morphism `Cyl(w)` takes the
markings and a proof of `S' = w^{-1}⟨⟨S⟩⟩` as arguments (`rem:relative-cylinder-functor-markings`). -/
noncomputable def relCylFunctor :
    Model.RelCylFunctor (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s))
      (fun _ S => relCyl (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)) S) :=
  FillerSet.relCylFunctor hΘ (fillers hΘ hA χ P s) (isConsistent_fillers hΘ hA χ P s) (fillers_isSome hΘ hA χ P s)

/-- **A relative cylinder functor on the vertical extension**, part (b) (blueprint
`cor:vertical-relative-cylinder-functor` (b)). The relative cylinder functor of the vertical extension is, by
definition, the relative cylinder functor of the filler set `Φ_∞` (`def:filler-set-relative-cylinder-functor`). -/
theorem relCylFunctor_def :
    relCylFunctor hΘ hA χ P s
      = FillerSet.relCylFunctor hΘ (fillers hΘ hA χ P s) (isConsistent_fillers hΘ hA χ P s) (fillers_isSome hΘ hA χ P
          s) := rfl

end VerticalExt

end HomotopyHypothesis.Globular
