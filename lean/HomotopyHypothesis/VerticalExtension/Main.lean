import HomotopyHypothesis.VerticalExtension.Functor
import HomotopyHypothesis.VerticalExtension.Trivial

/-!
# The vertical extension

This is the front file of the chapter "The vertical extension" (blueprint chapter `ch:verticalext`).

**Theorem B.** Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the
dimension property (every generator of arity table `T` and dimension `n` satisfies `dim T ≤ n + 1`), `χ` an
admissible contraction of `𝓐`, `λ : Θ → M` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism by a cellular tower, `s` a family of globular sum structures on the arities of the generators of
`P`, and `𝓜` the presented extension of `(P, s)`. The chapter constructs the vertical extension
`𝓝(𝓜) = 𝓝_{𝓐,χ}(𝓜)`, a presented extension over `Θ` whose first stage is `𝓐` extended by `𝓜`, with a morphism of
presented extensions `υ_∞ : 𝓐 → 𝓝(𝓜)`, an inclusion `ῑ : 𝓜 → 𝓝(𝓜)`, and a filler set `Φ_∞` on `𝓝(𝓜)` for the
operations `𝒪^{υ_∞} = (υ_∞)_♯O(χ)`. It proves that `𝓝(𝓜)` is cellular over `Θ`, that `Φ_∞` is consistent, that it
extends the filler set `Φ^𝓐` of `𝓐` along `υ_∞`, and that it is defined at every marked generator of `𝓝(𝓜)`. With
the results of the chapter "Relative cylinders" it deduces that every pair over `𝓝(𝓜)`, relative to any model, has a
cylinder relative to `Φ_∞`, and that the chosen relative cylinders over `𝓝(𝓜)` carry a relative cylinder functor. When the
tower of `P` adjoins no generators, the morphism of globular extensions underlying `υ_∞` is an isomorphism and `Φ_∞`
is `Φ^𝓐` read along `υ_∞`. By `lem:admissible-contraction-exists`, the pairs `(𝓐, χ)` of the hypotheses are the Ara
coherators over `Θ` with a choice of fillers for their admissible pairs.
Through `Functor.lean` and `Trivial.lean` this file imports the whole chapter.

The file re-exports four constructions and restates eight results of the chapter: the vertical extension
(`def:vertical-extension`) and its inclusion of `𝓜` (`def:vertical-extension-morphisms` (2)); the filler set `Φ_∞`
(`def:vertical-fillers`); the relative cylinder functor of the vertical extension
(`def:vertical-relative-cylinder-functor`); the cellularity of `𝓝(𝓜)` (`thm:vertical-extension-cellular`); the
soundness of the stages, the consistency of `Φ_∞` and the extension of `Φ^𝓐` by `Φ_∞` (`thm:vertical-extension` (a)
and the two halves of (b)); that `Φ_∞` is defined at every marked generator (`thm:vertical-total` (a)); the cylinder
of a pair (`cor:vertical-relative-cylinder-functor` (a)); and the isomorphism `𝓐 ≅ 𝓝(𝓜)` and the
equation `Φ_∞ = (υ_∞)_!Φ^𝓐` when the tower adjoins no generators (`prop:vertical-extension-trivial` (c) and (b)). Each
of them lies in the namespace `HomotopyHypothesis.VerticalExtension` and is defined or proved by its working form, the
declaration with the same last name component in the namespace `HomotopyHypothesis.Globular.VerticalExt`, with the
same hypotheses and the same conclusion. The blueprint `\lean{}` tags of these nodes name the restatements of this
file. The tags of `def:vertical-extension`, `def:vertical-extension-morphisms`, `def:vertical-fillers`,
`def:vertical-relative-cylinder-functor`, `thm:vertical-extension-cellular` and `thm:vertical-total` also name the
working form beside the restatement, and the tags of `def:vertical-extension`, `def:vertical-extension-morphisms`,
`thm:vertical-total`, `cor:vertical-relative-cylinder-functor` and `prop:vertical-extension-trivial` name the working
forms of the parts that this file does not restate, listed in the next paragraph.

The file does not restate the legs `ϖ_{r,∞}` of the vertical extension (`def:vertical-extension`,
`VerticalExt.stageLeg`); the morphism `υ_∞ : 𝓐 → 𝓝(𝓜)` (`def:vertical-extension-morphisms` (1)), which the
statements below use in its working form `VerticalExt.fromCoherator`; part (b) of `thm:vertical-total`
(`VerticalExt.exists_verticalFiller`); the compatibility of compatible cylinder data in part (a) of
`cor:vertical-relative-cylinder-functor` (`VerticalExt.isCompatibleAtFaces_fillers`) and its part (b)
(`VerticalExt.relCylFunctor_def`); part (a) of `prop:vertical-extension-trivial`
(`VerticalExt.fromCoherator_gen_surjective`); or the results of the other sections of the chapter.

The statements depart from the blueprint in form only. Of `thm:vertical-extension-cellular`, only the cellularity is a
theorem; that `𝓝(𝓜)` is a presented extension over `Θ` and that `ῑ` and `υ_∞` are morphisms of presented extensions
are part of the data of the constructions (`rem:vertical-extension`). The second half of part (b) of
`thm:vertical-extension` is stated with the equation `(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}` (`VerticalExt.fromCoherator_ops`),
because `Φ^𝓐` is a filler set for `𝒪^id` and `Φ_∞` one for `𝒪^{υ_∞}`. A cylinder of a pair and a relative cylinder
functor are data; the existence of a cylinder is stated as a proposition, and the relative cylinder functor is a
definition (`rem:vertical-relative-cylinder-functor-formal`). The hypothesis that the tower adjoins no generators is a
map from each index set `I_n` to `False` (`rem:vertical-extension-trivial`), and part (c) of
`prop:vertical-extension-trivial` asserts an isomorphism in the category of globular extensions whose forward morphism
is the morphism underlying `υ_∞`. Where a formal proof departs from the blueprint proof, the module docstring of the
file of its working form says so.

No declaration of this file depends on `sorry`. In particular `nonempty_pairCylinder` rests on the
"if" half of `thm:pair-cylinder-exists` of the chapter "Relative cylinders", which is proved.

The sections of the chapter are formalized in the following files. "The presented extension `𝓐` extended by `𝓜`"
(`sec:verticalext-extended`) is ExtendedStages.lean, ExtendedCoherator.lean and GeneratorFaces.lean. "A step of
vertical fillers" (`sec:verticalext-step`) is Stage.lean, StepProperties.lean and StepSound.lean; the matching of the
partial ends that later sections use is in RelativeCylinder/PartialEndsMatching.lean. "The vertical extension"
(`sec:verticalext-extension`) is Stages.lean, UnionFillers.lean and WellDefined.lean. "Ancestors and generations" (`sec:verticalext-ancestry`) is Ancestry.lean.
"Cells below an ancestor" (`sec:verticalext-below`) is Below.lean, BelowAlong.lean, BelowClosure.lean,
BelowOpsFormal.lean, BelowOps.lean and BelowSquares.lean. "The bounds along the construction"
(`sec:verticalext-bounds`) is BelowValues.lean, FormalFaces.lean, FormalStructure.lean, FormalStraightening.lean,
BelowConjugate.lean, BoundsStart.lean, BelowFillerThrough.lean and Bounds.lean. "What a filler
reads, and the order" (`sec:verticalext-order`) is Key.lean, Reads.lean and Descent.lean. "Every marked generator
receives a filler" (`sec:verticalext-totality`) is ReadsLater.lean, Totality.lean, Functor.lean and Trivial.lean.

## Background

The following notions of other files appear in the statements below.

The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion
(Globular/Completion.lean, `def:completion`): a globular extension with a morphism of globular
extensions to every globular extension and exactly one two-cell between every two such morphisms.
The morphism `base : Θ → M` is the blueprint's `λ`. A presentation `P : RelCellular base` of `λ` as
a relative cellular morphism (Cellular/Tower.lean, `def:rel-cellular`) is a cellular tower from `Θ`,
whose step `n` adjoins exactly the fillers of filler data `K_n = (I_n, p_n, h_n)`
(`P.tower.fillers n`, with index set `I_n = (P.tower.fillers n).Index`), together with a colimit
cocone with vertex `M` whose leg at `0` is `λ`. A generator of `P` (`P.tower.Gen`) is a pair
`(n, i)` with `i ∈ I_n`, and `P.genArity g` is its arity, an object of `Θ`
(`def:presentation-generators`). A globular sum structure on an object `Z` (`GlobularSumOn Θ Z`,
Globular/GlobularSumOn.lean, `def:globular-sum-structure`) is a table `T` with cells of `Z` that form
a colimit cocone under the diagram of `T`. The presented extension `𝓜` of `(P, s)`
(`PresentedExt.ofRelCellular base P s`, PresentedComplexes/Presented.lean,
`def:presented-of-relcellular`) is `M` with base `λ` and one generator for each generator of `P`.

A presented extension over `Θ` (`PresentedExt Θ`, `def:presented-extension`) is a globular extension
`E.ext` with sets `Gen_{T,n}` (`E.Gen T n`) of generators of arity table `T` and dimension `n`. A
morphism of presented extensions `σ : E → E'` (`PresentedExt.Hom E E'`,
PresentedComplexes/PresentedHom.lean, `def:presented-hom`) consists of a morphism of globular
extensions `σ.map` and an injective map of generators `σ.gen`, compatible with the bases and the
outputs. A globular extension `C` is cellular over `Θ` (`IsCellularOver Θ C`, Cellular/Tower.lean,
`def:cellular-over`) if `Θ` is a globular completion and some morphism of globular extensions
`Θ → C` is relative cellular. An isomorphism in the category `Ext` of globular extensions
(`Iso (C := extCat)`, `def:ext-cat` and `def:iso`) is a pair of inverse morphisms of globular
extensions; `e.hom` is its forward morphism.

The hypothesis `hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)` says that the set of all generators of `𝓐` has the
dimension property (`def:generator-dimension-property`), and `χ : AdmissibleContraction 𝓐.ext` is an admissible
contraction of `𝓐` (`def:admissible-contraction`), which assigns to every admissible pair of cells of every
representable `D^U_𝓐` a filler. For a morphism of presented extensions `υ : 𝓐 → E`, the operations `𝒪^υ = υ_♯O(χ)`
(`AraCoherator.extensionOps χ υ`, AraCoherator/FormalOps.lean, `def:extension-ops`) are the composition operations of
`E` along `υ`. The filler set `Φ^𝓐` (`AraCoherator.coheratorFillerSet hΘ hA χ`, CoheratorFillers/Recursion.lean,
`def:coherator-filler-set`) is a filler set on `𝓐` for the operations `𝒪^id` along the identity.

The constructions of the chapter used below are recalled from VerticalExtension/Stages.lean and
VerticalExtension/UnionFillers.lean. The stage `VerticalExt.stage hΘ hA χ P s r` is the stage for vertical fillers
`(𝓝_r, υ_r, Φ_r, V_r)` of `def:vertical-stages`: a presented extension `𝓝_r`, a morphism `υ_r : 𝓐 → 𝓝_r`, a filler set
`Φ_r` on `𝓝_r` for `𝒪^{υ_r}`, and an assignment `V_r` of vertical fillers. Stage `0` is `𝓐` extended by `𝓜` with the
filler set `Φ^𝓐` read along its leg `ϖ⁰_{0,∞}`, and stage `r + 1` is the next stage of stage `r`. The vertical extension
`𝓝(𝓜)` is the chosen colimit of the stages, with legs `ϖ_{r,∞} : 𝓝_r → 𝓝(𝓜)`, and
`VerticalExt.fromCoherator hΘ hA χ P s` is `υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞}` (`def:vertical-extension-morphisms` (1)). A stage
`(E, υ, Φ, V)` is sound (`Stage.IsSound`, VerticalExtension/StepSound.lean, `def:sound-stage`) if `Φ` is consistent, `Φ`
is defined at every marked formal coherence `(υ X₀, S)`, and at every marked generator `(X, S)` at which `V` is defined
the datum of `J_S` is compatible at the faces of `φ_X` relative to `Φ` and the output of `V(X, S)` fills the vertical
pair of `(X, S)` relative to `Φ`.

A filler set `Φ` on a presented extension `E` for composition operations `O` (`FillerSet E O`,
RelativeCylinder/FillerSets.lean, `def:filler-set`) assigns to every marked generator `(X, S)`, with
`X ∈ Gen_{T,n}` and `S` a marking of `T`, either nothing or an `(n+2)`-cell `Φ(X, S)` of the chosen
relative cylinder `J_S` (`relCyl O S`, `def:chosen-relative-cylinder`). In Lean the value is the
optional cell `Φ.val X S`, and `(Φ.val X S).isSome` says that `Φ` is defined at `(X, S)`. The filler
set `Φ` is consistent (`FillerSet.IsConsistent`, RelativeCylinder/Fillers.lean,
`def:consistent-filler-set`) if each of its values `Φ(X, S)` is a filler of `(X, S)` relative to
`Φ`. For a morphism of presented extensions `σ : E → E'`, composition operations `O'` on `E'` and a
proof `hO` of `σ_♯O = O'`, a filler set `Φ'` on `E'` for `O'` extends `Φ` along `σ`
(`FillerSet.Extends σ hO Φ Φ'`, `def:filler-set-read` (2)) if, at every marked generator `(X, S)` of
`E` at which `Φ` is defined, `Φ'` is defined at `(σX, S)` with the value `ζ̄^σ_S(Φ(X, S))`, the
image of `Φ(X, S)` under the comparison of relative cylinders along `σ`. The reading
`σ_!Φ = Φ.read σ hO` (`def:filler-set-read` (1)) is the filler set on `E'` for `O'` that is defined
exactly at the marked generators `(σX, S)` at which `Φ` is defined at `(X, S)`, with these values.

A pair `(Z, A)` over `E` relative to a model `B` (`ComplexPair E.ext B`, PresentedComplexes/Pairs.lean,
`def:complex-pair`) is a complex `Z` relative to `B`, with base map `B → Z` and a presentation of it, and a closed set
`A` of indices of the presentation; a pair of complexes is the case where `B` is the empty model. That `Φ` is defined
at every marked generator is written `Φ.IsTotal` (`FillerSet.IsTotal`, RelativeCylinder/FillerSets.lean,
`def:filler-set-defined-everywhere`). A
cylinder of `(Z, A)` relative to `Φ` (`FillerSet.PairCylinder hΘ Φ Q`,
RelativeCylinder/PairCylinder.lean, `def:pair-cylinder`) is a complex with a cylinder datum for
`(Z, A)` that is compatible relative to `Φ`, through which every compatible cylinder datum for
`(Z, A)` factors by exactly one morphism of models, and whose presentation attaches exactly the
cells of that datum. A relative cylinder functor for the family of the chosen relative cylinders
`J_{T,S}` (`Model.RelCylFunctor`, RelativeCylinder/Functors.lean, `def:relative-cylinder-functor`)
assigns to every morphism of models `w : D^{T'} → D^T` and markings `S` of `T` and `S'` of `T'` with
`S' = w^{-1}⟨⟨S⟩⟩` a morphism of models `Cyl(w) : J_{T',S'} → J_{T,S}` that commutes with the
bottoms and the tops, preserves identities and composites, and sends the middle cell at the main
disk of a point table to the middle cell at the corresponding mark.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.VerticalExtension

open CategoryTheory Globular Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

/-- **The vertical extension** (blueprint `def:vertical-extension`). Let `Θ` be a globular completion, `𝓐`
a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P`
a presentation of a morphism of globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower,
and `s` a family of globular sum structures on the arities of the generators of `P`. The vertical extension `𝓝(𝓜)` of
the presented extension `𝓜` of `(P, s)` is the chosen colimit of the chain of the stages `𝓝_r` and the steps
`ϖ_r : 𝓝_r → 𝓝_{r+1}`, a presented extension over `Θ`. -/
noncomputable abbrev extension (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) : PresentedExt Θ :=
  VerticalExt.extension hΘ hA χ P s

/-- **The filler set of the vertical extension** (blueprint `def:vertical-fillers`). For `Θ`, `𝓐`, `χ`, `P` and
`s` as in `extension`, this is the filler set `Φ_∞` on `𝓝(𝓜)` for the operations `𝒪^{υ_∞}`. It is defined at a marked
generator `(Y, S)` exactly when there are a natural number `r` and a generator `X` of the stage `𝓝_r` with
`ϖ_{r,∞} X = Y` at which the filler set `Φ_r` of the stage is defined. Its value there is
`Φ_∞(Y, S) = ζ̄^{ϖ_{r,∞}}_S(Φ_r(X, S))` for a chosen such pair `(r, X)`; the value does not depend on the choice
(`lem:vertical-fillers` (b)). -/
noncomputable abbrev fillers (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    FillerSet (VerticalExt.extension hΘ hA χ P s)
      (AraCoherator.extensionOps χ (VerticalExt.fromCoherator hΘ hA χ P s)) :=
  VerticalExt.fillers hΘ hA χ P s

/-- **The vertical extension is cellular** (blueprint `thm:vertical-extension-cellular`). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of a morphism of globular extensions `λ : Θ → M` as a relative cellular
morphism by a cellular tower, and `s` a family of globular sum structures on the arities of the generators of `P`.
Then the globular extension underlying the vertical extension `𝓝(𝓜)` is cellular over `Θ`. The other assertions of the
blueprint theorem are part of the data of `extension`, `inclusion` and `VerticalExt.fromCoherator`
(`rem:vertical-extension`). -/
theorem isCellularOver_extension (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    IsCellularOver Θ (VerticalExt.extension hΘ hA χ P s).ext :=
  VerticalExt.isCellularOver_extension hΘ hA χ P s

/-- **The inclusion of `𝓜` into the vertical extension** (blueprint `def:vertical-extension-morphisms` (2)). For `Θ`,
`𝓐`, `χ`, `P` and `s` as in `extension`, this is the morphism of presented extensions `ῑ = ϖ_{0,∞} ∘ i : 𝓜 → 𝓝(𝓜)`,
where `i : 𝓜 → 𝓝₀(𝓜)` is the inclusion of `𝓜` into `𝓐` extended by `𝓜` and `ϖ_{0,∞}` is the leg of the vertical
extension at the stage `0`. -/
noncomputable abbrev inclusion (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    PresentedExt.Hom (PresentedExt.ofRelCellular base P s) (VerticalExt.extension hΘ hA χ P s) :=
  VerticalExt.inclusion hΘ hA χ P s

/-- **The stages of the vertical extension are sound** (blueprint `thm:vertical-extension` (a)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `P` a presentation of a morphism of globular extensions `λ : Θ → M` as a relative
cellular morphism by a cellular tower, and `s` a family of globular sum structures on the arities of the generators of
`P`. For every natural number `r`, the stage `(𝓝_r, υ_r, Φ_r, V_r)` is sound. -/
theorem stage_isSound (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (r : Nat) :
    (VerticalExt.stage hΘ hA χ P s r).IsSound hΘ hA :=
  VerticalExt.stage_isSound hΘ hA χ P s r

/-- **The filler set of the vertical extension is consistent** (blueprint `thm:vertical-extension` (b), first
half). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of globular extensions `λ : Θ → M` as
a relative cellular morphism by a cellular tower, and `s` a family of globular sum structures on the arities of the
generators of `P`. Then the filler set `Φ_∞` is consistent: at every marked generator `(Y, S)` of `𝓝(𝓜)` at which
`Φ_∞` is defined, the value `Φ_∞(Y, S)` is a filler of `(Y, S)` relative to `Φ_∞`. -/
theorem isConsistent_fillers (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    FillerSet.IsConsistent hΘ (VerticalExt.fillers hΘ hA χ P s) :=
  VerticalExt.isConsistent_fillers hΘ hA χ P s

/-- **The filler set of the vertical extension extends the filler set `Φ^𝓐` of `𝓐`** (blueprint
`thm:vertical-extension` (b), second half). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of
globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower, and `s` a family of globular sum
structures on the arities of the generators of `P`. Then `Φ_∞` extends `Φ^𝓐` along `υ_∞ : 𝓐 → 𝓝(𝓜)`, for the
operations `𝒪^id` on `𝓐` and `𝒪^{υ_∞}` on `𝓝(𝓜)`: at every marked generator `(X₀, S)` of `𝓐` at which `Φ^𝓐` is
defined, the filler set `Φ_∞` is defined at `(υ_∞ X₀, S)` with the value `ζ̄^{υ_∞}_S(Φ^𝓐(X₀, S))`. The argument
`VerticalExt.fromCoherator_ops` is the equation `(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}`. -/
theorem fillers_extends_coherator (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    FillerSet.Extends (VerticalExt.fromCoherator hΘ hA χ P s) (VerticalExt.fromCoherator_ops hΘ hA χ P s)
      (AraCoherator.coheratorFillerSet hΘ hA χ) (VerticalExt.fillers hΘ hA χ P s) :=
  VerticalExt.fillers_extends_coherator hΘ hA χ P s

/-- **Every marked generator receives a filler** (blueprint `thm:vertical-total` (a)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of a morphism of globular extensions `λ : Θ → M` as a relative cellular
morphism by a cellular tower, and `s` a family of globular sum structures on the arities of the generators of `P`.
Then the filler set `Φ_∞` is defined at every marked generator `(X, S)` of the vertical extension `𝓝(𝓜)`, with
`X ∈ Gen_{T,n}` and `S` a marking of `T`. -/
theorem fillers_isSome (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    (VerticalExt.fillers hΘ hA χ P s).IsTotal :=
  VerticalExt.fillers_isSome hΘ hA χ P s

/-- **A relative cylinder functor on the vertical extension**, the cylinder of a pair (blueprint
`cor:vertical-relative-cylinder-functor` (a)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism
of globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower, and `s` a family of globular
sum structures on the arities of the generators of `P`. Then, for every model `B` of `𝓝(𝓜)`, every pair `(Z, A)` over
`𝓝(𝓜)` relative to `B`, here `Q`, has a cylinder relative to `Φ_∞`. -/
theorem nonempty_pairCylinder (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ =>
    True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {B : Mod (VerticalExt.extension hΘ hA χ P s).ext}
    (Q : ComplexPair (VerticalExt.extension hΘ hA χ P s).ext B) :
    Nonempty (FillerSet.PairCylinder hΘ (VerticalExt.fillers hΘ hA χ P s) Q) :=
  VerticalExt.nonempty_pairCylinder hΘ hA χ P s Q

/-- **The relative cylinder functor of the vertical extension** (blueprint `def:vertical-relative-cylinder-functor`; its
morphisms are described in `cor:vertical-relative-cylinder-functor` (b)). For `Θ`, `𝓐`, `χ`, `P` and `s` as in
`extension`, this is a relative cylinder functor for the family of the chosen relative cylinders `J_{T,S}` over `𝓝(𝓜)`
and `𝒪^{υ_∞}`. Its morphism at a morphism of models `w : D^{T'} → D^T` of `𝓝(𝓜)`, for markings `S` of `T` and `S'` of
`T'` with `S' = w^{-1}⟨⟨S⟩⟩`, is

  `Cyl(w) = lift_{J_{T',S'}}(β ∘ w, θ ∘ w, e ↦ μ^S_{w(e)}) : J_{T',S'} → J_{T,S}`,

where `(β, θ, μ)` is the datum of `J_{T,S}` and `μ^S_ψ` is the canonical cell of `J_{T,S}` at `ψ`
relative to `Φ_∞`. It is the relative cylinder functor of the filler set `Φ_∞`
(`def:filler-set-relative-cylinder-functor`, `VerticalExt.relCylFunctor_def`). -/
noncomputable abbrev relCylFunctor (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _
    => True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    Model.RelCylFunctor (AraCoherator.extensionOps χ (VerticalExt.fromCoherator hΘ hA χ P s))
      (fun _ S => relCyl (AraCoherator.extensionOps χ (VerticalExt.fromCoherator hΘ hA χ P s)) S) :=
  VerticalExt.relCylFunctor hΘ hA χ P s

/-- **The vertical extension when no generator is adjoined**, the isomorphism (blueprint
`prop:vertical-extension-trivial` (c)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `λ : Θ → M` a morphism of globular
extensions with a presentation `P` as a relative cellular morphism by a cellular tower whose filler data
`K_n = (I_n, p_n, h_n)` satisfy `I_n = ∅` for every `n ≥ 0`, and `s` a family of globular sum structures on the
arities of the generators of `P`. Then there is an isomorphism `𝓐 → 𝓝(𝓜)` in the category of globular extensions whose
forward morphism is the morphism of globular extensions underlying `υ_∞`. The hypothesis `hP` states `I_n = ∅` as a
map from `I_n` to `False`. -/
theorem isIso_fromCoherator (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (hP : ∀ n : Nat, (P.tower.fillers n).Index → False) :
    ∃ e : Iso (C := extCat) 𝓐.ext (VerticalExt.extension hΘ hA χ P s).ext,
      e.hom = (VerticalExt.fromCoherator hΘ hA χ P s).map :=
  VerticalExt.isIso_fromCoherator hΘ hA χ P s hP

/-- **The vertical extension when no generator is adjoined**, the filler set (blueprint
`prop:vertical-extension-trivial` (b)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `λ : Θ → M` a morphism of globular
extensions with a presentation `P` as a relative cellular morphism by a cellular tower whose filler data
`K_n = (I_n, p_n, h_n)` satisfy `I_n = ∅` for every `n ≥ 0`, and `s` a family of globular sum structures on the
arities of the generators of `P`. Then the filler set of the vertical extension is the filler set `Φ^𝓐` read along
`υ_∞`:

  `Φ_∞ = (υ_∞)_!Φ^𝓐`.

The hypothesis `hP` states `I_n = ∅` as a map from `I_n` to `False`, and the reading is formed with
the equation `(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}` (`VerticalExt.fromCoherator_ops`). -/
theorem fillers_eq_read (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (hP : ∀ n : Nat, (P.tower.fillers n).Index → False) :
    VerticalExt.fillers hΘ hA χ P s
      = (AraCoherator.coheratorFillerSet hΘ hA χ).read (VerticalExt.fromCoherator hΘ hA χ P s)
          (VerticalExt.fromCoherator_ops hΘ hA χ P s) :=
  VerticalExt.fillers_eq_read hΘ hA χ P s hP

end HomotopyHypothesis.VerticalExtension
