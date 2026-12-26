import HomotopyHypothesis.CoheratorCylinders.Coherators
import HomotopyHypothesis.CoheratorCylinders.FillerSet

/-!
# Relative cylinders over coherators

This is the front file of the chapter "Relative cylinders over coherators" (blueprint chapter
`ch:coheratorcylinders`). Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions (the
variable `base`) with a presentation `P` as a relative cellular morphism by a cellular tower, `s` a family of globular
sum structures on the arities of the generators of `P`, and `κ` a global contraction of `C`. Let `𝓝(C)` be the
vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`. The
chapter defines the retraction `q_κ : 𝓝(C) → C` of the vertical extension for `κ`, a left inverse of the inclusion
`ῑ : C → 𝓝(C)`. It characterizes `q_κ` by three conditions, and it proves that `q_κ` carries the operations `O^{υ_∞}`
of the vertical extension to the composition operations `O_κ` of `κ`. For morphisms of globular extensions
`σ : C → E'` and `ρ : E' → C` with `ρ ∘ σ = id_C`, it carries a relative cylinder functor from `E'` to `C` along `ρ`.
With `E' = 𝓝(C)`, `σ = ῑ` and `ρ = q_κ`, this gives the relative cylinder functor of `κ`, for the chosen relative
cylinders over `C` and `O_κ`. Its filler set on the presented extension `E_{P,s}` of `(P, s)` is consistent and defined
at every marked generator, so every pair over `C` relative to a model has a cylinder relative to it. It follows that a
cellular globular extension has a relative cylinder functor for the composition operations of each of its global
contractions, and that every coherator has one for the composition operations of some global contraction; in
particular every Ara coherator over a globular completion has one (`thm:ara-is-coherator`). Through `FillerSet.lean`
this file imports the whole chapter.

The file re-exports three constructions and restates eleven results of the chapter: the retraction `q_κ`
(`def:vertical-retraction`); its characterization (`thm:vertical-retraction` (a), with its displayed equation
`q_κ ∘ ῑ = id_C` as a second statement, and (b)); the equation of operations (`cor:retraction-operations`); the
composites, reversals and identity cells of `κ` computed along `q_κ` (`cor:retraction-composites` (a), (b) and (c),
and (d)); the relative cylinder functor along a retraction (`def:relative-cylinder-functor-along`); the relative
cylinder functor of `κ` (`def:contraction-relative-cylinder-functor`); the two statements about coherators
(`cor:coherators-relative-cylinder-functor` (a) and (b)); part (b) of `cor:contraction-filler-set`; and the cylinders
of pairs relative to the filler set of the relative cylinder functor of `κ` (`thm:contraction-pair-cylinders`). Each
of them lies in the namespace `HomotopyHypothesis.CoheratorCylinders` and is defined or proved by a declaration of the
file of its section, with the same hypotheses and the same conclusion. That declaration has the same last name
component in the namespace `HomotopyHypothesis.Globular.VerticalExt` for the results on `q_κ`; for the others it is
`Model.RelCylFunctor.alongRetraction`, `GlobalContraction.relCylFunctor`, `GlobalContraction.nonempty_relCylFunctor`,
`IsCoherator.exists_relCylFunctor`, `IsCoherator.exists_fillerSet` and `GlobalContraction.nonempty_pairCylinder`. The
blueprint `\lean{}` tags of these results name the declarations of this file; the tags of the three definitions also
name the declarations they re-export. Part (a) of `cor:contraction-filler-set` is
`GlobalContraction.isConsistent_fillerSet`, not restated.

The file does not restate the definitions of the chapter other than `q_κ` and the two relative cylinder functors: the
retractions of the vertical extension for `κ` (`def:retraction-for`, `VerticalExt.IsRetractionFor`), the fillers of
`κ` along a morphism (`def:contraction-fillers`), the stages of the retraction (`def:retraction-stages`) and the
morphisms along a retraction (`def:functor-along-retraction`).

The statements depart from the blueprint in form only. The relative cylinder functor along a retraction and the relative
cylinder functor of `κ` are definitions, `relCylFunctorAlong` and `relCylFunctor`, as in the blueprint. Their conditions
are `thm:functor-along-retraction`, proved in `FunctorAlong.lean`, and the equation
`thm:contraction-relative-cylinder-functor` holds by definition (`GlobalContraction.relCylFunctor_def` in
`Coherators.lean`, `rem:contraction-relative-cylinder-functor-formal`). The existence of a cylinder of a pair, of a
relative cylinder functor and of a filler set are stated as propositions, with `Nonempty` or `∃`. Parts (b) and (c) of
`cor:retraction-composites` are one conjunction, as in the corresponding result of the chapter "Ara coherators"
(`rem:retraction-composites`). Where a formal proof departs from the blueprint proof, the module docstring of the file
of its section says so.

The proof of `nonempty_pairCylinder` is `lem:filler-set-defined-everywhere` (b)
(`FillerSet.nonempty_pairCylinder_of_total`, in `RelativeCylinder/Functors.lean`) for the filler set of the relative
cylinder functor of `κ`, whose two hypotheses are part (a) of `cor:contraction-filler-set`. No declaration of this file
depends on `sorry`.

The sections of the chapter are formalized in the following files. "The retraction of the vertical extension"
(`sec:coheratorcylinders-retraction`) is Retraction.lean and RetractionProperties.lean. "Relative cylinder functors
along a retraction" (`sec:coheratorcylinders-functors`) is FunctorAlong.lean. "Coherators have relative cylinder
functors" (`sec:coheratorcylinders-coherators`) is Coherators.lean, and its last subsection, "The filler set of a
coherator", is FillerSet.lean.

## Background

The following notions of other files appear in the statements below. In Lean, `GlobularFunctor.comp g f` is the
composite `g ∘ f` of morphisms of globular extensions and `GlobularFunctor.id C` is `id_C`. For a type `X`, the
proposition `Nonempty X` says that `X` has a member; it states the existence of data such as a cylinder or a relative
cylinder functor.

The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (Globular/Completion.lean,
`def:completion`). A presentation `P : RelCellular base` of `λ` as a relative cellular morphism (Cellular/Tower.lean,
`def:rel-cellular`) is a cellular tower from `Θ` with a colimit cocone with vertex `C` whose leg at `0` is `λ`. A
generator of `P` (`P.tower.Gen`) has an arity `P.genArity g`, an object of `Θ` (`def:presentation-generators`), and a
globular sum structure on an object (`GlobularSumOn`, Globular/GlobularSumOn.lean, `def:globular-sum-structure`) is a
table with cells of the object that form a colimit cocone under the diagram of the table. A global contraction `κ` of
`C` (`GlobalContraction C`, Coherator/Coherator.lean, `def:global-contraction`) assigns a filler to every parallel pair
of cells of `C`, and `κ.compositionOps` is the family `O_κ = O(χ_κ)` of its composition operations, those
generated by its admissible contraction `χ_κ` (AraCoherator/GeneratedOps.lean, `def:gc-composition-ops`). A globular
extension is cellular (`IsCellular`, Cellular/Tower.lean, `def:cellular`) if it is cellular over some globular
completion. A coherator (`IsCoherator`,
Coherator/Coherator.lean, `def:coherator`) is a cellular globular extension in which every parallel pair has a filler.

The standard Ara coherator `𝓕` over `Θ` (`AraCoherator.standard Θ`, AraCoherator/Stages.lean,
`def:std-ara-coherator`) is a presented extension over `Θ`; `AraCoherator.hasDimensionProperty Θ` is the proof that its
generators have the dimension property (`lem:std-ara-dimension-property` (b)), and `AraCoherator.formalContraction hΘ`
is its formal contraction `χ_𝓕`, an admissible contraction of `𝓕` (AraCoherator/FormalOps.lean,
`def:formal-contraction`). The vertical extension `𝓝(C)` of `(P, s)` over `𝓕` and `χ_𝓕`
(`VerticalExt.extension hΘ hA χ P s` with `hA = AraCoherator.hasDimensionProperty Θ` and `χ = χ_𝓕`,
VerticalExtension/Stages.lean, `def:vertical-extension`) is a presented extension over `Θ`, and `.ext` is its globular
extension. It is the chosen colimit of its stages `𝓝_r`, with legs `ϖ_{r,∞}`. Its inclusion `ῑ`
(`VerticalExt.inclusion hΘ hA χ P s`, `def:vertical-extension-morphisms`) is a morphism of presented extensions from
the presented extension of `(P, s)`, whose globular extension is `C`, so that `(VerticalExt.inclusion hΘ hA χ P s).map`
is the morphism of globular extensions `ῑ : C → 𝓝(C)`. The morphism `υ_∞ : 𝓕 → 𝓝(C)`
(`VerticalExt.fromCoherator hΘ hA χ P s`) is a morphism of presented extensions. For a morphism of presented extensions
`υ` out of `𝓕`, the composition operations `O^υ = υ_♯O(χ_𝓕)` of its target are
`AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) υ` (AraCoherator/FormalOps.lean, `def:extension-ops`).
The filler set `Φ_∞ = VerticalExt.fillers hΘ hA χ P s` (VerticalExtension/UnionFillers.lean, `def:vertical-fillers`)
is a filler set on `𝓝(C)` for `O^{υ_∞}`. From `Retraction.lean`: a morphism of globular extensions `q : 𝓝(C) → C` is a
retraction of the vertical extension for `κ` (`VerticalExt.IsRetractionFor hΘ P s κ q`, `def:retraction-for`) if
(i) `q ∘ ῑ = id_C`, (ii) `q ∘ υ_∞ = ind_{λ,χ_κ}`, the morphism induced over `λ` by the admissible contraction `χ_κ` of
`κ` (`def:induced-morphism`), and (iii) for every `r ≥ 0` the morphism `q ∘ ϖ_{r+1,∞}` extends `q ∘ ϖ_{r,∞}` along
the step `ϖ_r`, carrying the filler adjoined for each due vertical pair to the filler that `κ` assigns to the image of
that pair.

Composition operations `O` on a globular extension (`CompositionOps`, Coherator/CompositionOps.lean,
`def:composition-operations`) compute, in every model `Y`, composites `m ∗_j x` and `x ∗_j m`, reversals `m⁻¹` and
identity cells `1_y` (`O.whiskerL`, `O.whiskerR`, `O.reversal`, `O.identity`; `def:ops-composites` and
`def:ops-identity-cells`). Their image along a morphism `ρ` is `ρ_♯O = O.image ρ` (`def:ops-image`). For a morphism
of globular extensions `ρ : E → C` and a model `Y` of `C`, the restriction `ρ^*Y` is `restrictModel ρ Y`
(Restriction/Restrict.lean, `def:restrict-model`). The map `Presheaf.cellToRestrict ρ Y.val` reads a cell `y` of `Y` as the cell `ȳ` of `ρ^*Y`,
and `Presheaf.cellOfRestrict ρ Y.val` is its inverse (Globular/RestrictCell.lean, `def:cell-to-restrict`). For natural
numbers `a < b` (the proof `h`) and a `b`-cell `x` of `Y`, the cell `cellFace Y.val h e x` is the face
`σ_{a,b}^* x` when `e = Globe.Face.sigma` and `τ_{a,b}^* x` when `e = Globe.Face.tau` (Coherator/FacesAndElements.lean,
`def:iterated-face`); `Y.val.src` and `Y.val.tgt` are the source and the target.

A relative cylinder functor (`Model.RelCylFunctor`, RelativeCylinder/Functors.lean, `def:relative-cylinder-functor`)
for the family `fun _ S => relCyl O S` of the chosen relative cylinders `J_{T,S}` over a globular extension with
composition operations `O` (`def:chosen-relative-cylinder`) assigns to every morphism of models `w : D^{T'} → D^T` and
all markings `S` of `T` and `S'` of `T'` with `S' = w^{-1}⟨⟨S⟩⟩` a morphism of models `Cyl(w) : J_{T',S'} → J_{T,S}`.
These morphisms commute with the bottoms and the tops, preserve identities and composites, and send the middle cell at
the main disk of a point table to the middle cell at the corresponding mark.

A presented extension `E'` over `Θ` (`PresentedExt Θ`, PresentedComplexes/Presented.lean, `def:presented-extension`) is
a globular extension `E'.ext` with generators, each with an arity table, a dimension and a cell; the presented extension
`E_{P,s}` of `(P, s)` is `PresentedExt.ofRelCellular base P s` (`def:presented-of-relcellular`), whose globular
extension is `C` by definition. A filler set `Φ` on `E'` for composition operations `O'` (`FillerSet E' O'`,
RelativeCylinder/FillerSets.lean, `def:filler-set`) assigns to every marked generator `(X, S)`, with `X` of arity table
`T` and dimension `n`, either nothing or an `(n + 2)`-cell of `J_{T,S}`. It is consistent (`FillerSet.IsConsistent hΘ
Φ`, RelativeCylinder/Fillers.lean, `def:consistent-filler-set`) if each of its cells is a filler of its marked
generator relative to `Φ`, and `Φ.IsTotal` says that `Φ` is defined at every marked generator
(`def:filler-set-defined-everywhere`). The filler set `Φ_F` of a relative cylinder functor `F` on `(E'.ext, O')`
(`F.fillerSet E' hΘ`, RelativeCylinder/FunctorFillerSet.lean, `def:functor-filler-set`) assigns to a marked generator
`(X, S)` the image under the morphism of `F` at the point morphism of the output of `X` of the middle cell at the main
disk. A pair over `C` relative to a model `B` (`ComplexPair C B`,
PresentedComplexes/Pairs.lean, `def:complex-pair`) is a model `Z` with a morphism of models `i_Z : B → Z`, a
presentation of `i_Z` as a relative cell complex and a closed set `A` of indices of that presentation. A cylinder of the
pair relative to `Φ` (`FillerSet.PairCylinder hΘ Φ Q`, RelativeCylinder/PairCylinder.lean, `def:pair-cylinder`) is a
complex relative to `B` with a cylinder datum for the pair that is compatible relative to `Φ`; its base map is the
bottom of the datum composed with `i_Z`, every compatible cylinder datum for the pair factors through it by exactly one
morphism of models, and its presentation attaches exactly the cells of its datum.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CoheratorCylinders

open CategoryTheory Globular Model

variable {Θ C : GlobularExtension} {base : GlobularFunctor Θ C}

/-- **The retraction of the vertical extension** (blueprint `def:vertical-retraction`). Let `Θ` be a globular
completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative cellular morphism, `s`
a family of globular sum structures on the arities of the generators of `P`, and `κ` a global contraction of `C`. Let
`𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ` with its formal contraction
`χ_𝓕`. The retraction `q_κ : 𝓝(C) → C` of the vertical extension for `κ` is the morphism of globular extensions out
of the chosen colimit of the stages `𝓝_r` with `q_κ ∘ ϖ_{r,∞} = q_{κ,r}` for every `r ≥ 0`, where
`q_{κ,r} : 𝓝_r → C` are the stages of the retraction (`def:retraction-stages`). -/
noncomputable abbrev retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) :
    GlobularFunctor
      (VerticalExt.extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext
      C :=
  VerticalExt.retraction hΘ P s κ

/-- **Characterization of the retraction**, existence (blueprint `thm:vertical-retraction` (a)). For `Θ`, `λ`,
`P`, `s` and `κ` as in `retraction`, with the vertical extension `𝓝(C)` over the standard Ara coherator `𝓕` and its
formal contraction `χ_𝓕`, the morphism `q_κ` is a retraction of the vertical extension for `κ`
(`def:retraction-for`). -/
theorem isRetractionFor_retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) :
    VerticalExt.IsRetractionFor hΘ P s κ (VerticalExt.retraction hΘ P s κ) :=
  VerticalExt.isRetractionFor_retraction hΘ P s κ

/-- **The retraction is a left inverse of the inclusion** (the displayed equation of blueprint
`thm:vertical-retraction` (a)). For `Θ`, `λ`, `P`, `s` and `κ` as in `retraction`, with the vertical extension `𝓝(C)`
over the standard Ara coherator `𝓕` and its formal contraction `χ_𝓕`, we have `q_κ ∘ ῑ = id_C`. -/
theorem retraction_comp_inclusion (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) :
    GlobularFunctor.comp (VerticalExt.retraction hΘ P s κ)
      (VerticalExt.inclusion hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).map
      = GlobularFunctor.id C :=
  VerticalExt.retraction_comp_inclusion hΘ P s κ

/-- **Characterization of the retraction**, uniqueness (blueprint `thm:vertical-retraction` (b)). For `Θ`, `λ`,
`P` and `s` as in `retraction`, with the vertical extension `𝓝(C)` over the standard Ara coherator `𝓕` and its
formal contraction `χ_𝓕`, a global contraction `κ` of `C`, and a morphism of globular extensions `q : 𝓝(C) → C` that
is a retraction of the vertical extension for `κ` (the hypothesis `hq`), we have `q = q_κ`. -/
theorem eq_retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {κ : GlobalContraction C}
    {q : GlobularFunctor
      (VerticalExt.extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C}
    (hq : VerticalExt.IsRetractionFor hΘ P s κ q) :
    q = VerticalExt.retraction hΘ P s κ :=
  VerticalExt.eq_retraction hΘ P s hq

/-- **The retraction carries the operations of the vertical extension to those of `κ`** (blueprint
`cor:retraction-operations`). For `Θ`, `λ`, `P`, `s` and `κ` as in `retraction`, with the vertical extension `𝓝(C)`
over the standard Ara coherator `𝓕` and its formal contraction `χ_𝓕`, and its operations `O^{υ_∞} = (υ_∞)_♯O(χ_𝓕)`,
we have `(q_κ)_♯O^{υ_∞} = O_κ`. -/
theorem image_extensionOps_retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) :
    (AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (VerticalExt.fromCoherator hΘ
      (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).image
      (VerticalExt.retraction hΘ P s κ) = κ.compositionOps :=
  VerticalExt.image_extensionOps_retraction hΘ P s κ

/-- **Composites of `κ` computed along the retraction**, left composites (blueprint `cor:retraction-composites`
(a)). Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a
global contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over
`Θ` with its formal contraction `χ_𝓕`, and `O^{υ_∞}` its operations. Let `Y` be a model of `C`, let `j < b` be natural
numbers, and let `m` be a `(j + 1)`-cell and `x` a `b`-cell of `Y` such that the source of `m` is the face
`τ_{j,b}^* x` (the hypothesis `hc`). Then the composite `m ∗_j x` computed with `O_κ` (`def:ops-composites`) is the
composite `m̄ ∗_j x̄` computed with the operations `O^{υ_∞}` in the restriction `q_κ^*Y`, read as a cell of `Y`. -/
theorem whiskerL_retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) (Y : Mod C) {j b : Nat}
    (h : j < b) (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b) (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    κ.compositionOps.whiskerL Y h m x
      = Presheaf.cellOfRestrict (VerticalExt.retraction hΘ P s κ) Y.val
          ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (VerticalExt.fromCoherator hΘ
            (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).whiskerL
            (restrictModel (VerticalExt.retraction hΘ P s κ) Y) h
            (Presheaf.cellToRestrict (VerticalExt.retraction hΘ P s κ) Y.val m)
            (Presheaf.cellToRestrict (VerticalExt.retraction hΘ P s κ) Y.val x)) :=
  VerticalExt.whiskerL_retraction hΘ P s κ Y h m x hc

/-- **Composites of `κ` computed along the retraction**, right composites and reversals (blueprint
`cor:retraction-composites` (b) and (c)). Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular
extensions with a presentation `P` as a relative cellular morphism, `s` a family of globular sum structures on the
arities of the generators of `P`, `κ` a global contraction of `C`, and `Y` a model of `C`. Let `𝓝(C)` be the vertical
extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`, and `O^{υ_∞}`
its operations.

(b) Let `j < b` be natural numbers, and let `x` be a `b`-cell and `m` a `(j + 1)`-cell of `Y` such that the face
`σ_{j,b}^* x` is the target of `m`. Then the composite `x ∗_j m` computed with `O_κ` (`def:ops-composites`) is the
composite `x̄ ∗_j m̄` computed with the operations `O^{υ_∞}` in the restriction `q_κ^*Y`, read as a cell of `Y`.

(c) Let `j ≥ 0` and let `m` be a `(j + 1)`-cell of `Y`. Then the reversal `m⁻¹` computed with `O_κ` is the reversal
of `m̄` computed with `O^{υ_∞}` in `q_κ^*Y`, read as a cell of `Y`.

The conclusion is the conjunction of (b) and (c) (`rem:retraction-composites`). -/
theorem whiskerR_reversal_retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) (Y : Mod C) :
    (∀ {j b : Nat} (h : j < b) (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
        (_ : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m),
        κ.compositionOps.whiskerR Y h x m
          = Presheaf.cellOfRestrict (VerticalExt.retraction hΘ P s κ) Y.val
              ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (VerticalExt.fromCoherator hΘ
                (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).whiskerR
                (restrictModel (VerticalExt.retraction hΘ P s κ) Y) h
                (Presheaf.cellToRestrict (VerticalExt.retraction hΘ P s κ) Y.val x)
                (Presheaf.cellToRestrict (VerticalExt.retraction hΘ P s κ) Y.val m))) ∧
      ∀ {j : Nat} (m : Y.val.Cell (j + 1)),
        κ.compositionOps.reversal Y m
          = Presheaf.cellOfRestrict (VerticalExt.retraction hΘ P s κ) Y.val
              ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (VerticalExt.fromCoherator hΘ
                (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).reversal
                (restrictModel (VerticalExt.retraction hΘ P s κ) Y)
                (Presheaf.cellToRestrict (VerticalExt.retraction hΘ P s κ) Y.val m)) :=
  VerticalExt.whiskerR_reversal_retraction hΘ P s κ Y

/-- **Composites of `κ` computed along the retraction**, identity cells (blueprint `cor:retraction-composites`
(d)). For `Θ`, `λ`, `P`, `s` and `κ` as in `retraction`, with the vertical extension `𝓝(C)` over the standard Ara
coherator `𝓕` and its formal contraction `χ_𝓕`, a model `Y` of `C` and a `j`-cell `y` of `Y`, the identity cell `1_y`
computed with `O_κ` is the identity cell `1_ȳ` computed with `O^{υ_∞}` in the restriction `q_κ^*Y`, read as a cell of
`Y`. -/
theorem identity_retraction (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C) (Y : Mod C) {j : Nat}
    (y : Y.val.Cell j) :
    κ.compositionOps.identity Y y
      = Presheaf.cellOfRestrict (VerticalExt.retraction hΘ P s κ) Y.val
          ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (VerticalExt.fromCoherator hΘ
            (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).identity
            (restrictModel (VerticalExt.retraction hΘ P s κ) Y)
            (Presheaf.cellToRestrict (VerticalExt.retraction hΘ P s κ) Y.val y)) :=
  VerticalExt.identity_retraction hΘ P s κ Y y

/-- **The relative cylinder functor along a retraction** (blueprint `def:relative-cylinder-functor-along`). Let
`σ : C → E'` and `ρ : E' → C` be morphisms of globular extensions with `ρ ∘ σ = id_C` (the hypothesis `hρσ`). Let `O'`
be composition operations on `E'` and `O` composition operations on `C` with `ρ_♯O' = O` (the hypothesis `hO`), and
let `F` be a relative cylinder functor on `(E', O')` for the chosen relative cylinders `J^{E'}_{T,S}`, with morphisms
`Cyl(u)`. The relative cylinder functor along `ρ` is the relative cylinder functor on `(C, O)` for the chosen relative
cylinders `J_{T,S}` whose morphism at a morphism of models `w : D^{T'} → D^T` over `C`, for markings `S` of `T` and
`S'` of `T'` with `S' = w^{-1}⟨⟨S⟩⟩`, is the unique morphism of models `Cyl^ρ(w) : J_{T',S'} → J_{T,S}` with
`ρ^*(Cyl^ρ(w)) ∘ ζ̄^ρ_{S'} = ζ̄^ρ_S ∘ Cyl(σ_!w)` (`def:functor-along-retraction`). It re-exports
`Model.RelCylFunctor.alongRetraction`; the conditions of a relative cylinder functor are `thm:functor-along-retraction`,
proved in `FunctorAlong.lean`. -/
noncomputable abbrev relCylFunctorAlong {E' : GlobularExtension} {O' : CompositionOps E'}
    (F : RelCylFunctor O' (fun _ S => relCyl O' S)) (σ : GlobularFunctor C E') (ρ : GlobularFunctor E' C)
    (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C) (O : CompositionOps C) (hO : O'.image ρ = O) :
    RelCylFunctor O (fun _ S => relCyl O S) :=
  F.alongRetraction σ ρ hρσ O hO

/-- **The relative cylinder functor of a global contraction** (blueprint
`def:contraction-relative-cylinder-functor`). For `Θ`, `λ`, `P`, `s` and
`κ` as in `retraction`, with the vertical extension `𝓝(C)` over the standard Ara coherator `𝓕` and its formal
contraction `χ_𝓕`, this is the relative cylinder functor on `(C, O_κ)` for the chosen relative cylinders `J_{T,S}`
over `C` and `O_κ` along `q_κ` (`relCylFunctorAlong`, `def:relative-cylinder-functor-along`), formed with `σ = ῑ`,
`ρ = q_κ`, `O' = O^{υ_∞}` and the relative cylinder functor of the vertical extension relative to `Φ_∞`
(`def:vertical-relative-cylinder-functor`). It depends on `Θ`, `λ`, `P` and `s` through `𝓝(C)`, `Φ_∞` and `q_κ`,
although its type mentions only `C` and `O_κ` (`rem:contraction-relative-cylinder-functor-formal`). -/
noncomputable abbrev relCylFunctor (κ : GlobalContraction C) (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    Model.RelCylFunctor κ.compositionOps (fun _ S => relCyl κ.compositionOps S) :=
  κ.relCylFunctor hΘ P s

/-- **Coherators have relative cylinder functors**, cellular extensions (blueprint
`cor:coherators-relative-cylinder-functor` (a)). Let `C` be a cellular globular extension (the hypothesis `hC`) and
`κ` a global contraction of `C`. Then there is a relative cylinder functor on `(C, O_κ)` for the chosen relative
cylinders `J_{T,S}` over `C` and `O_κ`. -/
theorem nonempty_relCylFunctor {C : GlobularExtension} (κ : GlobalContraction C) (hC : IsCellular C) :
    Nonempty (Model.RelCylFunctor κ.compositionOps (fun _ S => relCyl κ.compositionOps S)) :=
  κ.nonempty_relCylFunctor hC

/-- **Coherators have relative cylinder functors** (blueprint `cor:coherators-relative-cylinder-functor` (b)). Let
`C` be a coherator (the hypothesis `hC`). Then `C` has a global contraction `κ` such that there is a relative cylinder
functor on `(C, O_κ)` for the chosen relative cylinders `J_{T,S}` over `C` and `O_κ`. -/
theorem exists_relCylFunctor {C : GlobularExtension} (hC : IsCoherator C) :
    ∃ κ : GlobalContraction C,
      Nonempty (Model.RelCylFunctor κ.compositionOps (fun _ S => relCyl κ.compositionOps S)) :=
  IsCoherator.exists_relCylFunctor hC

/-- **Coherators have consistent filler sets** (blueprint `cor:contraction-filler-set` (b)).
Let `C` be a coherator (the hypothesis `hC`). Then there are a globular completion `Θ`, a morphism
`λ : Θ → C` (`base`) with a presentation `P` as a relative cellular morphism, a family `s` of
globular sum structures on the arities of the generators of `P`, a global contraction `κ` of `C` and
a consistent filler set `Φ` on the presented extension `E_{P,s}` for `O_κ` that is defined at every
marked generator. -/
theorem exists_fillerSet {C : GlobularExtension} (hC : IsCoherator C) :
    ∃ (Θ : GlobularExtension) (hΘ : IsCompletion Θ) (base : GlobularFunctor Θ C)
      (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))
      (κ : GlobalContraction C) (Φ : FillerSet (PresentedExt.ofRelCellular base P s) κ.compositionOps),
      FillerSet.IsConsistent hΘ Φ ∧ Φ.IsTotal :=
  IsCoherator.exists_fillerSet hC

/-- **Cylinders of pairs relative to the filler set of a global contraction** (blueprint
`thm:contraction-pair-cylinders`). For `Θ`, `λ`, `P`, `s` and `κ` as in `retraction`, let `Φ_F` be the
filler set on the presented extension `E_{P,s}` for `O_κ` of the relative cylinder functor `F` of `κ`
(`def:functor-filler-set`). Then, for every model `B` of `C`, every pair `(Z, A)` over `C` relative to
`B` (the pair `Q`) has a cylinder relative to `Φ_F`. -/
theorem nonempty_pairCylinder (κ : GlobalContraction C) (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {B : Mod C} (Q : ComplexPair C B) :
    Nonempty (FillerSet.PairCylinder hΘ
      ((κ.relCylFunctor hΘ P s).fillerSet (PresentedExt.ofRelCellular base P s) hΘ) Q) :=
  κ.nonempty_pairCylinder hΘ P s Q

end HomotopyHypothesis.CoheratorCylinders
