import HomotopyHypothesis.RelativeCylinder.ChainPaths
import HomotopyHypothesis.RelativeCylinder.Functors
import HomotopyHypothesis.RelativeCylinder.PartialEndsCells
import HomotopyHypothesis.RelativeCylinder.PartialEndsMatching
import HomotopyHypothesis.RelativeCylinder.FunctorFillerSet
import HomotopyHypothesis.RelativeCylinder.ValuesMono

/-!
# Relative cylinders

This is the front file of the chapter "Relative cylinders" (blueprint chapter `ch:relcylinders`).
Let `E` be a globular extension with composition operations `O`. The chapter defines chain paths in
the representables of tables, the conjugate of a cell of a model of `E` along a cell of a globular
set by a family of middle cells, and relative cylinders of sub-presheaves and of markings of tables.
It fixes one relative cylinder `J_S` of every marking `S`, and it compares the relative cylinders
over `E` and over `E'` along a morphism of globular extensions `σ : E → E'`. Over a presented
extension `E` on a globular completion `Θ`, the chapter defines filler sets, the values of a
cylinder datum of a pair relative to a model, relative to a filler set, consistent filler sets and
cylinders of pairs. It proves that a pair has a cylinder relative to a consistent filler set if and
only if the filler set is defined at the faces of the pair. It carries values, fillers and the
condition on the faces of a pair of complexes along morphisms of presented extensions, and compares
two given cylinders of matched pairs of complexes. Finally, it obtains a relative cylinder functor
from a consistent filler set that is defined at every marked generator. Through its imports the file
reaches the whole chapter.

The file states eight results. Seven of them restate results of other files of the chapter: the
faces of partial conjugates (`lem:conjugate-faces`); the existence of a relative cylinder of every
marking (`thm:marking-relative-cylinder-exists`); the determination of a morphism out of a relative
cylinder by its values at the bottom, the top and the middle cells (`lem:marking-relative-cylinder`
(3)); the freeness of the comparison of relative cylinders (`thm:relative-cylinder-free`); the
criterion for a value to be defined (`thm:values-defined` (a)); the existence criterion for
cylinders of pairs (`thm:pair-cylinder-exists`); and the consistency of the reading of a consistent
filler set along a morphism of presented extensions (`lem:persist-fillers` (b)). Each restatement
lies in the namespace `HomotopyHypothesis.RelCylinders` and is proved by the declaration that it
restates, the declaration with the same last name component in `HomotopyHypothesis.Model` for the
first four and in `HomotopyHypothesis.Globular.FillerSet` for the last three. For instance
`RelCylinders.nonempty_relCylinder` is proved by `Model.nonempty_relCylinder`. Each restatement has
the same hypotheses and the same conclusion as the declaration that it restates. The blueprint
`\lean{}` tag of each of the seven results names its restatement in this file. Where the file
restates only part of a result, the tag also names the declarations of the other parts:
`Model.cellFace_conjugateUpTo_below` and `Model.cellFace_conjugateUpTo_mid` (parts (a) and (b) of
`lem:conjugate-faces`, one at a time), `Model.RelCylinder.lift_carries` and
`Model.RelCylinder.lift_unique` (parts (1) and (2) of `lem:marking-relative-cylinder`),
`Globular.FillerSet.isCompatibleAtFaces_of_isSome` (part (b) of `thm:values-defined`),
`Globular.FillerSet.definedAtFaces_of_pairCylinder` (the "only if" half of
`thm:pair-cylinder-exists`) and `Globular.FillerSet.IsFiller.compare` (part (a) of
`lem:persist-fillers`). The restated declarations themselves are recorded in the blueprint ledger
of their sections. Where a formal proof departs from the blueprint proof, the module docstring of
the file of the restated declaration says so.

The eighth result, `nonempty_pairCylinder_of_total`, is part (b) of
`lem:filler-set-defined-everywhere`, and the blueprint tag of that lemma names it. It restates no
other declaration. Its proof combines part (a) of the same lemma
(`Globular.FillerSet.definedAtFaces_of_total`, in Functors.lean) with `thm:pair-cylinder-exists`, as
the blueprint proof does.

The file does not state parts (1) and (2) of `lem:marking-relative-cylinder`, part (b) of
`thm:values-defined`, part (a) of `lem:persist-fillers`, parts (a) and (c) of
`lem:filler-set-defined-everywhere`, or `prop:relative-cylinder-functor`
(`Globular.FillerSet.relCylFunctor_map` of Functors.lean). The relative cylinder functor of a filler
set (`def:filler-set-relative-cylinder-functor`) is a construction, the definition
`Globular.FillerSet.relCylFunctor` of Functors.lean.

The subsection "The filler set of a relative cylinder functor" of that section is formalized in
FunctorFillers.lean and FunctorFillerSet.lean. The file also restates part (b) of
`prop:functor-filler-set` (`isConsistent_fillerSet`, proved by
`Model.RelCylFunctor.isConsistent_fillerSet`): the filler set `Φ_F` of a relative cylinder functor
`F` for the chosen relative cylinders is consistent and defined at every marked generator.

The "if" half of `thm:pair-cylinder-exists` builds a chain of cylinder stages, a model `C_i` with a
morphism `ι_i : Z → C_i` and a datum for the sub-pair on `G_i = A ∪ {a | step(a) < i}` with bottom
`ι_i ∘ j_{G_i}`, starting at `C_0 = Z`, and passes to its colimit: `lem:cylinder-stage-step` is
`Globular.FillerSet.PairCylStage.exists_next` (PairCylStageStepUniv.lean) and
`lem:cylinder-of-stages` is `Globular.FillerSet.PairCylStageChain.nonempty_pairCylinder`
(PairCylStageColimitPres.lean). Each step attaches the top cells along the boundaries of the
sources of step `i`, formed in the cylinder stage (`PairCylStage.source`, PairCylStageSources.lean),
and then the middle cells along the pairs of the sources and the top cells (`PairCylStage.Step`,
PairCylStageStepDef.lean).

The sections of the chapter are formalized in the following files. "Chain paths"
(`sec:relcylinders-chainpaths`) is ChainPaths.lean. "Conjugates" (`sec:relcylinders-conjugates`) is
ConjugateDefs.lean, ConjugateSteps.lean, ConjugateFaces.lean, ConjugateNatural.lean and
ConjugateImage.lean. "Relative cylinders of sub-presheaves" (`sec:relcylinders-setcylinders`) is
SetCylinder.lean, SetCylinderCells.lean, SetCylinderFaces.lean, SetCylinderNatural.lean,
SetCylinderSolutions.lean and SetCylinderExists.lean. "Relative cylinders of markings"
(`sec:relcylinders-markings`) is MarkingDatum.lean, MarkingCylinder.lean, TwoStepComplex.lean,
MarkingCylinderExists.lean and Ends.lean, together with the composites in submodels of
SubmodelComposites.lean (`lem:composites-in-submodel`). "Relative cylinders along a morphism of
globular extensions" (`sec:relcylinders-basechange`) is BaseChange.lean and BaseChangeFree.lean.
"Filler sets and the values of a cylinder datum" (`sec:relcylinders-fillersets`) is FillerSets.lean,
PairDatum.lean, Values.lean, ValuesUnfold.lean, CanonicalCells.lean, Fillers.lean, PartialEnds.lean
and PartialEndsCells.lean. "Properties of values" (`sec:relcylinders-values`) is ValuesNatural.lean,
ValuesMono.lean, ValuesPullbackSteps.lean, ValuesPullback.lean, ValuesDefined.lean,
SubPairRestrict.lean, SubPairs.lean and ValuesAlong.lean. "Cylinders of pairs"
(`sec:relcylinders-paircylinders`) is PairCylinder.lean, PairCylinderStages.lean,
PairStageIncl.lean, PairStageCells.lean, SubPairSubterms.lean, PairCylStage.lean,
PairCylStageStepCells.lean, PairCylStageStepFaces.lean, PairCylStageSources.lean,
PairCylStageStepDef.lean, PairCylStageStep.lean, PairCylStageStepUniv.lean, PairCylStageChain.lean,
PairCylStageColimit.lean,
PairCylStageColimitUniv.lean, PairCylStageColimitPres.lean, PairCylinderExists.lean,
PairCylinderMap.lean and PairCylinderSub.lean. "Values, cylinders and fillers along a morphism of presented extensions"
(`sec:relcylinders-persistence`) is PersistenceMatching.lean, PersistenceValues.lean,
PersistenceConjugates.lean, PersistenceCompatible.lean, Persistence.lean,
PersistenceRepresentable.lean and PersistenceFillers.lean, with the matching of the partial ends in
PartialEndsMatching.lean.
"Relative cylinder functors" (`sec:relcylinders-functors`) is Functors.lean, FunctorFillers.lean and
FunctorFillerSet.lean.

The principal definitions of the chapter are the chain paths `Model.chainPath`; the partial
conjugates `Model.conjugateUpTo`, the conjugates `Model.conjugate` and compatibility at a cell
`Model.IsCompatibleAt`; the cylinder data `Model.CylDatum` and the relative cylinders
`Model.IsRelCylinder` of sub-presheaves; the cylinder data `Model.MarkingCylDatum` and the relative
cylinders `Model.RelCylinder` of markings, with the lift `Model.RelCylinder.lift`, the comparison
`Model.RelCylinder.compare`, the chosen relative cylinder `Model.relCyl` and the indices of the
cylinder cells `Model.RelCylinder.cellIdx`; the comparison along a morphism of globular extensions
`Model.relCylCompare`; the filler sets `Globular.FillerSet` and their reading
`Globular.FillerSet.read`; the cylinder data of pairs `Model.PairCylDatum`, their values
`Globular.FillerSet.value`, and the consistent filler sets `Globular.FillerSet.IsConsistent`; the
cylinders of pairs `Globular.FillerSet.PairCylinder` and the chosen one
`Globular.FillerSet.pairCyl`; and the relative cylinder functors `Model.RelCylFunctor` and
`Globular.FillerSet.relCylFunctor`.

## Background

A morphism of globular extensions `σ : E → E'` is an element of `GlobularFunctor E E'`
(`def:globular-functor`). The following notions of other files appear in the statements below.

Composition operations `O` on a globular extension `E` (`CompositionOps E`, in
Coherator/CompositionOps.lean, `def:composition-operations`) consist of whiskering, reversal
and identity operations. In a model of `E` they define the composites `m ∗_j x` and `x ∗_j m` and
the reversals `m⁻¹`. The image `σ_♯O` of `O` along a morphism of globular extensions `σ : E → E'`
(`O.image σ`, in AraCoherator/Images.lean, `def:ops-image`) consists of the images of the
operations of `O`.

A sub-presheaf `A` of a globular set `W` (`SubPresheaf W`, in Prerequisites/SubPresheaf.lean,
`def:sub-presheaf`) is a family of sets of cells of `W` closed under faces; `A.mem k v` says that
the `k`-cell `v` lies in `A`. For `i < n`, a label `ε` (`Globe.Face.sigma` for the source,
`Globe.Face.tau` for the target) and an `n`-cell `w` of `W`, the face `ε_{i,n}^* w` of `w` with
label `ε` in dimension `i`, that is `s_i(w)` or `t_i(w)`, is `gsFace W hi ε w` (in
Globular/GlobeFace.lean, `def:gs-faces`). For a `b`-cell `x` of a model `Y` the face `ε_{i,b}^* x`
is `cellFace Y.val hi ε x` (in Coherator/FacesAndElements.lean, `def:iterated-face`).

From ConjugateDefs.lean: a graded map `f : W → Y` (`def:graded-map`) sends each `k`-cell of
`W` to a `k`-cell of `Y` and need not commute with faces; in Lean it is a function
`GradedMap W Y`. A family `h` of middle cells without bound
(`def:middle-cells`) sends each `k`-cell `v` of `W` outside `A` to a `(k+1)`-cell `h(v)` of `Y`;
in Lean it takes the proof of `v ∉ A` as an argument, and a family below `n` takes also a proof of
`k < n`. For `n ≤ b`, an `n`-cell `w` of `W`, a `b`-cell `x` of `Y` and `j ≤ n`, the partial
conjugate `x^{h,w}_{<j}` (`conjugateUpTo O W A Y hnb w x h j hj`, `def:conjugate-along`) is defined
by `x^{h,w}_{<0} = x` and

  `x^{h,w}_{<j+1} = (h(t_j w) ∗_j x^{h,w}_{<j}) ∗_j h(s_j w)⁻¹`,

where a factor over a face of `w` that lies in `A` is left out. The family `h` is compatible at a
`k`-cell `v` outside `A` with graded maps `f₀` and `f₁` (`IsCompatibleAt O W A f₀ f₁ h v hv`,
`def:compatible-at`) if `s(h(v)) = f₀(v)^{h,v}_{<k}` and `t(h(v)) = f₁(v)`.

A marking `S` of a table `T` (`T.Marking`, in Tables/Markings.lean, `def:table-marking`) is a
sub-presheaf of `[T]` that omits at least one cell of `[T]`; the marks of `S` (`S.IsMark v`) are the
cells outside `S`. The representable model of `T` is `D^T` (`tableRep E T`, in
PresentedComplexes/Representables.lean, `def:table-representable`). A cylinder datum `(f₀, f₁, h)`
for `S` in a model `Y` (`MarkingCylDatum O S Y`, in MarkingDatum.lean, `def:marking-cylinder-datum`)
consists of morphisms of models `f₀, f₁ : D^T → Y` that agree on the cells of `S`, and of a middle
cell `h(v)`, a `(k+1)`-cell of `Y`, at every mark `v` of dimension `k`, compatible at every mark. A
relative cylinder `R` of `S` over `E` and `O` (`RelCylinder O S`, in MarkingCylinder.lean,
`def:marking-relative-cylinder`) is a complex over `E` with a cylinder datum `(β, θ, μ)` for `S`
(the fields `R.datum.bot`, `R.datum.top` and `R.datum.mid`) such that every cylinder datum for `S`
in every model `Y` of `E` is the image of `(β, θ, μ)` under exactly one morphism of models `R → Y`,
and whose presentation attaches exactly the cells `β(e)`, `θ(v)` and `μ_v`. Its model is
`R.cx.model`. The chosen relative cylinder `J_S` of `S` (`relCyl O S`, in
MarkingCylinderExists.lean, `def:chosen-relative-cylinder`) is one relative cylinder of `S` picked
by the axiom of choice; when two extensions occur, the one over `E'` is written `J^{E'}_S`.

For a morphism of globular extensions `σ : E → E'` and a model `Y` of `E'`, the restriction `σ^*Y`
is `restrictModel σ Y` (in Restriction/Restrict.lean, `def:restrict-model`). A morphism of models
`η : X → σ^*Z` exhibits the model `Z` of `E'` as a free model on the model `X` of `E` along `σ`
(`IsFreeModel σ η`, in Restriction/FreeModel.lean, `def:free-model`) if for every model `W` of
`E'` and every morphism of models `f : X → σ^*W` there is exactly one morphism of models
`u : Z → W` with `σ^*u ∘ η = f`. For composition operations `O'` on `E'` with `σ_♯O = O'` (the
hypothesis `hO`), the comparison `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` (`relCylCompare O σ hO S`, in
BaseChange.lean, `def:relative-cylinder-comparison`) is the lift of the restriction along `σ` of the
datum of `J^{E'}_S`.

A globular completion (`IsCompletion Θ`, in Globular/Completion.lean, `def:completion`) is a
bi-initial globular extension; the argument `hΘ` is the proof that `Θ` is one. A presented extension
`E` over `Θ` (`PresentedExt Θ`, in PresentedComplexes/Presented.lean, `def:presented-extension`) is
a globular extension `E.ext` with a base `Θ → E.ext`, sets `Gen_{T,n}` of generators
(`E.Gen T n`), and for every generator `X ∈ Gen_{T,n}` an output `φ_X`, an `(n+1)`-cell of `D^T`,
such that the outputs present the base. Composition operations on `E` are composition operations on
`E.ext`. A morphism of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom E E'`, in
PresentedComplexes/PresentedHom.lean, `def:presented-hom`) is a morphism of globular extensions `σ`
(the field `map`) compatible with the bases, together with injective maps `γ` of generators (the
field `gen`) that carry outputs to outputs. For a generator `X ∈ Gen_{T,n}` and a morphism of
models `u : D^T → Z`, the generated cell `X[u] = u(φ_X)` is `E.generated X u` (in
PresentedComplexes/Generated.lean, `def:generated-cell`). The statement `E.IsSubterm y x` says
that the cell `y` is a subterm of the cell `x` (in PresentedComplexes/Subterms.lean,
`def:subterm`); each cell is passed with its dimension `k`, as the dependent pair `⟨k, z⟩`.

For a model `B` of `E`, a complex `Z` over `E` relative to `B` (`RelComplex E.ext B`, in
PresentedComplexes/Complexes.lean, `def:presented-complex`) is a model `Z` with a morphism of models
`i_Z : B → Z`, its base map, and a presentation of `i_Z` as a relative cell complex. A pair `(Z, A)`
over `E` relative to `B` (`ComplexPair E.ext B`, in PresentedComplexes/Pairs.lean,
`def:complex-pair`) is a complex `Z` relative to `B` (the field `cx`, with model `P.cx.model`)
together with a closed set `A` of indices of its presentation (the field `sub`); a pair of complexes
is a pair relative to the empty model. Its subcomplex is the submodel `Z_A` on `A`, the least
submodel containing `i_Z(B)` and the attached cells `z_a`, `a ∈ A`, and `P.Mem z` says that the cell
`z` lies in `Z_A`. For a generated cell `X[u]` outside `Z_A`, with `X ∈ Gen_{T,n}`, the preimage
`u^{-1}Z_A` is a marking of `T` (`E.preimageMarking hΘ P X u hout`, in
PresentedComplexes/Preimage.lean, `def:preimage-marking`).

A filler set `Φ` on `E` for `O` (`FillerSet E O`, in FillerSets.lean, `def:filler-set`) assigns to
some marked generators `(X, S)`, with `X ∈ Gen_{T,n}` and `S` a marking of `T`, an `(n+2)`-cell
`Φ(X, S)` of `J_{T,S}`. The value `Φ.val X S` is `some` of that cell where `Φ` is defined at
`(X, S)` and `none` elsewhere, so `(Φ.val X S).isSome` says that `Φ` is defined at `(X, S)`. For a
morphism of presented extensions `(σ, γ) : E → E'` and composition operations `O'` on `E'` with
`σ_♯O = O'`, the reading `σ_!Φ` (`FillerSet.read Φ σ hO`, in FillerSets.lean, `def:filler-set-read`)
is the filler set on `E'` for `O'` that is defined at `(γ(X), S)`, with value `ζ̄^σ_S(Φ(X, S))`,
whenever `Φ` is defined at `(X, S)`, and nowhere else. A filler set `Φ` is defined at every marked
generator (`FillerSet.IsTotal Φ`, in FillerSets.lean, `def:filler-set-defined-everywhere`) if
`Φ.val X S` is defined for every generator `X` and every marking `S` of its arity table. It is
consistent (`FillerSet.IsConsistent hΘ Φ`, in Fillers.lean, `def:consistent-filler-set`) if each of
its values `Φ(X, S)` is a filler of `(X, S)` relative to `Φ` (`def:filler-relative`).

A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)` in a model `Y` (`PairCylDatum P Y`, in
PairDatum.lean, `def:pair-cylinder-datum`) consists of morphisms of models `f₀, f₁ : Z → Y` with
`f₀ ∘ i_Z = f₁ ∘ i_Z` that agree on the attached cells `z_a` with `a ∈ A`, and of a component `x_a`,
a cell of `Y` of dimension one more than `z_a`, for every index `a ∉ A`. Its value `d̂(z)` relative
to `Φ` at a `k`-cell `z` of `Z` (`FillerSet.value hΘ Φ d z`, in Values.lean, `def:pair-values`) is
an optional `(k+1)`-cell of `Y`, defined by recursion on the rank of `z` relative to the base;
`.isSome` says that the value is defined. The datum is compatible relative to `Φ`
(`FillerSet.IsCompatible hΘ Φ d`, `def:pair-compatible` (2)) if, for every index `a ∉ A`, the values
of `d` are compatible with `d` at `z_a` and at the proper faces of `z_a` outside `Z_A`. A cylinder
of `(Z, A)` relative to `Φ` (`FillerSet.PairCylinder hΘ Φ P`, in PairCylinder.lean,
`def:pair-cylinder`) is a complex relative to `B` with a compatible cylinder datum `(β', θ', ν)` for
`(Z, A)`, whose base map is `β' ∘ i_Z`, that is universal among the compatible cylinder data and
whose presentation attaches exactly the cells of that datum. The filler set `Φ` is defined at the
faces of `(Z, A)` (`FillerSet.DefinedAtFaces hΘ Φ P`, in PairCylinderStages.lean,
`def:defined-at-faces`) if, for every index `a ∉ A`, every proper face `y` of `z_a` and every
generated cell `X[u]` that is a subterm of `y` and lies outside `Z_A`, the filler set `Φ` is defined
at `(X, u^{-1}Z_A)`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.RelCylinders

open CategoryTheory Globular Model

/-- **Faces of partial conjugates** (blueprint `lem:conjugate-faces` (a), (b)). Let `E` be a
globular extension, `O` composition operations on `E`, `W` a globular set, `A` a sub-presheaf of `W`
and `Y` a model of `E`. Let `f₀, f₁ : W → Y` be graded maps with `f₀(v) = f₁(v)` for every cell `v`
of `A`, and let `h` be a family of middle cells without bound. Let `n ≤ b` and `d ≤ n` be natural
numbers, `w` an `n`-cell of `W` and `x` a `b`-cell of `Y`, and suppose that

(i) for every `k < d` and every label `ε` such that the face `ε_{k,n}^* w` lies outside `A`, the
family `h` is compatible at `ε_{k,n}^* w` with `f₀` and `f₁`; and

(ii) `ε_{i,b}^* x = f₀(ε_{i,n}^* w)` for every `i < n` and every label `ε`.

Let `j ≤ d`. Then for every label `ε`:

(b) `ε_{i,b}^* x^{h,w}_{<j} = f₀(u)^{h,u}_{<j}` for every `i` with `j ≤ i < n`, where
`u = ε_{i,n}^* w`;

(a) `ε_{i,b}^* x^{h,w}_{<j} = f₁(ε_{i,n}^* w)` for every `i < j`.

The conclusion is the conjunction of (b) and (a), in this order. The partial conjugates take a
family below a bound, and `fun k _ => h k` is `h` with the proof of the bound ignored. -/
theorem conjugateUpTo_faces {E : GlobularExtension} {O : CompositionOps E}
    {W : Presheaf Globe.category} {A : SubPresheaf W} (Y : Mod E)
    {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    (j : Nat) (hjd : j ≤ d) :
    (∀ (i : Nat) (hji : j ≤ i) (hin : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hin hnb) ε
          (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
        = conjugateUpTo O W A Y (Nat.le_refl i) (gsFace W hin ε w) (f₀ i (gsFace W hin ε w))
            (fun k _ => h k) j hji) ∧
    (∀ (i : Nat) (hij : i < j) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hij (Nat.le_trans hjd (Nat.le_trans hdn hnb))) ε
          (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
        = f₁ i (gsFace W (Nat.lt_of_lt_of_le hij (Nat.le_trans hjd hdn)) ε w)) :=
  Model.conjugateUpTo_faces Y hagree hnb hdn w hc x hx j hjd

/-- **Every marking has a relative cylinder** (blueprint `thm:marking-relative-cylinder-exists`).
Let `E` be a globular extension with composition operations `O`, `T` a table and `S` a marking of
`T`. Then there is a relative cylinder of `S` over `E` and `O`. A relative cylinder is data, a
complex together with a cylinder datum, so its existence is stated with `Nonempty`. -/
theorem nonempty_relCylinder {E : GlobularExtension} (O : CompositionOps E) {T : Table}
    (S : T.Marking) : Nonempty (RelCylinder O S) :=
  Model.nonempty_relCylinder O S

/-- **Morphisms out of a relative cylinder**, part (3) (blueprint `lem:marking-relative-cylinder`).
Let `E` be a globular extension with composition operations `O`, `T` a table, `S` a marking of `T`,
`R` a relative cylinder of `S` with datum `(β, θ, μ)`, and `Y` a model of `E`. Let `g, g' : R → Y`
be morphisms of models with `g ∘ β = g' ∘ β`, `g ∘ θ = g' ∘ θ` and `g(μ_v) = g'(μ_v)` for every
mark `v` of `S`. Then `g = g'`. -/
theorem RelCylinder.hom_ext {E : GlobularExtension} {O : CompositionOps E} {T : Table}
    {S : T.Marking} (R : RelCylinder O S) {Y : Mod E} {g g' : (modelCat E).Hom R.cx.model Y}
    (hb : (modelCat E).comp g R.datum.bot = (modelCat E).comp g' R.datum.bot)
    (ht : (modelCat E).comp g R.datum.top = (modelCat E).comp g' R.datum.top)
    (hm : ∀ {k : Nat} (v : T.Cells k) (hv : S.IsMark v),
      g.app _ (R.datum.mid v hv) = g'.app _ (R.datum.mid v hv)) : g = g' :=
  Model.RelCylinder.hom_ext R hb ht hm

/-- **The relative cylinder over the target is free on the relative cylinder over the source**
(blueprint `thm:relative-cylinder-free`). Let `σ : E → E'` be a morphism of globular extensions,
`O` composition operations on `E` and `O'` composition operations on `E'` with `σ_♯O = O'`, and
`S` a marking of a table `T`. Then the comparison `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` exhibits the
relative cylinder `J^{E'}_S` of `S` over `(E', O')` as a free model of `E'` on the relative
cylinder `J^E_S` of `S` over `(E, O)` along `σ`: for every model `W` of `E'` and every morphism of
models `f : J^E_S → σ^*W` there is exactly one morphism of models `u : J^{E'}_S → W` with
`σ^*u ∘ ζ̄^σ_S = f`. -/
theorem isFreeModel_relCylCompare {E E' : GlobularExtension} (O : CompositionOps E)
    (σ : GlobularFunctor E E') {O' : CompositionOps E'} (hO : O.image σ = O') {T : Table}
    (S : T.Marking) : IsFreeModel σ (relCylCompare O σ hO S) :=
  Model.isFreeModel_relCylCompare O σ hO S

/-- **When values are defined**, part (a) (blueprint `thm:values-defined` (a)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a consistent filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E`
relative to `B`, `Y` a model of `E` and `d` a cylinder datum for `(Z, A)` in `Y` that is compatible
relative to `Φ`. Let `z` be a `k`-cell of `Z` outside `Z_A`. Then the value `d̂(z)` relative to `Φ`
is defined if and only if `Φ` is defined at the occurrences of `z` (`def:defined-at-occurrences`):
for every table `T`, every `n ≥ 0`, every generator `X ∈ Gen_{T,n}` and every morphism of models
`u : D^T → Z` such that `X[u]` is a subterm of `z` and lies outside `Z_A`, the filler set `Φ` is
defined at `(X, u^{-1}Z_A)`. -/
theorem isSome_value_iff {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}
    (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : FillerSet.IsConsistent hΘ Φ)
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    (hd : FillerSet.IsCompatible hΘ Φ d)
    {k : Nat} (z : P.cx.model.val.Cell k) (hz : ¬ P.Mem z) :
    (FillerSet.value hΘ Φ d z).isSome ↔ FillerSet.DefinedAtOccurrences hΘ Φ P z :=
  FillerSet.isSome_value_iff hΘ Φ hΦ d hd z hz

/-- **Existence of cylinders of pairs** (blueprint `thm:pair-cylinder-exists`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a consistent filler set on `E` for `O`, `B` a model of `E`, and `(Z, A)` a
pair over `E` relative to `B`. Then `(Z, A)` has a cylinder relative to `Φ` if and only if `Φ` is
defined at the faces of `(Z, A)`. -/
theorem nonempty_pairCylinder_iff {Θ : GlobularExtension} {E : PresentedExt Θ}
    {O : CompositionOps E.ext} (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : FillerSet.IsConsistent hΘ Φ) {B : Mod E.ext} (P : ComplexPair E.ext B) :
    Nonempty (FillerSet.PairCylinder hΘ Φ P) ↔ FillerSet.DefinedAtFaces hΘ Φ P :=
  FillerSet.nonempty_pairCylinder_iff hΘ Φ hΦ P

/-- **Fillers along a morphism of presented extensions**, part (b) (blueprint `lem:persist-fillers`
(b)). Let `Θ` be a globular completion, `E` and `E'` presented extensions over `Θ`,
`(σ, γ) : E → E'` a morphism of presented extensions, `O` and `O'` composition operations on `E` and
on `E'` with `σ_♯O = O'`, and `Φ` a consistent filler set on `E` for `O`. Then the reading `σ_!Φ` of
`Φ` along `(σ, γ)` is a consistent filler set on `E'` for `O'`. In the Lean statement `σ` is the
pair `(σ, γ)`, and `σ.map` is its morphism of globular extensions. -/
theorem isConsistent_read {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}
    (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E') {O' : CompositionOps E'.ext}
    (hO : O.image σ.map = O') {Φ : FillerSet E O} (hΦ : FillerSet.IsConsistent hΘ Φ) :
    FillerSet.IsConsistent hΘ (FillerSet.read Φ σ hO) :=
  FillerSet.isConsistent_read hΘ σ hO hΦ

/-- **Filler sets defined at every marked generator**, part (b) (blueprint
`lem:filler-set-defined-everywhere` (b)). Let `Θ` be a globular completion, `E` a presented
extension over `Θ`, `O` composition operations on `E`, and `Φ` a consistent filler set on `E` for
`O` that is defined at every marked generator of `E`. Then, for every model `B` of `E`, every pair
`(Z, A)` over `E` relative to `B` has a cylinder relative to `Φ`. The hypothesis `htot : Φ.IsTotal`
says that `Φ` is defined at `(X, S)` for every generator `X` and every marking `S` of its arity
table (`def:filler-set-defined-everywhere`). -/
theorem nonempty_pairCylinder_of_total {Θ : GlobularExtension} {E : PresentedExt Θ}
    {O : CompositionOps E.ext} (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : FillerSet.IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {B : Mod E.ext} (P : ComplexPair E.ext B) :
    Nonempty (FillerSet.PairCylinder hΘ Φ P) :=
  FillerSet.nonempty_pairCylinder_of_total hΘ Φ hΦ htot P

/-- **The filler set of a relative cylinder functor is consistent** (blueprint
`prop:functor-filler-set` (b)). Let `Θ` be a globular completion, `E` a presented extension over
`Θ`, `O` composition operations on `E` and `F` a relative cylinder functor for the family of the
chosen relative cylinders `J_{T,S}` over `E` and `O`. Then the filler set `Φ_F` of `F`
(`def:functor-filler-set`) is consistent and defined at every marked generator. -/
theorem isConsistent_fillerSet {Θ : GlobularExtension} {E : PresentedExt Θ}
    {O : CompositionOps E.ext} (hΘ : IsCompletion Θ)
    (F : Model.RelCylFunctor O (fun _ S => relCyl O S)) :
    FillerSet.IsConsistent hΘ (F.fillerSet E hΘ) ∧ (F.fillerSet E hΘ).IsTotal :=
  F.isConsistent_fillerSet hΘ

end HomotopyHypothesis.RelCylinders
