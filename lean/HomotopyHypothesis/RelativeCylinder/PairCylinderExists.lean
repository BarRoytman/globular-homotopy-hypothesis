import HomotopyHypothesis.RelativeCylinder.PairCylStageChain
import HomotopyHypothesis.RelativeCylinder.PairCylStageColimitPres

/-!
# Existence of cylinders of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a consistent filler set on `E`, and `(Z, A)` a pair over `E` relative
to a model `B` with attached cells `z_a`. This file proves the existence theorem of the subsection
"Existence" of the section "Cylinders of pairs" (`sec:relcylinders-paircylinders`, blueprint
`thm:pair-cylinder-exists`): `(Z, A)` has a cylinder relative to `Φ` if and only if `Φ` is defined
at the faces of `(Z, A)`. It then defines the cylinder `Cyl(Z, A)` of a pair satisfying this
condition (`def:chosen-pair-cylinder`).

The two halves of the theorem are proved as in the blueprint. The "only if" half,
`definedAtFaces_of_pairCylinder`, reads the condition off the compatibility of the datum of an
arbitrary cylinder through `thm:values-defined` (a). The "if" half, in `nonempty_pairCylinder_iff`,
builds by recursion on `i` a stage `(C_i, ι_i, d_i)` at `i` for every `i ≥ 0`: a morphism
`ι_i : Z → C_i` and a datum for the sub-pair on `G_i = A ∪ {a | step(a) < i}` with bottom
`ι_i ∘ j_{G_i}`, universal among such, with a step from each stage to the next
(`def:cylinder-stage-zero` and `lem:cylinder-stage-step`, assembled by
`nonempty_pairCylStageChain` in `PairCylStageChain.lean`), and passes to the colimit of this chain
(`lem:cylinder-of-stages`, `PairCylStageChain.nonempty_pairCylinder` in
`PairCylStageColimitPres.lean`). Existence is stated with `Nonempty`, since a cylinder is data (a
complex and a datum), and the cylinder `Cyl(Z, A)` is the one that the axiom of choice picks.

The main declarations are `nonempty_pairCylinder_iff`, `definedAtFaces_of_pairCylinder` and
`pairCyl`.

## Background

A *globular completion* (`IsCompletion`, in `Globular/Completion.lean`, blueprint `def:completion`)
is a globular extension `Θ` with a morphism of globular extensions to every globular extension and
exactly one two-cell between every two such morphisms. A *presented extension* `E` over `Θ`
(`PresentedExt`, in `PresentedComplexes/Presented.lean`, `def:presented-extension`) is a globular
extension `E.ext` with a base `λ : Θ → E.ext` and generators `W ∈ Gen_{T,n}`, each with an output
`(n+1)`-cell `φ_W` of `D^T`, such that the outputs present `λ`; for a morphism of models
`u : D^T → Z` the generated cell `W[u]` (`E.generated W u`, `def:generated-cell`) is `u(φ_W)`. A
pair `(W, u)` is an *occurrence* of a cell `y` (`def:subterm`) if `W[u]` is a subterm of `y`
(`E.IsSubterm`, in `PresentedComplexes/Subterms.lean`).

A *pair* `(Z, A)` over `E` relative to a model `B` (`ComplexPair E.ext B`, in
`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is a complex `Z` (`P.cx`) over `E` relative to
`B`, with base map `i_Z : B → Z`, together with a closed set `A` (`P.sub`) of indices of its
presentation; `P.Mem z` says that the cell `z` lies in the subcomplex `Z_A`, and
`P.cx.pres.cellOf a` is the attached cell `z_a` with its dimension. A *filler set* `Φ` (`FillerSet E
O`, in `RelativeCylinder/FillerSets.lean`, `def:filler-set`) assigns to a generator `W ∈ Gen_{T,n}`
and a marking `S` of `T` an optional `(n+2)`-cell `Φ.val W S` of the chosen relative cylinder
`J_{T,S}`; it is *consistent* (`IsConsistent`, in `RelativeCylinder/Fillers.lean`,
`def:consistent-filler-set`) if each value `Φ(W, S)` is a filler of `(W, S)` relative to `Φ`.

A *cylinder* of `(Z, A)` relative to `Φ` (`PairCylinder`, in `RelativeCylinder/PairCylinder.lean`,
`def:pair-cylinder`) is a complex `C` relative to `B` with a cylinder datum `d_C = (β', θ', ν)` for
`(Z, A)` in `C`, such that the base map of `C` is `β' ∘ i_Z`, `d_C` is compatible relative to `Φ`,
every compatible datum for `(Z, A)` in a model `Y` is the image of `d_C` under exactly one morphism
of models `C → Y`, and whose presentation attaches exactly the cells `β'(z_a)`, for the indices `a`
of `Z`, and `θ'(z_a)` and `ν_a`, for the indices `a ∉ A`. The filler set `Φ` is *defined at the
faces* of `(Z, A)` (`DefinedAtFaces`, in `RelativeCylinder/PairCylinderStages.lean`,
`def:defined-at-faces`) if, for every index `a ∉ A`, every proper face `y` of `z_a` and every
occurrence `(W, u)` of `y` with `W[u]` outside `Z_A`, the filler set `Φ` is defined at the marked
generator `(W, u^{-1} Z_A)`. In Lean the face `y` is
`cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2`, the face of `z_a` with label `ε` in dimension
`i < k`, and the marking `u^{-1} Z_A` is `E.preimageMarking hΘ P W u hout`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-- **Existence of cylinders of pairs**, the "only if" half (blueprint `thm:pair-cylinder-exists`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a consistent filler set on `E`, and `(Z, A)` a pair over `E` relative
to a model `B`. If `(Z, A)` has a cylinder `C` relative to `Φ`, then `Φ` is defined at the faces of
`(Z, A)`. -/
theorem definedAtFaces_of_pairCylinder (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) {P : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P) :
    DefinedAtFaces hΘ Φ P := by
  -- Let `a ∉ A`, `y` the face of `z_a` with label `ε` in dimension `i`, and `(W, u)` an occurrence of
  -- `y` with `W[u]` outside `Z_A`. Cases on whether `y` lies in `Z_A`.
  intro a ha i hi ε T n W u hocc hout
  by_cases hy : P.Mem (cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2)
  · -- `y` lies in `Z_A`: every attached subterm of `W[u]` is one of `y` (`lem:subterm-basic` (a)),
    -- so lies in `A`, and `W[u]` lies in `Z_A` by `thm:membership` (1), which is excluded.
    refine absurd ((E.mem_iff_attachedSubterms hΘ P ⟨n + 1, E.generated W u⟩).mpr
      (fun b hb => ?_)) hout
    exact (E.mem_iff_attachedSubterms hΘ P _).mp hy b (hb.trans hocc)
  · -- `y` lies outside `Z_A`: the datum `d_C` is compatible at the proper faces of `z_a`, so the
    -- value `d̂_C(y)` is defined, and `thm:values-defined` (a) gives the condition at `(W, u)`.
    have hcomp := (C.compatible a ha).2 i hi ε hy
    have hsome : (value hΘ Φ C.datum (cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2)).isSome :=
      Exists.elim hcomp (fun v hv => congrArg Option.isSome hv.1)
    exact (isSome_value_iff hΘ Φ hΦ C.datum C.compatible _ hy).mp hsome W u hocc hout

/-- **Existence of cylinders of pairs** (blueprint `thm:pair-cylinder-exists`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a consistent filler set on `E`, and `(Z, A)` a pair over `E` relative to a
model `B`. Then `(Z, A)` has a cylinder relative to `Φ` if and only if `Φ` is defined at the faces
of `(Z, A)`. -/
theorem nonempty_pairCylinder_iff (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (P : ComplexPair E.ext B) :
    Nonempty (PairCylinder hΘ Φ P) ↔ DefinedAtFaces hΘ Φ P := by
  constructor
  · intro hC
    exact Nonempty.elim hC (fun C => definedAtFaces_of_pairCylinder hΘ Φ hΦ C)
  · intro h
    -- The chain of cylinder stages, by recursion on `i` from the first stage `Z`
    -- (`def:cylinder-stage-zero`) and one step of the construction (`lem:cylinder-stage-step`);
    -- then its colimit (`lem:cylinder-of-stages`).
    have hCh : Nonempty (PairCylStageChain hΘ Φ P) := nonempty_pairCylStageChain hΘ Φ hΦ P h
    exact Nonempty.elim hCh (fun Ch => Ch.nonempty_pairCylinder)

/-- **The cylinder of a pair** (blueprint `def:chosen-pair-cylinder`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E`, and `(Z, A)` a pair over `E` relative to a model `B`
such that `Φ` is defined at the faces of `(Z, A)`. The cylinder `Cyl(Z, A)` of `(Z, A)` relative to
`Φ` is the cylinder that the axiom of choice picks among those that `thm:pair-cylinder-exists`
provides. In Lean it is the whole structure, the complex together with its datum. -/
noncomputable def pairCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (P : ComplexPair E.ext B) (h : DefinedAtFaces hΘ Φ P) : PairCylinder hΘ Φ P :=
  Classical.choice ((nonempty_pairCylinder_iff hΘ Φ hΦ P).mpr h)

end HomotopyHypothesis.Globular.FillerSet
