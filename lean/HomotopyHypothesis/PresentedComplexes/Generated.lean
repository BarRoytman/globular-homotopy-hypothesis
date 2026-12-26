import HomotopyHypothesis.PresentedComplexes.PresentedHom

/-!
# Generated cells

This file formalizes the subsection "Generated cells" of the blueprint section "Generated cells and
the normal form" (`sec:presentedcomplexes-normalform`). Let `E` be a presented extension over a
globular extension `Θ`, `T` a table, `n ≥ 0` and `X` a generator of `E` of arity table `T` and
dimension `n`. For a model `Y` of `E` and a morphism of models `f : D^T → Y`, the generated cell
`X[f] = f(φ_X)` (`PresentedExt.generated`, `def:generated-cell`) is the image under `f` of the
output `φ_X` of `X`, an `(n+1)`-cell of `Y`. The file proves that `p(X[f]) = X[p ∘ f]` for every
morphism of models `p : Y → Y'` and that `φ_X = X[id]` (`PresentedExt.app_generated` and
`PresentedExt.generated_id`, `lem:generated-cell-natural`), and that a morphism of presented
extensions `(σ, γ) : E → E'` relates the generated cells of `E` in a restriction `σ^*Y` to the
generated cells of `E'` in `Y` (`PresentedExt.Hom.generated_restrict`, `lem:hom-output`).

The proofs are those of the blueprint. Both parts of `lem:generated-cell-natural` hold by
definition. The members of a generated cell, which `def:generated-cell` also defines, are the cells
`f(e)` of `Y` for the cells `e` of `[T]`; they are not a declaration of this file. The main
declarations are `PresentedExt.generated`, in terms of which the normal form of `NormalForm.lean`
(`thm:presented-normal-form`) is stated, and `PresentedExt.Hom.generated_restrict`.

## Background

A presented extension `E : PresentedExt Θ` (`Presented.lean`, `def:presented-extension`) consists
of a globular extension `E.ext`, a base `λ : Θ → E.ext`, for every table `T` and every `n ≥ 0` a type
`E.Gen T n`, the set `Gen_{T,n}` of generators of arity table `T` and dimension `n`, and for every
generator `X` its output `E.output X = φ_X`, an `(n+1)`-cell of `D^T`; the outputs present `λ` over
the identity of `Θ`. The models of `E` are the models of `E.ext`. The representable `D^T_E` of a
table `T` (`tableRep E.ext T`, in `Representables.lean`, `def:table-representable`) is the
representable model at the vertex of the chosen globular sum of `T` in `E.ext`.

A morphism of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom`, in `PresentedHom.lean`,
`def:presented-hom`) consists of a morphism of globular extensions `σ.map : E.ext → E'.ext`, written
`σ`, with `σ ∘ λ = λ'`, and injective maps `σ.gen = γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` such that
`φ_{γ(X)} = ζ^σ_T(φ_X)`. Here `ζ^σ_T : D^T_E → σ^* D^T_{E'}` (`repCompare σ T`, in
`BaseChange.lean`, `def:representable-comparison`) is the morphism of models named by the main
disks of `D^T_{E'}`. For a morphism of models `u : Y → W` of `E'.ext`, the morphism
`σ^*u : σ^*Y → σ^*W` (`restrictModelHom σ u`, in `Restriction/Restrict.lean`, `def:restrict-model`)
is its restriction along `σ`, with components `(σ^*u)_c = u_{σ(c)}`. For a presheaf `Y` on
`E'.ext`, the map `Presheaf.cellToRestrict σ Y` (in `Globular/RestrictCell.lean`,
`def:cell-to-restrict`) reads an `m`-cell of `Y` as an `m`-cell of `σ^*Y`. On paper it is the
identity; in Lean it is the restriction along the transport morphism of the equation
`σ(ι(D_m)) = ι(D_m)`, which holds by a proof and not by definition.

In the statements, `(modelCat E.ext).Hom A B`, `(modelCat E.ext).comp p f` and
`(modelCat E.ext).id A` are the morphisms of models `A → B`, the composite `p ∘ f` and the identity
of `A`; `f.app _ x` is the image `f(x)` of a cell `x` under a morphism `f`; and `Y.val.Cell m` is
the set of `m`-cells of a model `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The generated cell** (blueprint `def:generated-cell`). For a presented extension `E` over
`Θ`, a table `T`, a number `n ≥ 0`, a generator `X ∈ Gen_{T,n}`, a model `Y` of `E` and a morphism
of models `f : D^T → Y`, the generated cell of `X` and `f` is the `(n+1)`-cell
`X[f] = f(φ_X)` of `Y`. -/
def PresentedExt.generated (E : PresentedExt Θ) {T : Table} {n : Nat} (X : E.Gen T n)
    {Y : Mod E.ext} (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) : Y.val.Cell (n + 1) :=
  f.app _ (E.output X)

/-- The defining equation `X[f] = f(φ_X)` of the generated cell (blueprint `def:generated-cell`),
for rewriting in later files. -/
theorem PresentedExt.generated_def (E : PresentedExt Θ) {T : Table} {n : Nat} (X : E.Gen T n)
    {Y : Mod E.ext} (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) :
    E.generated X f = f.app _ (E.output X) := rfl

/-- **Generated cells under morphisms** (blueprint `lem:generated-cell-natural` (a)). For a
presented extension `E` over `Θ`, a table `T`, a number `n ≥ 0`, a generator `X ∈ Gen_{T,n}`, models
`Y` and `Y'` of `E` and morphisms of models `f : D^T → Y` and `p : Y → Y'`,
`p(X[f]) = X[p ∘ f]`. -/
theorem PresentedExt.app_generated (E : PresentedExt Θ) {T : Table} {n : Nat} (X : E.Gen T n)
    {Y Y' : Mod E.ext} (p : (modelCat E.ext).Hom Y Y')
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) :
    p.app _ (E.generated X f) = E.generated X ((modelCat E.ext).comp p f) := rfl

/-- **The output is a generated cell** (blueprint `lem:generated-cell-natural` (b)). For a
presented extension `E` over `Θ`, a table `T`, a number `n ≥ 0` and a generator `X ∈ Gen_{T,n}`,
the output of `X` is the generated cell of `X` and the identity of `D^T`: `X[id] = φ_X`. -/
theorem PresentedExt.generated_id (E : PresentedExt Θ) {T : Table} {n : Nat} (X : E.Gen T n) :
    E.generated X ((modelCat E.ext).id (tableRep E.ext T)) = E.output X := rfl

/-- **Generated cells along a morphism of presented extensions** (blueprint `lem:hom-output`).
Let `E` and `E'` be presented extensions over `Θ` and `(σ, γ) : E → E'` a morphism of presented
extensions. Let `T` be a table, `n ≥ 0`, `X ∈ Gen^E_{T,n}`, `Y` a model of `E'` and
`f' : D^T_{E'} → Y` a morphism of models of `E'`, and let
`f = σ^*f' ∘ ζ^σ_T : D^T_E → σ^*Y`. Then `X[f] = γ(X)[f']` as `(n+1)`-cells of `σ^*Y`, where the
right side, an `(n+1)`-cell of `Y`, is read as a cell of `σ^*Y` by `Presheaf.cellToRestrict`. -/
theorem PresentedExt.Hom.generated_restrict {E E' : PresentedExt Θ} (σ : PresentedExt.Hom E E')
    {T : Table} {n : Nat} (X : E.Gen T n) {Y : Mod E'.ext}
    (f' : (modelCat E'.ext).Hom (tableRep E'.ext T) Y) :
    E.generated X ((modelCat E.ext).comp (restrictModelHom σ.map f') (repCompare σ.map T))
      = Presheaf.cellToRestrict σ.map Y.val (E'.generated (σ.gen X) f') := by
  show (restrictModelHom σ.map f').app _ ((repCompare σ.map T).app _ (E.output X))
    = Presheaf.cellToRestrict σ.map Y.val (f'.app _ (E'.output (σ.gen X)))
  -- First, the output equation `φ_{γ(X)} = ζ^σ_T(φ_X)` of `(σ, γ)` (`def:presented-hom`).
  rw [σ.output_gen X]
  -- Next, `lem:cell-of-restrict-map` for `f'`; finally, reading a cell of `σ^*Y` as a cell of
  -- `Y` and back returns it (`lem:cell-to-restrict-inv`).
  exact (Eq.trans (congrArg (Presheaf.cellToRestrict σ.map Y.val)
    (Presheaf.cellOfRestrict_map σ.map f' _)) (Presheaf.cellToRestrict_cellOfRestrict σ.map Y.val _)).symm

end HomotopyHypothesis.Globular
