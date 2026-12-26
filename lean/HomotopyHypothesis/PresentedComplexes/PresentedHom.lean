import HomotopyHypothesis.PresentedComplexes.Presented

/-!
# Morphisms of presented extensions

This file formalizes the second part of the blueprint subsection "Presented extensions and their
morphisms" of the section "Presented extensions" (`sec:presentedcomplexes-presented`). Let `Θ` be a
globular extension and `E`, `E'` presented extensions over `Θ` with bases `λ` and `λ'`. A morphism
of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom`, blueprint `def:presented-hom`)
consists of a morphism of globular extensions `σ : E → E'` with `σ ∘ λ = λ'` and, for every table
`T` and every `n ≥ 0`, an injective map `γ : Gen^E_{T,n} → Gen^{E'}_{T,n}`, such that
`φ_{γ(X)} = ζ^σ_T(φ_X)` for every generator `X` of `E`. The identity and the composite are
`PresentedExt.Hom.id` and `PresentedExt.Hom.comp`. A morphism `(σ, γ)` is a cellular morphism of
presented extensions (`PresentedExt.CellularHom`, `def:presented-cellular-hom`) when the outputs of
its new generators, the generators of `E'` outside the image of `γ`, present `σ` over `λ`.

The proofs that the identity and the composite are morphisms of presented extensions are those of
the blueprint. They use two rules for the reverse identification of the cells of a restricted
presheaf, which `lem:cell-to-restrict-comp` states for the identification itself and which the
blueprint proof transfers to the reverse through `lem:cell-to-restrict-inv`: along the identity
the reverse identification is the identity (`cellOfRestrict_id`), and along a composite `G ∘ F` it
is the reverse identification along `F` followed by the one along `G` (`cellOfRestrict_comp`); both
rules are in `Globular/RestrictCell.lean`. The output equation of a composite is the separate lemma `PresentedExt.Hom.comp_output_gen`. As
`rem:presented-cellular-hom` records, composites are defined for morphisms of presented extensions
and not for cellular morphisms.

## Background

A presented extension `E : PresentedExt Θ` (`Presented.lean`, `def:presented-extension`) consists of
a globular extension `E.ext`, a morphism of globular extensions `E.base : Θ → E.ext`, its base `λ`,
for every table `T` and every `n` a type `E.Gen T n` of generators of arity table `T` and dimension
`n`, the set `Gen^E_{T,n}` of the blueprint, and for every generator `X` its output
`E.output X = φ_X`, an `(n+1)`-cell of the representable `D^T_E`; the outputs present `λ` over the
identity of `Θ`. For morphisms of globular extensions `λ : Θ → C` and `F : C → D`, sets `G_{T,n}`
and `(n+1)`-cells `ψ_X` of `D^T_D` for `X ∈ G_{T,n}`, the proposition `Presents λ F G ψ`
(`Presented.lean`, `def:outputs-present`) says that there are a presentation of `F` as a relative
cellular morphism and a bijection `e` from its generators onto the disjoint union of the sets
`G_{T,n}` such that, for every generator `g` with arity `a_g`, dimension `d_g` and filler `φ_g`,
some object `a` of `Θ` with `λ(a) = a_g` carries a globular sum structure `(U, s)` with
`e(g) ∈ G_{U,d_g}` and `ψ_{e(g)}` equal to `φ_g` read in `D^U_D` through the comparison of globular
sums.

The representable `D^T_E` of a table `T` (`tableRep E T`, in `Representables.lean`,
`def:table-representable`) is the representable model at the vertex of the chosen globular sum of
`T` in `E`; `(tableRep E T).val` is its underlying presheaf. For a morphism of globular extensions
`σ : E → E'`, the comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}` (`repCompare σ T`, in
`BaseChange.lean`, `def:representable-comparison`) is the morphism of models named by the main disks
of `D^T_{E'}`; along the identity it is the identity, and along a composite `τ ∘ σ` it is
`σ^*(ζ^τ_T) ∘ ζ^σ_T` (`repCompare_id`, `repCompare_comp`, `lem:representable-comparison-compose`).
For a presheaf `Y` on `E'`, the reverse identification `Presheaf.cellOfRestrict σ Y`
(`Globular/RestrictCell.lean`, `def:cell-to-restrict`) reads an `n`-cell of the restriction `σ^*Y`
(`Y.restrictAlong σ.functor`) as an `n`-cell of `Y`. On paper it is the identity; in Lean it is the
restriction along the transport morphism from `ι(D_n)` to `σ(ι(D_n))`, because these objects are
equal by a proof and not by definition (`rem:cell-to-restrict-encoding`). Finally
`GlobularFunctor.id E` is the identity of `E` and `GlobularFunctor.comp τ σ` is the composite
`τ ∘ σ` (`def:ext-cat`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- Morphisms of presented extensions (`def:presented-hom` (1)). For presented extensions `E` and
`E'` over `Θ` with bases `λ` and `λ'`, a morphism `(σ, γ) : E → E'` consists of a morphism of
globular extensions `σ : E → E'` with `σ ∘ λ = λ'` and, for every table `T` and every `n ≥ 0`, an
injective map `γ : Gen^E_{T,n} → Gen^{E'}_{T,n}`, such that `φ_{γ(X)} = ζ^σ_T(φ_X)` for every table
`T`, every `n ≥ 0` and every `X ∈ Gen^E_{T,n}`. The cell `ζ^σ_T(φ_X)` of `σ^* D^T_{E'}` is read as a
cell of `D^T_{E'}` by the reverse identification `Presheaf.cellOfRestrict`. -/
structure PresentedExt.Hom (E E' : PresentedExt Θ) : Type 1 where
  /-- The morphism of globular extensions `σ : E → E'`. -/
  map : GlobularFunctor E.ext E'.ext
  /-- The base equation `σ ∘ λ = λ'`. -/
  base_comp : GlobularFunctor.comp map E.base = E'.base
  /-- The map of generators `γ`, which keeps the arity table and the dimension. -/
  gen : {T : Table} → {n : Nat} → E.Gen T n → E'.Gen T n
  /-- Each map `γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` is injective. -/
  gen_injective : ∀ {T : Table} {n : Nat}, Function.Injective (@gen T n)
  /-- The output equation `φ_{γ(X)} = ζ^σ_T(φ_X)`, with the right side read in `D^T_{E'}`. -/
  output_gen : ∀ {T : Table} {n : Nat} (X : E.Gen T n),
    E'.output (gen X)
      = Presheaf.cellOfRestrict map (tableRep E'.ext T).val ((repCompare map T).app _ (E.output X))

/-- The identity `(id_E, id) : E → E` of a presented extension `E` (`def:presented-hom` (2)). Its
output equation follows from `ζ^{id}_T = id` (`repCompare_id`) and `cellOfRestrict_id`. -/
def PresentedExt.Hom.id (E : PresentedExt Θ) : PresentedExt.Hom E E where
  map := GlobularFunctor.id E.ext
  base_comp := rfl
  gen X := X
  gen_injective h := h
  output_gen X := by
    rw [repCompare_id]
    exact (cellOfRestrict_id E.ext _ (E.output X)).symm

/-- The morphism of globular extensions underlying the identity of `E` is the identity of `E`. -/
theorem PresentedExt.Hom.id_map (E : PresentedExt Θ) :
    (PresentedExt.Hom.id E).map = GlobularFunctor.id E.ext := rfl

/-- Comparison morphisms along a composite, evaluated at a cell: for morphisms of globular
extensions `σ' : A → B` and `τ : B → C`, a table `T` and an `m`-cell `x` of `D^T_A`,
`ζ^τ_T(ζ^{σ'}_T(x)) = ζ^{τ∘σ'}_T(x)` in `D^T_C`, each value of a comparison morphism read as a cell
of the representable over its target. It follows from lem:representable-comparison-compose (b),
lem:cell-of-restrict-map and lem:cell-to-restrict-comp; it is the computation of the output
equation of a composite, `PresentedExt.Hom.comp_output_gen`, and has no blueprint node.
-/
theorem cellOfRestrict_repCompare_comp {A B C : GlobularExtension} (τ : GlobularFunctor B C)
    (σ' : GlobularFunctor A B) (T : Table) {m : Nat} (x : (tableRep A T).val.Cell m) :
    Presheaf.cellOfRestrict τ (tableRep C T).val ((repCompare τ T).app _
        (Presheaf.cellOfRestrict σ' (tableRep B T).val ((repCompare σ' T).app _ x)))
      = Presheaf.cellOfRestrict (GlobularFunctor.comp τ σ') (tableRep C T).val
          ((repCompare (GlobularFunctor.comp τ σ') T).app _ x) := by
  rw [repCompare_comp]
  exact Eq.trans (congrArg (Presheaf.cellOfRestrict τ (tableRep C T).val)
    (Presheaf.cellOfRestrict_map σ' (repCompare τ T) _)) (cellOfRestrict_comp τ σ' _ _)

/-- The output equation of a composite (proof of `def:presented-hom` (3)). For morphisms of
presented extensions `(σ, γ) : E → E'` and `(τ, δ) : E' → E''` over `Θ`, a table `T`, `n ≥ 0` and
`X ∈ Gen^E_{T,n}`, the output of `δ(γ(X))` is `φ_{δ(γ(X))} = ζ^{τ∘σ}_T(φ_X)`, with the right side
read in `D^T_{E''}`. -/
theorem PresentedExt.Hom.comp_output_gen {E E' E'' : PresentedExt Θ}
    (τ : PresentedExt.Hom E' E'') (σ : PresentedExt.Hom E E') {T : Table} {n : Nat}
    (X : E.Gen T n) :
    E''.output (τ.gen (σ.gen X))
      = Presheaf.cellOfRestrict (GlobularFunctor.comp τ.map σ.map) (tableRep E''.ext T).val
          ((repCompare (GlobularFunctor.comp τ.map σ.map) T).app _ (E.output X)) := by
  -- The output equations of `(τ, δ)` and `(σ, γ)`, and composition of comparisons on cells.
  rw [τ.output_gen (σ.gen X), σ.output_gen X]
  exact cellOfRestrict_repCompare_comp τ.map σ.map T (E.output X)

/-- The composite `(τ, δ) ∘ (σ, γ) = (τ ∘ σ, δ ∘ γ) : E → E''` of morphisms of presented extensions
`(σ, γ) : E → E'` and `(τ, δ) : E' → E''` (`def:presented-hom` (3)). The second morphism is the
first argument. -/
def PresentedExt.Hom.comp {E E' E'' : PresentedExt Θ} (τ : PresentedExt.Hom E' E'')
    (σ : PresentedExt.Hom E E') : PresentedExt.Hom E E'' where
  map := GlobularFunctor.comp τ.map σ.map
  base_comp := Eq.trans (congrArg (GlobularFunctor.comp τ.map) σ.base_comp) τ.base_comp
  gen X := τ.gen (σ.gen X)
  gen_injective h := σ.gen_injective (τ.gen_injective h)
  output_gen X := PresentedExt.Hom.comp_output_gen τ σ X

/-- The morphism of globular extensions underlying the composite `(τ, δ) ∘ (σ, γ)` is `τ ∘ σ`. -/
theorem PresentedExt.Hom.comp_map {E E' E'' : PresentedExt Θ} (τ : PresentedExt.Hom E' E'')
    (σ : PresentedExt.Hom E E') :
    (PresentedExt.Hom.comp τ σ).map = GlobularFunctor.comp τ.map σ.map := rfl

/-- The composite `(τ, δ) ∘ (σ, γ)` sends a generator `X` of `E` to `δ(γ(X))`. -/
theorem PresentedExt.Hom.comp_gen {E E' E'' : PresentedExt Θ} (τ : PresentedExt.Hom E' E'')
    (σ : PresentedExt.Hom E E') {T : Table} {n : Nat} (X : E.Gen T n) :
    (PresentedExt.Hom.comp τ σ).gen X = τ.gen (σ.gen X) := rfl

/-- Cellular morphisms of presented extensions (`def:presented-cellular-hom`). Let `E` and `E'` be
presented extensions over `Θ`, where `E` has base `λ`, and let `(σ, γ) : E → E'` be a morphism of
presented extensions. Its new generators of arity table `T` and dimension `n` form the set
`Gen^new_{T,n}(σ) = Gen^{E'}_{T,n} \ γ(Gen^E_{T,n})`. The morphism is cellular if the outputs
`φ_{X'}` of the new generators `X' ∈ Gen^new_{T,n}(σ)`, over all tables `T` and all `n ≥ 0`, present
`σ` over `λ` (`def:outputs-present`). In Lean, `Gen^new_{T,n}(σ)` is the subtype of the generators
`X'` of `E'` of arity table `T` and dimension `n` with `γ(X) ≠ X'` for every `X ∈ Gen^E_{T,n}`. -/
structure PresentedExt.CellularHom (E E' : PresentedExt Θ) : Type 1
    extends PresentedExt.Hom E E' where
  /-- The outputs of the new generators present `σ` over the base `λ` of `E`. -/
  presents_new : Presents E.base map (fun T n => {X' : E'.Gen T n // ∀ X : E.Gen T n, gen X ≠ X'})
    (fun X' => E'.output X'.val)

end HomotopyHypothesis.Globular
