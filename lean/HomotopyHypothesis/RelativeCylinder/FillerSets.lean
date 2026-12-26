import HomotopyHypothesis.RelativeCylinder.BaseChangeFree
import HomotopyHypothesis.PresentedComplexes.Presented
import HomotopyHypothesis.PresentedComplexes.PresentedHom

/-!
# Filler sets

Let `Θ` be a globular extension, `E` a presented extension over `Θ` and `O` composition
operations on its globular extension. A marked generator of `E` is a pair `(X, S)` of a generator
`X ∈ Gen_{T,n}` and a marking `S` of its arity table `T`. A filler set `Φ` on `E` for `O` assigns
to every marked generator `(X, S)` either nothing or an `(n+2)`-cell `Φ(X, S)` of the chosen
relative cylinder `J_{T,S}` over `(E, O)`. This file defines filler sets, their restriction
`Φ|_P` to a set `P` of marked generators and their order `Φ ≤ Φ'` (blueprint `def:filler-set`),
proves that the order is reflexive and transitive and that `Φ|_P ≤ Φ`
(`lem:filler-set-order`), defines the filler sets that are defined at every marked generator
(`def:filler-set-defined-everywhere`) and the empty filler set (`def:empty-filler-set`), and, for
a morphism of presented extensions `(σ, γ) : E → E'`, defines the reading `σ_!Φ` of `Φ` along
`(σ, γ)` and the relation "`Φ'` extends `Φ` along `(σ, γ)`" (`def:filler-set-read`), and proves
that `σ_!Φ` extends `Φ` (`lem:filler-set-read-extends`).

The formalization departs from the blueprint in three points of encoding, recorded in
`rem:filler-set-encoding` and `rem:filler-set-read`. A filler set is a function with values in
optional cells, the absent value standing for "nothing", wrapped in a structure with one field.
The restriction decides membership in `P` classically. The reading picks the generator `X` with
`γ(X) = X'` by the axiom of choice when there is one; the injectivity of `γ` is used only in
`read_extends`, to identify the chosen generator.

The definitions are `FillerSet`, `FillerSet.restrict`, `FillerSet.Le`, `FillerSet.IsTotal`,
`FillerSet.empty`, `FillerSet.read` and `FillerSet.Extends`; the results are `FillerSet.le_refl`, `FillerSet.Le.trans`,
`FillerSet.restrict_le` and `FillerSet.read_extends`. The lemmas `FillerSet.ext`,
`FillerSet.restrict_def` and `FillerSet.empty_val` serve the proofs, and `FillerSet.restrict_congr`
(two sets of marked generators with the same members give the same restriction) has no blueprint
node of its own.

## Background

A presented extension `E` over `Θ` (`PresentedExt`, in `PresentedComplexes/Presented.lean`,
blueprint `def:presented-extension`) is a globular extension `E.ext` with a base `λ : Θ → E.ext`,
a set `Gen_{T,n}` (`E.Gen T n`) of generators of arity table `T` and dimension `n` for every table
`T` and every `n ≥ 0`, and an `(n+1)`-cell `φ_X` of `D^T` for every generator `X ∈ Gen_{T,n}`, such
that the cells `φ_X` present `λ`. Composition operations `O` on `E.ext` (`CompositionOps`, in
`Coherator/CompositionOps.lean`, blueprint `def:composition-operations`) are a choice of
whiskering, reversal and identity operations with their filler equations. A marking `S` of a table
`T` (`T.Marking`, in `Tables/Markings.lean`, blueprint `def:table-marking`) is a sub-presheaf of
the globular set `[T]` that does not contain every cell of `[T]`. The chosen relative cylinder
`J_{T,S}` of `S` over `(E, O)` (`Model.relCyl O S`, in `MarkingCylinderExists.lean`, blueprint
`def:chosen-relative-cylinder`) is a relative cylinder of `S`, chosen by the axiom of choice; its
`k`-cells are the terms of `(Model.relCyl O S).cx.model.val.Cell k`, the `k`-cells of the model of
the cell complex `cx`.

A morphism of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom`, in
`PresentedComplexes/PresentedHom.lean`, blueprint `def:presented-hom`) consists of a morphism of
globular extensions `σ` (`σ.map`) compatible with the bases and injective maps
`γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` (`σ.gen`) compatible with the outputs. The image `σ_♯O` of `O`
along `σ` (`O.image σ.map`, in `AraCoherator/Images.lean`, blueprint `def:ops-image`) is a set
of composition operations on `E'.ext`. For composition operations `O'` on `E'.ext` and a proof
`hO` of `σ_♯O = O'`, the comparison `ζ̄^σ_S : J_S → σ^*J^{E'}_S` (`Model.relCylCompare O σ.map hO S`,
in `BaseChange.lean`, blueprint `def:relative-cylinder-comparison`) is the morphism of models that
carries the datum of `J_S` over `E` to the restriction along `σ` of the datum of `J^{E'}_S`. A
`k`-cell of the restriction `σ^*Y` of a model `Y` is read as a `k`-cell of `Y` by
`Presheaf.cellOfRestrict σ.map` (in `Globular/RestrictCell.lean`, blueprint `def:cell-to-restrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **Filler set** (blueprint `def:filler-set` (1), (2)). Let `Θ` be a globular extension, `E` a
presented extension over `Θ` and `O` composition operations on `E`. A filler set `Φ` on `E` for `O`
assigns to every marked generator `(X, S)`, with `X ∈ Gen_{T,n}` and `S` a marking of `T`, either
nothing or an `(n+2)`-cell `Φ(X, S)` of the chosen relative cylinder `J_{T,S}` over `(E, O)`; in
the second case `Φ` is defined at `(X, S)`.

The value `Φ.val X S` is `none` for "nothing" and `some x` for the cell `x` (`rem:filler-set-encoding`).
The function is wrapped in a structure with one field because a bare function type with the
implicit arguments `T` and `n` would have these arguments inserted wherever a filler set is
passed as an argument. -/
structure FillerSet (E : PresentedExt Θ) (O : CompositionOps E.ext) : Type where
  val : {T : Table} → {n : Nat} → E.Gen T n → (S : T.Marking) →
    Option ((Model.relCyl O S).cx.model.val.Cell (n + 2))

namespace FillerSet

variable {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- Two filler sets with the same value at every marked generator are equal
(`rem:filler-set-encoding`). -/
theorem ext {Φ Φ' : FillerSet E O}
    (h : ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking), Φ.val X S = Φ'.val X S) :
    Φ = Φ' := by
  cases Φ with
  | mk v =>
    cases Φ' with
    | mk v' =>
      have hv : @v = @v' := by
        funext T n X S
        exact h X S
      subst hv
      rfl

open Classical in
/-- **Restriction of a filler set** (blueprint `def:filler-set` (3)). For a filler set `Φ` on `E`
for `O` and a set `P` of marked generators of `E`, the restriction `Φ|_P` is the filler set that is
defined at `(X, S)` exactly when `(X, S) ∈ P` and `Φ` is defined at `(X, S)`, with the value
`Φ(X, S)` there.

The set `P` is a predicate on marked generators, and membership in it is decided classically. -/
noncomputable def restrict (Φ : FillerSet E O)
    (P : {T : Table} → {n : Nat} → E.Gen T n → T.Marking → Prop) : FillerSet E O :=
  ⟨fun X S => if P X S then Φ.val X S else none⟩

/-- The defining equation of the restriction `Φ|_P`, for rewriting. -/
theorem restrict_def (Φ : FillerSet E O) (P : {T : Table} → {n : Nat} → E.Gen T n → T.Marking → Prop)
    {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking) :
    (restrict Φ P).val X S = (open Classical in if P X S then Φ.val X S else none) := rfl

/-- **Order of filler sets** (blueprint `def:filler-set` (4)). For filler sets `Φ` and `Φ'` on `E`
for `O`, `Φ ≤ Φ'` holds if, for every marked generator `(X, S)` at which `Φ` is defined, `Φ'` is
defined at `(X, S)` and `Φ'(X, S) = Φ(X, S)`. -/
def Le (Φ Φ' : FillerSet E O) : Prop :=
  ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (x : (Model.relCyl O S).cx.model.val.Cell (n + 2)), Φ.val X S = some x → Φ'.val X S = some x

/-- **The restriction is below the filler set** (blueprint `lem:filler-set-order` (c)). For a
filler set `Φ` on `E` for `O` and every set `P` of marked generators of `E`, `Φ|_P ≤ Φ`. -/
theorem restrict_le (Φ : FillerSet E O)
    (P : {T : Table} → {n : Nat} → E.Gen T n → T.Marking → Prop) : Le (restrict Φ P) Φ := by
  intro T n X S x h
  by_cases hP : P X S
  -- Case `(X, S) ∈ P`: the value of `Φ|_P` at `(X, S)` is that of `Φ`.
  · rw [restrict_def, ite_eq_left hP] at h
    exact h
  -- Case `(X, S) ∉ P`: `Φ|_P` is not defined at `(X, S)`, against the hypothesis.
  · rw [restrict_def, ite_eq_right hP] at h
    exact absurd h.symm (Option.some_ne_none x)

/-- **The order of filler sets is transitive** (blueprint `lem:filler-set-order` (b)). For filler
sets `Φ`, `Φ'` and `Φ''` on `E` for `O`, if `Φ ≤ Φ'` and `Φ' ≤ Φ''`, then `Φ ≤ Φ''`. -/
theorem Le.trans {Φ Φ' Φ'' : FillerSet E O} (h₁ : Φ.Le Φ') (h₂ : Φ'.Le Φ'') : Φ.Le Φ'' :=
  fun X S x h => h₂ X S x (h₁ X S x h)

/-- **The order of filler sets is reflexive** (blueprint `lem:filler-set-order` (a)). For a filler
set `Φ` on `E` for `O`, `Φ ≤ Φ`. -/
theorem le_refl (Φ : FillerSet E O) : Φ.Le Φ := fun _ _ _ h => h

/-! ### Filler sets defined everywhere, the empty filler set, and restrictions to equal sets -/

/-- **Filler sets defined at every marked generator** (blueprint
`def:filler-set-defined-everywhere`). A filler set `Φ` on `E` for `O` is defined at every marked
generator if `Φ` is defined at `(X, S)` for every generator `X ∈ Gen_{T,n}` and every marking `S`
of `T`, that is, `Φ.val X S` is a cell and not `none`. -/
def IsTotal (Φ : FillerSet E O) : Prop :=
  ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking), (Φ.val X S).isSome

/-- **The empty filler set** (blueprint `def:empty-filler-set`). For a presented extension `E`
and composition operations `O` on `E`, the filler set on `E` for `O` that is defined at no marked
generator. The recursion of `def:fillers-below` (2), in the chapter "Relative cylinders over Ara coherators",
starts with it. -/
def empty (E : PresentedExt Θ) (O : CompositionOps E.ext) : FillerSet E O := ⟨fun _ _ => none⟩

/-- The defining equation of the empty filler set, for rewriting. -/
theorem empty_val (E : PresentedExt Θ) (O : CompositionOps E.ext) {T : Table} {n : Nat} (X : E.Gen T n)
    (S : T.Marking) : (empty E O).val X S = none := rfl

/-- For a filler set `Φ` and two sets `P` and `Q` of marked generators with the same members,
`Φ|_P = Φ|_Q`. It has no blueprint node of its own; the proof of
`lem:coherator-filler-set-recursion` (a) in the chapter "Relative cylinders over Ara coherators" uses it at the
keys `(D + 1, 0)`. -/
theorem restrict_congr (Φ : FillerSet E O) (P Q : {T : Table} → {n : Nat} → E.Gen T n → T.Marking → Prop)
    (h : ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking), P X S ↔ Q X S) :
    Φ.restrict P = Φ.restrict Q := by
  refine FillerSet.ext (fun X S => ?_)
  rw [restrict_def, restrict_def]
  by_cases hP : P X S
  · rw [ite_eq_left hP, ite_eq_left ((h X S).mp hP)]
  · rw [ite_eq_right hP, ite_eq_right (fun hQ => hP ((h X S).mpr hQ))]

/-! ### Reading a filler set along a morphism of presented extensions -/

variable {E' : PresentedExt Θ}

open Classical in
/-- **Reading of a filler set along a morphism** (blueprint `def:filler-set-read` (1)). Let
`(σ, γ) : E → E'` be a morphism of presented extensions over `Θ`, `O` composition operations on
`E`, `O'` composition operations on `E'` with `σ_♯O = O'`, and `Φ` a filler set on `E` for `O`.
The reading `σ_!Φ` is the filler set on `E'` for `O'` that is defined at a marked generator
`(X', S)` of `E'` exactly when `X' = γ(X)` for a generator `X` of `E` such that `Φ` is defined at
`(X, S)`, with the value `σ_!Φ(γ(X), S) = ζ̄^σ_S(Φ(X, S))` there.

The generator `X` with `γ(X) = X'` is picked by the axiom of choice when it exists; it is unique
because `γ` is injective, and `read_extends` uses this (`rem:filler-set-read`). The cell
`ζ̄^σ_S(Φ(X, S))` of `σ^*J^{E'}_S` is read in `J^{E'}_S` by `Presheaf.cellOfRestrict`. -/
noncomputable def read (Φ : FillerSet E O) (σ : PresentedExt.Hom E E') {O' : CompositionOps E'.ext}
    (hO : O.image σ.map = O') : FillerSet E' O' :=
  ⟨fun X' S =>
    if h : ∃ X, σ.gen X = X' then
      Option.map (fun x => Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ x))
        (Φ.val (Classical.choose h) S)
    else none⟩

/-- **Extension of a filler set along a morphism** (blueprint `def:filler-set-read` (2)). Let
`(σ, γ) : E → E'` be a morphism of presented extensions over `Θ`, `O` and `O'` composition
operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for `O` and `Φ'` a filler
set on `E'` for `O'`. Then `Φ'` extends `Φ` along `(σ, γ)` if, for every marked generator `(X, S)`
of `E` at which `Φ` is defined, `Φ'` is defined at `(γ(X), S)` and
`Φ'(γ(X), S) = ζ̄^σ_S(Φ(X, S))`.

The proof `hO` of `σ_♯O = O'` is an argument because the comparison `ζ̄^σ_S` is defined only
under it (`rem:filler-set-read`). -/
def Extends (σ : PresentedExt.Hom E E') {O' : CompositionOps E'.ext} (hO : O.image σ.map = O')
    (Φ : FillerSet E O) (Φ' : FillerSet E' O') : Prop :=
  ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (x : (Model.relCyl O S).cx.model.val.Cell (n + 2)), Φ.val X S = some x →
      Φ'.val (σ.gen X) S = some (Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ x))

open Classical in
/-- **The reading of a filler set extends it** (blueprint `lem:filler-set-read-extends`). Let
`(σ, γ) : E → E'` be a morphism of presented extensions over `Θ`, `O` composition operations on
`E`, `O'` composition operations on `E'` with `σ_♯O = O'`, and `Φ` a filler set on `E` for `O`.
Then `σ_!Φ` extends `Φ` along `(σ, γ)`. -/
theorem read_extends (Φ : FillerSet E O) (σ : PresentedExt.Hom E E') {O' : CompositionOps E'.ext}
    (hO : O.image σ.map = O') : Extends σ hO Φ (read Φ σ hO) := by
  intro T n X S x hx
  -- The generator chosen with image `γ(X)` is `X`, by the injectivity of `γ`.
  have hex : ∃ X', σ.gen X' = σ.gen X := ⟨X, rfl⟩
  have hc : Classical.choose hex = X := σ.gen_injective (Classical.choose_spec hex)
  show (if h : ∃ X', σ.gen X' = σ.gen X then
      Option.map (fun x => Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ x))
        (Φ.val (Classical.choose h) S) else none) = _
  rw [dite_eq_left hex, hc, hx]
  rfl

end FillerSet

/-! ### Extensions along composites -/

variable {E E' E'' : PresentedExt Θ}

/-- The comparisons of relative cylinders compose on cells. Let `σ : E → E'` and `τ : E' → E''` be
morphisms of presented extensions over `Θ`, and `O`, `O'` and `O''` composition operations on `E`,
`E'` and `E''` with `σ_♯O = O'` and `τ_♯O' = O''`. For a marking `S` of a table `T` and a `k`-cell
`x` of `J^E_S`, the cell `ζ̄^τ_S(ζ̄^σ_S(x))` of `Y^{E''}_S` equals `ζ̄^{τ∘σ}_S(x)`, where each image
under a comparison is read as a cell of the relative cylinder over the target extension. It is the
cellwise form of `lem:relative-cylinder-comparison-compose` (b) and is the main step of the proof of
`lem:filler-set-extends-compose`; it has no blueprint node of its own. -/
theorem cellOfRestrict_relCylCompare_comp {O : CompositionOps E.ext} {O' : CompositionOps E'.ext}
    {O'' : CompositionOps E''.ext} (σ : PresentedExt.Hom E E') (τ : PresentedExt.Hom E' E'')
    (h₁ : O.image σ.map = O') (h₂ : O'.image τ.map = O'') {T : Table} (S : T.Marking) {k : Nat}
    (x : (relCyl O S).cx.model.val.Cell k) :
    Presheaf.cellOfRestrict τ.map (relCyl O'' S).cx.model.val ((relCylCompare O' τ.map h₂ S).app _
        (Presheaf.cellOfRestrict σ.map (relCyl O' S).cx.model.val ((relCylCompare O σ.map h₁ S).app _ x)))
      = Presheaf.cellOfRestrict (GlobularFunctor.comp τ.map σ.map) (relCyl O'' S).cx.model.val
          ((relCylCompare O (GlobularFunctor.comp τ.map σ.map)
            (Eq.trans (O.image_comp σ.map τ.map) (Eq.trans (congrArg (fun P => P.image τ.map) h₁) h₂)) S).app _ x) := by
  -- `ζ̄^{τ∘σ}_S = σ^*(ζ̄^τ_S) ∘ ζ̄^σ_S` (`lem:relative-cylinder-comparison-compose` (b)); then reading
  -- along `σ` and then along `τ` is reading along `τ ∘ σ` (`lem:cell-to-restrict-comp` (2)).
  rw [relCylCompare_comp O σ.map τ.map h₁ h₂ S]
  show _ = Presheaf.cellOfRestrict (GlobularFunctor.comp τ.map σ.map) _
      ((restrictModelHom σ.map (relCylCompare O' τ.map h₂ S)).app _ ((relCylCompare O σ.map h₁ S).app _ x))
  rw [restrictModelHom_app_eq σ.map (relCylCompare O' τ.map h₂ S)]
  refine Eq.trans ?_ (cellOfRestrict_comp τ.map σ.map (relCyl O'' S).cx.model.val _)
  exact congrArg (Presheaf.cellOfRestrict τ.map _) (Presheaf.cellOfRestrict_cellToRestrict σ.map _ _).symm

/-- **Extensions along composites** (blueprint `lem:filler-set-extends-compose`). Let `Θ` be a
globular extension, `E`, `E'` and `E''` presented extensions over `Θ`, and `σ : E → E'` and
`τ : E' → E''` morphisms of presented extensions. Let `O`, `O'` and `O''` be composition operations
on `E`, `E'` and `E''` with `σ_♯O = O'` (the hypothesis `h₁`) and `τ_♯O' = O''` (the hypothesis
`h₂`), and let `Φ`, `Φ'` and `Φ''` be filler sets on `E`, `E'` and `E''` for `O`, `O'` and `O''`. If
`Φ'` extends `Φ` along `σ` and `Φ''` extends `Φ'` along `τ` (`def:filler-set-read` (2)), then `Φ''`
extends `Φ` along `τ ∘ σ`.

An extension along `τ ∘ σ` takes a proof of `(τ ∘ σ)_♯O = O''`. The one written in the statement is
obtained from `h₁`, `h₂` and `(τ ∘ σ)_♯O = τ_♯(σ_♯O)` (`lem:ops-image-functorial` (b)); since two
proofs of a proposition are equal, the statement does not depend on it. -/
theorem FillerSet.Extends.comp {O : CompositionOps E.ext} {O' : CompositionOps E'.ext}
    {O'' : CompositionOps E''.ext} (σ : PresentedExt.Hom E E') (τ : PresentedExt.Hom E' E'')
    (h₁ : O.image σ.map = O') (h₂ : O'.image τ.map = O'') {Φ : FillerSet E O} {Φ' : FillerSet E' O'}
    {Φ'' : FillerSet E'' O''} (hσ : FillerSet.Extends σ h₁ Φ Φ') (hτ : FillerSet.Extends τ h₂ Φ' Φ'') :
    FillerSet.Extends (PresentedExt.Hom.comp τ σ)
      (Eq.trans (O.image_comp σ.map τ.map) (Eq.trans (congrArg (fun P => P.image τ.map) h₁) h₂)) Φ Φ'' := by
  intro T n X S x hx
  -- `Φ''(τσX, S) = ζ̄^τ_S(ζ̄^σ_S(x))` by the two extensions, and the map of generators of `τ ∘ σ`
  -- sends `X` to `τσX` by definition.
  have h1 := hτ (σ.gen X) S _ (hσ X S x hx)
  exact Eq.trans h1 (congrArg some (cellOfRestrict_relCylCompare_comp σ τ h₁ h₂ S x))

end HomotopyHypothesis.Globular
