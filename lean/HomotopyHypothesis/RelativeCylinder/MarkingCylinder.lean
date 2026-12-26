import HomotopyHypothesis.RelativeCylinder.MarkingDatum
import HomotopyHypothesis.PresentedComplexes.Complexes

/-!
# Relative cylinders of a marking

Let `E` be a globular extension with composition operations `O`, `T` a table and `S` a marking of
`T`. This file defines the cylinder cells of `S` and the cell of a cylinder datum at each of them
(blueprint `def:marking-cylinder-cells`), the relative cylinders of `S`
(`def:marking-relative-cylinder`), the lift of a cylinder datum out of a relative cylinder
(`def:relative-cylinder-lift`) and the comparison of two relative cylinders
(`def:relative-cylinder-compare-map`). It proves that a morphism of models out of a relative
cylinder is determined by the cylinder datum it carries the datum of the relative cylinder to
(`lem:marking-relative-cylinder`), and that the comparisons between two relative cylinders of `S`
are inverse to each other (`lem:relative-cylinder-compare`). All of these are in the subsection
"Relative cylinders" of the section "Relative cylinders of markings" (`sec:relcylinders-markings`).
The existence of a relative cylinder (`thm:marking-relative-cylinder-exists`) and the chosen
relative cylinder `J_S` (`def:chosen-relative-cylinder`) are in `MarkingCylinderExists.lean`.

A relative cylinder `R` of `S` is a complex `Z` over `E` with a cylinder datum `d_R = (β, θ, μ)`
for `S` in `Z` with two properties: for every model `Y` and every cylinder datum `d` for `S` in
`Y`, exactly one morphism of models `Z → Y` carries `d_R` to `d`; and the presentation of `Z`
attaches exactly the cells `β(e)`, for the cells `e` of `[T]`, and the cells `θ(v)` and `μ_v`, for
the marks `v` of `S`.

The formalization departs from the blueprint in three points of encoding; the proofs are those of
the blueprint. A relative cylinder is a structure (`RelCylinder`) that holds the complex and the
datum as data, and the lift is the morphism that the axiom of choice picks from the existence
clause of the first property. The second property fixes which cells the presentation attaches but
not the steps at which it attaches them: every stage clause is the true one (blueprint
`rem:marking-relative-cylinder-steps`). The bijection between morphisms `R → Y` and cylinder data
for `S` in `Y` (blueprint `rem:marking-relative-cylinder-bijection`) is stated through its three
parts `RelCylinder.lift_carries`, `RelCylinder.lift_unique` and `RelCylinder.hom_ext`.

The main declarations are `RelCylinder`, `RelCylinder.lift`, `RelCylinder.lift_carries`,
`RelCylinder.lift_unique`, `RelCylinder.hom_ext`, `RelCylinder.compare` and
`RelCylinder.compare_comp_compare`. The declarations `MarkingCylDatum.carries_id`,
`MarkingCylDatum.Carries.comp` and the unfolding equation `RelCylinder.compare_def` have no
blueprint node of their own.

## Background

A *marking* `S` of a table `T` (`Table.Marking`, in `Tables/Markings.lean`, blueprint
`def:table-marking`) is a sub-presheaf of the globular set `[T]` of `T` that misses some cell. Its
*marks* are the cells of `[T]` outside `S`; the proposition `S.IsMark v` says that `v` is a mark.
The *representable* `D^T` of `T` over `E` (`tableRep E T`, in
`PresentedComplexes/Representables.lean`, blueprint `def:table-representable`) comes with the
morphism of globular sets `tableGen E T` from `[T]` to the underlying globular set of `D^T`, whose
values are the generating cells of `D^T`. For a morphism of models `f : D^T → Y` and a `k`-cell
`e` of `[T]`, the blueprint writes `f(e)` for the image under `f` of the generating cell of `e`,
the term `f.app _ ((tableGen E T).app k e)`.

A *cylinder datum* `(f₀, f₁, h)` for `S` in a model `Y` (`MarkingCylDatum O S Y`, in
`RelativeCylinder/MarkingDatum.lean`, blueprint `def:marking-cylinder-datum`) consists of two
morphisms of models `f₀, f₁ : D^T → Y`, the bottom `bot` and the top `top`, with `f₀(e) = f₁(e)`
for every cell `e` of `S`, and of a middle cell `h(v) ∈ Y_{k+1}` (`mid v hv`) at every mark `v` of
dimension `k`, whose source is the conjugate of `f₀(v)` along `v` by `h`, formed with the
composites and reversals of `O`, and whose target is `f₁(v)`. A morphism of models `g : Y → Y'`
*carries* `(f₀, f₁, h)` to a cylinder datum `(f₀', f₁', h')` for `S` in `Y'`
(`MarkingCylDatum.Carries`, same file and blueprint node) if `g ∘ f₀ = f₀'`, `g ∘ f₁ = f₁'` and
`g(h(v)) = h'(v)` for every mark `v` of `S`.

A *complex* over `E` (`CellComplex E`, in `PresentedComplexes/Complexes.lean`, blueprint
`def:presented-complex`) is a model `Z` (the field `model`) with a presentation `Q` (the field
`pres`) of the morphism from the empty model to `Z` as a relative cell complex. The presentation
`Q` *attaches exactly* a family of cells `(c_s)_{s ∈ C}` with stage clauses `(P_s)_{s ∈ C}`
(`Q.AttachesExactly c P`, in `Models/Complex.lean`, blueprint `def:attaches-exactly`) if there is
a bijection `e` from the indices of `Q` onto `C` such that, for every index `(k, a)`, the attached
cell of `(k, a)`, with its dimension, is `c_{e(k,a)}` and `P_{e(k,a)}(k)` holds.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {O : CompositionOps E} {T : Table}

/-- The set `C_S` of *cylinder cells* of a marking `S` of a table `T` (blueprint
`def:marking-cylinder-cells`): a symbol `β e` (the constructor `bot`) for every cell `e` of `[T]`,
and symbols `θ v` (`top`) and `μ_v` (`mid`) for every mark `v` of `S`. They index the cells that
the presentation of a relative cylinder attaches. The dimension `k` of the cell is an implicit
argument, and `top` and `mid` also take the proof `hv` that `v` is a mark; since two proofs of a
proposition are equal, the symbol does not depend on it. -/
inductive CylinderCell (S : T.Marking) : Type where
  | bot {k : Nat} (e : T.Cells k) : CylinderCell S
  | top {k : Nat} (v : T.Cells k) (hv : S.IsMark v) : CylinderCell S
  | mid {k : Nat} (v : T.Cells k) (hv : S.IsMark v) : CylinderCell S

variable {S : T.Marking}

/-- The cell of a cylinder datum `d = (f₀, f₁, h)` for `S` in a model `Y` at a cylinder cell, with
its dimension (blueprint `def:marking-cylinder-cells`): for a `k`-cell `e` of `[T]` and a mark `v`
of `S` of dimension `k`, the cylinder cells `β e`, `θ v` and `μ_v` go to `(k, f₀(e))`,
`(k, f₁(v))` and `(k + 1, h(v))`. The value is an element of `Σ k : Nat, Y.val.Cell k`, a pair of
a natural number `k` and a `k`-cell of `Y`. -/
noncomputable def MarkingCylDatum.cellOf {Y : Mod E} (d : MarkingCylDatum O S Y) :
    CylinderCell S → Σ k : Nat, Y.val.Cell k
  | CylinderCell.bot (k := k) e => ⟨k, d.bot.app _ ((tableGen E T).app k e)⟩
  | CylinderCell.top (k := k) v _ => ⟨k, d.top.app _ ((tableGen E T).app k v)⟩
  | CylinderCell.mid (k := k) v hv => ⟨k + 1, d.mid v hv⟩

/-- The identity of a model carries every cylinder datum for `S` in it to itself. It has no
blueprint node of its own and is used in the proof of `lem:relative-cylinder-compare` (1). -/
theorem MarkingCylDatum.carries_id {Y : Mod E} (d : MarkingCylDatum O S Y) :
    d.Carries d ((modelCat E).id Y) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- If `g : Y → Y'` carries a cylinder datum `d` for `S` to `d'` and `g' : Y' → Y''` carries `d'`
to `d''`, then the composite `g' ∘ g` (written `(modelCat E).comp g' g`) carries `d` to `d''`. It
has no blueprint node of its own and is used in the proof of `lem:relative-cylinder-compare` (2)
and in `Persistence.lean`. -/
theorem MarkingCylDatum.Carries.comp {Y Y' Y'' : Mod E} {d : MarkingCylDatum O S Y}
    {d' : MarkingCylDatum O S Y'} {d'' : MarkingCylDatum O S Y''} {g : (modelCat E).Hom Y Y'}
    {g' : (modelCat E).Hom Y' Y''} (h₁ : d.Carries d' g) (h₂ : d'.Carries d'' g') :
    d.Carries d'' ((modelCat E).comp g' g) :=
  ⟨Eq.trans (congrArg ((modelCat E).comp g') h₁.1) h₂.1,
    Eq.trans (congrArg ((modelCat E).comp g') h₁.2.1) h₂.2.1,
    fun v hv => Eq.trans (congrArg (g'.app _) (h₁.2.2 v hv)) (h₂.2.2 v hv)⟩

variable (O S) in
/-- A *relative cylinder* of a marking `S` of a table `T` over the globular extension `E` and the
composition operations `O` (blueprint `def:marking-relative-cylinder`): a complex `Z` over `E` (the
field `cx`) with presentation `Q` and a cylinder datum `d_R = (β, θ, μ)` for `S` in `Z` (the field
`datum`), with the following two properties.

(i) For every model `Y` of `E` and every cylinder datum `d` for `S` in `Y`, there is exactly one
morphism of models `Z → Y` that carries `d_R` to `d` (the field `universal`).

(ii) The presentation `Q` attaches exactly the cells of `d_R` at the cylinder cells of `S`, with
every stage clause true (the field `attaches`): there is a bijection from the indices of `Q` onto
the cylinder cells of `S` that sends each index to a cylinder cell at which the cell of `d_R` is
the attached cell of the index, with its dimension.

So `Q` attaches the cells `β(e)`, for the cells `e` of `[T]`, and the cells `θ(v)` and `μ_v`, for
the marks `v` of `S`. The stage clause `fun _ _ => True` leaves free the steps at which these cells
are attached (blueprint `rem:marking-relative-cylinder-steps`). As in the blueprint, `R` also
stands for the complex and for its model, which is `R.cx.model` in Lean. -/
structure RelCylinder : Type 1 where
  cx : CellComplex E
  datum : MarkingCylDatum O S cx.model
  universal : ∀ (Y : Mod E) (d : MarkingCylDatum O S Y),
    ∃ g : (modelCat E).Hom cx.model Y, datum.Carries d g ∧
      ∀ g' : (modelCat E).Hom cx.model Y, datum.Carries d g' → g' = g
  attaches : cx.pres.AttachesExactly datum.cellOf (fun _ _ => True)

/-- The *lift* `lift_R(d) : R → Y` of a cylinder datum `d` for `S` in a model `Y` out of a
relative cylinder `R` of `S` (blueprint `def:relative-cylinder-lift`): the morphism of models that
carries the datum `d_R` of `R` to `d`, given by property (i) of `RelCylinder`. The axiom of choice
picks it from the existence clause; by `RelCylinder.lift_unique` it is the only such morphism. -/
noncomputable def RelCylinder.lift (R : RelCylinder O S) {Y : Mod E} (d : MarkingCylDatum O S Y) :
    (modelCat E).Hom R.cx.model Y :=
  Classical.choose (R.universal Y d)

/-- *Morphisms out of a relative cylinder*, part (1) (blueprint `lem:marking-relative-cylinder`).
Let `E` be a globular extension with composition operations `O`, `T` a table, `S` a marking of
`T`, `R` a relative cylinder of `S` with datum `d_R`, and `d` a cylinder datum for `S` in a model
`Y` of `E`. Then the lift `lift_R(d)` carries `d_R` to `d`. -/
theorem RelCylinder.lift_carries (R : RelCylinder O S) {Y : Mod E} (d : MarkingCylDatum O S Y) :
    R.datum.Carries d (R.lift d) :=
  (Classical.choose_spec (R.universal Y d)).1

/-- *Morphisms out of a relative cylinder*, part (2) (blueprint `lem:marking-relative-cylinder`).
Let `E` be a globular extension with composition operations `O`, `T` a table, `S` a marking of
`T`, `R` a relative cylinder of `S` with datum `d_R`, `d` a cylinder datum for `S` in a model `Y`
of `E`, and `g : R → Y` a morphism of models that carries `d_R` to `d`. Then `g = lift_R(d)`. -/
theorem RelCylinder.lift_unique (R : RelCylinder O S) {Y : Mod E} (d : MarkingCylDatum O S Y)
    (g : (modelCat E).Hom R.cx.model Y) (h : R.datum.Carries d g) : g = R.lift d :=
  (Classical.choose_spec (R.universal Y d)).2 g h

/-- *Morphisms out of a relative cylinder*, part (3) (blueprint `lem:marking-relative-cylinder`).
Let `E` be a globular extension with composition operations `O`, `T` a table, `S` a marking of
`T`, `R` a relative cylinder of `S` with datum `(β, θ, μ)`, `Y` a model of `E`, and
`g, g' : R → Y` morphisms of models with `g ∘ β = g' ∘ β`, `g ∘ θ = g' ∘ θ` and
`g(μ_v) = g'(μ_v)` for every mark `v` of `S`. Then `g = g'`. -/
theorem RelCylinder.hom_ext (R : RelCylinder O S) {Y : Mod E}
    {g g' : (modelCat E).Hom R.cx.model Y}
    (hb : (modelCat E).comp g R.datum.bot = (modelCat E).comp g' R.datum.bot)
    (ht : (modelCat E).comp g R.datum.top = (modelCat E).comp g' R.datum.top)
    (hm : ∀ {k : Nat} (v : T.Cells k) (hv : S.IsMark v),
      g.app _ (R.datum.mid v hv) = g'.app _ (R.datum.mid v hv)) : g = g' := by
  -- The morphism `g` carries `d_R` to its image `g_* d_R` (lem:marking-cylinder-datum (b)), and
  -- `g'` carries `d_R` to `g_* d_R` by the three hypotheses. By part (2), both are the lift of
  -- `g_* d_R`.
  have h₁ : g = R.lift (R.datum.map g) := R.lift_unique _ g (R.datum.carries_map g)
  have h₂ : g' = R.lift (R.datum.map g) :=
    R.lift_unique _ g' ⟨hb.symm, ht.symm, fun v hv => (hm v hv).symm⟩
  exact Eq.trans h₁ h₂.symm

/-- *Two relative cylinders of a marking are isomorphic*, part (1) (blueprint
`lem:relative-cylinder-compare`). Let `E` be a globular extension with composition operations
`O`, `T` a table, `S` a marking of `T`, and `R` a relative cylinder of `S` with datum `d_R`. Then
the lift `lift_R(d_R)` is the identity of `R`. -/
theorem RelCylinder.lift_self (R : RelCylinder O S) : R.lift R.datum = (modelCat E).id _ :=
  (R.lift_unique R.datum ((modelCat E).id _) R.datum.carries_id).symm

/-- The *comparison* from a relative cylinder `R` of `S` to a second relative cylinder `R'` of `S`
(blueprint `def:relative-cylinder-compare-map`): the lift `lift_R(d_{R'}) : R → R'` of the datum
`d_{R'}` of `R'`. -/
noncomputable def RelCylinder.compare (R R' : RelCylinder O S) :
    (modelCat E).Hom R.cx.model R'.cx.model :=
  R.lift R'.datum

/-- The definition of `RelCylinder.compare` as an equation, for rewriting. -/
theorem RelCylinder.compare_def (R R' : RelCylinder O S) : R.compare R' = R.lift R'.datum := rfl

/-- *Two relative cylinders of a marking are isomorphic*, part (2) (blueprint
`lem:relative-cylinder-compare`). Let `E` be a globular extension with composition operations
`O`, `T` a table, `S` a marking of `T`, and `R`, `R'` relative cylinders of `S` with data `d_R`
and `d_{R'}`. Then `lift_{R'}(d_R) ∘ lift_R(d_{R'}) = id_R`: the comparison from `R'` to `R`
composed with the comparison from `R` to `R'` is the identity of `R`. Applied to `(R, R')` and to
`(R', R)`, this shows that the two comparisons are inverse isomorphisms of models. -/
theorem RelCylinder.compare_comp_compare (R R' : RelCylinder O S) :
    (modelCat E).comp (R'.compare R) (R.compare R') = (modelCat E).id R.cx.model := by
  -- By lem:marking-relative-cylinder (1), the first comparison carries `d_R` to `d_{R'}` and the
  -- second carries `d_{R'}` to `d_R`, so the composite carries `d_R` to itself. By
  -- lem:marking-relative-cylinder (2) it is `lift_R(d_R)`, which is the identity by part (1).
  have h : R.datum.Carries R.datum ((modelCat E).comp (R'.compare R) (R.compare R')) :=
    (R.lift_carries R'.datum).comp (R'.lift_carries R.datum)
  exact Eq.trans (R.lift_unique R.datum _ h) R.lift_self

end HomotopyHypothesis.Model
