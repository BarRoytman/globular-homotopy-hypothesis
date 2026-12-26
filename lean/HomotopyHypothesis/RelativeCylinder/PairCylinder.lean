import HomotopyHypothesis.RelativeCylinder.SubPairs

/-!
# Cylinders of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a filler set on `E`, and `(Z, A)` a pair over `E` relative to a model
`B`, with base map `i_Z : B → Z` and attached cells `z_a`. This file defines the cylinders of
`(Z, A)` relative to `Φ` (blueprint `def:pair-cylinder`) and the lift of a compatible cylinder datum
out of a cylinder (`def:pair-cylinder-lift`). It proves that a morphism of models out of a cylinder
`C` with datum `d_C = (β', θ', ν)` is determined by the cylinder datum it carries `d_C` to
(`lem:pair-cylinder-values`), and that the value of a morphism of models `H : C → Y` at a cell `z`
of `Z` is `H(c)` whenever the canonical cell `c` of `C` at `z` is defined
(`lem:pair-cylinder-homotopy-values`). All of these are in the subsection "The definition" of the
section "Cylinders of pairs" (`sec:relcylinders-paircylinders`). The existence of a cylinder of a
pair (`thm:pair-cylinder-exists`) and the chosen cylinder `Cyl(Z, A)` (`def:chosen-pair-cylinder`)
are in `PairCylinderExists.lean`, and the comparison with the cylinder of a sub-pair is in
`PairCylinderSub.lean`.

A cylinder of `(Z, A)` relative to `Φ` is a complex `C` over `E` relative to `B` with a cylinder
datum `d_C = (β', θ', ν)` for `(Z, A)` in `C` such that the base map of `C` is `β' ∘ i_Z`, with
three further properties: `d_C` is compatible relative to `Φ`; for every model `Y` and every
cylinder datum `d` for `(Z, A)` in `Y` that is compatible relative to `Φ`, exactly one morphism of
models `C → Y` carries `d_C` to `d`; and the presentation of `C` attaches exactly the cells
`β'(z_a)`, for the indices `a` of `Z`, and the cells `θ'(z_a)` and `ν_a`, for the indices `a ∉ A`.

The formalization departs from the blueprint in three points of encoding; the proofs are those of
the blueprint. A cylinder of a pair is a structure (`PairCylinder`) that holds the complex and the
datum as data, and the lift is the morphism that the axiom of choice picks from the existence
clause of the second property. The family of cells in the third property is indexed by the
inductive type `PairCell` with one constructor for each summand of the disjoint union
(`rem:pair-cylinder-cells`), and every stage clause is the true one. The canonical cells, the
homotopies fixing `A` and their values (`def:pair-cylinder`) have no declarations of their own: the
canonical cell of `C` at `z` is `value hΘ Φ C.datum z`, a homotopy is a morphism of models
`H : C.cx.model → Y`, and its value at `z` is `value hΘ Φ (C.datum.map H) z`.

The main declarations are `PairCylinder`, `PairCylinder.lift`, `PairCylinder.lift_carries`,
`PairCylinder.lift_unique`, `PairCylinder.hom_ext` and `PairCylinder.value_lift`.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is the composite `g ∘ f`, and `g.app _ x` is the cell `g(x)`.

A *globular completion* (`IsCompletion`, in `Globular/Completion.lean`, blueprint
`def:completion`) is a globular extension `Θ` with a morphism of globular extensions to every
globular extension `E'` and exactly one two-cell `F ⇒ G` for every two such morphisms
`F, G : Θ → E'`; the proof `hΘ` that
`Θ` is one enters through the values, which read the normal form of the cells of `Z`. A *presented
extension* `E` over `Θ` (`PresentedExt`, in `PresentedComplexes/Presented.lean`,
`def:presented-extension`) is a globular extension `E.ext` with a base `λ : Θ → E.ext`, a set
`Gen_{T,n}` of generators of arity table `T` and dimension `n` for every table `T` and every
`n ≥ 0`, and an `(n+1)`-cell `φ_X` of `D^T` for every `X ∈ Gen_{T,n}`, such that the cells `φ_X`
present `λ`. A *filler set* `Φ` on `E` for `O` (`FillerSet`, in `RelativeCylinder/FillerSets.lean`,
`def:filler-set`) assigns to every marked generator `(X, S)`, with `X ∈ Gen_{T,n}`, either nothing
or an `(n+2)`-cell of the chosen relative cylinder `J_{T,S}`.

A *complex over `E.ext` relative to `B`* (`RelComplex E.ext B`, in
`PresentedComplexes/Complexes.lean`, `def:presented-complex`) is a model (`model`) with a morphism
of models from `B` to it, its base map (`base`), and a presentation (`pres`) of the base map as a
relative cell complex. A *pair* `(Z, A)` over `E.ext` relative to `B` (`ComplexPair E.ext B`, in
`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is a complex `Z` relative to `B` (`P.cx`, with
base map `i = P.cx.base` and presentation `P.cx.pres`) together with a closed set `A` of indices of
its presentation (the predicate `P.sub`, so that `¬ P.sub a` says `a ∉ A`). A *cylinder datum*
`d = (f₀, f₁, x)` for `(Z, A)` in a model `Y` (`PairCylDatum P Y`, in
`RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) consists of morphisms of models
`f₀, f₁ : Z → Y` (`bot`, `top`) with `f₀ ∘ i_Z = f₁ ∘ i_Z` and `f₀(z_a) = f₁(z_a)` for `a ∈ A`, and
of a `(k+1)`-cell `x_a` of `Y` (`comp a ha`) for every index `a ∉ A` with `z_a` of dimension `k`.
Its image under `g : Y → Y'` is `g_* d = (g ∘ f₀, g ∘ f₁, (g(x_a))_{a ∉ A})` (`PairCylDatum.map`),
and `g` *carries* `d` to a datum `d'` (`PairCylDatum.Carries`) if `g ∘ f₀ = f'₀`, `g ∘ f₁ = f'₁` and
`g(x_a) = x'_a` for every `a ∉ A`. The map `PairCylDatum.cellOf` sends the members `bot a`,
`top a ha` and `comp a ha` of `PairCell P` to the cells `f₀(z_a)`, `f₁(z_a)` and `x_a`, each with
its dimension (`rem:pair-cylinder-datum`).

The *values* of `d` relative to `Φ` (`value`, in `RelativeCylinder/Values.lean`,
`def:pair-values`) form a partial family `z ↦ d̂(z)` on the cells of `Z`, defined by recursion on
the rank; for a `k`-cell `z`, the term `value hΘ Φ d z` is `some v` when `d̂(z)` is defined and
equals the `(k+1)`-cell `v` of `Y`, and `none` when it is undefined. The datum `d` is *compatible*
relative to `Φ` (`IsCompatible`, same file, `def:pair-compatible`) if, for every index `a ∉ A`, the
values of `d` are compatible with `d` at `z_a` when `z_a` lies outside the subcomplex `Z_A`, and at
every proper face of `z_a` that lies outside `Z_A`.

A presentation `Q` *attaches exactly* a family of
cells `(c_s)_{s ∈ J}` with stage clauses `(R_s)_{s ∈ J}` (`Q.AttachesExactly c R`, in
`Models/Complex.lean`, `def:attaches-exactly`) if there is a bijection `e` from the indices of `Q`
onto `J` such that, for every index `a` attached at step `m`, the attached cell of `a`, with its
dimension, is `c_{e(a)}` and `R_{e(a)}(m)` holds.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Cylinder of a pair** (blueprint `def:pair-cylinder`). Let `Θ` be a globular completion (the
hypothesis `hΘ`), `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a filler set on `E`, `B` a model of `E`, and `(Z, A)` a pair over `E`
relative to `B` (the pair `P`), with base map `i_Z : B → Z` and attached cells `z_a`. A cylinder of
`(Z, A)` relative to `Φ` is a complex `C` over `E` relative to `B` (the field `cx`), with base map
`i_C : B → C` and presentation `Q_C` of `i_C`, and a cylinder datum `d_C = (β', θ', ν)` for `(Z, A)`
in `C` (the field `datum`), with the following properties.

(o) `i_C = β' ∘ i_Z` (the field `base_eq`).

(i) The datum `d_C` is compatible relative to `Φ` (the field `compatible`).

(ii) For every model `Y` of `E` and every cylinder datum `d` for `(Z, A)` in `Y` that is compatible
relative to `Φ`, there is exactly one morphism of models `g : C → Y` that carries `d_C` to `d`,
that is, with `g ∘ β' = f₀`, `g ∘ θ' = f₁` and `g(ν_a) = x_a` for every index `a ∉ A`, where
`d = (f₀, f₁, x)` (the field `universal`).

(iii) The presentation `Q_C` attaches exactly the cells `β'(z_a)`, for the indices `a` of `Z`, and
the cells `θ'(z_a)` and `ν_a`, for the indices `a ∉ A`, with every stage clause true (the field
`attaches`).

In (iii) the family is indexed by `PairCell P`, the disjoint union of the indices of `Z` and of
two copies of the indices outside `A` (`rem:pair-cylinder-cells`). For `a ∈ A` the cells
`θ'(z_a)` and `β'(z_a)` are equal, and the cell is attached once, under the member `bot a`. As in
the blueprint, `C` also stands for its model, which is `C.cx.model` in Lean. -/
structure PairCylinder (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    (P : ComplexPair E.ext B) : Type 1 where
  cx : RelComplex E.ext B
  datum : PairCylDatum P cx.model
  base_eq : cx.base = (modelCat E.ext).comp datum.bot P.cx.base
  compatible : IsCompatible hΘ Φ datum
  universal : ∀ (Y : Mod E.ext) (d : PairCylDatum P Y), IsCompatible hΘ Φ d →
    ∃ g : (modelCat E.ext).Hom cx.model Y, datum.Carries d g ∧
      ∀ g' : (modelCat E.ext).Hom cx.model Y, datum.Carries d g' → g' = g
  attaches : cx.pres.AttachesExactly datum.cellOf (fun _ _ => True)

variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {B : Mod E.ext} {P : ComplexPair E.ext B}

/-- **The lift of a compatible datum** (blueprint `def:pair-cylinder-lift`). Let `C` be a cylinder
of the pair `(Z, A)` relative to `Φ` with datum `d_C`, `Y` a model of `E` and `d` a cylinder datum
for `(Z, A)` in `Y` that is compatible relative to `Φ` (the hypothesis `hd`). The lift
`g_d : C → Y` of `d` is the morphism of models that carries `d_C` to `d`, given by property (ii) of
`PairCylinder`. The axiom of choice picks it from the existence clause; by
`PairCylinder.lift_unique` it is the only such morphism. -/
noncomputable def PairCylinder.lift (C : PairCylinder hΘ Φ P) {Y : Mod E.ext}
    (d : PairCylDatum P Y) (hd : IsCompatible hΘ Φ d) : (modelCat E.ext).Hom C.cx.model Y :=
  Classical.choose (C.universal Y d hd)

/-- *Morphisms out of a cylinder of a pair*, part (a) (blueprint `lem:pair-cylinder-values`). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`,
`C` a cylinder of `(Z, A)` relative to `Φ` with datum `d_C`, and `d` a cylinder datum for `(Z, A)`
in a model `Y` of `E` that is compatible relative to `Φ`. Then the lift `g_d` of `d` carries `d_C`
to `d`. -/
theorem PairCylinder.lift_carries (C : PairCylinder hΘ Φ P) {Y : Mod E.ext}
    (d : PairCylDatum P Y) (hd : IsCompatible hΘ Φ d) : C.datum.Carries d (C.lift d hd) :=
  (Classical.choose_spec (C.universal Y d hd)).1

/-- *Morphisms out of a cylinder of a pair*, part (b) (blueprint `lem:pair-cylinder-values`). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`,
`C` a cylinder of `(Z, A)` relative to `Φ` with datum `d_C`, `d` a cylinder datum for `(Z, A)` in a
model `Y` of `E` that is compatible relative to `Φ`, and `g : C → Y` a morphism of models that
carries `d_C` to `d`. Then `g = g_d`. -/
theorem PairCylinder.lift_unique (C : PairCylinder hΘ Φ P) {Y : Mod E.ext}
    (d : PairCylDatum P Y) (hd : IsCompatible hΘ Φ d) (g : (modelCat E.ext).Hom C.cx.model Y)
    (h : C.datum.Carries d g) : g = C.lift d hd :=
  (Classical.choose_spec (C.universal Y d hd)).2 g h

/-- *Morphisms out of a cylinder of a pair*, part (c) (blueprint `lem:pair-cylinder-values`). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`,
`C` a cylinder of `(Z, A)` relative to `Φ` with datum `d_C = (β', θ', ν)`, `Y` a model of `E`, and
`g, g' : C → Y` morphisms of models with `g ∘ β' = g' ∘ β'`, `g ∘ θ' = g' ∘ θ'` and
`g(ν_a) = g'(ν_a)` for every index `a ∉ A`. Then `g = g'`. -/
theorem PairCylinder.hom_ext (C : PairCylinder hΘ Φ P) {Y : Mod E.ext}
    {g g' : (modelCat E.ext).Hom C.cx.model Y}
    (hb : (modelCat E.ext).comp g C.datum.bot = (modelCat E.ext).comp g' C.datum.bot)
    (ht : (modelCat E.ext).comp g C.datum.top = (modelCat E.ext).comp g' C.datum.top)
    (hc : ∀ (a : P.cx.pres.Idx) (ha : ¬ P.sub a),
      g.app _ (C.datum.comp a ha) = g'.app _ (C.datum.comp a ha)) : g = g' := by
  -- The image `g_* d_C` is compatible by property (i) and lem:values-natural (b); this is where
  -- property (i) is used. The morphism `g` carries `d_C` to `g_* d_C` (lem:pair-cylinder-datum (b)),
  -- and `g'` carries `d_C` to `g_* d_C` by the three hypotheses. By part (b), both are the lift of
  -- `g_* d_C`.
  have hd := isCompatible_map hΘ Φ C.datum g C.compatible
  have h₁ := C.lift_unique (C.datum.map g) hd g (C.datum.carries_map g)
  have h₂ := C.lift_unique (C.datum.map g) hd g' ⟨hb.symm, ht.symm, fun a ha => (hc a ha).symm⟩
  exact Eq.trans h₁ h₂.symm

/-- The identity of a model carries every cylinder datum for `(Z, A)` in it to itself. It has no
blueprint node of its own and is used in the proof of `lem:pair-cylinder-compare` (1). -/
theorem _root_.HomotopyHypothesis.Model.PairCylDatum.carries_id {D : GlobularExtension}
    {B : Mod D} {P : ComplexPair D B} {Y : Mod D} (d : PairCylDatum P Y) :
    d.Carries d ((modelCat D).id Y) :=
  ⟨(modelCat D).id_comp _, (modelCat D).id_comp _, fun _ _ => rfl⟩

/-- Carrying composes: for cylinder data `d`, `d'`, `d''` for a pair `(Z, A)` over a globular
extension `D` relative to a model `B` of `D` in models `Y`, `Y'`, `Y''`, if `g : Y → Y'` carries `d`
to `d'` and `g' : Y' → Y''` carries `d'` to `d''`, then `g' ∘ g` carries `d` to `d''`. It has no
blueprint node of its own; the proof of `lem:pair-cylinder-compare` (2) and the construction of
cylinders use it. -/
theorem _root_.HomotopyHypothesis.Model.PairCylDatum.Carries.comp {D : GlobularExtension}
    {B : Mod D} {P : ComplexPair D B} {Y Y' Y'' : Mod D} {d : PairCylDatum P Y}
    {d' : PairCylDatum P Y'}
    {d'' : PairCylDatum P Y''} {g : (modelCat D).Hom Y Y'} {g' : (modelCat D).Hom Y' Y''}
    (h₁ : d.Carries d' g) (h₂ : d'.Carries d'' g') : d.Carries d'' ((modelCat D).comp g' g) :=
  ⟨Eq.trans (congrArg ((modelCat D).comp g') h₁.1) h₂.1,
    Eq.trans (congrArg ((modelCat D).comp g') h₁.2.1) h₂.2.1,
    fun a ha => Eq.trans (congrArg (g'.app _) (h₁.2.2 a ha)) (h₂.2.2 a ha)⟩

/-- *Two cylinders of a pair are isomorphic*, part (1) (blueprint `lem:pair-cylinder-compare`). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`,
and `C` a cylinder of `(Z, A)` relative to `Φ` with datum `d_C`. Then the lift `g_{d_C}` of `d_C`
out of `C` is the identity of `C`. -/
theorem PairCylinder.lift_self (C : PairCylinder hΘ Φ P) :
    C.lift C.datum C.compatible = (modelCat E.ext).id C.cx.model :=
  (C.lift_unique C.datum C.compatible _ C.datum.carries_id).symm

/-- *Two cylinders of a pair are isomorphic*, part (2) (blueprint `lem:pair-cylinder-compare`). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`,
and `C`, `C'` cylinders of `(Z, A)` relative to `Φ` with data `d_C` and `d_{C'}`. Then the lift of
`d_C` out of `C'` after the lift of `d_{C'}` out of `C` is the identity of `C`. The composite carries
`d_C` to itself (part (a) of `lem:pair-cylinder-values` twice), so it is the lift of `d_C` out of
`C` (part (b)), which is the identity by part (1). -/
theorem PairCylinder.lift_comp_lift (C C' : PairCylinder hΘ Φ P) :
    (modelCat E.ext).comp (C'.lift C.datum C.compatible) (C.lift C'.datum C'.compatible)
      = (modelCat E.ext).id C.cx.model :=
  Eq.trans (C.lift_unique C.datum C.compatible _
      ((C.lift_carries C'.datum C'.compatible).comp (C'.lift_carries C.datum C.compatible)))
    C.lift_self

/-- **Values of a homotopy** (blueprint `lem:pair-cylinder-homotopy-values`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`, `C` a cylinder
of `(Z, A)` relative to `Φ` with datum `d_C`, `Y` a model of `E` and `H : C → Y` a morphism of
models. Let `k ≥ 0`, let `z` be a `k`-cell of `Z`, and suppose that the canonical cell of `C` at `z`
is defined and equals the `(k+1)`-cell `c` of `C`, that is, `d̂_C(z) = c`. Then the value `Ĥ(z)` of
`H` at `z`, the value of `H_* d_C` at `z`, is defined and `Ĥ(z) = H(c)`.

In Lean the cell `z` is `x` and the cell `c` is `ν`. The statement is `lem:values-natural` (a)
applied to the datum `d_C` and the morphism `H`. -/
theorem PairCylinder.value_lift (C : PairCylinder hΘ Φ P) {Y : Mod E.ext}
    (H : (modelCat E.ext).Hom C.cx.model Y) {k : Nat} {x : P.cx.model.val.Cell k}
    {ν : C.cx.model.val.Cell (k + 1)} (h : value hΘ Φ C.datum x = some ν) :
    value hΘ Φ (C.datum.map H) x = some (H.app _ ν) :=
  value_map hΘ Φ C.datum H h

end HomotopyHypothesis.Globular.FillerSet
