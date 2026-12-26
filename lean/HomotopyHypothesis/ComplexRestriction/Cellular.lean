import HomotopyHypothesis.ComplexRestriction.Tower
import HomotopyHypothesis.ComplexRestriction.TowerFreeComplex
import HomotopyHypothesis.Models.CompletionAttach

/-!
# Restriction along relative cellular morphisms out of a cellular extension

This file formalizes the blueprint section "Restriction along cellular morphisms"
(`sec:restriction-cellular`): `lem:cellular-invariant`, `def:restriction-index-no-dependencies`,
`thm:restriction-cellular`, `thm:free-unit-cellular`, `cor:representable-complex` and
`cor:complex-injective`.

Let `C` be a cellular globular extension: there are a globular completion `Θ` and a relative
cellular morphism `Θ → C` (`def:cellular`).
* Attaching cells to models of `C` is injective at every object (`IsCellular.attachInjectiveAt`).
  Over `Θ` it is injective at the objects receiving a globe
  (`cor:completion-attach-injective-globes`), and this passes along `Θ → C`
  (`IsCellular.attachInjectiveAtGlobes`, by `thm:tower-restriction`). Every object of `C` receives a
  globe (`lem:tabular-receives-globe`), because `C` is tabular: `Θ` is (`thm:completion-tabular`),
  and the target of a relative cellular morphism out of a tabular extension is tabular
  (`cor:tabular-of-rel-cellular`).
* Let `F : C → D` have a presentation `P` as a relative cellular morphism, whose generators `g` have
  arities `a_g` in `C` and cells `φ_g`, `(d_g + 1)`-cells of `D` at `F(a_g)`
  (`def:presentation-generators`). For a presentation `Q` of a morphism of models `i : X → Y` of
  `D`, the restriction `F^* i` has a presentation that attaches exactly the cells of `Q`, read in
  `F^* Y`, and the cells `φ_g^* w` for the elements `w ∈ Y(F(a_g))` not of the form `i(x)`, the
  latter at a step whose source stage contains `w` (`IsCellular.restrict_relCellComplex`). This is
  `thm:restriction-tower` for `P` with no dependencies, so that only the stage clauses of the
  generated cells remain (`restrictIdxStage₀`).
* For every morphism of models `η : X → F^* Z` exhibiting `Z` as a free model of `D` along `F`, `η`
  has a presentation that attaches exactly the cells `φ_g^* w`, one for every generator `g` and
  every `w ∈ Z(F(a_g))`, each at a step whose source stage contains `w`
  (`IsCellular.relCellComplex_of_isFreeModel`, from `thm:free-unit-tower`). The comparison
  `y(c) → F^* y(F(c))`, `f ↦ F(f)`, is a free model (`lem:yoneda-free-model`), so it has a
  presentation that attaches exactly the cells `w ∘ φ_g`, one for every generator `g` and every
  morphism `w : F(a_g) → F(c)` of `D` (`IsCellular.yonedaToRestrict_relCellComplex`).
* Every relative cell complex of models of `C` is injective at every object
  (`IsCellular.relCellComplex_injective`), by `lem:complex-injective-invariant`.

The headline restatements of these results are in `Main.lean` (`rem:restriction-cellular-names`).

## Background

Attaching cells to models of `E` is injective at an object `b` (`AttachInjectiveAt E b`,
`def:attach-injective`, in `Models/Attach.lean`) if for every attachment `i : X → X'` of cells to a
model `X` of `E` the component `i_b : X(b) → X'(b)` is injective, and it is injective at the objects
receiving a globe (`AttachInjectiveAtGlobes E`) if this holds at every object `b` with a morphism
`ι(Dₙ) → b` (`def:receives-globe`). The generator system `Γ_P` of a presentation `P` (`P.genSystem`,
`def:presentation-generators`, in `Cellular/Generators.lean`) has the generators `g` of its tower,
with arities `a_g` in `C`, numbers `d_g` and cells `φ_g`. From `Models/Complex.lean`:
`Q.AttachesExactly cell stage` (`def:attaches-exactly`) says that a bijection from the index set of
`Q` onto the index set of the family carries every attached cell to the cell of its image index, the
step of attachment satisfying the stage clause; and `Q.InStage n y` (`def:in-stage`) says that `y`
is the image under the leg `λ_n` of an element of stage `n`. From `RestrictComplexes.lean`: the
index set `R_Γ(Q)` of the restriction of `Q` (`restrictIdx`, `restrictIdxCell`,
`def:restriction-index`), and the index set `E_Γ(Z)` of a free model with its cells and stage
clauses (`freeIdxCell`, `freeIdxStage`, `def:free-index`). From `Restriction/FreeModel.lean`: free
models along `F` (`IsFreeModel`, `def:free-model`) and the comparison `y(c) → F^* y(F(c))`
(`yonedaToRestrict`, `def:yoneda-to-restrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension}

/-- **Attaching cells over a cellular extension is injective at the objects receiving a globe**
(blueprint `lem:cellular-invariant` (1)). For a cellular globular extension `C` (`def:cellular`),
attaching cells to models of `C` is injective at the objects receiving a globe
(`def:attach-injective`). There is a relative cellular morphism `Θ → C` out of a globular completion
`Θ`; attaching cells to models of `Θ` is injective at the objects receiving a globe
(`cor:completion-attach-injective-globes`), and `thm:tower-restriction` carries this along `Θ → C`.
-/
theorem _root_.HomotopyHypothesis.Globular.IsCellular.attachInjectiveAtGlobes
    (hC : IsCellular C) : AttachInjectiveAtGlobes C :=
  Exists.elim hC (fun _ hΘ => Exists.elim hΘ.right (fun _ hF₀ =>
    IsRelativeCellular.attachInjectiveAtGlobes (attachInjectiveAtGlobes_of_isCompletion hΘ.left)
      hF₀))

/-- **Attaching cells over a cellular extension is injective at every object** (blueprint
`lem:cellular-invariant` (2)). For a cellular globular extension `C` and an object `b` of `C`,
attaching cells to models of `C` is injective at `b` (`def:attach-injective`). The object `b`
receives a globe (`lem:tabular-receives-globe`) because `C` is tabular, as the target of a relative
cellular morphism out of a globular completion, which is tabular (`thm:completion-tabular`,
`cor:tabular-of-rel-cellular`); so part (1) applies at `b`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCellular.attachInjectiveAt (hC : IsCellular C)
    (b : C.cat.Obj) : AttachInjectiveAt C b :=
  hC.attachInjectiveAtGlobes b (Exists.elim hC (fun _ hΘ => Exists.elim hΘ.right (fun _ hF₀ =>
    (IsTabular.of_isRelativeCellular hF₀ hΘ.left.isTabular).receivesGlobe b)))

/-- **The stage clauses without dependencies** (blueprint `def:restriction-index-no-dependencies`).
For a morphism `G : C → D` with a generator system `Γ`, a presentation `Q` of a morphism of models
`i : X → Y` of `D` and a presentation `Q'` of `G^* i`, the clause of an index of `Q` holds for every
`n`, and the clause of a generated index `(g, w)` at `n` says that `w ∈ (G^* Y)(a_g)` lies in stage
`n` of `Q'`. These are the clauses of `def:restriction-index` (3) for the dependencies that give no
index a dependency. -/
def restrictIdxStage₀ {G : GlobularFunctor C D} (Γ : GenSystem G) {X Y : Mod D}
    {i : (modelCat D).Hom X Y} (Q : RelCellComplex i) (Q' : RelCellComplex (restrictModelHom G i)) :
    restrictIdx Γ Q → Nat → Prop
  | Sum.inl _, _ => True
  | Sum.inr ⟨_, w⟩, n => Q'.InStage n w.val

/-- **Restriction of relative cell complexes along a cellular morphism** (blueprint
`thm:restriction-cellular`). Let `C` be a cellular globular extension (`def:cellular`), `F : C → D`
a morphism of globular extensions with a presentation `P` as a relative cellular morphism
(`def:rel-cellular`), and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex (`def:rel-cell-complex`). Then `F^* i` has a presentation `Q'` as a relative
cell complex of models of `C` that attaches exactly the cells `σ_s` of the indices `s ∈ R_{Γ_P}(Q)`
(`def:restriction-index`, `def:attaches-exactly`): the attached cells of `Q`, read in `F^* Y`, and,
for every generator `g` and every `w ∈ Y(F(a_g))` not of the form `i(x)`, the cell `φ_g^* w`, read
in `F^* Y`; with the stage clauses without dependencies for `Q` and `Q'`
(`def:restriction-index-no-dependencies`). It is `thm:restriction-tower`, whose hypothesis on `C`
holds by `lem:cellular-invariant` (1), applied with no dependencies. -/
theorem _root_.HomotopyHypothesis.Globular.IsCellular.restrict_relCellComplex
    {F : GlobularFunctor C D} (hC : IsCellular C) (P : RelCellular F) {X Y : Mod D}
    {i : (modelCat D).Hom X Y} (Q : RelCellComplex i) :
    ∃ Q' : RelCellComplex (restrictModelHom F i),
      Q'.AttachesExactly (restrictIdxCell P.genSystem Q) (restrictIdxStage₀ P.genSystem Q Q') := by
  -- Restriction of relative cell complexes along `F` (`thm:restriction-tower`), with no
  -- dependencies.
  refine Exists.elim (P.restrictsComplexes hC.attachInjectiveAtGlobes X Y i Q (fun _ => none))
    (fun Q' hQ' => ⟨Q', ?_⟩)
  refine Exists.elim hQ' (fun e he => ⟨e, he.left, he.right.left, fun a =>
    ⟨(he.right.right a).left, ?_⟩⟩)
  -- The stage clauses: those of the indices of `Q` hold at every step, and those of the generated
  -- indices are unchanged.
  have hs := (he.right.right a).right
  revert hs
  cases e a with
  | inl _ => exact fun _ => trivial
  | inr s => exact fun hs => hs

/-- **The unit of a free model along a cellular morphism** (blueprint `thm:free-unit-cellular`). Let
`C` be a cellular globular extension, `F : C → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, `X` a model of `C`, `Z` a model of `D`, and
`η : X → F^* Z` a morphism of models that exhibits `Z` as a free model of `D` on `X` along `F`
(`def:free-model`). Then `η` has a presentation `Q` as a relative cell complex of models of `C` that
attaches exactly the cells of the indices in `E_{Γ_P}(Z)` with their stage clauses for `Q`
(`def:free-index`): the cells `φ_g^* w` of `F^* Z`, one for every generator `g` and every
`w ∈ Z(F(a_g))`, the cell of `(g, w)` attached at a step `m` such that `w` lies in stage `m` of `Q`.
It is `thm:free-unit-tower`, whose hypothesis on `C` holds by `lem:cellular-invariant` (1). -/
theorem _root_.HomotopyHypothesis.Globular.IsCellular.relCellComplex_of_isFreeModel
    {F : GlobularFunctor C D} (hC : IsCellular C) (P : RelCellular F) {X : Mod C} {Z : Mod D}
    {η : (modelCat C).Hom X (restrictModel F Z)} (hη : IsFreeModel F η) :
    ∃ Q : RelCellComplex η,
      Q.AttachesExactly (freeIdxCell P.genSystem Z) (freeIdxStage P.genSystem Q) :=
  P.freeUnitsComplexes hC.attachInjectiveAtGlobes X Z η hη

/-- **The comparison of representables is a relative cell complex** (blueprint
`cor:representable-complex`). Let `C` be a cellular globular extension, `F : C → D` a morphism of
globular extensions with a presentation `P` as a relative cellular morphism, whose generators `g`
have arities `a_g` and cells `φ_g : ι(D_{d_g+1}) → F(a_g)`, and `c` an object of `C`. Then the
comparison `y(c) → F^* y(F(c))`, `f ↦ F(f)` (`def:yoneda-to-restrict`), has a presentation `Q` as a
relative cell complex of models of `C` that attaches exactly the cells of the indices in
`E_{Γ_P}(y(F(c)))` with their stage clauses for `Q`: the cells `w ∘ φ_g` of `F^* y(F(c))`, one for
every generator `g` and every morphism `w : F(a_g) → F(c)` of `D`, the cell of `(g, w)` attached at
a step `m` such that `w` lies in stage `m` of `Q`. The comparison is a free model
(`lem:yoneda-free-model`), so `thm:free-unit-cellular` applies; in the representable `y(F(c))` the
cell `φ_g^* w` is `w ∘ φ_g`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCellular.yonedaToRestrict_relCellComplex
    {F : GlobularFunctor C D} (hC : IsCellular C) (P : RelCellular F) (c : C.cat.Obj) :
    ∃ Q : RelCellComplex (yonedaToRestrict F c),
      Q.AttachesExactly (freeIdxCell P.genSystem (yonedaModel D (F.obj c)))
        (freeIdxStage P.genSystem Q) :=
  hC.relCellComplex_of_isFreeModel P (isFreeModel_yonedaToRestrict F c)

/-- **Relative cell complexes over a cellular extension are injective** (blueprint
`cor:complex-injective`). For a cellular globular extension `C`, a presentation `Q` of a morphism of
models `i : X → Y` of `C` as a relative cell complex (`def:rel-cell-complex`) and an object `a` of
`C`, the map `i_a : X(a) → Y(a)` is injective: attaching cells to models of `C` is injective at `a`
(`lem:cellular-invariant` (2)), so `lem:complex-injective-invariant` applies. -/
theorem _root_.HomotopyHypothesis.Globular.IsCellular.relCellComplex_injective
    (hC : IsCellular C) {X Y : Mod C} {i : (modelCat C).Hom X Y} (Q : RelCellComplex i)
    (a : C.cat.Obj) : Function.Injective (i.app a) :=
  Q.injective_of_attachInjectiveAt (hC.attachInjectiveAt a)

end HomotopyHypothesis.Model
