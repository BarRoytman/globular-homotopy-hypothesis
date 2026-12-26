import HomotopyHypothesis.RelativeCylinder.PairCylinderSub
import HomotopyHypothesis.PresentedComplexes.Enlarge

/-!
# Matchings of pairs and the restriction along a matching

Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`,
`O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E`
for `O` and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(Z, A)` be a
pair of complexes over `E` with attached cells `z_a`, `(Z', A')` a pair of complexes over `E'`
with attached cells `z'_{a'}`, and `η : Z → σ^*Z'` a morphism of models of `E`. This file defines
matchings `(e, η)` of `(Z, A)` with `(Z', A')` along `η` (`ComplexPair.Matching`, blueprint
`def:pair-matching`): bijections `e` of the sets of indices with `η(z_a) = z'_{e(a)}` and
`a ∈ A` if and only if `e(a) ∈ A'`. For a cylinder datum `d'` for `(Z', A')` in a model `Y` of `E'`
it defines the restriction `η^*d'` along the matching, a cylinder datum for `(Z, A)` in `σ^*Y`
(`PairCylDatum.restrictAlong`, `def:matching-restriction`). An attached cell is a pair of a
dimension and a cell, so the component of `η^*d'` at `a` is the component of `d'` at `e(a)`
transported along the equation `η(z_a) = z'_{e(a)}` of such pairs
(`rem:matching-restriction-encoding`). The file also proves that `η` is injective on the cells of
`Z` (`matching_image_injective`, through `thm:subterms-injective` (b)), which the proof of
`lem:matching-subcomplexes` (PersistenceValues.lean) uses. The section
`sec:relcylinders-persistence` continues in PersistenceValues.lean, PersistenceConjugates.lean,
PersistenceCompatible.lean and Persistence.lean.

## Background

In Lean, `(modelCat E).Hom X Y` is the type of morphisms of models `X → Y`,
`(modelCat E).comp g f` is the composite `g ∘ f`, and `g.app _ x` is the cell `g(x)`. The
hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`).

The restriction `σ^*Y` of a model `Y` of `E'` along a morphism of globular extensions `σ` is
`restrictModel σ Y`, and the restriction `σ^*g` of a morphism of models is `restrictModelHom σ g`
(in `Restriction/Restrict.lean`, `def:restrict-model`). A `k`-cell of `Y` is read as a `k`-cell of
`σ^*Y` by `Presheaf.cellToRestrict σ`, and a `k`-cell of `σ^*Y` as a `k`-cell of `Y` by
`Presheaf.cellOfRestrict σ` (in `Globular/RestrictCell.lean`, `def:cell-to-restrict`); the two are
mutually inverse (`lem:cell-to-restrict-inv`). For `η : X → σ^*Z`, the predicate
`IsFreeModel σ η` (in `Restriction/FreeModel.lean`, `def:free-model`) says that for every model `W`
of `E'` and every morphism of models `f : X → σ^*W` there is exactly one morphism of models
`u : Z → W` with `σ^*u ∘ η = f`; that `u` is `hη.lift W f` (`def:free-model-lift`).

A morphism of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom`, in
`PresentedComplexes/PresentedHom.lean`, `def:presented-hom`) has the morphism of globular
extensions `σ` (`σ.map`) and the injective maps of generators `γ : Gen^E_{T,n} → Gen^{E'}_{T,n}`
(`σ.gen`). For a generator `X ∈ Gen_{T,n}` and `u : D^T → Z`, the generated cell `X[u]` is
`E.generated X u` (`def:generated-cell`). The comparison `ζ^σ_T : D^T_E → σ^*D^T_{E'}` of
representables exhibits `D^T_{E'}` as a free model of `E'` on `D^T_E` along `σ`
(`isFreeModel_repCompare σ T`, `thm:representable-comparison-free`); the factorization of
`η ∘ u` through it is `(isFreeModel_repCompare σ.map T).lift Z' (η ∘ u)`.

A pair of complexes `(Z, A)` over `E` (`ComplexPair E.ext (emptyModel E.ext)`, in
`PresentedComplexes/Pairs.lean`, `def:complex-pair`: a pair relative to the empty model) is a
complex `Z` (`P.cx`) with a closed set `A` (`P.sub`) of indices of its presentation;
`P.cx.pres.cellOf a` is the pair `(k, z_a)` of the dimension and the attached cell of the index `a`,
and `P.Mem z` says that `z` lies in the subcomplex `Z_A`. For a generated cell `X[u]` outside `Z_A`,
`E.preimageMarking hΘ P X u hout` is the marking `u^{-1}Z_A` of `T` (in `Values.lean`). A cylinder
datum `d = (f₀, f₁, x)` for `(Z, A)` in `Y` (`PairCylDatum`, in `PairDatum.lean`,
`def:pair-cylinder-datum`) has bottom `f₀` (`bot`), top `f₁` (`top`), agreeing on the attached cells
`z_a` with `a ∈ A`, and a `(k+1)`-cell `x_a` (`comp a ha`) for each index `a ∉ A` with `z_a` of
dimension `k`.

A filler set `Φ` on `E` for `O` (`FillerSet`, in `FillerSets.lean`, `def:filler-set`) is a partial
assignment `Φ(X, S)` (`Φ.val X S`, `none` where undefined) of an `(n+2)`-cell of the chosen
relative cylinder `J_S` to each marked generator `(X, S)` with `X ∈ Gen_{T,n}`. The image `σ_♯O` of
`O` is `O.image σ.map` (`def:ops-image`). With a proof `hO` of `σ_♯O = O'`, `Extends σ hO Φ Φ'`
(`def:filler-set-read`) says that `Φ'(γ(X), S) = ζ̄^σ_S(Φ(X, S))` wherever `Φ(X, S)` is defined,
`ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` being the comparison of relative cylinders (`relCylCompare`). The
value `d̂(z)` of a cylinder datum `d` relative to `Φ` is `value hΘ Φ d z`, an element of `Option`
(in `Values.lean`, `def:pair-values`). The datum `d` is compatible at `z` and its faces
(`IsCompatibleAtFaces`) if at `z`, when `z` lies outside `Z_A`, and at each proper face of `z`
outside `Z_A`, the value is defined and runs from the conjugate of the bottom by the values to the
top; it is compatible (`IsCompatible`) if this holds at every `z_a` with `a ∉ A`
(`def:pair-compatible`). The one-cell form of this condition is `PairCylDatum.IsCompatibleAt`
(`def:family-compatible-at`), and it unfolds to `Model.IsCompatibleAt`
(`ConjugateDefs.lean`, `def:compatible-at`) on the underlying globular set `globCells Z` of `Z`
with the sub-presheaf `globSub Z_A`. The filler set `Φ` is consistent (`IsConsistent`,
`def:consistent-filler-set`) if each defined `Φ(X, S)` is a filler of `(X, S)` relative to `Φ`, and
it is defined at the faces of `(Z, A)` (`DefinedAtFaces`, `def:defined-at-faces`) if it is defined
at `(X, u^{-1}Z_A)` for every subterm `X[u]` outside `Z_A` of a proper face of an attached cell
`z_a` with `a ∉ A`. A cylinder of `(Z, A)` relative to `Φ` (`PairCylinder`, `def:pair-cylinder`)
is a complex `C` with a compatible datum `d_C` through which every compatible datum `d` factors by
a unique morphism of models, the lift `C.lift d hd` (`def:pair-cylinder-lift`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

/-- **Matchings of pairs** (blueprint `def:pair-matching`). Let `σ : E → E'` be a morphism of
globular extensions, `(Z, A)` a pair of complexes over `E` with set of indices `I` and attached
cells `z_a`, `(Z', A')` a pair of complexes over `E'` with set of indices `I'` and attached cells
`z'_{a'}`, and `η : Z → σ^*Z'` a morphism of models of `E`. A matching of `(Z, A)` with `(Z', A')`
along `η` is a bijection `e : I → I'` (the field `idx`) such that, for every `a ∈ I`,
`η(z_a) = z'_{e(a)}`, with `η(z_a)` read as a cell of `Z'`, and `a ∈ A` if and only if
`e(a) ∈ A'`.

The first equation (`cellOf_idx`) is an equation of pairs of a dimension and a cell; in particular
`z'_{e(a)}` has the dimension of `z_a`. -/
structure Model.ComplexPair.Matching {E E' : GlobularExtension} (σ : GlobularFunctor E E')
    (P : ComplexPair E (emptyModel E)) (P' : ComplexPair E' (emptyModel E'))
    (η : (modelCat E).Hom P.cx.model (restrictModel σ P'.cx.model)) : Type where
  idx : P.cx.pres.Idx → P'.cx.pres.Idx
  bijective : Function.Injective idx ∧ Function.Surjective idx
  cellOf_idx : ∀ a, P'.cx.pres.cellOf (idx a)
    = ⟨(P.cx.pres.cellOf a).1, Presheaf.cellOfRestrict σ _ (η.app _ (P.cx.pres.cellOf a).2)⟩
  sub_iff : ∀ a, P.sub a ↔ P'.sub (idx a)

/-- The restriction along a matching satisfies the agreement condition of a cylinder datum (the
proof of blueprint `def:matching-restriction`). Let `σ : E → E'` be a morphism of globular
extensions, `(e, η)` a matching of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`, `Y` a model of
`E'` and `d' = (f₀', f₁', x')` a cylinder datum for `(Z', A')` in `Y`. Then for every index `a ∈ A`,
`(σ^*f₀' ∘ η)(z_a) = (σ^*f₁' ∘ η)(z_a)`. -/
theorem Model.PairCylDatum.restrictAlong_agree {E E' : GlobularExtension} {σ : GlobularFunctor E E'}
    {P : ComplexPair E (emptyModel E)} {P' : ComplexPair E' (emptyModel E')}
    {η : (modelCat E).Hom P.cx.model (restrictModel σ P'.cx.model)} (M : ComplexPair.Matching σ P P' η)
    {Y : Mod E'} (d' : PairCylDatum P' Y) (a : P.cx.pres.Idx) (ha : P.sub a) :
    ((modelCat E).comp (restrictModelHom σ d'.bot) η).app _ (P.cx.pres.cellOf a).2
      = ((modelCat E).comp (restrictModelHom σ d'.top) η).app _ (P.cx.pres.cellOf a).2 := by
  -- Step 1 of the blueprint proof: `e(a) ∈ A'`, so the bottom and the top of `d'` agree at
  -- `z'_{e(a)}`, which is `η(z_a)` read in `Z'`.
  have hag := d'.agree (M.idx a) ((M.sub_iff a).mp ha)
  rw [M.cellOf_idx a] at hag
  -- Step 2: `σ^*f_i'` sends a cell of `σ^*Z'` to `f_i'` of that cell read in `Z'`, read in `σ^*Y`.
  refine Eq.trans (restrictModelHom_app_eq σ d'.bot _) ?_
  refine Eq.trans ?_ (restrictModelHom_app_eq σ d'.top _).symm
  exact congrArg (Presheaf.cellToRestrict σ Y.val) hag

/-- **The restriction of a cylinder datum along a matching** (blueprint `def:matching-restriction`).
Let `σ : E → E'` be a morphism of globular extensions, `(e, η)` a matching of `(Z, A)` with
`(Z', A')` along `η : Z → σ^*Z'`, `Y` a model of `E'` and `d' = (f₀', f₁', x')` a cylinder datum for
`(Z', A')` in `Y`. The restriction of `d'` along the matching is the cylinder datum
`η^*d' = (σ^*f₀' ∘ η, σ^*f₁' ∘ η, (x'_{e(a)})_{a ∉ A})` for `(Z, A)` in `σ^*Y`, with each component
`x'_{e(a)}` read as a cell of `σ^*Y`.

The component at `a` is transported by `cast` along the equation `η(z_a) = z'_{e(a)}` of pairs of a
dimension and a cell (`rem:matching-restriction-encoding`). -/
noncomputable def Model.PairCylDatum.restrictAlong {E E' : GlobularExtension}
    {σ : GlobularFunctor E E'} {P : ComplexPair E (emptyModel E)}
    {P' : ComplexPair E' (emptyModel E')}
    {η : (modelCat E).Hom P.cx.model (restrictModel σ P'.cx.model)} (M : ComplexPair.Matching σ P P' η)
    {Y : Mod E'} (d' : PairCylDatum P' Y) : PairCylDatum P (restrictModel σ Y) where
  bot := (modelCat E).comp (restrictModelHom σ d'.bot) η
  top := (modelCat E).comp (restrictModelHom σ d'.top) η
  comp a ha := cast (congrArg (fun s : Σ k : Nat, P'.cx.model.val.Cell k =>
      (restrictModel σ Y).val.Cell (s.1 + 1)) (M.cellOf_idx a))
    (Presheaf.cellToRestrict σ Y.val (d'.comp (M.idx a) (fun h => ha ((M.sub_iff a).mpr h))))
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree a ha := d'.restrictAlong_agree M a ha

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-- Under a matching `(e, η)`, the image `η(z_a)` of every attached cell of `Z`, read in `Z'`, is an
attached cell of `Z'`, namely `z'_{e(a)}`. This is the hypothesis of `thm:subterms-injective` for
the morphism `η`. -/
theorem matching_attached {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (a : P.cx.pres.Idx) :
    ∃ a' : P'.cx.pres.Idx, P'.cx.pres.cellOf a'
      = ⟨(P.cx.pres.cellOf a).1,
          Presheaf.cellOfRestrict σ.map P'.cx.model.val (η.app _ (P.cx.pres.cellOf a).2)⟩ :=
  ⟨M.idx a, M.cellOf_idx a⟩

/-- Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`
and `(e, η)` a matching of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`. Two cells `y` and `w` of
`Z`, of possibly different dimensions, whose images `η(y)` and `η(w)`, read in `Z'`, are equal as
pairs of a dimension and a cell, are equal. It is `thm:subterms-injective` (b) for `η`. -/
theorem matching_image_injective (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'}
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (y w : Σ k : Nat, P.cx.model.val.Cell k)
    (h : (⟨y.1, Presheaf.cellOfRestrict σ.map P'.cx.model.val (η.app _ y.2)⟩ :
        Σ k : Nat, P'.cx.model.val.Cell k)
      = ⟨w.1, Presheaf.cellOfRestrict σ.map P'.cx.model.val (η.app _ w.2)⟩) : y = w := by
  -- Step 1: distinct indices have distinct images, because `e` is injective and attached cells of
  -- distinct indices of `Z'` are distinct (`lem:complex-attached-cells`, `E'` being cellular).
  have hinj : ∀ a b : P.cx.pres.Idx,
      (⟨(P.cx.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map P'.cx.model.val
          (η.app _ (P.cx.pres.cellOf a).2)⟩ : Σ k : Nat, P'.cx.model.val.Cell k)
        = ⟨(P.cx.pres.cellOf b).1, Presheaf.cellOfRestrict σ.map P'.cx.model.val
            (η.app _ (P.cx.pres.cellOf b).2)⟩ → a = b := by
    intro a b hab
    have hcells : P'.cx.pres.cellOf (M.idx a) = P'.cx.pres.cellOf (M.idx b) :=
      Eq.trans (M.cellOf_idx a) (Eq.trans hab (M.cellOf_idx b).symm)
    exact M.bijective.1 (RelComplex.cellOf_injective (E'.isCellular hΘ) P'.cx hcells)
  -- Step 2: the dimensions agree, and `thm:subterms-injective` (b) applies in that dimension.
  cases y with
  | mk k y =>
    cases w with
    | mk k' w =>
      have hk : k = k' := congrArg Sigma.fst h
      subst hk
      have hw := eq_of_heq (Sigma.mk.inj h).2
      have hyw : y = w :=
        σ.injective_of_attached hΘ P.cx P'.cx η (matching_attached M) hinj k hw
      subst hyw
      rfl

end Globular.FillerSet

end HomotopyHypothesis
