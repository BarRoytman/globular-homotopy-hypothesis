import HomotopyHypothesis.RelativeCylinder.PersistenceCompatible

/-!
# Values and cylinders of pairs along a matching

Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`,
`O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E`
for `O` and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(Z, A)` be a
pair of complexes over `E` with attached cells `z_a`, `(Z', A')` a pair of complexes over `E'`
with attached cells `z'_{a'}`, and `η : Z → σ^*Z'` a morphism of models of `E`. This file defines
matchings `(e, η)` of `(Z, A)` with `(Z', A')` along `η` (`ComplexPair.Matching`, blueprint
`def:pair-matching`): bijections `e` of the sets of indices with `η(z_a) = z'_{e(a)}` and
`a ∈ A` if and only if `e(a) ∈ A'`. For a cylinder datum `d'` for `(Z', A')` in a model `Y` of `E'`
it defines the restriction `η^*d'` along the matching, a cylinder datum for `(Z, A)` in `σ^*Y`
(`PairCylDatum.restrictAlong`, `def:matching-restriction`). It then proves:

* a cell `z` of `Z` lies in `Z_A` if and only if `η(z)` lies in `Z'_{A'}`
  (`mem_iff_of_matching`, `lem:matching-subcomplexes`);
* at one cell, the conjugates by the values of `η^*d'` and of `d'` correspond, and so does
  compatibility (`conjByValues_restrictAlong`, `isCompatibleAt_restrictAlong_iff`,
  `lem:matching-conjugates`);
* a value of `η^*d'` relative to `Φ` at `z` is the value of `d'` relative to `Φ'` at `η(z)`
  (`value_restrictAlong`, `lem:persist-values` (a));
* if `η^*d'` is compatible relative to `Φ`, then `d'` is compatible relative to `Φ'`
  (`isCompatible_of_restrictAlong`, `lem:persist-values` (b)), and conversely when `Φ` is
  consistent and defined at the faces of `(Z, A)` (`isCompatible_restrictAlong`,
  `lem:persist-values-converse`);
* if `Φ` is defined at the faces of `(Z, A)`, then `Φ'` is defined at the faces of `(Z', A')`
  (`definedAtFaces_of_matching`, `lem:persist-cylinder` (a));
* for consistent `Φ`, cylinders `C` of `(Z, A)` relative to `Φ` and `C'` of `(Z', A')` relative
  to `Φ'` come with a comparison `ζ_{C,C'} : C → σ^*C'` (`pairCylCompare`,
  `def:pair-cylinder-comparison`), which exhibits `C'` as a free model of `E'` on `C` along `σ`
  when `η` exhibits `Z'` as a free model of `E'` on `Z` along `σ` (`isFreeModel_pairCylCompare`,
  `lem:persist-cylinder` (b)).

These are the first part of the section "Values, cylinders and fillers along a morphism of presented
extensions" (`sec:relcylinders-persistence`); canonical cells and fillers are carried along in
`PersistenceFillers.lean`. The matchings and the restriction are defined in
PersistenceMatching.lean, `lem:matching-subcomplexes` is proved in PersistenceValues.lean,
`lem:matching-conjugates` in PersistenceConjugates.lean, `lem:persist-values` and
`lem:persist-values-converse` in PersistenceCompatible.lean, and this file proves
`lem:persist-cylinder` and defines the comparison of cylinders.

The blueprint proofs record four points of the formal proofs. In part (a) of `lem:persist-values`,
the passage of compatibility from `u(e₀)` to `η(u(e₀))` (Step 3 of the blueprint proof) is the
separate lemma `isCompatibleAt_of_matching`, proved by induction on the dimension of the cell:
`lem:matching-conjugates` needs compatibility at the proper faces of `η(u(e₀))`, and the induction
supplies it. Step 4 identifies `σ^*Cyl(u') ∘ ζ̄^σ_{S'}` with `Cyl(u)` through the uniqueness of
lifts out of a relative cylinder, with `MarkingCylDatum.Carries.restrict` carrying the datum through
the restriction along `σ`. The proof of `lem:persist-values-converse` is by induction on the rank of
the attached cells rather than on their step, and it uses no sub-pairs: for an index `a ∉ A`,
compatibility at every subterm outside `Z_A` of a proper face of `z_a` is proved by induction on
cells (`lem:presented-cell-induction`), with the induction hypothesis at attached subterms
(`lem:subterm-rank`, `lem:relative-rank-faces`) and, at a generated subterm `X[u]`,
`lem:values-generated-compatible`, since `Φ` is defined at `(X, u^{-1}Z_A)` by the hypothesis on the
faces, and at `z_a` itself it applies `lem:matching-conjugates` (b). In part (b) of
`lem:persist-cylinder`, the cylinder datum on `(Z', A')` that the blueprint
builds from a datum on `(Z, A)` is the definition `extendAlong`, whose component at `a'` is taken at
the preimage of `a'` under `e` chosen by `Matching.inv`. Finally, an attached cell is a pair of a
dimension and a cell, so the component of `η^*d'` at `a` is the component of `d'` at `e(a)`
transported along the equation `η(z_a) = z'_{e(a)}` of such pairs
(`rem:matching-restriction-encoding`); the lemmas `cast_cellOfRestrict`, `cast_cellToRestrict_cast`,
`restrictModelHom_cast` and `cast_cellToRestrict_inj` handle this transport.

The main declarations are `ComplexPair.Matching`, `PairCylDatum.restrictAlong`,
`mem_iff_of_matching`, `conjByValues_restrictAlong`, `isCompatibleAt_restrictAlong_iff`,
`value_restrictAlong`, `isCompatible_of_restrictAlong`,
`isCompatible_restrictAlong`, `pairCylCompare`, `definedAtFaces_of_matching` and
`isFreeModel_pairCylCompare`. All other declarations have no blueprint node of their own.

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

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Cylinders along a matching**, part (a) (blueprint `lem:persist-cylinder`). Let `Θ` be a
globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'`
composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for `O` and
`Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(e, η)` be a matching of
`(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`. If `Φ` is defined at the faces of `(Z, A)`, then
`Φ'` is defined at the faces of `(Z', A')`. -/
theorem definedAtFaces_of_matching (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (h : DefinedAtFaces hΘ Φ P) :
    DefinedAtFaces hΘ Φ' P' := by
  intro a' ha' i hi ε T n W' u' hsub hout'
  refine Exists.elim (M.bijective.2 a') (fun a hidx => ?_)
  subst hidx
  have hna : ¬ P.sub a := fun h' => ha' ((M.sub_iff a).mp h')
  revert hi hsub
  rw [M.cellOf_idx a]
  intro hi hsub
  -- Step 1: write `a' = e(a)` with `a ∉ A`. The subterm `W'[u']` of a proper face of
  -- `z'_{e(a)} = η(z_a)` is `η(y)` for a subterm `y` of the face of `z_a`
  -- (`thm:subterms-injective` (a)).
  rw [← matching_cellFace η hi ε (P.cx.pres.cellOf a).2] at hsub
  refine Exists.elim ((σ.isSubterm_map_iff hΘ P.cx P'.cx η (matching_attached M)
    ⟨i, cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2⟩ _).1 hsub) (fun y hy => ?_)
  -- Step 2: `y = W[u]` with `W' = γ(W)` and `u'` the factorization of `η ∘ u`
  -- (`matching_generated_eq`).
  refine Exists.elim (matching_generated_eq hΘ M W' u' y hy.2) (fun W hW => ?_)
  refine Exists.elim hW (fun u hu => ?_)
  have hy1 := hy.1
  rw [hu.1] at hy1
  have hgen := hu.2.1
  have hlift := hu.2.2
  subst hgen
  subst hlift
  -- Step 3: `W[u]` lies outside `Z_A` (`lem:matching-subcomplexes`), so `Φ` is defined at
  -- `(W, u^{-1}Z_A)` by the hypothesis.
  have hout : ¬ P.Mem (E.generated W u) := by
    intro hm
    have hm' := (mem_iff_of_matching hΘ σ M (E.generated W u)).mp hm
    rw [σ.cellOfRestrict_generated η W u] at hm'
    exact hout' hm'
  have hdef := h a hna i hi ε W u hy1 hout
  refine Exists.elim (exists_eq_some_of_isSome hdef) (fun x hx => ?_)
  -- Step 4: since `Φ'` extends `Φ`, it is defined at `(γ(W), u^{-1}Z_A)`, and
  -- `u^{-1}Z_A = u'^{-1}Z'_{A'}` (`preimageMarking_matching`).
  rw [preimageMarking_matching hΘ M W u hout hout', hext W _ x hx]
  rfl

/-- **The comparison of cylinders of pairs** (blueprint `def:pair-cylinder-comparison`). Let `Θ` be
a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'`
composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a consistent filler set on `E` for
`O`, and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(e, η)` be a
matching of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`, `C` a cylinder of `(Z, A)` relative to
`Φ` with datum `d_C`, and `C'` a cylinder of `(Z', A')` relative to `Φ'` with datum `d_{C'}`. The
comparison `ζ_{C,C'} : C → σ^*C'` is the lift of the restriction `η^*d_{C'}`, the unique morphism of
models with `(ζ_{C,C'})_* d_C = η^*d_{C'}`. The restriction is compatible relative to `Φ` by
`lem:persist-values-converse`, since `Φ` is defined at the faces of `(Z, A)` by the "only if" half
of `thm:pair-cylinder-exists`. -/
noncomputable def pairCylCompare (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (C : PairCylinder hΘ Φ P) (C' : PairCylinder hΘ Φ' P') :
    (modelCat E.ext).Hom C.cx.model (restrictModel σ.map C'.cx.model) :=
  C.lift (C'.datum.restrictAlong M)
    (isCompatible_restrictAlong hΘ σ hO hext hΦ M (definedAtFaces_of_pairCylinder hΘ Φ hΦ C) C'.datum
      C'.compatible)

/-- A cell of `τ^*W` read in `W`, transported along an equation `s = t` of pairs of a dimension and
a cell, read back in `τ^*W` and transported along `t = s`, is the cell itself. -/
theorem cast_cellToRestrict_cast {E₀ E₁ : GlobularExtension} (τ : GlobularFunctor E₀ E₁)
    {Z' W : Mod E₁} {s t : Σ k : Nat, Z'.val.Cell k} (h₁ : s = t) (h₂ : t = s)
    (x : (restrictModel τ W).val.Cell (s.1 + 1)) :
    cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k => (restrictModel τ W).val.Cell (r.1 + 1)) h₂)
      (Presheaf.cellToRestrict τ W.val (cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k =>
        W.val.Cell (r.1 + 1)) h₁) (Presheaf.cellOfRestrict τ W.val x))) = x := by
  subst h₁
  exact Presheaf.cellToRestrict_cellOfRestrict τ W.val x

/-- For a morphism of models `g : Y → Y'` of `E₁`, the restriction `τ^*g` commutes with reading a
cell in `τ^*Y` followed by transport along an equation `s = t` of pairs of a dimension and a
cell. -/
theorem restrictModelHom_cast {E₀ E₁ : GlobularExtension} (τ : GlobularFunctor E₀ E₁)
    {Z' Y Y' : Mod E₁} (g : (modelCat E₁).Hom Y Y') {s t : Σ k : Nat, Z'.val.Cell k} (h : s = t)
    (x : Y.val.Cell (s.1 + 1)) :
    (restrictModelHom τ g).app _ (cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k =>
        (restrictModel τ Y).val.Cell (r.1 + 1)) h) (Presheaf.cellToRestrict τ Y.val x))
      = cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k => (restrictModel τ Y').val.Cell (r.1 + 1)) h)
          (Presheaf.cellToRestrict τ Y'.val (g.app _ x)) := by
  subst h
  exact Presheaf.cellToRestrict_map τ g x

/-- Two cells of `Y` that become equal after reading in `τ^*Y` and transport along an equation
`s = t` of pairs of a dimension and a cell are equal. -/
theorem cast_cellToRestrict_inj {E₀ E₁ : GlobularExtension} (τ : GlobularFunctor E₀ E₁)
    {Z' Y : Mod E₁} {s t : Σ k : Nat, Z'.val.Cell k} (h : s = t) {x y : Y.val.Cell (s.1 + 1)}
    (hxy : cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k => (restrictModel τ Y).val.Cell (r.1 + 1)) h)
        (Presheaf.cellToRestrict τ Y.val x)
      = cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k => (restrictModel τ Y).val.Cell (r.1 + 1)) h)
        (Presheaf.cellToRestrict τ Y.val y)) : x = y := by
  subst h
  exact Presheaf.cellToRestrict_injective τ Y.val hxy

/-- The preimage `e^{-1}(a')` of an index `a'` of `Z'` under the bijection `e` of a matching, chosen
by the axiom of choice from the surjectivity of `e`. -/
noncomputable def Matching.inv {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (a' : P'.cx.pres.Idx) : P.cx.pres.Idx :=
  Classical.choose (M.bijective.2 a')

/-- The chosen preimage satisfies `e(e^{-1}(a')) = a'`. -/
theorem Matching.idx_inv {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (a' : P'.cx.pres.Idx) : M.idx (Matching.inv M a') = a' :=
  Classical.choose_spec (M.bijective.2 a')

/-- The extension of a cylinder datum along a matching whose morphism is free (Step 1 of the proof
of `lem:persist-cylinder` (b)). Let `(e, η)` be a matching of `(Z, A)` with `(Z', A')` along
`η : Z → σ^*Z'`, where `η` exhibits `Z'` as a free model of `E'` on `Z` along `σ`, let `W` be a
model of `E'` and `D = (g₀, g₁, y)` a cylinder datum for `(Z, A)` in `σ^*W`. The extension is the
cylinder datum for `(Z', A')` in `W` whose bottom and top are the factorizations of `g₀` and `g₁`
through `η`, and whose component at an index `a' ∉ A'` is `y_{e^{-1}(a')}` read in `W`. Its
restriction along the matching is `D` (`restrictAlong_extendAlong`). -/
noncomputable def extendAlong {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (hη : IsFreeModel σ.map η) {W : Mod E'.ext}
    (D : PairCylDatum P (restrictModel σ.map W)) : PairCylDatum P' W where
  bot := hη.lift W D.bot
  top := hη.lift W D.top
  comp a' ha' := cast (congrArg (fun r : Σ k : Nat, P'.cx.model.val.Cell k => W.val.Cell (r.1 + 1))
      (Eq.trans (M.cellOf_idx (Matching.inv M a')).symm (congrArg P'.cx.pres.cellOf (Matching.idx_inv M a'))))
    (Presheaf.cellOfRestrict σ.map W.val (D.comp (Matching.inv M a')
      (fun h => ha' (Eq.subst (motive := fun b => P'.sub b) (Matching.idx_inv M a') ((M.sub_iff _).mp h)))))
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree a' ha' := by
    refine Exists.elim (M.bijective.2 a') (fun a hidx => ?_)
    subst hidx
    rw [M.cellOf_idx a]
    have hb := PresheafHom.congr_app (hη.lift_unit W D.bot) _ (P.cx.pres.cellOf a).2
    have ht := PresheafHom.congr_app (hη.lift_unit W D.top) _ (P.cx.pres.cellOf a).2
    refine Eq.trans (Presheaf.cellOfRestrict_map σ.map _ _) ?_
    refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map W.val) (Eq.trans hb
      (Eq.trans (D.agree a ((M.sub_iff a).mpr ha')) ht.symm))) ?_
    exact (Presheaf.cellOfRestrict_map σ.map _ _).symm

/-- The restriction along the matching of the extension of a cylinder datum `D` is `D` (Step 1 of
the proof of `lem:persist-cylinder` (b)). -/
theorem restrictAlong_extendAlong {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (hη : IsFreeModel σ.map η) {W : Mod E'.ext}
    (D : PairCylDatum P (restrictModel σ.map W)) : (extendAlong M hη D).restrictAlong M = D := by
  refine PairCylDatum.ext (hη.lift_unit W D.bot) (hη.lift_unit W D.top) (fun a ha => ?_)
  have hia : Matching.inv M (M.idx a) = a := M.bijective.1 (Matching.idx_inv M (M.idx a))
  suffices key : ∀ (b : P.cx.pres.Idx) (hb : b = a) (hb' : ¬ P.sub b)
      (h₁ : (⟨(P.cx.pres.cellOf b).1, Presheaf.cellOfRestrict σ.map P'.cx.model.val
        (η.app _ (P.cx.pres.cellOf b).2)⟩ : Σ k : Nat, P'.cx.model.val.Cell k) = P'.cx.pres.cellOf (M.idx a)),
      cast (congrArg (fun r : Σ k : Nat, P'.cx.model.val.Cell k =>
          (restrictModel σ.map W).val.Cell (r.1 + 1)) (M.cellOf_idx a))
        (Presheaf.cellToRestrict σ.map W.val (cast (congrArg (fun r : Σ k : Nat, P'.cx.model.val.Cell k =>
          W.val.Cell (r.1 + 1)) h₁) (Presheaf.cellOfRestrict σ.map W.val (D.comp b hb'))))
        = D.comp a ha from key _ hia _ (Eq.trans (M.cellOf_idx _).symm
          (congrArg P'.cx.pres.cellOf (Matching.idx_inv M (M.idx a))))
  intro b hb hb' h₁
  subst hb
  exact cast_cellToRestrict_cast σ.map h₁ (M.cellOf_idx b) _

/-- **Cylinders along a matching**, part (b) (blueprint `lem:persist-cylinder`). Let `Θ` be a
globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'`
composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a consistent filler set on `E` for
`O`, and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(e, η)` be a
matching of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`, where `η` exhibits `Z'` as a free model
of `E'` on `Z` along `σ`. Let `C` be a cylinder of `(Z, A)` relative to `Φ` and `C'` a cylinder of
`(Z', A')` relative to `Φ'`. Then the comparison `ζ_{C,C'} : C → σ^*C'` exhibits `C'` as a free
model of `E'` on `C` along `σ`: for every model `W` of `E'` and every morphism of models
`f : C → σ^*W` there is exactly one morphism of models `g : C' → W` with `σ^*g ∘ ζ_{C,C'} = f`. -/
theorem isFreeModel_pairCylCompare (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (hη : IsFreeModel σ.map η) (C : PairCylinder hΘ Φ P)
    (C' : PairCylinder hΘ Φ' P') :
    IsFreeModel σ.map (pairCylCompare hΘ σ hO hext hΦ M C C') := by
  subst hO
  intro Wm f
  have hg : C.datum.Carries (C'.datum.restrictAlong M) (pairCylCompare hΘ σ rfl hext hΦ M C C') :=
    C.lift_carries _ _
  -- Step 1, a datum over `E'`: the image `f_* d_C` is compatible relative to `Φ`
  -- (`cor:compatible-image`); its extension `d'_W` along the matching restricts to `f_* d_C`, so it
  -- is compatible relative to `Φ'` (`lem:persist-values` (b)).
  have hre := restrictAlong_extendAlong M hη (C.datum.map f)
  have hD' : IsCompatible hΘ Φ' (extendAlong M hη (C.datum.map f)) :=
    isCompatible_of_restrictAlong hΘ σ rfl hext M _ (Eq.subst (motive := fun d => IsCompatible hΘ Φ d)
      hre.symm (isCompatible_map hΘ Φ C.datum f C.compatible))
  have hu := C'.lift_carries _ hD'
  refine ⟨C'.lift _ hD', ?_, fun u' hu' => ?_⟩
  -- Step 2, existence: for the lift `g` of `d'_W` out of `C'`, the morphisms `σ^*g ∘ ζ_{C,C'}` and `f` agree
  -- after composition with the bottom and the top of `d_C` and at its components, so they are equal
  -- (`lem:pair-cylinder-values` (c)).
  · refine C.hom_ext ?_ ?_ (fun a ha => ?_)
    · exact Eq.trans (congrArg ((modelCat E.ext).comp (restrictModelHom σ.map (C'.lift _ hD'))) hg.1)
        (Eq.trans (congrArg (fun t => (modelCat E.ext).comp (restrictModelHom σ.map t) η) hu.1)
          (congrArg PairCylDatum.bot hre))
    · exact Eq.trans (congrArg ((modelCat E.ext).comp (restrictModelHom σ.map (C'.lift _ hD'))) hg.2.1)
        (Eq.trans (congrArg (fun t => (modelCat E.ext).comp (restrictModelHom σ.map t) η) hu.2.1)
          (congrArg PairCylDatum.top hre))
    · refine Eq.trans (congrArg ((restrictModelHom σ.map (C'.lift _ hD')).app _) (hg.2.2 a ha)) ?_
      refine Eq.trans (restrictModelHom_cast σ.map (C'.lift _ hD') (M.cellOf_idx a) _) ?_
      rw [hu.2.2 (M.idx a) _]
      exact congrArg (fun d => d.comp a ha) hre
  -- Step 3, uniqueness: a morphism `g'` with `σ^*g' ∘ ζ_{C,C'} = f` carries `d_{C'}` to `d'_W`, by the
  -- uniqueness of factorizations through `η` (`lem:free-model-lift` (2)) on the bottom and the top
  -- and by the injectivity of reading cells on the components; so `g'` is the lift
  -- (`lem:pair-cylinder-values` (b)).
  · refine C'.lift_unique _ hD' u' ⟨?_, ?_, fun a' ha' => ?_⟩
    · refine hη.lift_unique Wm _ _ ?_
      exact Eq.trans (congrArg ((modelCat E.ext).comp (restrictModelHom σ.map u')) hg.1).symm
        (congrArg (fun t => (modelCat E.ext).comp t C.datum.bot) hu')
    · refine hη.lift_unique Wm _ _ ?_
      exact Eq.trans (congrArg ((modelCat E.ext).comp (restrictModelHom σ.map u')) hg.2.1).symm
        (congrArg (fun t => (modelCat E.ext).comp t C.datum.top) hu')
    · refine Exists.elim (M.bijective.2 a') (fun a hidx => ?_)
      subst hidx
      have hna : ¬ P.sub a := fun h' => ha' ((M.sub_iff a).mp h')
      refine cast_cellToRestrict_inj σ.map (M.cellOf_idx a) ?_
      refine Eq.trans (restrictModelHom_cast σ.map u' (M.cellOf_idx a) _).symm ?_
      refine Eq.trans (congrArg ((restrictModelHom σ.map u').app _) (hg.2.2 a hna).symm) ?_
      refine Eq.trans (PresheafHom.congr_app hu' _ (C.datum.comp a hna)) ?_
      exact congrArg (fun d => d.comp a hna) hre.symm

end Globular.FillerSet

end HomotopyHypothesis