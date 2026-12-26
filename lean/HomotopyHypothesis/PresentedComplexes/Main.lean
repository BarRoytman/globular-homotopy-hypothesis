import HomotopyHypothesis.PresentedComplexes.ColimitCellsStage
import HomotopyHypothesis.PresentedComplexes.TowerStages
import HomotopyHypothesis.PresentedComplexes.CellNormalForm
import HomotopyHypothesis.PresentedComplexes.AdjoinPairs
import HomotopyHypothesis.PresentedComplexes.Subcomplex

/-!
# Complexes over a presented extension

This is the front file of the chapter "Complexes over a presented extension" (blueprint chapter
`ch:presentedcomplexes`). The chapter studies the models of a globular extension `E` presented
over a globular extension `Θ`, which most results require to be a globular completion. Such a
presented extension carries a base `λ : Θ → E`, sets `Gen_{T,n}` of generators and outputs
`φ_X`. The chapter covers the
representables `D^T_E` of tables and the images of their cells along morphisms of globular
extensions, complexes relative to a model and their pairs (complexes and pairs of complexes being
the case of the empty model), the presented extensions adjoining fillers and their colimits,
generated cells `X[f]` and the normal form of cells relative to the base, subterms, membership in
subcomplexes, and the effect on all of these of enlarging the presented extension. Through
`ColimitCellsStage.lean`, `TowerStages.lean`, `CellNormalForm.lean`, `AdjoinPairs.lean` and
`Subcomplex.lean` the file imports the whole chapter.

The file restates fourteen headline results: the uniqueness part of the universal property of a
representable (`thm:table-representable-families` (c)), the freeness of the comparison morphism
(`thm:representable-comparison-free` (b)), the attached cells of the free model of a complex
(`thm:free-complex` (a)), the normal form relative to the base and the rank
(`thm:relative-normal-form` (a) and (b)), the normal form of the cells of a complex
(`thm:presented-normal-form`), membership in a subcomplex (`thm:membership` (1) and (2)),
preimages and generated submodels (`thm:membership-preimage` (a)), enlarging the extension (`thm:enlarge` (a) and (c)), the faces of
an adjoined generator (`thm:presented-adjoin` (c)), the generators of a colimit
(`thm:presented-colimit` (c)), and the cells over a colimit (`cor:colimit-cells-stage` (a)).

Each restatement lies in the namespace `HomotopyHypothesis.PresentedComplexes` and is proved by
the declaration with the same last name component in the namespace `HomotopyHypothesis.Model` or
`HomotopyHypothesis.Globular`, its working form. For instance `PresentedComplexes.nfMap_bijective`
is proved by `Globular.PresentedExt.nfMap_bijective`. Each restatement has the same hypotheses
and the same conclusion as its working form. The blueprint `\lean{}` tag of each of these results
names its restatement, together with the working forms of the parts that are not restated. The
tags of `thm:representable-comparison-free`, `thm:presented-normal-form` and
`cor:colimit-cells-stage` also name the working form of the restated part. Where a formal proof
departs from the blueprint proof, the file that proves the working form records the departure.

The sections of the chapter are formalized in the following files. "Representables of tables"
(`sec:presentedcomplexes-representables`) is Representables.lean and SumCompare.lean.
"Representables along a morphism of globular extensions" (`sec:presentedcomplexes-basechange`)
is BaseChange.lean, RepImage.lean and RepCellImage.lean. "Complexes and pairs"
(`sec:presentedcomplexes-complexes`) is Complexes.lean, Pairs.lean, Subcomplex.lean,
FreeChain.lean, FreeStages.lean and FreeComplex.lean. "Presented extensions" (`sec:presentedcomplexes-presented`) is
Presented.lean, PresentedHom.lean, TowerStageGen.lean, TowerStageLevels.lean and TowerStages.lean.
"Adjoining fillers and colimits" (`sec:presentedcomplexes-constructions`) is OneStep.lean,
PresentsChain.lean, Adjoin.lean, Colimit.lean and AdjoinPairs.lean. "Generated cells and the normal
form" (`sec:presentedcomplexes-normalform`) is Generated.lean, FactorBase.lean, NormalForm.lean,
RelNormalForm.lean, RelRank.lean and CellNormalForm.lean. "Subterms and occurrences" (`sec:presentedcomplexes-subterms`) is Subterms.lean
and Injective.lean. "Membership and preimages" (`sec:presentedcomplexes-membership`) is
Membership.lean and Preimage.lean. "Enlarging the extension" (`sec:presentedcomplexes-enlarging`) is
Enlarge.lean, EnlargeTables.lean, Steps.lean and ColimitCellsStage.lean.

Three encodings recur in the statements below. A cell of a model `Y` of unspecified dimension is
a pair `(k, y)` of a natural number `k` and a `k`-cell `y` of `Y`, an element of
`Σ k : Nat, Y.val.Cell k`. A set of indices, or of generators, is a predicate. For a morphism of
globular extensions `σ : E → E'` and a model `Y` of `E'`, a cell of the restriction `σ^*Y` is read
as a cell of `Y` by `Presheaf.cellOfRestrict`, recalled below. The blueprint states this
identification in words: the cell is "read as a cell of `Y`".

## Background

Throughout, `T` is a table of width `k` with long labels `a_0, …, a_k`, and `[T]` is its globular
set, with `T.Cells n` the set of its `n`-cells. The following notions of earlier chapters appear
in the statements of this file.

A cocone `c` under `ι ∘ Δ_T` in `E` (`Cocone`, in Prerequisites/Colimit.lean, `def:cocone`) has a
vertex `c.pt` and a leg `c_v` at every vertex `v` of the zigzag of `T`; the long vertex `L_i` is
`Sum.inl i` (Prerequisites/Zigzag.lean). The predicate `IsColimit c` says that `c` is a colimit
cocone (`def:colimit`); in this chapter such a cocone is called a globular sum of `T`. The
chosen cocone `𝖼^E_T` (`chosenCocone E T`, in Globular/Comparison.lean, `def:chosen-cocone`) is a
globular sum of `T` in `E`. A globular sum structure `s` on an object `a` of `Θ`
(`GlobularSumOn Θ a`, in Globular/GlobularSumOn.lean, `def:globular-sum-structure`) is a table `U`
(`s.table`) together with a colimit cocone under `ι ∘ Δ_U` with vertex `a`. Two `m`-cells are
parallel (`Parallel E m y y'`, in Globular/Cell.lean, `def:parallel-pair`) when `m = 0`, or when
they have the same source and the same target.

A globular completion (`IsCompletion Θ`, in Globular/Completion.lean, `def:completion`) is a
globular extension `Θ` with a morphism to every globular extension, such that between two
morphisms from `Θ` to the same globular extension there is exactly one 2-cell. The
representable model on an object `Z` of `E` is `y(Z) = yonedaModel E Z` (Models/Model.lean,
`def:representable-model`).

For a morphism of globular extensions `σ : E → E'`, the restriction of a model `Y` of `E'` is the
model `σ^*Y = restrictModel σ Y` of `E` (Restriction/Restrict.lean, `def:restrict-model`). A
morphism of models `η : X → σ^*Z` exhibits `Z` as a free model of `E'` on `X` along `σ`
(`IsFreeModel σ η`, in Restriction/FreeModel.lean, `def:free-model`) if for every model `W` of
`E'` and every morphism of models `f : X → σ^*W` there is exactly one morphism of models
`u : Z → W` with `σ^*(u) ∘ η = f`. An `n`-cell of `σ^*Y` is read as an `n`-cell of `Y` by
`Presheaf.cellOfRestrict σ Y` (Globular/RestrictCell.lean, `def:cell-to-restrict`), the restriction
along the identification of the globe `σ(ι(D_n))` with `ι(D_n)`.

A presentation `Q` of a morphism of models as a relative cell complex (`RelCellComplex`, in
Models/Complex.lean, `def:rel-cell-complex`) has an index set `A_Q` (`Q.Idx`) and, for each index
`a`, an attached cell `z_a` of dimension `k`, with `cell_Q(a) = (k, z_a)` (`Q.cellOf a`,
`def:presentation-index`). For a set `S` of indices, `Y_S` is the submodel on `S`
(`Q.submodelOn S`, in Supports/Submodel.lean, `def:submodel-on`). Filler data `K = (I, p, h)` over
a morphism `F : E → E'` (`FillerData F`, in Cellular/Filling.lean, `def:filler-data`) consist of an
index set `I` (`K.Index`), a parallel pair `p_j` of `E` for each `j ∈ I`, of dimension `n_j`
(`(K.pair j).dim`) at an object `Z_j` (`(K.pair j).obj`), and a filler `h_j` in `E'` of the image of
`p_j` under `F`. A chain of stages `X_n` and steps `x_n : X_n → X_{n+1}` in a category
(`ChainFrom.ofSteps`, in Prerequisites/ChainOfSteps.lean, `def:chain-of-steps`) has cocones with
vertex `Z` (`ChainFrom.CoconeAt`, in Prerequisites/Chain.lean, `def:chain-cocone`), with legs
`d_n`, and such a cocone may be a colimit (`CoconeAt.IsColimit`, `def:chain-colimit`). Here the
category is the category `Ext` of globular extensions (`extCat`, in Globular/Extension.lean,
`def:ext-cat`).

The following notions of this chapter appear in the statements of this file. The representable of
`T` over `E` is `D^T_E = y(|T|_E)` (`tableRep E T`, in Representables.lean,
`def:table-representable`), on the vertex of the chosen cocone. The generating cell of a cell `e`
of `[T]` is `(tableGen E T).app k e`, the value at `e` of the morphism of globular sets
`[T] → D^T_E` of the chosen cocone. The comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}`
(`repCompare σ T`, in BaseChange.lean, `def:representable-comparison`) sends each main disk of
`D^T_E` to the corresponding main disk of `D^T_{E'}`.

A complex over `E` relative to a model `X` (`RelComplex E X`, in Complexes.lean,
`def:presented-complex`) is a model `Z` (`Z.model`) with a morphism of models `i : X → Z`
(`Z.base`) and a presentation `Q` (`Z.pres`) of `i` as a relative cell complex; a complex
(`CellComplex E`) is a complex relative to the empty model. For free models `u_X : X → σ^*F_X` and
`η : Z → σ^*Z'` along `σ`, `Z.freeAlong σ hX hη` is the complex `Z'` relative to `F_X` with the
presentation `σ_!Q`, which has the indices of `Q` (FreeComplex.lean, `def:free-complex`). A pair
`(Z, S)` relative to `X` (`ComplexPair E X`, in Pairs.lean, `def:complex-pair`) is a complex `Z`
relative to `X` (`P.cx`) with a closed set `S` of indices (`P.sub`). Its subcomplex is `Z_S`, and
`P.Mem z` says that the cell `z` lies in `Z_S`. A morphism `u` factors through `i`
(`FactorsThrough i u`, FactorBase.lean, `def:factors-through`) if `u = i ∘ v` for some `v`.

A presented extension `E` over `Θ` (`PresentedExt Θ`, in Presented.lean,
`def:presented-extension`) consists of a globular extension (`E.ext`), a base `λ : Θ → E.ext`
(`E.base`), sets `Gen_{T,n}` of generators (`E.Gen T n`), and for each generator `X ∈ Gen_{T,n}` an
`(n+1)`-cell `φ_X` of `D^T_E` (`E.output X`), such that the outputs present `λ`. A morphism of
presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom E E'`, in PresentedHom.lean,
`def:presented-hom`) is a morphism of globular extensions `σ` (`σ.map`) with `σ ∘ λ = λ'`
together with injective maps `γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` (`σ.gen`) with
`φ_{γ(X)} = ζ^σ_T(φ_X)`. It is cellular (`PresentedExt.CellularHom`,
`def:presented-cellular-hom`) if the outputs of the generators of `E'` outside the image of `γ`
present `σ` over `λ`. For a generator `X ∈ Gen_{T,n}` and a morphism of models `f : D^T_E → Y`,
the generated cell is the `(n+1)`-cell `X[f] = f(φ_X)` of `Y` (`E.generated X f`, in Generated.lean,
`def:generated-cell`). The value map `val_Q` of a presentation `Q` of `i : X → Y` (`E.relNfMap Q`,
in RelNormalForm.lean, `def:relative-normal-form-map`) sends a cell `(k, x)` of `X` to `(k, i(x))`,
an index `a` to `z_a` and a quadruple `(T, n, W, u)` with `u` not factoring through `i` (the set
`E.RelGenIdx i`) to `W[u]`; the value map `val_Z` of a complex `Z` (`E.nfMap Z`, in
CellNormalForm.lean, `def:presented-normal-form-map`) sends an index `a` to `z_a` and a quadruple
`(T, n, X, f)` to `X[f]`.

The subterm relation (`E.IsSubterm y x`, in Subterms.lean, `def:subterm`) is the least relation on
the cells of a model `Y` of `E` for which every cell is a subterm of itself and every member
`f(e)` of a generated cell `X[f]` that is a subterm of `x` is a subterm of `x`. A cell `x` is over a
set `H` of generators (`E.IsOver H x`) if `X ∈ H` for every generated cell `X[f]` that is a subterm
of `x`. For a sub-presheaf `V` of `[T]`, `⟨⟨V⟩⟩` is the submodel of `D^T_E` generated by the
generating cells of the cells of `V` (`tableSubmodel E T V`, in Membership.lean,
`def:table-generated-submodel`). For a morphism of models `w : D^T_E → Y` and a sub-presheaf `A` of
`Y`, `w^{-1}A` is the sub-presheaf of the cells `e` of `[T]` such that `w` sends the generating
cell of `e` into `A` (`tablePreimage w A`, in Preimage.lean, `def:table-preimage`).

For a morphism `λ : Θ → E`, a globular sum structure `(U, s)` on an object `a` of `Θ`, and parallel
`m`-cells `y, y'` of `D^U_E`, the pair read at `λ(a)` of `(y, y')` along `s`
(`pairAt λ s y y' hp`, in OneStep.lean, `def:pair-at-object`) is the parallel pair at `λ(a)` with
source `ζ(y)` and target `ζ(y')`, for the comparison `ζ : D^U_E → y(λ(a))` of the chosen cocone
of `U` with the image of `s` under `λ`. In the setting of `thm:presented-adjoin`, the output `ψ_j`
of the generator adjoined for `j ∈ I` (`E.adjoinOutput K a s ha j`, in Adjoin.lean,
`def:presented-adjoin-generators` (2)) is the `(n_j+1)`-cell of `D^{U_j}_{E'}` to which the
filler `h_j` is carried by the comparison of the image of `s_j` under `F ∘ λ` with the chosen
cocone of `U_j` in `E'`. Finally, for cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented
extensions (the argument `σ`, with `ϖ_n = (σ n).map` and `γ_n = (σ n).gen`) and a colimit cocone
`d` with vertex `L` under the chain of the `E_n` and the `ϖ_n`,
`PresentedExt.colim E σ d hd` is the presented extension `E_∞` on `L` of `thm:presented-colimit`
(Colimit.lean, `def:presented-colimit`), with generators `G^∞_{T,k}`. Its morphism of presented
extensions `(d_n, γ^∞_n) : E_n → E_∞` is `PresentedExt.colimLeg E σ d hd n`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.PresentedComplexes

open CategoryTheory Globular Model

/-- **Morphisms out of the representable on the vertex of a globular sum are determined by the legs**
(blueprint `thm:table-representable-families` (c)). Let `E` be a globular extension, `T` a table
of width `k`, `c` a globular sum of `T` in `E` with vertex `Z`, `Y` a model of `E`, and
`u, u' : y(Z) → Y` morphisms of models with `u(c_{L_i}) = u'(c_{L_i})` for every position `i ≤ k`.
Then `u = u'`. The leg `c.leg (Sum.inl i)` is `c_{L_i}`, an `a_i`-cell of `y(Z)`. -/
theorem hom_ext_legs {E : GlobularExtension} {T : Table}
    {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c) {Y : Mod E}
    (u u' : (modelCat E).Hom (yonedaModel E c.pt) Y)
    (h : ∀ i : Fin (T.width + 1), u.app _ (c.leg (Sum.inl i)) = u'.app _ (c.leg (Sum.inl i))) :
    u = u' :=
  Model.hom_ext_legs hc u u' h

/-- **The representable over the target is free on the representable over the source** (blueprint
`thm:representable-comparison-free` (b)). Let `σ : E → E'` be a morphism of globular extensions
and `T` a table. The comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}` exhibits `D^T_{E'}` as a
free model of `E'` on `D^T_E` along `σ`. That is, for every model `W` of `E'` and every morphism of
models `f : D^T_E → σ^*W` there is exactly one morphism of models `f' : D^T_{E'} → W` with
`σ^*(f') ∘ ζ^σ_T = f`. -/
theorem isFreeModel_repCompare {E E' : GlobularExtension} (σ : GlobularFunctor E E') (T : Table) :
    IsFreeModel σ (repCompare σ T) :=
  Model.isFreeModel_repCompare σ T

/-- **Attached cells of the free model of a complex** (blueprint `thm:free-complex` (a)). Let
`σ : E → E'` be a morphism of globular extensions, `Z` a complex over `E` relative to a model `X`
with presentation `Q`, and `u_X : X → σ^*F_X`, `η : Z → σ^*Z'` morphisms of models that exhibit
`F_X` and `Z'` as free models of `E'` on `X` and on `Z` along `σ`. Give `Z'` the presentation
`σ_!Q`. For every index `a` of `Q` with `cell_Q(a) = (k, z_a)`,
`cell_{σ_!Q}(a) = (k, η(z_a))`,
in which the cell `η(z_a)` of `σ^*Z'` is read as a cell of `Z'`. -/
theorem freeAlong_cellOf {E E' : GlobularExtension} {X : Mod E} (Z : RelComplex E X)
    (σ : GlobularFunctor E E') {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)}
    (hX : IsFreeModel σ uX) {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')}
    (hη : IsFreeModel σ η) (a : Z.pres.Idx) :
    (Z.freeAlong σ hX hη).pres.cellOf a
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ Z'.val (η.app _ (Z.pres.cellOf a).2)⟩ :=
  Z.freeAlong_cellOf σ hX hη a

/-- **The normal form relative to the base**, part (a) (blueprint `thm:relative-normal-form` (a)).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` and `Q` a presentation of a
morphism of models `i : X → Y` of `E` as a relative cell complex. The value map
`val_Q : Cell(X) ⊔ A_Q ⊔ G(i) → Cell(Y)` is injective and surjective: every cell of `Y` is exactly
one of `i(x)` for a unique cell `x` of `X`, the attached cell `z_a` of a unique index `a`, or a
generated cell `W[u]` for unique `T`, `n`, `W ∈ Gen_{T,n}` and `u : D^T_E → Y` not factoring
through `i`. -/
theorem relNfMap_bijective {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    Function.Injective (E.relNfMap Q) ∧ Function.Surjective (E.relNfMap Q) :=
  E.relNfMap_bijective hΘ Q

/-- **The rank relative to the base** (blueprint `thm:relative-normal-form` (b)). Under the
hypotheses of `relNfMap_bijective`, some function `ρ : Cell(Y) → ℕ` vanishes exactly at the cells
`i(x)`, decreases from an attached cell `z_a` of positive dimension to its source and its target,
and decreases from a generated cell `W[u]`, `u : D^T_E → Y` not factoring through `i`, to its
members `u(e)`, its source and its target. -/
theorem exists_relRank {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    ∃ ρ : (Σ k : Nat, Y.val.Cell k) → Nat,
      (∀ (k : Nat) (y : Y.val.Cell k), ρ ⟨k, y⟩ = 0 ↔ ∃ x : X.val.Cell k, i.app _ x = y) ∧
      (∀ (a : Q.Idx) (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
        ρ ⟨m, Y.val.src y⟩ < ρ ⟨m + 1, y⟩ ∧ ρ ⟨m, Y.val.tgt y⟩ < ρ ⟨m + 1, y⟩) ∧
      ∀ (T : Table) (n : Nat) (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) Y),
        (¬ FactorsThrough i u) →
        (∀ (k : Nat) (e : T.Cells k),
          ρ ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩ < ρ ⟨n + 1, E.generated W u⟩) ∧
        ρ ⟨n, Y.val.src (E.generated W u)⟩ < ρ ⟨n + 1, E.generated W u⟩ ∧
        ρ ⟨n, Y.val.tgt (E.generated W u)⟩ < ρ ⟨n + 1, E.generated W u⟩ :=
  E.exists_relRank hΘ Q

/-- **Normal form of cells** (blueprint `thm:presented-normal-form`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, and `Z` a complex over `E` with presentation `Q`.
The value map
`val_Z : A_Q ⊔ ∐_{T,n} Gen_{T,n} × Hom(D^T_E, Z) → cells(Z)`,
which sends an index `a` to `z_a` and a pair `(X, f)` to `X[f]`, is injective and surjective. So
every cell of `Z` is either the attached cell `z_a` of exactly one index `a`, or the generated
cell `X[f]` of exactly one table `T`, number `n ≥ 0`, generator `X ∈ Gen_{T,n}` and morphism of
models `f : D^T_E → Z`. -/
theorem nfMap_bijective {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) :
    Function.Injective (E.nfMap Z) ∧ Function.Surjective (E.nfMap Z) :=
  E.nfMap_bijective hΘ Z

/-- **Membership in a subcomplex** (blueprint `thm:membership` (1)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `B` a model of `E`, and `(Z, S)` a pair over `E`
relative to `B`, where `Z` has presentation `Q` with attached cells `z_a`. A cell `z` of `Z` lies in
the subcomplex `Z_S` if and only if `a ∈ S` for every attached subterm `a` of `z`, that is, for
every index `a` of `Q` whose attached cell `z_a` is a subterm of `z`. -/
theorem mem_iff_attachedSubterms {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (E : PresentedExt Θ) {B : Mod E.ext} (P : ComplexPair E.ext B)
    (z : Σ k : Nat, P.cx.model.val.Cell k) :
    P.Mem z.2 ↔ ∀ a : P.cx.pres.Idx, E.IsAttachedSubterm P.cx a z → P.sub a :=
  E.mem_iff_attachedSubterms hΘ P z

/-- **Membership of a generated cell** (blueprint `thm:membership` (2)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `B` a model of `E`, `(Z, S)` a pair over `E`
relative to `B`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` a generator and `f : D^T_E → Z` a morphism
of models. The generated cell `X[f]` lies in `Z_S` if and only if `f(e)` lies in `Z_S` for every
`k ≥ 0` and every `k`-cell `e` of `[T]`. Here `f(e)` is the value of `f` at the generating cell of
`e`. -/
theorem generated_mem_iff {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {B : Mod E.ext} (P : ComplexPair E.ext B) {T : Table} {n : Nat} (X : E.Gen T n)
    (f : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model) :
    P.Mem (E.generated X f) ↔
      ∀ (k : Nat) (e : T.Cells k), P.Mem (f.app _ ((tableGen E.ext T).app k e)) :=
  E.generated_mem_iff hΘ P X f

/-- **Preimages and generated submodels** (blueprint `thm:membership-preimage` (a)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `B` a model of `E`, `(Z, S)` a pair over
`E` relative to `B`, `T'` a table and `w : D^{T'}_E → Z` a morphism of models. For every `k ≥ 0` and every `k`-cell `x`
of `D^{T'}_E`, the cell `w(x)` lies in `Z_S` if and only if `x` lies in `⟨⟨w^{-1} Z_S⟩⟩`. The
sub-presheaf `Z_S` is `P.cx.pres.submodelOn P.sub`. -/
theorem mem_iff_mem_tableSubmodel {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (E : PresentedExt Θ) {B : Mod E.ext} (P : ComplexPair E.ext B) {T' : Table}
    (w : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) {k : Nat}
    (x : (tableRep E.ext T').val.Cell k) :
    P.Mem (w.app _ x) ↔
      (tableSubmodel E.ext T' (tablePreimage w (P.cx.pres.submodelOn P.sub))).mem _ x :=
  E.mem_iff_mem_tableSubmodel hΘ P w x

/-- **Enlarging the extension: the unit is injective on cells** (blueprint `thm:enlarge` (a)). Let
`Θ` be a globular completion, `E` and `E'` presented extensions over `Θ`, `(σ, γ) : E → E'` a
morphism of presented extensions, `Z` a complex over `E`, `Z'` a model of `E'`, and
`η : Z → σ^*Z'` a morphism of models that exhibits `Z'` as a free model of `E'` on `Z` along `σ`.
For every `k ≥ 0`, the map `x ↦ η(x)` from the `k`-cells of `Z` to the `k`-cells of `Z'` is
injective. -/
theorem injective_freeUnit {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (Z : CellComplex E.ext) {Z' : Mod E'.ext}
    {η : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z')} (hη : IsFreeModel σ.map η)
    (k : Nat) :
    Function.Injective (fun z : Z.model.val.Cell k =>
      Presheaf.cellOfRestrict σ.map Z'.val (η.app _ z)) :=
  σ.injective_freeUnit hΘ Z hη k

/-- **Enlarging the extension: the image of the unit** (blueprint `thm:enlarge` (c)). Let `Θ` be a
globular completion, `E` and `E'` presented extensions over `Θ`, `(σ, γ) : E → E'` a morphism of
presented extensions, `Z` a complex over `E`, `Z'` a model of `E'`, and `η : Z → σ^*Z'` a morphism
of models that exhibits `Z'` as a free model of `E'` on `Z` along `σ`. A cell `z'` of `Z'` is of the
form `η(z)` for some cell `z` of `Z` if and only if `z'` is over the image of `γ`. The image of `γ`
is the predicate that holds at a generator `X'` of `E'` exactly when `X' = γ(X)` for some generator
`X` of `E`. -/
theorem mem_range_freeUnit_iff {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {E E' : PresentedExt Θ} (σ : PresentedExt.Hom E E') (Z : CellComplex E.ext) {Z' : Mod E'.ext}
    {η : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z')} (hη : IsFreeModel σ.map η)
    (z' : Σ k : Nat, Z'.val.Cell k) :
    (∃ z : Σ k : Nat, Z.model.val.Cell k,
        z' = ⟨z.1, Presheaf.cellOfRestrict σ.map Z'.val (η.app _ z.2)⟩) ↔
      E'.IsOver (fun T n X' => ∃ X : E.Gen T n, σ.gen X = X') z' :=
  σ.mem_range_freeUnit_iff hΘ Z hη z'

/-- **The faces of an adjoined generator** (blueprint `thm:presented-adjoin` (c)). Let `E` be a
presented extension over `Θ` with base `λ`, `F : E → E'` a morphism of globular extensions, and
`K = (I, p, h)` filler data over `F`, the pair `p_j` having dimension `n_j` and lying at the object
`Z_j`. For every `j ∈ I` let `a_j` be an object of `Θ` and `(U_j, s_j)` a globular sum structure on
`a_j`, and suppose that `Z_j = λ(a_j)` for every `j ∈ I`. Let `j ∈ I`, `m ≥ 0`, and let `y, y'` be
parallel `m`-cells of `D^{U_j}_E`. If `p_j` is the pair read at `λ(a_j)` of `(y, y')` along `s_j`,
then `n_j = m`, and the output `ψ_j` of the generator adjoined for `j` satisfies
`s(ψ_j) = ζ^F_{U_j}(y)` and `t(ψ_j) = ζ^F_{U_j}(y')`
in `D^{U_j}_{E'}`. Each of the two equations is stated between pairs of a dimension and a cell,
since the faces of `ψ_j` are `n_j`-cells and `ζ^F_{U_j}(y)` is an `m`-cell; their first components
give `n_j = m`. -/
theorem adjoinOutput_src_tgt {Θ : GlobularExtension} (E : PresentedExt Θ)
    {E' : GlobularExtension} {F : GlobularFunctor E.ext E'} (K : FillerData F)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) (j : K.Index) {m : Nat}
    (y y' : E.ext.Cell m (chosenCocone E.ext (s j).table).pt) (hp : Parallel E.ext m y y')
    (hj : K.pair j = pairAt E.base (s j) y y' hp) :
    (⟨(K.pair j).dim, (tableRep E' (s j).table).val.src (E.adjoinOutput K a s ha j)⟩ :
        Σ k : Nat, (tableRep E' (s j).table).val.Cell k)
      = ⟨m, Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ y)⟩ ∧
    (⟨(K.pair j).dim, (tableRep E' (s j).table).val.tgt (E.adjoinOutput K a s ha j)⟩ :
        Σ k : Nat, (tableRep E' (s j).table).val.Cell k)
      = ⟨m, Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ y')⟩ :=
  E.adjoinOutput_src_tgt K a s ha j y y' hp hj

/-- **Every generator of the colimit comes from a stage** (blueprint `thm:presented-colimit` (c)).
For every `n ≥ 0` let `E_n` be a presented extension over `Θ` and `(ϖ_n, γ_n) : E_n → E_{n+1}` a
cellular morphism of presented extensions. For every table `T`, every `k ≥ 0` and every element
`Y ∈ G^∞_{T,k}`, there are `n ≥ 0` and `X ∈ Gen^{E_n}_{T,k}` with `γ^∞_n(X) = Y`. The sets `G^∞_{T,k}`
and the maps `γ^∞_n` involve no cocone (`def:presented-colimit-generators`), so neither does this
part of the theorem. -/
theorem colimLeg_gen_surjective {Θ : GlobularExtension} (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {T : Table} {k : Nat}
    (Y : PresentedExt.ColimGen E σ T k) :
    ∃ (n : Nat) (X : (E n).Gen T k), PresentedExt.colimLegGen E σ n X = Y :=
  PresentedExt.colimLegGen_surjective E σ Y

/-- **Cells over a colimit come from a stage** (blueprint `cor:colimit-cells-stage` (a)). Let `Θ`
be a globular completion. For every `n ≥ 0` let `E_n` be a presented extension over `Θ` and
`(ϖ_n, γ_n) : E_n → E_{n+1}` a cellular morphism of presented extensions, let `d` be a colimit
cocone with vertex `L` and legs `d_n` under the chain of the stages and steps `(E_n, ϖ_n)` in
`Ext`, and let `T` be a table. For every `k ≥ 0` and every `k`-cell `x` of `D^T_L` there are
`n ≥ 0` and a `k`-cell `y` of `D^T_{E_n}` with `x = ζ^{d_n}_T(y)`. The leg `d_n` is
`(PresentedExt.colimLeg E σ d hd n).map`. -/
theorem colim_exists_stage_cell {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (E : Nat → PresentedExt Θ) (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1)))
    {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (T : Table) {k : Nat} (x : (tableRep L T).val.Cell k) :
    ∃ (n : Nat) (y : (tableRep (E n).ext T).val.Cell k),
      x = Presheaf.cellOfRestrict (PresentedExt.colimLeg E σ d hd n).map _
        ((repCompare (PresentedExt.colimLeg E σ d hd n).map T).app _ y) :=
  PresentedExt.colim_exists_stage_cell hΘ E σ d hd T x

end HomotopyHypothesis.PresentedComplexes
