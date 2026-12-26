import HomotopyHypothesis.PresentedComplexes.FreeStages
import HomotopyHypothesis.PresentedComplexes.Pairs
import HomotopyHypothesis.PresentedComplexes.BaseChange

/-!
# The free model of a complex, as a complex

This file formalizes the end of the subsection "Free models along a morphism" of the blueprint
section "Complexes and pairs" (sec:presentedcomplexes-complexes). Let `σ : E → E'` be a morphism of
globular extensions, `Z` a complex over `E` relative to a model `X`, with base map `i : X → Z` and
presentation `Q`, and `u_X : X → σ^*F_X`, `η : Z → σ^*Z'` morphisms of models that exhibit `F_X`
and `Z'` as free models of `E'` on `X` and on `Z` along `σ`. The definition `RelComplex.freeAlong`
(def:free-complex (1)) makes `Z'` a complex over `E'` relative to `F_X`, with base map
`F(i) = lift^σ(η ∘ i)` and the presentation `σ_!Q` (`RelComplex.freePres`), whose index set is the
index set of `Q`: its chain is the chain of the chosen free models of the stages of `Q`, with
`(F_X, u_X)` at stage `0` (`FreeStages.ofBase`, def:free-complex-chain), its steps attach by
lem:free-complex-attach
(`IsAttachment.freeLift`) and its cocone of free models is a colimit by lem:free-chain-colimit
(`FreeStages.cocone_isColimit`). For a complex, `F_X` is the empty model of `E'`
(`CellComplex.freeAlong`, def:free-complex (2)). The three parts of the theorem on free models of
complexes (thm:free-complex) follow. The attached cell of an index `a` for `σ_!Q` is the image
under `η` of the attached cell of `a` for `Q` (`RelComplex.freeAlong_cellOf`, part (a)). For every
set `S` of indices, the morphism `η` maps the submodel `Z_S` on `S` for `Q` into the submodel
`Z'_S` on `S` for `σ_!Q` (`RelComplex.mem_freeAlong_submodelOn`, part (b)). A set of indices that
is closed for `Q` is closed for `σ_!Q` (`RelComplex.freeAlong_isClosedSet`, part (c)).

The formalization follows the blueprint proofs. Since the index set of `σ_!Q` is the index set of
`Q` by definition, a set `S` of indices of `Q` serves unchanged as a set of indices of `σ_!Q`. The
proof of part (c) uses the lemmas `cellOfRestrict_src` and `cellOfRestrict_tgt` of
`Globular/RestrictCell.lean`, which have no blueprint node: reading a cell of a restriction `σ^*Y`
as a cell of `Y` commutes with source and target. They follow from lem:cell-to-restrict-face and
lem:cell-to-restrict-inv, the two lemmas the blueprint proof cites at that step.

## Background

A complex over `E` relative to `X` (`RelComplex E X`, in `PresentedComplexes/Complexes.lean`,
def:presented-complex) is a model `Z` of `E` with a presentation `Q = Z.pres` of its base map
`Z.base : X → Z` as a relative cell complex (`RelCellComplex`, in `Models/Complex.lean`,
def:rel-cell-complex). The indices `Q.Idx` of `Q` are the pairs `(n, a)` of a step `n` and a cell
`a` attached at step `n` (def:presentation-index); the first component `n` is the step of the
index. The attached cell `Q.cellOf a` of an index `a` is the cell `z_a` of `Z` together with its
dimension.

For a morphism of globular extensions `σ : E → E'` and a model `Y` of `E'`, the restriction `σ^*Y`
(`restrictModel`, in `Restriction/Restrict.lean`, def:restrict-model) is the model of `E` whose
value at an object `c` is the value of `Y` at `σ(c)`. Its `n`-cells are the `n`-cells of `Y`, and
`Presheaf.cellOfRestrict` (in `Globular/RestrictCell.lean`, def:cell-to-restrict) reads an `n`-cell
of `σ^*Y` as an `n`-cell of `Y`; on paper this reading is the identity. A morphism of models `η : X
→ σ^*Z` exhibits `Z` as a free model of `E'` on `X` along `σ` (`IsFreeModel`, in
`Restriction/FreeModel.lean`, def:free-model) if for every model `W` of `E'` and every morphism of
models `f : X → σ^*W` there is exactly one morphism of models `u : Z → W` with `σ^*u ∘ η = f`.

For a presentation `Q` of a morphism of models `i : X → Y` as a relative cell complex and a set `S`
of indices of `Q`, the submodel `Y_S` on `S` (`RelCellComplex.submodelOn`, in
`Supports/Submodel.lean`, def:submodel-on) is the least sub-presheaf of `Y` that is closed under
amalgamation in `Y` and contains the image of `i` and the attached cells `z_s` for `s ∈ S`. The set
`S` is closed (`RelCellComplex.IsClosedSet`, in `Supports/Closed.lean`, def:closed-index-set) if,
for every `s ∈ S` whose attached cell `z_s` has positive dimension, the source and the target of
`z_s` lie in `Y_{S_{<step(s)}}`, where `S_{<n}` (`RelCellComplex.below`, def:index-truncation) is
the set of the indices in `S` of step less than `n`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- **The presentation of the free model of a complex** (def:free-complex (1)). Let `σ : E → E'` be
a morphism of globular extensions, `Z` a complex over `E` relative to a model `X`, with base map
`i : X → Z` and presentation `Q`, `u_X : X → σ^*F_X` and `η : Z → σ^*Z'` morphisms of models that
exhibit `F_X` and `Z'` as free models of `E'` on `X` and on `Z` along `σ` (`hX`, `hη`). The
presentation `σ_!Q` of `F(i) = lift^σ(η ∘ i) : F_X → Z'` as a relative cell complex: the chain of
free models of the stages of `Q` (def:free-complex-chain), the cell data of `Q` read in the free
models, the images of the cells attached by `Q` under the units of the stages, read in the free
models, and the cocone of free models into `Z'` (def:free-stages-chain). Its steps attach by
lem:free-complex-attach and its cocone is a colimit by lem:free-chain-colimit; the freeness of `η`
is used only there. -/
noncomputable def RelComplex.freePres {X : Mod E} (Z : RelComplex E X) (σ : GlobularFunctor E E')
    {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)} (hX : IsFreeModel σ uX)
    {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')} (hη : IsFreeModel σ η) :
    RelCellComplex (hX.lift Z' ((modelCat E).comp η Z.base)) where
  chain := (FreeStages.ofBase Z.pres.chain σ hX).chain
  cells n := ((Z.pres.cells n).map ((FreeStages.ofBase Z.pres.chain σ hX).unit n)).ofRestrict σ
    ((FreeStages.ofBase Z.pres.chain σ hX).chain.obj n).val
  newCell n a := ((FreeStages.ofBase Z.pres.chain σ hX).chain.next n).val.cellOfRestrict σ
    (((FreeStages.ofBase Z.pres.chain σ hX).unit (n + 1)).app _ (Z.pres.newCell n a))
  attach n := (Z.pres.attach n).freeLift ((FreeStages.ofBase Z.pres.chain σ hX).isFree n)
    ((FreeStages.ofBase Z.pres.chain σ hX).isFree (n + 1))
  cocone := (FreeStages.ofBase Z.pres.chain σ hX).cocone Z.pres.cocone η
  leg_zero := congrArg (fun t => hX.lift Z' ((modelCat E).comp η t)) Z.pres.leg_zero
  isColimit := (FreeStages.ofBase Z.pres.chain σ hX).cocone_isColimit Z.pres.isColimit hη

/-- **The free model of a complex, as a complex** (def:free-complex (1)). For `σ`, `Z`, `u_X`, `Z'`
and `η` as in `RelComplex.freePres`, the complex over `E'` relative to `F_X` with model `Z'`, base
map `F(i) = lift^σ(η ∘ i)` and presentation `σ_!Q`. Its indices are those of `Q`. -/
noncomputable def RelComplex.freeAlong {X : Mod E} (Z : RelComplex E X)
    (σ : GlobularFunctor E E') {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)}
    (hX : IsFreeModel σ uX) {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')}
    (hη : IsFreeModel σ η) : RelComplex E' FX where
  model := Z'
  base := hX.lift Z' ((modelCat E).comp η Z.base)
  pres := Z.freePres σ hX hη

/-- **The free model of a complex** (def:free-complex (2)). For a morphism of globular extensions
`σ : E → E'`, a complex `Z` over `E` and a morphism of models `η : Z → σ^*Z'` that exhibits `Z'` as
a free model of `E'` on `Z` along `σ`, the complex `RelComplex.freeAlong` over `E'` relative to the
empty model of `E'`, which is free on the empty model of `E` (`isFreeModel_emptyHom`). -/
noncomputable abbrev CellComplex.freeAlong (Z : CellComplex E) (σ : GlobularFunctor E E')
    {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')} (hη : IsFreeModel σ η) :
    CellComplex E' :=
  RelComplex.freeAlong Z σ (isFreeModel_emptyHom σ) hη

/-- The model of the complex `RelComplex.freeAlong` is `Z'`, by definition. -/
theorem RelComplex.freeAlong_model {X : Mod E} (Z : RelComplex E X) (σ : GlobularFunctor E E')
    {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)} (hX : IsFreeModel σ uX)
    {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')} (hη : IsFreeModel σ η) :
    (Z.freeAlong σ hX hη).model = Z' := rfl

/-- **Free models of complexes**, part (a) (thm:free-complex). Let `σ : E → E'` be a morphism of
globular extensions, `Z` a complex over `E` relative to a model `X` with presentation `Q`, and
`u_X : X → σ^*F_X`, `η : Z → σ^*Z'` morphisms of models that exhibit `F_X` and `Z'` as free models
of `E'` on `X` and on `Z` along `σ`. For every index `a` of `Q` with `cell_Q(a) = (k, z_a)`, the
attached cell of `a` for the presentation `σ_!Q` of `RelComplex.freeAlong` is
`cell_{σ_!Q}(a) = (k, η(z_a))`, where the cell `η(z_a)` of `σ^*Z'` is read as a cell of `Z'`. In
Lean, `η.app _` is the component of `η` at the globe of the dimension of the cell. -/
theorem RelComplex.freeAlong_cellOf {X : Mod E} (Z : RelComplex E X) (σ : GlobularFunctor E E')
    {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)} (hX : IsFreeModel σ uX)
    {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')} (hη : IsFreeModel σ η)
    (a : Z.pres.Idx) :
    (Z.freeAlong σ hX hη).pres.cellOf a
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ Z'.val (η.app _ (Z.pres.cellOf a).2)⟩ := by
  -- Write `a = (n, a')`. The attached cell of `a` for `σ_!Q` is `ℓ_{n+1}(c'_{n,a'})`, where `ℓ` is
  -- the cocone of free models and `c'_{n,a'}` is `u_{n+1}(c_{n,a'})` read in `M_{n+1}`
  -- (def:complex-cell).
  obtain ⟨n, a'⟩ := a
  -- Step 1: `σ^*ℓ_{n+1} ∘ u_{n+1} = η ∘ λ_{n+1}` (lem:free-model-lift (1)).
  have hL : (modelCat E).comp
      (restrictModelHom σ ((FreeStages.ofBase Z.pres.chain σ hX).coconeLeg Z.pres.cocone η (n + 1)))
      (freeModelUnit σ (Z.pres.chain.next n))
      = (modelCat E).comp η (Z.pres.cocone.leg (n + 1)) :=
    (FreeStages.ofBase Z.pres.chain σ hX).coconeLeg_unit Z.pres.cocone η (n + 1)
  -- Step 2: `ℓ_{n+1}(c'_{n,a'})` is `σ^*ℓ_{n+1}(u_{n+1}(c_{n,a'}))` read in `Z'`
  -- (lem:cell-of-restrict-map); by Step 1 this is `η(λ_{n+1}(c_{n,a'})) = η(z_a)` read in `Z'`.
  have hcell : ((FreeStages.ofBase Z.pres.chain σ hX).coconeLeg Z.pres.cocone η (n + 1)).app _
      (Presheaf.cellOfRestrict σ (freeModel σ (Z.pres.chain.next n)).val
        ((freeModelUnit σ (Z.pres.chain.next n)).app _ (Z.pres.newCell n a')))
      = Presheaf.cellOfRestrict σ Z'.val
          (η.app _ ((Z.pres.cocone.leg (n + 1)).app _ (Z.pres.newCell n a'))) :=
    Eq.trans (Presheaf.cellOfRestrict_map σ _ _) (congrArg (fun t : (modelCat E).Hom _ _ =>
      Presheaf.cellOfRestrict σ Z'.val (t.app _ (Z.pres.newCell n a'))) hL)
  exact congrArg (Sigma.mk ((Z.pres.cells n).dim a')) hcell

/-- **Free models of complexes**, part (b) (thm:free-complex). Let `σ : E → E'` be a morphism of
globular extensions, `Z` a complex over `E` relative to a model `X` with presentation `Q`,
`u_X : X → σ^*F_X` and `η : Z → σ^*Z'` morphisms of models that exhibit `F_X` and `Z'` as free
models of `E'` on `X` and on `Z` along `σ`, and `S` a set of indices of `Q`. For every `n ≥ 0` and
every `n`-cell `z` of `Z` that lies in the submodel `Z_S` on `S` for `Q`, the cell `η(z)` of
`σ^*Z'`, read as a cell of `Z'`, lies in the submodel `Z'_S` on `S` for the presentation `σ_!Q` of
`RelComplex.freeAlong`. -/
theorem RelComplex.mem_freeAlong_submodelOn {X : Mod E} (Z : RelComplex E X)
    (σ : GlobularFunctor E E') {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)}
    (hX : IsFreeModel σ uX) {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')}
    (hη : IsFreeModel σ η) (S : Z.pres.Idx → Prop) {n : Nat} (z : Z.model.val.Cell n)
    (hz : (Z.pres.submodelOn S).mem _ z) :
    ((Z.freeAlong σ hX hη).pres.submodelOn S).mem _
      (Presheaf.cellOfRestrict σ Z'.val (η.app _ z)) := by
  -- Step 1: the restriction `σ^*(Z'_S)` is closed under amalgamation in `σ^*Z'`
  -- (lem:submodel-on-generators (1), lem:restrict-sub-closed), so its preimage `P` under `η` is a
  -- submodel of `Z` (lem:submodel-preimage).
  have hT : IsClosedUnderAmalgamation Z.model.val
      ((restrictSub σ ((Z.freeAlong σ hX hη).pres.submodelOn S)).preimage η) :=
    isClosedUnderAmalgamation_preimage η (isClosedUnderAmalgamation_restrictSub σ
      ((Z.freeAlong σ hX hη).pres.isClosedUnderAmalgamation_submodelOn S))
  -- Step 2: `P` contains `z_s` for every `s ∈ S`. By part (a), `η(z_s)` read in `Z'` is the
  -- attached cell of `s` for `σ_!Q`, which lies in `Z'_S` (lem:submodel-on-generators (3)); read
  -- back in `σ^*Z'` it is `η(z_s)` (lem:cell-to-restrict-inv).
  have hcells : ∀ a : Z.pres.Idx, S a →
      ((restrictSub σ ((Z.freeAlong σ hX hη).pres.submodelOn S)).preimage η).mem _
        (Z.pres.cellOf a).2 := by
    intro a ha
    have hmem : ((Z.freeAlong σ hX hη).pres.submodelOn S).mem _
        ((Z.freeAlong σ hX hη).pres.cellOf a).2 :=
      (Z.freeAlong σ hX hη).pres.cellOf_mem_submodelOn ha
    rw [Z.freeAlong_cellOf σ hX hη a] at hmem
    have hback : ((Z.freeAlong σ hX hη).pres.submodelOn S).mem _
        (Z'.val.cellToRestrict σ
          (Presheaf.cellOfRestrict σ Z'.val (η.app _ (Z.pres.cellOf a).2))) :=
      ((Z.freeAlong σ hX hη).pres.submodelOn S).restrict_mem _ hmem
    exact Eq.subst (motive := fun t => ((Z.freeAlong σ hX hη).pres.submodelOn S).mem
        (σ.functor.obj (E.incl.obj (Z.pres.cellOf a).1)) t)
      (Z'.val.cellToRestrict_cellOfRestrict σ _) hback
  -- Step 3: `P` contains the old cells: `η(i(x)) = σ^*F(i)(u_X(x))` by the square of
  -- def:free-model-lift, and `F(i)` is the base map of `σ_!Q`, whose image lies in `Z'_S`
  -- (lem:submodel-on-generators (2)).
  have hbase : ∀ (b : E.cat.Obj) (x : X.val.obj b),
      ((restrictSub σ ((Z.freeAlong σ hX hη).pres.submodelOn S)).preimage η).mem b
        (Z.base.app b x) :=
    fun b x => Eq.subst (motive := fun t => ((Z.freeAlong σ hX hη).pres.submodelOn S).mem _ t)
      (PresheafHom.congr_app (hX.lift_unit Z' ((modelCat E).comp η Z.base)) b x)
      ((Z.freeAlong σ hX hη).pres.base_mem_submodelOn S (uX.app b x))
  -- Step 4: so `Z_S ⊆ P` (lem:submodel-on-least (1)). Hence `η(z)` lies in `σ^*(Z'_S)`, and read
  -- in `Z'` it lies in `Z'_S`.
  have hzT : ((restrictSub σ ((Z.freeAlong σ hX hη).pres.submodelOn S)).preimage η).mem _ z :=
    Z.pres.submodelOn_le hT hbase hcells _ z hz
  exact ((Z.freeAlong σ hX hη).pres.submodelOn S).restrict_mem _ hzT

/-- **Free models of complexes**, part (c) (thm:free-complex). Let `σ : E → E'` be a morphism of
globular extensions, `Z` a complex over `E` relative to a model `X` with presentation `Q`,
`u_X : X → σ^*F_X` and `η : Z → σ^*Z'` morphisms of models that exhibit `F_X` and `Z'` as free
models of `E'` on `X` and on `Z` along `σ`, and `S` a set of indices of `Q` that is closed for
`Q`. Then `S` is closed for the presentation `σ_!Q` of `RelComplex.freeAlong`, and for every
`n ≥ 0` and every `n`-cell `z` of `Z` that lies in `Z_S`, the cell `η(z)`, read as a cell of `Z'`,
lies in `Z'_S`. -/
theorem RelComplex.freeAlong_isClosedSet {X : Mod E} (Z : RelComplex E X)
    (σ : GlobularFunctor E E') {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)}
    (hX : IsFreeModel σ uX) {Z' : Mod E'} {η : (modelCat E).Hom Z.model (restrictModel σ Z')}
    (hη : IsFreeModel σ η) {S : Z.pres.Idx → Prop} (hS : Z.pres.IsClosedSet S) :
    (Z.freeAlong σ hX hη).pres.IsClosedSet S ∧
      ∀ {n : Nat} (z : Z.model.val.Cell n), (Z.pres.submodelOn S).mem _ z →
        ((Z.freeAlong σ hX hη).pres.submodelOn S).mem _
          (Presheaf.cellOfRestrict σ Z'.val (η.app _ z)) := by
  -- The second claim is part (b).
  refine ⟨?_, fun z hz => Z.mem_freeAlong_submodelOn σ hX hη S z hz⟩
  -- Step 1: closedness. Let `a ∈ S` with `cell_{σ_!Q}(a) = (m + 1, y)`, and write
  -- `cell_Q(a) = (k, x)`. By part (a), `k = m + 1` and `y` is `η(x)` read in `Z'`.
  intro a ha m y hy
  have hfree := Z.freeAlong_cellOf σ hX hη a
  generalize hp : Z.pres.cellOf a = p at hfree
  obtain ⟨k, x⟩ := p
  have hk : (⟨k, Presheaf.cellOfRestrict σ Z'.val (η.app _ x)⟩ : Σ j : Nat, Z'.val.Cell j)
      = ⟨m + 1, y⟩ := Eq.trans hfree.symm hy
  cases hk
  -- Step 2: since `S` is closed for `Q`, the source and the target of `x` lie in
  -- `Z_{S_{<step(a)}}`; by part (b) for the set `S_{<step(a)}`, their images under `η`, read in
  -- `Z'`, lie in `Z'_{S_{<step(a)}}`. These images are the source and the target of `y`
  -- (lem:presheaf-map-src-tgt, `cellOfRestrict_src`, `cellOfRestrict_tgt`), and the step of `a` is
  -- the same for `σ_!Q` as for `Q`.
  have hxs := hS a ha m x hp
  have hsrc : Presheaf.cellOfRestrict σ Z'.val (η.app _ (Z.model.val.src x))
      = Z'.val.src (Presheaf.cellOfRestrict σ Z'.val (η.app _ x)) :=
    Eq.trans (congrArg (Presheaf.cellOfRestrict σ Z'.val) (Presheaf.map_src η x))
      (cellOfRestrict_src σ Z'.val (η.app _ x))
  have htgt : Presheaf.cellOfRestrict σ Z'.val (η.app _ (Z.model.val.tgt x))
      = Z'.val.tgt (Presheaf.cellOfRestrict σ Z'.val (η.app _ x)) :=
    Eq.trans (congrArg (Presheaf.cellOfRestrict σ Z'.val) (Presheaf.map_tgt η x))
      (cellOfRestrict_tgt σ Z'.val (η.app _ x))
  have h1 := Z.mem_freeAlong_submodelOn σ hX hη (Z.pres.below S a.1) _ hxs.left
  have h2 := Z.mem_freeAlong_submodelOn σ hX hη (Z.pres.below S a.1) _ hxs.right
  rw [hsrc] at h1
  rw [htgt] at h2
  exact ⟨h1, h2⟩

end HomotopyHypothesis.Model
