import HomotopyHypothesis.PresentedComplexes.BaseChange
import HomotopyHypothesis.Globular.Cell

/-!
# Images of morphisms of representables, free models along composites, and retractions

Let `σ : E → E'` be a morphism of globular extensions. For tables `T` and `T'`, this file defines
the image `σ_! u : D^{T'}_{E'} → D^T_{E'}` of a morphism of models `u : D^{T'}_E → D^T_E` of `E`
(blueprint `def:representable-image`): the factorization of `ζ^σ_T ∘ u` through the comparison
morphism `ζ^σ_{T'}`. It proves the values of `σ_! u` at the generating cells and its compatibility
with composites of morphisms of models and of morphisms of globular extensions
(`lem:representable-image`), and with identities (`lem:representable-image-id`). It also proves
that the comparison morphism `ζ^σ_T` carries the comparison of a globular sum with the chosen one
to the comparison of their images (`lem:representable-comparison-image-cell`), that free models
along `σ` and along `τ : E' → E''` compose to free models along `τ ∘ σ` and that the identity of a
model is a free model along the identity (`lem:free-model-compose`), and that restriction along `σ`
undoes restriction along a morphism `ρ` with `ρ ∘ σ = id_E` (`lem:restrict-along-retraction`).
These are the second half of the blueprint section "Representables along a morphism of globular
extensions" (`sec:presentedcomplexes-basechange`); the first half is formalized in
`PresentedComplexes/BaseChange.lean`.

The proofs follow the blueprint. Every equation between morphisms out of a representable over
`E'` is proved by the uniqueness of factorizations through the comparison morphism
(`IsFreeModel.hom_ext`, `lem:free-model-lift` (3)). Restriction along `id_E` is the identity, and
restriction along `τ ∘ σ` is restriction along `τ` followed by restriction along `σ`, by
definition (`rem:restrict-transport-encoding`), so the statements of `repImage_idFunctor`,
`repImage_compFunctor`, `IsFreeModel.comp` and `isFreeModel_id` need no transport. Restriction
along `σ` after `ρ` is restriction along `id_E` only through the hypothesis `ρ ∘ σ = id_E`, so
`restrictModel_retraction` is an equation proved from that hypothesis, and
`retraction_cellToRestrict` carries the transport morphism of this equation
(`rem:restrict-along-retraction`). The lemma `yonedaToRestrict_cell` has no blueprint node: it is
the computation that the blueprint proof of `lem:representable-comparison-image-cell` reads off
`def:yoneda-to-restrict` and `rem:image-cell-encoding`.

The declarations used in later files are `repImage` with `repImage_tableGen`,
`repCompare_sumCompare`, and `restrictModel_retraction` with `retraction_cellToRestrict`.

In Lean, `(modelCat E).Hom X Y` is the set of morphisms of models of `E` from `X` to `Y`, and
`(modelCat E).comp f g` is the composite `f ∘ g`, in which `g` is applied first. The morphism
`GlobularFunctor.comp τ σ` is `τ ∘ σ`.

## Background

The restriction `σ^* Y` of a model `Y` of `E'` along `σ`, a model of `E`, and the restriction
`σ^* u` of a morphism of models are `restrictModel σ Y` and `restrictModelHom σ u`
(`Restriction/Restrict.lean`, `def:restrict-model`). An `n`-cell `y` of `Y` is read as an `n`-cell
of `σ^* Y` by `Presheaf.cellToRestrict σ Y.val y`, and an `n`-cell of `σ^* Y` is read back as an
`n`-cell of `Y` by `Presheaf.cellOfRestrict` (`Globular/RestrictCell.lean`, `def:cell-to-restrict`);
on paper both readings are the identity, and in Lean they are restrictions along transport
morphisms (`rem:cell-to-restrict-encoding`).

A morphism of models `η : X → σ^* Z` exhibits the model `Z` of `E'` as a free model on the model
`X` of `E` along `σ` (`IsFreeModel σ η`, `Restriction/FreeModel.lean`, `def:free-model`) if for
every model `W` of `E'` and every morphism of models `f : X → σ^* W` there is exactly one morphism
of models `u : Z → W` with `σ^* u ∘ η = f`; `IsFreeModel.lift` chooses this `u`
(`def:free-model-lift`). For an object `Z` of `E`, `yonedaToRestrict σ Z` is the comparison
`κ^σ_Z : y(Z) → σ^* y(σ(Z))`, which sends a morphism `f` of `E` with target `Z` to `σ(f)`
(`Restriction/FreeModel.lean`, `def:yoneda-to-restrict`).

The representable of a table `T` over `E` is the model `D^T_E = y(|T|_E)` (`tableRep E T`,
`PresentedComplexes/Representables.lean`, `def:table-representable`), where `|T|_E` is the vertex
of the chosen globular sum `chosenCocone E T` of `T` in `E`; `(tableGen E T).app n e` is the
generating cell in `D^T_E` of an `n`-cell `e` of `[T]`. The comparison morphism
`ζ^σ_T : D^T_E → σ^* D^T_{E'}` (`repCompare σ T`, `PresentedComplexes/BaseChange.lean`,
`def:representable-comparison`) is the morphism of models named by the main disks of `D^T_{E'}`,
read in the restriction. It exhibits `D^T_{E'}` as a free model on `D^T_E` along `σ`
(`isFreeModel_repCompare`, `thm:representable-comparison-free` (b)).

In this chapter a globular sum of `T` in `E` is a colimit cocone `c` under `ι ∘ Δ_T`, written
`c : Cocone (Functor.comp E.incl T.functor)` with `hc : IsColimit c`; its vertex is `c.pt`. For a
second cocone `c'` under the same diagram, `sumCompare hc c'` is the comparison
`ζ_{c,c'} : y(c.pt) → y(c'.pt)` named by the legs of `c'` at the long vertices
(`PresentedComplexes/SumCompare.lean`, `def:globular-sum-comparison`). The image `σ(y)` of an
`n`-cell `y` of `E` at `Z` is the `n`-cell `σ.cell y` of `E'` at `σ(Z)` (`Globular/Cell.lean`,
`def:image-cell`), and the image cocone `σ_* c`, with legs the images of the legs of `c`, is
`σ.mapCocone c`; it is a colimit cocone by `σ.mapCocone_isColimit hc` (`def:image-cocone`,
`lem:image-cocone`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' E'' : GlobularExtension}

/-! ### Images of morphisms of representables -/

/-- The image of a morphism of representables (blueprint `def:representable-image`). For a
morphism of globular extensions `σ : E → E'`, tables `T` and `T'`, and a morphism of models
`u : D^{T'}_E → D^T_E` of `E`, the image `σ_! u : D^{T'}_{E'} → D^T_{E'}` is the factorization of
`ζ^σ_T ∘ u : D^{T'}_E → σ^* D^T_{E'}` through the comparison morphism `ζ^σ_{T'}`, which exhibits
`D^{T'}_{E'}` as a free model on `D^{T'}_E` along `σ` (`thm:representable-comparison-free` (b)).
Its defining equation is `repImage_spec`. -/
noncomputable def repImage (σ : GlobularFunctor E E') {T T' : Table}
    (u : (modelCat E).Hom (tableRep E T') (tableRep E T)) :
    (modelCat E').Hom (tableRep E' T') (tableRep E' T) :=
  (isFreeModel_repCompare σ T').lift (tableRep E' T) ((modelCat E).comp (repCompare σ T) u)

/-- The defining equation of the image of a morphism of representables (blueprint
`def:representable-image`): for a morphism of globular extensions `σ : E → E'`, tables `T` and
`T'`, and a morphism of models `u : D^{T'}_E → D^T_E` of `E`,
`σ^*(σ_! u) ∘ ζ^σ_{T'} = ζ^σ_T ∘ u`. -/
theorem repImage_spec (σ : GlobularFunctor E E') {T T' : Table}
    (u : (modelCat E).Hom (tableRep E T') (tableRep E T)) :
    (modelCat E).comp (restrictModelHom σ (repImage σ u)) (repCompare σ T')
      = (modelCat E).comp (repCompare σ T) u :=
  (isFreeModel_repCompare σ T').lift_unit _ _

/-- Values of the image at generating cells (blueprint `lem:representable-image` (a)). Let
`σ : E → E'` be a morphism of globular extensions, `T` and `T'` tables, and
`u : D^{T'}_E → D^T_E` a morphism of models of `E`. For every `n ≥ 0` and every `n`-cell `e` of
`[T']`, the image `σ_! u` sends the generating cell of `e` in `D^{T'}_{E'}` to
`ζ^σ_T(u(g))`, where `g` is the generating cell of `e` in `D^{T'}_E`; the cell `ζ^σ_T(u(g))` of
`σ^* D^T_{E'}` is read as a cell of `D^T_{E'}` (`Presheaf.cellOfRestrict`). -/
theorem repImage_tableGen (σ : GlobularFunctor E E') {T T' : Table}
    (u : (modelCat E).Hom (tableRep E T') (tableRep E T)) {n : Nat} (e : T'.Cells n) :
    (repImage σ u).app _ ((tableGen E' T').app n e)
      = Presheaf.cellOfRestrict σ (tableRep E' T).val
          ((repCompare σ T).app _ (u.app _ ((tableGen E T').app n e))) := by
  -- The defining equation of `σ_! u`, evaluated at the generating cell `g` of `e` in `D^{T'}_E`.
  have h1 := PresheafHom.congr_app (repImage_spec σ u) _ ((tableGen E T').app n e)
  -- Since `ζ^σ_{T'}(g)` is the generating cell `g'` of `e` in `D^{T'}_{E'}`, read in the
  -- restriction (`thm:representable-comparison-free` (a)), the cell `σ_! u (g')`, read in the
  -- restriction, is `ζ^σ_T(u(g))` (`lem:cell-to-restrict-map` (1)).
  have h2 : Presheaf.cellToRestrict σ (tableRep E' T).val
        ((repImage σ u).app _ ((tableGen E' T').app n e))
      = (repCompare σ T).app _ (u.app _ ((tableGen E T').app n e)) := by
    refine Eq.trans (Presheaf.cellToRestrict_map σ (repImage σ u) _).symm ?_
    refine Eq.trans (congrArg (fun z => (restrictModelHom σ (repImage σ u)).app _ z)
      (repCompare_tableGen σ T' e).symm) ?_
    exact h1
  -- Read both sides back in `D^T_{E'}`; the reverse reading inverts the reading
  -- (`lem:cell-to-restrict-inv`).
  exact Eq.trans (Presheaf.cellOfRestrict_cellToRestrict σ _ _).symm
    (congrArg (Presheaf.cellOfRestrict σ (tableRep E' T).val) h2)

/-- The image of an identity is the identity (blueprint `lem:representable-image-id` (a)): for a
morphism of globular extensions `σ : E → E'` and a table `T`, the image along `σ` of the identity
of `D^T_E` is the identity of `D^T_{E'}`. -/
theorem repImage_id (σ : GlobularFunctor E E') (T : Table) :
    repImage σ ((modelCat E).id (tableRep E T)) = (modelCat E').id (tableRep E' T) :=
  (isFreeModel_repCompare σ T).hom_ext _ _ (repImage_spec σ _)

/-- The image of a composite is the composite of the images (blueprint
`lem:representable-image` (b)). Let `σ : E → E'` be a morphism of globular extensions, `T`, `T'`
and `T''` tables, and `u : D^{T'}_E → D^T_E` and `u' : D^{T''}_E → D^{T'}_E` morphisms of models
of `E`. Then `σ_!(u ∘ u') = σ_! u ∘ σ_! u'`. -/
theorem repImage_comp (σ : GlobularFunctor E E') {T T' T'' : Table}
    (u : (modelCat E).Hom (tableRep E T') (tableRep E T))
    (u' : (modelCat E).Hom (tableRep E T'') (tableRep E T')) :
    repImage σ ((modelCat E).comp u u') = (modelCat E').comp (repImage σ u) (repImage σ u') := by
  -- Both sides are compared after restriction along `σ` and composition with `ζ^σ_{T''}`; the
  -- right side is computed by the defining equation for `u'` and then for `u`.
  refine (isFreeModel_repCompare σ T'').hom_ext _ _ ?_
  refine Eq.trans (repImage_spec σ ((modelCat E).comp u u')) ?_
  show (modelCat E).comp (repCompare σ T) ((modelCat E).comp u u')
    = (modelCat E).comp (restrictModelHom σ (repImage σ u))
        ((modelCat E).comp (restrictModelHom σ (repImage σ u')) (repCompare σ T''))
  rw [repImage_spec σ u']
  show (modelCat E).comp (repCompare σ T) ((modelCat E).comp u u')
    = (modelCat E).comp ((modelCat E).comp (restrictModelHom σ (repImage σ u)) (repCompare σ T'))
        u'
  rw [repImage_spec σ u]
  rfl

/-- The image along the identity (blueprint `lem:representable-image-id` (b)): for a globular
extension `E`, tables `T` and `T'`, and a morphism of models `u : D^{T'}_E → D^T_E` of `E`,
`(id_E)_! u = u`. -/
theorem repImage_idFunctor {T T' : Table} (u : (modelCat E).Hom (tableRep E T') (tableRep E T)) :
    repImage (GlobularFunctor.id E) u = u := by
  -- The comparison morphisms along `id_E` are identities
  -- (`lem:representable-comparison-compose` (a)).
  refine (isFreeModel_repCompare (GlobularFunctor.id E) T').hom_ext _ _ ?_
  refine Eq.trans (repImage_spec (GlobularFunctor.id E) u) ?_
  rw [repCompare_id, repCompare_id]
  rfl

/-- Images along a composite (blueprint `lem:representable-image` (c)). Let `σ : E → E'` and
`τ : E' → E''` be morphisms of globular extensions, `T` and `T'` tables, and
`u : D^{T'}_E → D^T_E` a morphism of models of `E`. Then `(τ ∘ σ)_! u = τ_!(σ_! u)`. -/
theorem repImage_compFunctor (σ : GlobularFunctor E E') (τ : GlobularFunctor E' E'')
    {T T' : Table} (u : (modelCat E).Hom (tableRep E T') (tableRep E T)) :
    repImage (GlobularFunctor.comp τ σ) u = repImage τ (repImage σ u) := by
  -- Write `c^{τ∘σ}` as `σ^*(c^τ) ∘ c^σ` (`lem:representable-comparison-compose` (b)), then use
  -- the defining equation of the image along `τ` and then that of the image along `σ`.
  refine (isFreeModel_repCompare (GlobularFunctor.comp τ σ) T').hom_ext _ _ ?_
  refine Eq.trans (repImage_spec (GlobularFunctor.comp τ σ) u) ?_
  rw [repCompare_comp σ τ T, repCompare_comp σ τ T']
  show (modelCat E).comp (restrictModelHom σ (repCompare τ T)) ((modelCat E).comp (repCompare σ T) u)
    = (modelCat E).comp (restrictModelHom σ ((modelCat E').comp
        (restrictModelHom τ (repImage τ (repImage σ u))) (repCompare τ T'))) (repCompare σ T')
  rw [repImage_spec τ (repImage σ u)]
  show (modelCat E).comp (restrictModelHom σ (repCompare τ T)) ((modelCat E).comp (repCompare σ T) u)
    = (modelCat E).comp (restrictModelHom σ (repCompare τ T))
        ((modelCat E).comp (restrictModelHom σ (repImage σ u)) (repCompare σ T'))
  rw [repImage_spec σ u]

/-- For a morphism of globular extensions `σ : E → E'`, an object `Z` of `E` and an `n`-cell `f`
of `E` at `Z`, the comparison `κ^σ_Z : y(Z) → σ^* y(σ(Z))` sends `f` to the image cell `σ(f)`,
read in the restriction. Auxiliary for `repCompare_sumCompare`; on paper this is the definition of
`κ^σ_Z` (`def:yoneda-to-restrict`), and in Lean the transport morphism inside the image cell
(`rem:image-cell-encoding`) cancels against the one inside the reading. -/
theorem yonedaToRestrict_cell (σ : GlobularFunctor E E') {Z : E.cat.Obj} {n : Nat}
    (f : E.Cell n Z) :
    (yonedaToRestrict σ Z).app _ f
      = Presheaf.cellToRestrict σ (yonedaModel E' (σ.obj Z)).val (σ.cell f) := by
  show σ.functor.map f
    = E'.cat.comp (E'.cat.comp (σ.functor.map f) (eqToHom (σ.obj_incl n).symm))
        (eqToHom (σ.obj_incl n))
  refine Eq.symm (Eq.trans (E'.cat.assoc _ _ _) ?_)
  refine Eq.trans (congrArg (fun t => E'.cat.comp (σ.functor.map f) t)
    (eqToHom_symm_comp (σ.obj_incl n))) ?_
  exact E'.cat.comp_id _

/-- Comparison morphisms and images of cells (blueprint `lem:representable-comparison-image-cell`).
Let `σ : E → E'` be a morphism of globular extensions, `T` a table, `c` a globular sum of `T` in
`E` with vertex `Z`, `n ≥ 0`, and `y` an `n`-cell of `E` at `Z`. Write `c̄` and `c̄'` for the chosen
globular sums of `T` in `E` and in `E'`. Then
`ζ^σ_T(ζ_{c,c̄}(y)) = ζ_{σ_* c, c̄'}(σ(y))`, in which the right side, an `n`-cell of `D^T_{E'}`, is
read as an `n`-cell of `σ^* D^T_{E'}`. -/
theorem repCompare_sumCompare (σ : GlobularFunctor E E') {T : Table}
    {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c) {n : Nat}
    (y : E.Cell n c.pt) :
    (repCompare σ T).app _ ((sumCompare hc (chosenCocone E T)).app _ y)
      = Presheaf.cellToRestrict σ (tableRep E' T).val
          ((sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' T)).app _ (σ.cell y)) := by
  -- The proof compares the morphisms of models `L = ζ^σ_T ∘ ζ_{c,c̄}` and
  -- `R = σ^*(ζ_{σ_* c, c̄'}) ∘ κ^σ_Z` from `y(Z)` to `σ^* D^T_{E'}`.
  -- Step 1: the value of `R` at an `m`-cell `x` of `E` at `Z` is `ζ_{σ_* c, c̄'}(σ(x))`, read in
  -- the restriction (`yonedaToRestrict_cell`, `lem:cell-to-restrict-map` (1)).
  have hR : ∀ {m : Nat} (x : E.Cell m c.pt),
      ((modelCat E).comp (restrictModelHom σ (sumCompare (σ.mapCocone_isColimit hc)
          (chosenCocone E' T))) (yonedaToRestrict σ c.pt)).app _ x
        = Presheaf.cellToRestrict σ (tableRep E' T).val
            ((sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' T)).app _ (σ.cell x)) := by
    intro m x
    show (restrictModelHom σ (sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' T))).app _
        ((yonedaToRestrict σ c.pt).app _ x) = _
    rw [yonedaToRestrict_cell σ x]
    exact Presheaf.cellToRestrict_map σ
      (sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' T)) (σ.cell x)
  -- Step 2: `L` and `R` agree at the legs `c_{L_i}`, where both take the value `c̄'_{L_i}`, read in
  -- the restriction (`lem:globular-sum-comparison-desc` (a), `def:representable-comparison`,
  -- `def:image-cocone`); so `L = R` because `c` is a colimit cocone
  -- (`thm:table-representable-families` (c)).
  have hLR : (modelCat E).comp (repCompare σ T) (sumCompare hc (chosenCocone E T))
      = (modelCat E).comp (restrictModelHom σ (sumCompare (σ.mapCocone_isColimit hc)
          (chosenCocone E' T))) (yonedaToRestrict σ c.pt) := by
    refine hom_ext_legs hc _ _ (fun i => ?_)
    refine Eq.trans ?_ (hR (c.leg (Sum.inl i))).symm
    show (repCompare σ T).app _ ((sumCompare hc (chosenCocone E T)).app _ (c.leg (Sum.inl i)))
      = Presheaf.cellToRestrict σ (tableRep E' T).val
          ((sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' T)).app _
            ((σ.mapCocone c).leg (Sum.inl i)))
    rw [sumCompare_leg hc (chosenCocone E T) i]
    refine Eq.trans (repCompare_disk σ T i) ?_
    exact congrArg (Presheaf.cellToRestrict σ (tableRep E' T).val)
      (sumCompare_leg (σ.mapCocone_isColimit hc) (chosenCocone E' T) i).symm
  -- Step 3: the claim is the value of `L = R` at `y`.
  exact Eq.trans (PresheafHom.congr_app hLR _ y) (hR y)

/-! ### Free models along composites -/

/-- Free models along a composite (blueprint `lem:free-model-compose` (a)). Let `σ : E → E'` and
`τ : E' → E''` be morphisms of globular extensions, `X` a model of `E`, `Z'` a model of `E'` and
`Z''` a model of `E''`. Let `η : X → σ^* Z'` be a morphism of models that exhibits `Z'` as a free
model of `E'` on `X` along `σ`, and `η' : Z' → τ^* Z''` a morphism of models that exhibits `Z''`
as a free model of `E''` on `Z'` along `τ`. Then the composite
`σ^* η' ∘ η : X → σ^*(τ^* Z'') = (τ ∘ σ)^* Z''` exhibits `Z''` as a free model of `E''` on `X`
along `τ ∘ σ`. -/
theorem IsFreeModel.comp {σ : GlobularFunctor E E'} {τ : GlobularFunctor E' E''} {X : Mod E}
    {Z' : Mod E'} {Z'' : Mod E''} {η : (modelCat E).Hom X (restrictModel σ Z')}
    {η' : (modelCat E').Hom Z' (restrictModel τ Z'')} (h : IsFreeModel σ η)
    (h' : IsFreeModel τ η') :
    IsFreeModel (GlobularFunctor.comp τ σ) ((modelCat E).comp (restrictModelHom σ η') η) := by
  intro W f
  -- Existence: factor `f` through `η`, then the factorization through `η'`.
  refine ⟨h'.lift W (h.lift (restrictModel τ W) f), ?_, fun u hu => ?_⟩
  · refine Eq.trans ?_ (h.lift_unit (restrictModel τ W) f)
    exact congrArg (fun t => (modelCat E).comp (restrictModelHom σ t) η)
      (h'.lift_unit W (h.lift (restrictModel τ W) f))
  -- Uniqueness: `τ^* u ∘ η'` is the factorization of `f` through `η`, and then `u` is the
  -- factorization of that morphism through `η'`.
  · have hg : (modelCat E').comp (restrictModelHom τ u) η' = h.lift (restrictModel τ W) f :=
      h.lift_unique (restrictModel τ W) f _ hu
    exact h'.lift_unique W _ u hg

variable (E) in
/-- Free models along the identity (blueprint `lem:free-model-compose` (b)): for a globular
extension `E` and a model `X` of `E`, the identity of `X` exhibits `X` as a free model of `E` on
`X` along the identity `id_E`. -/
theorem isFreeModel_id (X : Mod E) :
    IsFreeModel (GlobularFunctor.id E) ((modelCat E).id X) :=
  fun _ f => ⟨f, rfl, fun _ hu' => hu'⟩

/-! ### Restriction along a retraction -/

/-- Restriction along a retraction (blueprint `lem:restrict-along-retraction`, first part): for
morphisms of globular extensions `σ : E → E'` and `ρ : E' → E` with `ρ ∘ σ = id_E`, and a model `Y`
of `E`, `σ^*(ρ^* Y) = Y`. -/
theorem restrictModel_retraction {σ : GlobularFunctor E E'} {ρ : GlobularFunctor E' E}
    (h : GlobularFunctor.comp ρ σ = GlobularFunctor.id E) (Y : Mod E) :
    restrictModel σ (restrictModel ρ Y) = Y :=
  Eq.trans (restrictModel_comp ρ σ Y).symm
    (Eq.trans (congrArg (fun H => restrictModel H Y) h) (restrictModel_id Y))

/-- Restriction along a retraction, on cells (blueprint `lem:restrict-along-retraction`, second
part). Let `σ : E → E'` and `ρ : E' → E` be morphisms of globular extensions with
`ρ ∘ σ = id_E`, `Y` a model of `E`, `n ≥ 0` and `y` an `n`-cell of `Y`. Then `y`, read as a cell
of `ρ^* Y` and then as a cell of `σ^*(ρ^* Y)`, is carried to `y` by the equation
`σ^*(ρ^* Y) = Y` of `restrictModel_retraction`. In Lean the equation acts through its transport
morphism `eqToHom` in the category of models of `E` (`rem:restrict-along-retraction`). -/
theorem retraction_cellToRestrict {σ : GlobularFunctor E E'} {ρ : GlobularFunctor E' E}
    (h : GlobularFunctor.comp ρ σ = GlobularFunctor.id E) (Y : Mod E) {n : Nat}
    (y : Y.val.Cell n) :
    (eqToHom (C := modelCat E) (restrictModel_retraction h Y)).app _
        (Presheaf.cellToRestrict σ (restrictModel ρ Y).val (Presheaf.cellToRestrict ρ Y.val y))
      = y := by
  -- For a morphism `G : E → E` equal to `id_E`, substituting the equation makes the transport
  -- morphism the identity, and reading along `id_E` is the identity
  -- (`lem:cell-to-restrict-comp` (1)).
  have key : ∀ (G : GlobularFunctor E E) (hG : G = GlobularFunctor.id E),
      (eqToHom (C := modelCat E) (congrArg (fun H => restrictModel H Y) hG)).app _
        (Presheaf.cellToRestrict G Y.val y) = y := by
    intro G hG
    subst hG
    exact Presheaf.cellToRestrict_id E Y.val y
  -- Reading along `ρ` and then along `σ` is reading along `ρ ∘ σ`
  -- (`lem:cell-to-restrict-comp` (2)).
  refine Eq.trans ?_ (key (GlobularFunctor.comp ρ σ) h)
  exact congrArg (fun z => (eqToHom (C := modelCat E) (restrictModel_retraction h Y)).app _ z)
    (Presheaf.cellToRestrict_comp ρ σ Y.val y).symm

end HomotopyHypothesis.Model
