import HomotopyHypothesis.RelativeCylinder.BaseChange

/-!
# The relative cylinder over the target is free on the relative cylinder over the source

Let `σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E` and `O'`
composition operations on `E'` with `σ_♯O = O'`, and let `S` be a marking of a table `T`. Write
`J^E_S` and `J^{E'}_S` for the chosen relative cylinders of `S` over `(E, O)` and over `(E', O')`,
and `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` for the comparison of relative cylinders along `σ`. This file
proves that `ζ̄^σ_S` exhibits `J^{E'}_S` as a free model of `E'` on `J^E_S` along `σ`
(`isFreeModel_relCylCompare`, blueprint `thm:relative-cylinder-free`), that the comparison along
an identity morphism is the identity (`relCylCompare_id`), and that the comparison along a
composite `τ ∘ σ` is `σ^*(ζ̄^τ_S) ∘ ζ̄^σ_S` (`relCylCompare_comp`); the last two are parts (a) and
(b) of `lem:relative-cylinder-comparison-compose`. The file has no other declarations.
They close the section "Relative cylinders along a morphism of globular extensions"
(`sec:relcylinders-basechange`), whose first part is `BaseChange.lean`.

The proofs follow the blueprint. Each one shows that two morphisms of models out of `J^E_S` are
equal by comparing them after composition with the bottom `β` and the top `θ` of the datum
`(β, θ, μ)` of `J^E_S`, and at its middle cells `μ_v` (`RelCylinder.hom_ext`, blueprint
`lem:marking-relative-cylinder`). As the blueprint records in `rem:relative-cylinder-free-proof`,
the freeness is proved without a presentation of the free model: composition with `ζ̄^σ_S` is a
bijection onto the morphisms `J^E_S → σ^*W` by the universal property of relative cylinders and
the correspondence between cylinder data for `S` in a model `W` of `E'` and in its restriction
`σ^*W` (`lem:marking-datum-restrict`), and it holds for arbitrary composition operations `O` on
`E`. As recorded in `rem:relative-cylinder-comparison-ops`, the operations `O'` are given and the
equation `σ_♯O = O'` is a hypothesis of every statement.

## Background

In Lean, `(modelCat E).Hom X Y` is the type of morphisms of models `X → Y`,
`(modelCat E).comp g f` is the composite `g ∘ f`, and `(modelCat E).id X` is the identity of `X`.
The identity morphism of `E` is `GlobularFunctor.id E`, and `GlobularFunctor.comp τ σ` is the
composite `τ ∘ σ` (in `Globular/Extension.lean`, blueprint `def:ext-cat`).

The restriction `σ^*Y` of a model `Y` of `E'` along `σ` is `restrictModel σ Y`, and the
restriction `σ^*u` of a morphism of models `u` is `restrictModelHom σ u` (in
`Restriction/Restrict.lean`, blueprint `def:restrict-model`). The restriction along the identity
is `Y` itself, and the restriction along `τ ∘ σ` is `σ^*(τ^*Y)`, both by definition (blueprint
`rem:restrict-transport-encoding`); this is why the two sides of `relCylCompare_id` and of
`relCylCompare_comp` have the same type. For a morphism of models `η : X → σ^*Z` from a model of
`E` to the restriction of a model of `E'`, `IsFreeModel σ η` (in `Restriction/FreeModel.lean`,
blueprint `def:free-model`) says that for every model `W` of `E'` and every morphism of models
`f : X → σ^*W` there is exactly one morphism of models `u : Z → W` with `σ^*u ∘ η = f`.

The image `σ_♯O` of composition operations `O` on `E` is the composition operations
`O.image σ` on `E'` (in `AraCoherator/Images.lean`, blueprint `def:ops-image`), and
`O.image_comp σ τ` is the equation `(τ ∘ σ)_♯O = τ_♯(σ_♯O)` (blueprint `lem:ops-image-functorial`
(b)).

The chosen relative cylinder `J_S` of `S` over `(E, O)` is `relCyl O S` (in
`MarkingCylinderExists.lean`, blueprint `def:chosen-relative-cylinder`), a relative cylinder of
`S` in the sense of `RelCylinder` (in `MarkingCylinder.lean`, blueprint
`def:marking-relative-cylinder`); its model is `(relCyl O S).cx.model` and its datum
`(β, θ, μ)` is `(relCyl O S).datum`. The comparison `ζ̄^σ_S` is `relCylCompare O σ hO S` (in
`BaseChange.lean`, blueprint `def:relative-cylinder-comparison`), for a proof `hO` of
`σ_♯O = O'`. It is the morphism of models of `E` that carries `(β, θ, μ)` to the restriction
along `σ` of the datum `(β', θ', μ')` of `J^{E'}_S`:
`ζ̄^σ_S ∘ β = σ^*β' ∘ ζ^σ_T`, `ζ̄^σ_S ∘ θ = σ^*θ' ∘ ζ^σ_T`, and `ζ̄^σ_S(μ_v) = μ'_v` read as a
cell of `σ^*J^{E'}_S`, for every mark `v` of `S`. Here `ζ^σ_T : D^T_E → σ^*D^T_{E'}` is the
comparison of representables (`repCompare σ T`, in `PresentedComplexes/BaseChange.lean`, blueprint
`def:representable-comparison`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' E'' : GlobularExtension} {T : Table}

/-- **The relative cylinder over the target is free on the relative cylinder over the source**
(blueprint `thm:relative-cylinder-free`). Let `σ : E → E'` be a morphism of globular extensions,
`O` composition operations on `E` and `O'` composition operations on `E'` with `σ_♯O = O'`, and
`S` a marking of a table `T`. Then the comparison `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` exhibits the
relative cylinder `J^{E'}_S` of `S` over `(E', O')` as a free model of `E'` on the relative
cylinder `J^E_S` of `S` over `(E, O)` along `σ`: for every model `W` of `E'` and every morphism of
models `f : J^E_S → σ^*W` there is exactly one morphism of models `u : J^{E'}_S → W` with
`σ^*u ∘ ζ̄^σ_S = f`. -/
theorem isFreeModel_relCylCompare (O : CompositionOps E) (σ : GlobularFunctor E E')
    {O' : CompositionOps E'} (hO : O.image σ = O') (S : T.Marking) :
    IsFreeModel σ (relCylCompare O σ hO S) := by
  intro Wm f
  -- The image `d = f_*(β, θ, μ)` is a cylinder datum for `S` in `σ^*W`; `d.extend σ hO` is the
  -- cylinder datum for `S` in `W` whose restriction is `d` (lem:marking-datum-restrict), and `u` is
  -- its lift out of `J^{E'}_S`.
  have hc := relCylCompare_carries O σ hO S
  let d : MarkingCylDatum O S (restrictModel σ Wm) := (relCyl O S).datum.map f
  let u : (modelCat E').Hom (relCyl O' S).cx.model Wm := (relCyl O' S).lift (d.extend σ hO)
  have hu := (relCyl O' S).lift_carries (d.extend σ hO)
  have hre := MarkingCylDatum.restrict_extend σ hO d
  refine ⟨u, ?_, ?_⟩
  -- Step 1 of the blueprint proof, existence: `σ^*u ∘ ζ̄^σ_S` and `f` agree after `β`, after `θ`
  -- and at the middle cells `μ_v`. The bottom and the top use that restricting the extended datum
  -- gives back `d`; the middle cells use that a cell read in `W` and read back is itself.
  · refine (relCyl O S).hom_ext ?_ ?_ ?_
    · refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ u)) hc.1) ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp (restrictModelHom σ t) (repCompare σ T))
        hu.1) ?_
      exact congrArg MarkingCylDatum.bot hre
    · refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ u)) hc.2.1) ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp (restrictModelHom σ t) (repCompare σ T))
        hu.2.1) ?_
      exact congrArg MarkingCylDatum.top hre
    · intro k v hv
      refine Eq.trans (congrArg ((restrictModelHom σ u).app _) (hc.2.2 v hv)) ?_
      refine Eq.trans (Presheaf.cellToRestrict_map σ u _) ?_
      refine Eq.trans (congrArg (Presheaf.cellToRestrict σ Wm.val) (hu.2.2 v hv)) ?_
      exact Presheaf.cellToRestrict_cellOfRestrict σ Wm.val _
  -- Step 2, uniqueness: a morphism `u'` with `σ^*u' ∘ ζ̄^σ_S = f` carries `(β', θ', μ')` to the
  -- extended datum, so it is the lift `u`. Its bottom and top are factorizations through `ζ^σ_T`
  -- (thm:representable-comparison-free); its middle cells are determined because reading cells
  -- of `W` in `σ^*W` is injective.
  · intro u' hu'
    refine (relCyl O' S).lift_unique _ u' ⟨?_, ?_, ?_⟩
    · refine (isFreeModel_repCompare σ T).lift_unique Wm _ _ ?_
      refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ u')) hc.1).symm ?_
      exact congrArg (fun t => (modelCat E).comp t (relCyl O S).datum.bot) hu'
    · refine (isFreeModel_repCompare σ T).lift_unique Wm _ _ ?_
      refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ u')) hc.2.1).symm ?_
      exact congrArg (fun t => (modelCat E).comp t (relCyl O S).datum.top) hu'
    · intro k v hv
      refine Presheaf.cellToRestrict_injective σ Wm.val ?_
      refine Eq.trans (Presheaf.cellToRestrict_map σ u' _).symm ?_
      refine Eq.trans (congrArg ((restrictModelHom σ u').app _) (hc.2.2 v hv)).symm ?_
      refine Eq.trans (PresheafHom.congr_app hu' _ _) ?_
      exact (Presheaf.cellToRestrict_cellOfRestrict σ Wm.val _).symm

/-- **Comparisons along identities** (blueprint `lem:relative-cylinder-comparison-compose` (a)).
Let `O` be composition operations on a globular extension `E` with `id_♯O = O`, and `S` a marking
of a table `T`. Then the comparison `ζ̄^{id}_S` along the identity morphism of `E`, formed with `O`
on both sides, is the identity of the relative cylinder `J_S` of `S` over `(E, O)`. The equation
`id_♯O = O` always holds (`CompositionOps.image_id`, blueprint `lem:ops-image-functorial` (a)); it
is a hypothesis because the comparison is formed from a proof of it. -/
theorem relCylCompare_id (O : CompositionOps E) (hO : O.image (GlobularFunctor.id E) = O)
    (S : T.Marking) :
    relCylCompare O (GlobularFunctor.id E) hO S = (modelCat E).id (relCyl O S).cx.model := by
  have hc := relCylCompare_carries O (GlobularFunctor.id E) hO S
  -- Bottom and top: `ζ^{id}_T` is the identity (lem:representable-comparison-compose (a)). Middle
  -- cells: reading a cell along the identity leaves it unchanged (lem:cell-to-restrict-comp (1)).
  refine (relCyl O S).hom_ext ?_ ?_ ?_
  · refine Eq.trans hc.1 ?_
    show (modelCat E).comp (relCyl O S).datum.bot (repCompare (GlobularFunctor.id E) T)
      = (relCyl O S).datum.bot
    rw [repCompare_id]
    rfl
  · refine Eq.trans hc.2.1 ?_
    show (modelCat E).comp (relCyl O S).datum.top (repCompare (GlobularFunctor.id E) T)
      = (relCyl O S).datum.top
    rw [repCompare_id]
    rfl
  · intro k v hv
    exact Eq.trans (hc.2.2 v hv) (Presheaf.cellToRestrict_id E _ _)

/-- **Comparisons along composites** (blueprint `lem:relative-cylinder-comparison-compose` (b)).
Let `σ : E → E'` and `τ : E' → E''` be morphisms of globular extensions, and `O`, `O'` and `O''`
composition operations on `E`, `E'` and `E''` with `σ_♯O = O'` and `τ_♯O' = O''`. Let `S` be a
marking of a table `T`. Then
`ζ̄^{τ∘σ}_S = σ^*(ζ̄^τ_S) ∘ ζ̄^σ_S`
as morphisms of models from `J^E_S` to `(τ ∘ σ)^*J^{E''}_S = σ^*(τ^*J^{E''}_S)`. The comparison
along `τ ∘ σ` is formed from the proof of `(τ ∘ σ)_♯O = O''` obtained from the two hypotheses and
`(τ ∘ σ)_♯O = τ_♯(σ_♯O)` (`CompositionOps.image_comp`); since equal propositions have equal
proofs in Lean, every proof of that equation gives the same comparison. -/
theorem relCylCompare_comp (O : CompositionOps E) (σ : GlobularFunctor E E')
    (τ : GlobularFunctor E' E'') {O' : CompositionOps E'} {O'' : CompositionOps E''}
    (h₁ : O.image σ = O') (h₂ : O'.image τ = O'') (S : T.Marking) :
    relCylCompare O (GlobularFunctor.comp τ σ)
        (Eq.trans (O.image_comp σ τ) (Eq.trans (congrArg (fun P => P.image τ) h₁) h₂)) S
      = (modelCat E).comp (restrictModelHom σ (relCylCompare O' τ h₂ S))
          (relCylCompare O σ h₁ S) := by
  have hc := relCylCompare_carries O (GlobularFunctor.comp τ σ)
    (Eq.trans (O.image_comp σ τ) (Eq.trans (congrArg (fun P => P.image τ) h₁) h₂)) S
  have hc₁ := relCylCompare_carries O σ h₁ S
  have hc₂ := relCylCompare_carries O' τ h₂ S
  -- Bottom and top: `ζ^{τ∘σ}_T = σ^*(ζ^τ_T) ∘ ζ^σ_T` (lem:representable-comparison-compose (b))
  -- and the equations of the comparisons along `τ` and along `σ`. Middle cells: reading along
  -- `τ ∘ σ` is reading along `τ` and then along `σ` (lem:cell-to-restrict-comp (2)), and `σ^*`
  -- of a morphism commutes with reading along `σ` (lem:cell-to-restrict-map).
  refine (relCyl O S).hom_ext ?_ ?_ ?_
  · refine Eq.trans hc.1 ?_
    refine Eq.trans ?_ (congrArg ((modelCat E).comp (restrictModelHom σ (relCylCompare O' τ h₂ S)))
      hc₁.1).symm
    show (modelCat E).comp (restrictModelHom (GlobularFunctor.comp τ σ) (relCyl O'' S).datum.bot)
        (repCompare (GlobularFunctor.comp τ σ) T)
      = (modelCat E).comp (restrictModelHom σ ((modelCat E').comp
          (relCylCompare O' τ h₂ S) (relCyl O' S).datum.bot))
          (repCompare σ T)
    rw [hc₂.1, repCompare_comp]
    rfl
  · refine Eq.trans hc.2.1 ?_
    refine Eq.trans ?_ (congrArg ((modelCat E).comp (restrictModelHom σ (relCylCompare O' τ h₂ S)))
      hc₁.2.1).symm
    show (modelCat E).comp (restrictModelHom (GlobularFunctor.comp τ σ) (relCyl O'' S).datum.top)
        (repCompare (GlobularFunctor.comp τ σ) T)
      = (modelCat E).comp (restrictModelHom σ ((modelCat E').comp
          (relCylCompare O' τ h₂ S) (relCyl O' S).datum.top))
          (repCompare σ T)
    rw [hc₂.2.1, repCompare_comp]
    rfl
  · intro k v hv
    refine Eq.trans (hc.2.2 v hv) ?_
    refine Eq.trans (Presheaf.cellToRestrict_comp τ σ _ _) ?_
    refine Eq.trans ?_ (congrArg ((restrictModelHom σ (relCylCompare O' τ h₂ S)).app _)
      (hc₁.2.2 v hv)).symm
    refine Eq.trans ?_ (Presheaf.cellToRestrict_map σ (relCylCompare O' τ h₂ S) _).symm
    exact congrArg (Presheaf.cellToRestrict σ _) (hc₂.2.2 v hv).symm

end HomotopyHypothesis.Model
