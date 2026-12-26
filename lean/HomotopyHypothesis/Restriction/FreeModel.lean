import HomotopyHypothesis.Prerequisites.Lan
import HomotopyHypothesis.Restriction.Restrict
import HomotopyHypothesis.Models.Reflect

/-!
# Free models along a morphism of globular extensions

This file formalizes the blueprint section "Free models" (`sec:models-free`,
chapter/restriction/free.tex) of the chapter "Restriction and free models", up to
`rem:free-model-presheaf`: `def:free-model`, `def:free-model-lift`, `lem:free-model-lift`,
`lem:free-model-unique`, `def:free-model-construction`, `thm:free-model-exists`,
`def:yoneda-to-restrict` and `lem:yoneda-free-model`. The existence form `exists_freeModel` of
`thm:free-model-exists` is in Restriction/Main.lean, citing `isFreeModel_freeModelUnit` from
here.

Let `F : C → D` be a morphism of globular extensions and `X` a model of `C`. A morphism of
models `η : X → F^*Z`, for a model `Z` of `D`, exhibits `Z` as a free model of `D` on `X`
along `F` (`IsFreeModel F η`) when every morphism of models `f : X → F^*W`, for `W` a model
of `D`, is `F^*(u) ∘ η` for exactly one morphism of models `u : Z → W`. Two free models on
the same model are isomorphic by exactly one isomorphism under it
(`IsFreeModel.exists_iso`).

Free models exist along every morphism (`isFreeModel_freeModelUnit`): the free model is the
reflection into models of the left Kan extension `Lan_F X` (Prerequisites/Lan.lean), and
its unit is `F^*(r) ∘ η_X`, for `η_X` the unit of the Kan extension and `r` the unit of the
reflection. Maps out of the reflection to a model `W` are the maps of presheaves
`Lan_F X → W` (`isReflection_reflectUnit`), which are the maps `X → F^*W`
(`lanUnit_universal`).

At a representable the free model is a representable (`isFreeModel_yonedaToRestrict`):
`y_C(c) → F^* y_D(F c)`, `f ↦ F(f)`, is a free model of `D` on `y_C(c)` along `F`, because
`u ↦ F^*(u) ∘ η` is the composite of the two Yoneda bijections
`Hom(y_D(F c), W) ≅ W(F c) ≅ Hom(y_C(c), F^*W)`.

The section continues in Restriction/FreeFunctor.lean: the free models form a
functor `F_! : Mod(C) → Mod(D)` (`def:free-model-functor`), left adjoint to restriction of
models (`def:free-model-adjunction`; the theorem `thm:free-model-adjunction` is in
Restriction/Main.lean), and the unit of the adjunction has the units of the free models as its
components (`lem:free-model-adjunction-unit`). The construction uses only the underlying
presheaf of `X`; the notion is stated for models, the case that is used
(`rem:free-model-presheaf`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension}

/-- **Free model along a morphism** (blueprint `def:free-model`). A morphism of models
`η : X → F^*Z` exhibits the model `Z` of `D` as a free model of `D` on the model `X` of `C`
along `F` when for every model `W` of `D` and every morphism of models `f : X → F^*W` there is
exactly one morphism of models `u : Z → W` with `F^*(u) ∘ η = f`. -/
def IsFreeModel (F : GlobularFunctor C D) {X : Mod C} {Z : Mod D}
    (η : (modelCat C).Hom X (restrictModel F Z)) : Prop :=
  ∀ (W : Mod D) (f : (modelCat C).Hom X (restrictModel F W)),
    ∃ u : (modelCat D).Hom Z W, (modelCat C).comp (restrictModelHom F u) η = f ∧
      ∀ u' : (modelCat D).Hom Z W, (modelCat C).comp (restrictModelHom F u') η = f → u' = u

/-- The defining equivalence of `IsFreeModel` (no blueprint node of its own). -/
theorem isFreeModel_def (F : GlobularFunctor C D) {X : Mod C} {Z : Mod D}
    (η : (modelCat C).Hom X (restrictModel F Z)) :
    IsFreeModel F η ↔ ∀ (W : Mod D) (f : (modelCat C).Hom X (restrictModel F W)),
      ∃ u : (modelCat D).Hom Z W, (modelCat C).comp (restrictModelHom F u) η = f ∧
        ∀ u' : (modelCat D).Hom Z W, (modelCat C).comp (restrictModelHom F u') η = f → u' = u :=
  Iff.rfl

/-- **Factorization through a free model** (blueprint `def:free-model-lift`). For a free model
`η : X → F^*Z` and a morphism of models `f : X → F^*W`, the morphism of models `u : Z → W` with
`F^*(u) ∘ η = f` that the definition of a free model provides, chosen once. -/
noncomputable def IsFreeModel.lift {F : GlobularFunctor C D} {X : Mod C} {Z : Mod D}
    {η : (modelCat C).Hom X (restrictModel F Z)} (h : IsFreeModel F η) (W : Mod D)
    (f : (modelCat C).Hom X (restrictModel F W)) : (modelCat D).Hom Z W :=
  (h W f).choose

/-- **The factorization through a free model**, existence part (blueprint
`lem:free-model-lift`). The factorization composed with the unit is `f`:
`F^*(lift f) ∘ η = f`. -/
theorem IsFreeModel.lift_unit {F : GlobularFunctor C D} {X : Mod C} {Z : Mod D}
    {η : (modelCat C).Hom X (restrictModel F Z)} (h : IsFreeModel F η) (W : Mod D)
    (f : (modelCat C).Hom X (restrictModel F W)) :
    (modelCat C).comp (restrictModelHom F (h.lift W f)) η = f :=
  (h W f).choose_spec.left

/-- **The factorization through a free model**, uniqueness part (blueprint
`lem:free-model-lift`). Every morphism of models `u : Z → W` with `F^*(u) ∘ η = f` is
`lift f`. -/
theorem IsFreeModel.lift_unique {F : GlobularFunctor C D} {X : Mod C} {Z : Mod D}
    {η : (modelCat C).Hom X (restrictModel F Z)} (h : IsFreeModel F η) (W : Mod D)
    (f : (modelCat C).Hom X (restrictModel F W)) (u : (modelCat D).Hom Z W)
    (hu : (modelCat C).comp (restrictModelHom F u) η = f) : u = h.lift W f :=
  (h W f).choose_spec.right u hu

/-- **The factorization through a free model**, determination of morphisms (blueprint
`lem:free-model-lift`). Two morphisms of models `u₁, u₂ : Z → W` with
`F^*(u₁) ∘ η = F^*(u₂) ∘ η` are equal: both are the factorization of their common composite. -/
theorem IsFreeModel.hom_ext {F : GlobularFunctor C D} {X : Mod C} {Z : Mod D}
    {η : (modelCat C).Hom X (restrictModel F Z)} (h : IsFreeModel F η) {W : Mod D}
    (u₁ u₂ : (modelCat D).Hom Z W)
    (h12 : (modelCat C).comp (restrictModelHom F u₁) η
      = (modelCat C).comp (restrictModelHom F u₂) η) : u₁ = u₂ :=
  Eq.trans (h.lift_unique W _ u₁ rfl) (h.lift_unique W _ u₂ h12.symm).symm

/-- **Free models are unique** (blueprint `lem:free-model-unique`). If `η₁ : X → F^*Z₁` and
`η₂ : X → F^*Z₂` both exhibit free models of `D` on `X` along `F`, there is exactly one
isomorphism of models `e : Z₁ ≅ Z₂` with `F^*(e) ∘ η₁ = η₂`. The comparison morphisms in the
two directions are the two factorizations, and their composites are identities by
`IsFreeModel.hom_ext`. -/
theorem IsFreeModel.exists_iso {F : GlobularFunctor C D} {X : Mod C} {Z₁ Z₂ : Mod D}
    {η₁ : (modelCat C).Hom X (restrictModel F Z₁)}
    {η₂ : (modelCat C).Hom X (restrictModel F Z₂)}
    (h₁ : IsFreeModel F η₁) (h₂ : IsFreeModel F η₂) :
    ∃ e : Iso (C := modelCat D) Z₁ Z₂,
      (modelCat C).comp (restrictModelHom F e.hom) η₁ = η₂ ∧
        ∀ e' : Iso (C := modelCat D) Z₁ Z₂,
          (modelCat C).comp (restrictModelHom F e'.hom) η₁ = η₂ → e' = e := by
  refine Exists.elim (h₁ Z₂ η₂) (fun u hu => ?_)
  refine Exists.elim (h₂ Z₁ η₁) (fun v hv => ?_)
  have hvu : (modelCat D).comp v u = (modelCat D).id Z₁ := by
    refine h₁.hom_ext _ _ ?_
    show (modelCat C).comp (restrictModelHom F v) ((modelCat C).comp (restrictModelHom F u) η₁)
      = η₁
    exact Eq.trans (congrArg ((modelCat C).comp (restrictModelHom F v)) hu.left) hv.left
  have huv : (modelCat D).comp u v = (modelCat D).id Z₂ := by
    refine h₂.hom_ext _ _ ?_
    show (modelCat C).comp (restrictModelHom F u) ((modelCat C).comp (restrictModelHom F v) η₂)
      = η₂
    exact Eq.trans (congrArg ((modelCat C).comp (restrictModelHom F u)) hv.left) hu.left
  exact ⟨⟨u, v, hvu, huv⟩, hu.left, fun e' he' => Iso.ext (hu.right e'.hom he')⟩

/-- **The free model** (blueprint `def:free-model-construction`). The free model `F_!X` of `D`
on a model `X` of `C` along `F` is the reflection into models of the left Kan extension
`Lan_F X` of the underlying presheaf of `X` along the underlying functor of `F`. -/
noncomputable def freeModel (F : GlobularFunctor C D) (X : Mod C) : Mod D :=
  reflectModel D (lanPresheaf F.functor X.val)

/-- **The unit of the free model** (blueprint `def:free-model-construction`). The morphism of
models `X → F^*(F_!X)` is the unit `η_X : X → F^*(Lan_F X)` of the Kan extension followed by the
restriction along `F` of the unit `r` of the reflection. -/
noncomputable def freeModelUnit (F : GlobularFunctor C D) (X : Mod C) :
    (modelCat C).Hom X (restrictModel F (freeModel F X)) :=
  PresheafHom.comp
    (PresheafHom.restrictAlong F.functor (reflectUnit D (lanPresheaf F.functor X.val)))
    (lanUnit F.functor X.val)

/-- **Free models exist** (blueprint `thm:free-model-exists`). For every morphism
`F : C → D` of globular extensions and every model `X` of `C`, the unit `X → F^*(F_!X)` exhibits
`F_!X` as a free model of `D` on `X` along `F`. Given `f : X → F^*W`, the morphism of presheaves
`Lan_F X → W` corresponding to `f` (`lanDesc`) factors through the reflection as `u ∘ r`, and
then `F^*(u) ∘ F^*(r) ∘ η_X = F^*(u ∘ r) ∘ η_X = f`. A second factorization `u'` satisfies
`F^*(u' ∘ r) ∘ η_X = f`, so `u' ∘ r` is the morphism corresponding to `f`
(`lanPresheaf_hom_ext`), and `u' = u` by the uniqueness of factorizations through the
reflection. -/
theorem isFreeModel_freeModelUnit (F : GlobularFunctor C D) (X : Mod C) :
    IsFreeModel F (freeModelUnit F X) := by
  intro W f
  have hr := isReflection_reflectUnit D (lanPresheaf F.functor X.val)
  have hα : PresheafHom.comp (hr.lift W (lanDesc F.functor X.val W.val f))
      (reflectUnit D (lanPresheaf F.functor X.val)) = lanDesc F.functor X.val W.val f :=
    hr.lift_unit W _
  refine ⟨hr.lift W (lanDesc F.functor X.val W.val f), ?_, fun u' hu' => ?_⟩
  · show PresheafHom.comp (PresheafHom.restrictAlong F.functor
        (PresheafHom.comp (hr.lift W (lanDesc F.functor X.val W.val f))
          (reflectUnit D (lanPresheaf F.functor X.val)))) (lanUnit F.functor X.val) = f
    refine Eq.trans (congrArg (fun t => PresheafHom.comp (PresheafHom.restrictAlong F.functor t)
      (lanUnit F.functor X.val)) hα) ?_
    exact lanDesc_unit F.functor X.val W.val f
  · refine hr.lift_unique W _ u' ?_
    refine lanPresheaf_hom_ext F.functor X.val _ _ ?_
    exact Eq.trans hu' (lanDesc_unit F.functor X.val W.val f).symm

/-- **The comparison at a representable** (blueprint `def:yoneda-to-restrict`). The morphism
of models `κ^F_c : y_C(c) → F^* y_D(F c)` sends a morphism `f : b → c` of `C` to
`F(f) : F b → F c`. It is natural because `F` preserves composites. -/
def yonedaToRestrict (F : GlobularFunctor C D) (c : C.cat.Obj) :
    (modelCat C).Hom (yonedaModel C c) (restrictModel F (yonedaModel D (F.obj c))) where
  app _ f := F.functor.map f
  naturality h g := F.functor.map_comp g h

/-- The components of the comparison at a representable: `κ^F_c(f) = F(f)`. This is the
defining equation of `def:yoneda-to-restrict` and has no blueprint node of its own. -/
theorem yonedaToRestrict_app (F : GlobularFunctor C D) (c b : C.cat.Obj) (f : C.cat.Hom b c) :
    (yonedaToRestrict F c).app b f = F.functor.map f := rfl

/-- **Free models on representables** (blueprint `lem:yoneda-free-model`). For every morphism
`F : C → D` of globular extensions and every object `c` of `C`, the comparison
`κ^F_c : y_C(c) → F^* y_D(F c)` exhibits `y_D(F c)` as a free model of `D` on `y_C(c)` along `F`.
For `f : y_C(c) → F^*W`, the factorization is the morphism `y_D(F c) → W` named by the element
`w = f(id_c)` of `W(F c)` under the Yoneda bijection. A second factorization `u'` satisfies
`u'(id_{F c}) = u'(F(id_c)) = f(id_c) = w`, so it is the same (`yoneda_ext`). -/
theorem isFreeModel_yonedaToRestrict (F : GlobularFunctor C D) (c : C.cat.Obj) :
    IsFreeModel F (yonedaToRestrict F c) := by
  intro W f
  refine ⟨yonedaElt (X := W.val) (f.app c (C.cat.id c)), ?_, fun u' hu' => ?_⟩
  · refine PresheafHom.ext (fun a g => ?_)
    show W.val.restrict (F.functor.map g) (f.app c (C.cat.id c)) = f.app a g
    refine Eq.trans (f.naturality g (C.cat.id c)).symm ?_
    exact congrArg (f.app a) (C.cat.id_comp g)
  · refine yoneda_ext ?_
    refine Eq.trans ?_ (yonedaEval_elt (X := W.val) (f.app c (C.cat.id c))).symm
    show u'.app (F.obj c) (D.cat.id (F.obj c)) = f.app c (C.cat.id c)
    refine Eq.trans (congrArg (u'.app (F.obj c)) (F.functor.map_id c).symm) ?_
    exact congrArg (fun t : (modelCat C).Hom (yonedaModel C c) (restrictModel F W) =>
      t.app c (C.cat.id c)) hu'

end HomotopyHypothesis.Model
