import HomotopyHypothesis.Prerequisites.Adjunction
import HomotopyHypothesis.Restriction.FreeModel

/-!
# The free model functor

This file formalizes the end of the blueprint section "Free models" (`sec:models-free`,
chapter/restriction/free.tex) of the chapter "Restriction and free models", after
`rem:free-model-presheaf`: `def:free-model-functor`, `def:free-model-adjunction` and
`lem:free-model-adjunction-unit`. The section begins in Restriction/FreeModel.lean. The theorem
`thm:free-model-adjunction` is `exists_freeModelAdjunction` in Restriction/Main.lean, with the
adjunction `freeModelAdjunction` of this file as its witness.

Let `F : C → D` be a morphism of globular extensions. The free models `F_!X` of the models `X` of
`C` (`freeModel`, Restriction/FreeModel.lean) are the values on objects of a functor
`F_! : Mod(C) → Mod(D)` (`freeModelFunctor F`, `def:free-model-functor`): a morphism of models
`f : X → X'` goes to the factorization of `η_{X'} ∘ f` through the unit `η_X : X → F^*(F_!X)`
(`freeModelUnit`), the one morphism of models `F_!f : F_!X → F_!X'` with
`F^*(F_!f) ∘ η_X = η_{X'} ∘ f`. Identities and composites are preserved by the uniqueness of
factorizations.

`F_!` is left adjoint to restriction `F^* : Mod(D) → Mod(C)` (`freeModelAdjunction F`,
`def:free-model-adjunction`): the bijection `Hom(F_!X, Y) → Hom(X, F^*Y)` sends `u` to
`F^*(u) ∘ η_X`, and its inverse sends `f` to the factorization of `f` through `η_X`; that these
are inverse to each other is the definition of a free model (`def:free-model`). Naturality in
`Y` holds by definition, since `F^*` preserves composites by definition; naturality in `X` is
the defining equation of `F_!f`. The unit of the adjunction is, by definition, the unit of the
free models (`freeModelAdjunction_unit_app`, `lem:free-model-adjunction-unit`).

The functor and the adjunction depend on the factorizations, which are chosen
(`IsFreeModel.lift`), so they are `noncomputable`.

## Background

Recall from Prerequisites/Adjunction.lean that an adjunction `L ⊣ R` (`Adjunction L R`,
`def:adjunction`) is a bijection `φ : Hom(L X, Y) → Hom(X, R Y)` (`transpose X Y`) with inverse
`transposeInv X Y`, natural in `X` and in `Y`, and that its unit is `η_X = φ(id_{L X})`
(`Adjunction.unit`, `def:adjunction-unit-counit`). Recall from Restriction/FreeModel.lean that
`η : X → F^*Z` exhibits `Z` as a free model on `X` along `F` (`IsFreeModel F η`, `def:free-model`)
when every morphism of models `f : X → F^*W` is `F^*(u) ∘ η` for exactly one `u : Z → W`, the
factorization `lift W f`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension}

/-- **The free model functor** (blueprint `def:free-model-functor`). For a morphism
`F : C → D` of globular extensions, the functor `F_! : Mod(C) → Mod(D)` sends a model `X` to its
free model `F_!X`, and a morphism of models `f : X → X'` to the factorization
`F_!f : F_!X → F_!X'` of `η_{X'} ∘ f` through the unit `η_X`. The identity law holds because
`F^*(id) ∘ η_X = η_X ∘ id_X` and factorizations are unique; the composition law holds because
`F^*(F_!g ∘ F_!f) ∘ η_X = F^*(F_!g) ∘ η_{X'} ∘ f = η_{X''} ∘ g ∘ f`. -/
noncomputable def freeModelFunctor (F : GlobularFunctor C D) :
    Functor (modelCat C) (modelCat D) where
  obj X := freeModel F X
  map {X X'} f :=
    (isFreeModel_freeModelUnit F X).lift (freeModel F X') ((modelCat C).comp (freeModelUnit F X') f)
  map_id X :=
    ((isFreeModel_freeModelUnit F X).lift_unique (freeModel F X) _
      ((modelCat D).id (freeModel F X)) rfl).symm
  map_comp {X X' X''} g f := by
    have hf : (modelCat C).comp (restrictModelHom F ((isFreeModel_freeModelUnit F X).lift
          (freeModel F X') ((modelCat C).comp (freeModelUnit F X') f))) (freeModelUnit F X)
        = (modelCat C).comp (freeModelUnit F X') f :=
      (isFreeModel_freeModelUnit F X).lift_unit _ _
    have hg : (modelCat C).comp (restrictModelHom F ((isFreeModel_freeModelUnit F X').lift
          (freeModel F X'') ((modelCat C).comp (freeModelUnit F X'') g))) (freeModelUnit F X')
        = (modelCat C).comp (freeModelUnit F X'') g :=
      (isFreeModel_freeModelUnit F X').lift_unit _ _
    refine ((isFreeModel_freeModelUnit F X).lift_unique _ _ _ ?_).symm
    -- `F^*` preserves composites and composition of morphisms of models is associative, both
    -- by definition.
    show (modelCat C).comp (restrictModelHom F ((isFreeModel_freeModelUnit F X').lift
          (freeModel F X'') ((modelCat C).comp (freeModelUnit F X'') g)))
        ((modelCat C).comp (restrictModelHom F ((isFreeModel_freeModelUnit F X).lift
          (freeModel F X') ((modelCat C).comp (freeModelUnit F X') f))) (freeModelUnit F X))
      = (modelCat C).comp ((modelCat C).comp (freeModelUnit F X'') g) f
    refine Eq.trans (congrArg ((modelCat C).comp (restrictModelHom F
      ((isFreeModel_freeModelUnit F X').lift (freeModel F X'')
        ((modelCat C).comp (freeModelUnit F X'') g)))) hf) ?_
    exact congrArg (fun t => (modelCat C).comp t f) hg

/-- The free model functor sends a model `X` to its free model `F_!X`. This is the defining
equation of `def:free-model-functor` on objects and has no blueprint node of its own. -/
theorem freeModelFunctor_obj (F : GlobularFunctor C D) (X : Mod C) :
    (freeModelFunctor F).obj X = freeModel F X := rfl

/-- The free model functor sends a morphism of models `f : X → X'` to the factorization of
`η_{X'} ∘ f` through `η_X`. This is the defining equation of `def:free-model-functor` on
morphisms and has no blueprint node of its own. -/
theorem freeModelFunctor_map (F : GlobularFunctor C D) {X X' : Mod C}
    (f : (modelCat C).Hom X X') :
    (freeModelFunctor F).map f
      = (isFreeModel_freeModelUnit F X).lift (freeModel F X')
          ((modelCat C).comp (freeModelUnit F X') f) := rfl

/-- **The adjunction between free models and restriction** (blueprint
`def:free-model-adjunction`). For a morphism `F : C → D` of globular extensions, the
adjunction (`def:adjunction`) with the free model functor `F_! : Mod(C) → Mod(D)` as left
adjoint and restriction `F^* : Mod(D) → Mod(C)` as right adjoint. Its bijection
`Hom(F_!X, Y) → Hom(X, F^*Y)` sends `u` to `F^*(u) ∘ η_X`, where `η_X` is the unit of the free
model on `X`, and its inverse sends `f : X → F^*Y` to the factorization of `f` through `η_X`.
The two inverse laws are the uniqueness and the existence of factorizations
(`IsFreeModel.lift_unique`, `IsFreeModel.lift_unit`, `lem:free-model-lift`). Naturality in `Y`,
`F^*(h ∘ u) ∘ η_X = F^*(h) ∘ F^*(u) ∘ η_X`, holds by definition; naturality in `X`,
`F^*(u ∘ F_!f) ∘ η_{X'} = F^*(u) ∘ η_X ∘ f` for `f : X' → X`, is the defining equation of
`F_!f`. That such an adjunction exists is `thm:free-model-adjunction`
(`exists_freeModelAdjunction`, Restriction/Main.lean). -/
noncomputable def freeModelAdjunction (F : GlobularFunctor C D) :
    Adjunction (freeModelFunctor F) (restrictFunctor F) where
  transpose X _ u := (modelCat C).comp (restrictModelHom F u) (freeModelUnit F X)
  transposeInv X Y f := (isFreeModel_freeModelUnit F X).lift Y f
  transposeInv_transpose X Y u := ((isFreeModel_freeModelUnit F X).lift_unique Y _ u rfl).symm
  transpose_transposeInv X Y f := (isFreeModel_freeModelUnit F X).lift_unit Y f
  transpose_naturality_left {X' X _} f u := by
    show (modelCat C).comp (restrictModelHom F u)
        ((modelCat C).comp (restrictModelHom F ((freeModelFunctor F).map f)) (freeModelUnit F X'))
      = (modelCat C).comp (restrictModelHom F u) ((modelCat C).comp (freeModelUnit F X) f)
    exact congrArg ((modelCat C).comp (restrictModelHom F u))
      ((isFreeModel_freeModelUnit F X').lift_unit (freeModel F X) _)
  transpose_naturality_right _ _ := rfl

/-- The bijection of the adjunction `F_! ⊣ F^*` sends `u : F_!X → Y` to `F^*(u) ∘ η_X`. This is
the defining equation of `def:free-model-adjunction` and has no blueprint node of its own; it is
the equation asserted in `thm:free-model-adjunction` (`exists_freeModelAdjunction`,
Restriction/Main.lean). -/
theorem freeModelAdjunction_transpose (F : GlobularFunctor C D) (X : Mod C) (Y : Mod D)
    (u : (modelCat D).Hom (freeModel F X) Y) :
    (freeModelAdjunction F).transpose X Y u
      = (modelCat C).comp (restrictModelHom F u) (freeModelUnit F X) := rfl

/-- The inverse bijection of the adjunction `F_! ⊣ F^*` sends `f : X → F^*Y` to the
factorization of `f` through `η_X`. This is the defining equation of
`def:free-model-adjunction` and has no blueprint node of its own. -/
theorem freeModelAdjunction_transposeInv (F : GlobularFunctor C D) (X : Mod C) (Y : Mod D)
    (f : (modelCat C).Hom X (restrictModel F Y)) :
    (freeModelAdjunction F).transposeInv X Y f = (isFreeModel_freeModelUnit F X).lift Y f := rfl

/-- **The unit of the adjunction is the unit of the free models** (blueprint
`lem:free-model-adjunction-unit`). The component at a model `X` of `C` of the unit of the
adjunction `F_! ⊣ F^*` is `η_X : X → F^*(F_!X)`. It holds by definition, the component being
`F^*(id_{F_!X}) ∘ η_X`. -/
theorem freeModelAdjunction_unit_app (F : GlobularFunctor C D) (X : Mod C) :
    (freeModelAdjunction F).unit.app X = freeModelUnit F X := rfl

end HomotopyHypothesis.Model
