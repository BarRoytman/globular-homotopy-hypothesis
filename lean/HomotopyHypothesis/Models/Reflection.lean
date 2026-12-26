import HomotopyHypothesis.Models.Model

/-!
# The reflection of a presheaf into models: the universal property

This file formalizes def:reflection, def:reflection-lift and lem:reflection-lift of the section
"The reflection into models" (`sec:models-reflection`, chapter/models/reflection.tex) of the
blueprint chapter on models. The construction of the reflection, def:refl-model, thm:reflection
and lem:reflection-iff-cocone-data, is in `Models/Reflect.lean`, and the existence form
`exists_reflection` of thm:reflection in `Models/Main.lean`.

A morphism of presheaves `η : X → L` from a presheaf `X` to a model `L` exhibits `L` as a
reflection of `X` into models (`IsReflection η`) when every morphism `g` from `X` to a model `Y`
is `g' ∘ η` for exactly one morphism of models `g' : L → Y`. This file states the property,
extracts the factorization once by choice (`IsReflection.lift`), and proves its two equations
(`IsReflection.lift_unit`, `IsReflection.lift_unique`) and the uniqueness of morphisms out of `L`
that they give (`IsReflection.hom_ext`).

A reflection is a property of its unit, in the form "there is exactly one" that is used also for
colimits (`IsColimit`) and attachments (`IsAttachment`); it is not a structure carrying the
factorizations as data (rem:reflection-unit).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- Reflections into models (blueprint def:reflection). For a presheaf `X` on `E` and a model
`L`, a morphism of presheaves `η : X → L` exhibits `L` as a reflection of `X` into models if for
every model `Y` and every morphism of presheaves `g : X → Y` there is exactly one morphism of models
`g' : L → Y` with `g' ∘ η = g`. Such an `η` is the unit of the reflection. A morphism of models is
by definition a morphism of the underlying presheaves (`modelCat_Hom`), so `g' ∘ η` is the
composite of morphisms of presheaves `PresheafHom.comp g' η`. -/
def IsReflection {X : Presheaf E.cat} {L : Mod E} (η : PresheafHom X L.val) : Prop :=
  ∀ (Y : Mod E) (g : PresheafHom X Y.val), ∃ g' : (modelCat E).Hom L Y,
    PresheafHom.comp g' η = g ∧
      ∀ g'' : (modelCat E).Hom L Y, PresheafHom.comp g'' η = g → g'' = g'

/-- The defining property of a reflection, as an equivalence that holds by definition; for
rewriting. No blueprint node. -/
theorem isReflection_def {X : Presheaf E.cat} {L : Mod E} (η : PresheafHom X L.val) :
    IsReflection η ↔ ∀ (Y : Mod E) (g : PresheafHom X Y.val), ∃ g' : (modelCat E).Hom L Y,
      PresheafHom.comp g' η = g ∧
        ∀ g'' : (modelCat E).Hom L Y, PresheafHom.comp g'' η = g → g'' = g' := Iff.rfl

/-- The factorization through a reflection (blueprint def:reflection-lift): for a model `Y` and a
morphism of presheaves `g : X → Y`, the morphism of models `lift(g) : L → Y` with
`lift(g) ∘ η = g` that the definition of a reflection provides, picked by choice. -/
noncomputable def IsReflection.lift {X : Presheaf E.cat} {L : Mod E} {η : PresheafHom X L.val}
    (h : IsReflection η) (Y : Mod E) (g : PresheafHom X Y.val) : (modelCat E).Hom L Y :=
  (h Y g).choose

/-- The factorization through a reflection (blueprint lem:reflection-lift, part (1)):
`lift(g) ∘ η = g`. -/
theorem IsReflection.lift_unit {X : Presheaf E.cat} {L : Mod E} {η : PresheafHom X L.val}
    (h : IsReflection η) (Y : Mod E) (g : PresheafHom X Y.val) :
    PresheafHom.comp (h.lift Y g) η = g :=
  (h Y g).choose_spec.left

/-- The factorization through a reflection (blueprint lem:reflection-lift, part (2)): every
morphism of models `g' : L → Y` with `g' ∘ η = g` is `lift(g)`. -/
theorem IsReflection.lift_unique {X : Presheaf E.cat} {L : Mod E} {η : PresheafHom X L.val}
    (h : IsReflection η) (Y : Mod E) (g : PresheafHom X Y.val) (g' : (modelCat E).Hom L Y)
    (hg' : PresheafHom.comp g' η = g) : g' = h.lift Y g :=
  (h Y g).choose_spec.right g' hg'

/-- The factorization through a reflection (blueprint lem:reflection-lift, part (3)): two
morphisms of models `g₁, g₂ : L → Y` with `g₁ ∘ η = g₂ ∘ η` are equal, since both are `lift` of
their common composite with `η`. -/
theorem IsReflection.hom_ext {X : Presheaf E.cat} {L : Mod E} {η : PresheafHom X L.val}
    (h : IsReflection η) {Y : Mod E} (g₁ g₂ : (modelCat E).Hom L Y)
    (h12 : PresheafHom.comp g₁ η = PresheafHom.comp g₂ η) : g₁ = g₂ :=
  Eq.trans (h.lift_unique Y _ g₁ rfl) (h.lift_unique Y _ g₂ h12.symm).symm

end HomotopyHypothesis.Model
