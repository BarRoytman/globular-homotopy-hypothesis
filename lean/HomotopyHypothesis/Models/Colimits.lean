import HomotopyHypothesis.Models.Reflect
import HomotopyHypothesis.Prerequisites.PresheafColimit
import HomotopyHypothesis.Prerequisites.FullSub

/-!
# Colimits of models

This file formalizes the section "Colimits of models" (`sec:models-colimits`) of the chapter on
models: the reflection into models carries a colimit cocone of presheaves of a diagram of models to
a colimit cocone of models (blueprint `lem:reflection-colimit`), and so the category of models is
cocomplete (`thm:model-colimits`).

A morphism of models out of the reflection `L` of a presheaf `P` is a morphism of presheaves out of
`P` (`def:reflection`), and a morphism of presheaves out of the vertex `P` of a colimit cocone is a
cocone (`def:colimit`); composing the two universal properties gives that of a colimit of models.
Colimits over a directed set need no reflection: there the colimit in presheaves is already a model
(`thm:model-directed-colimit`, `Models/DirectedColimit.lean`).

## Background

Recall from `Models/Reflection.lean` that a morphism of presheaves `η : X → L` into a model is a
reflection (`IsReflection η`) when every morphism of presheaves from `X` to a model `Y` is `g' ∘ η`
for exactly one morphism of models `g' : L → Y`, with the factorization `IsReflection.lift` and its
uniqueness `IsReflection.hom_ext`; and from `Models/Reflect.lean` that every presheaf has a
reflection, `reflectUnit E X` (`thm:reflection`). Recall from `Prerequisites/FullSub.lean` that
`fullSubIncl` is the inclusion of the models into the presheaves.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Reflecting a colimit of presheaves** (blueprint `lem:reflection-colimit`): for a functor
`F : K → Mod(E)`, a colimit cocone `c` of `incl ∘ F` in presheaves with vertex `P`, a model `L` and
a reflection `η : P → L`, the cocone under `F` with vertex `L` and legs `η ∘ c_k` is a colimit cocone
of models. Proof: a cocone `δ` under `F` with vertex a model `Y` is a cocone in presheaves; its
mediating morphism `m : P → Y` (`def:colimit`) factors as `m' ∘ η` for a morphism of models `m'`
(`def:reflection`), and `m'` satisfies `m' ∘ η ∘ c_k = δ_k`. A morphism of models `m''` with these
equations has `m'' ∘ η = m` by the uniqueness of `m`, hence `m'' = m'` by that of `m'`. -/
theorem isColimit_reflection {K : SmallCategory} {F : Functor K (modelCat E)}
    {c : Cocone (Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F)} (hc : IsColimit c)
    {L : Mod E} {η : PresheafHom c.pt L.val} (hη : IsReflection η) :
    IsColimit (F := F)
      { pt := L
        leg := fun k => PresheafHom.comp η (c.leg k)
        leg_comp := fun f => congrArg (PresheafHom.comp η) (c.leg_comp f) } := by
  intro δ
  obtain ⟨m, hm, hmu⟩ := hc { pt := δ.pt.val, leg := δ.leg, leg_comp := δ.leg_comp }
  refine ⟨hη.lift δ.pt m, fun k => ?_, fun m'' hm'' => ?_⟩
  · exact Eq.trans (congrArg (fun t => PresheafHom.comp t (c.leg k)) (hη.lift_unit δ.pt m)) (hm k)
  · exact hη.lift_unique δ.pt m m'' (hmu _ hm'')

/-- **Colimits of models** (blueprint `thm:model-colimits`): the category of models of a globular
extension is cocomplete. For a functor `F : K → Mod(E)` from a small category, a colimit cocone of
`incl ∘ F` in presheaves exists (`isCocomplete_presheafCat`), its vertex has a reflection into models
(`isReflection_reflectUnit`), and the reflection of the cocone is a colimit cocone of models
(`isColimit_reflection`). -/
theorem isCocomplete_modelCat (E : GlobularExtension) : IsCocomplete (modelCat E) := by
  intro K F
  obtain ⟨c, hc⟩ := isCocomplete_presheafCat E.cat K
    (Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F)
  exact ⟨_, isColimit_reflection hc (isReflection_reflectUnit E c.pt)⟩

end HomotopyHypothesis.Model
