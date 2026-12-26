import HomotopyHypothesis.Prerequisites.Reflect
import HomotopyHypothesis.Models.Reflection

/-!
# The reflection of a presheaf into models: the construction

The reflection into models is the case of the chosen colimit cocones of the table diagrams of the
reflection into the presheaves sending finite cocone data to limits. This file formalizes
def:refl-model, thm:reflection and lem:reflection-iff-cocone-data of the section "The reflection
into models" (`sec:models-reflection`, chapter/models/reflection.tex) of the blueprint chapter on
models; the universal property is in `Models/Reflection.lean`, and the existence form
`exists_reflection` of thm:reflection in `Models/Main.lean`.

For a globular extension `E`, the models are the presheaves sending the chosen colimit cocones of
the table diagrams to limits (`isModel_iff_sendsAllToLimits`, `Models/Model.lean`). These cocones
are finite cocone data in `E`, indexed by the tables (`tableCoconeData E`,
`tableCoconeData_isFinite`): the diagram of a table is indexed by a zigzag category, the free
category on a finite graph. For finite cocone data `Φ` in a small category, the reflection of a
presheaf `X` into the presheaves sending `Φ` to limits is the colimit `L_Φ X` of the tower of
`Prerequisites/Reflect.lean`, with its unit `η_X : X → L_Φ X` (`CoconeData.reflColim`,
`CoconeData.reflUnit`, `CoconeData.isReflection_reflUnit`). At the cocone data `tableCoconeData E`
this colimit is a model (`reflectModel E X`), its unit is `reflectUnit E X`, and every morphism
from `X` to a model factors uniquely through it (`isReflection_reflectUnit`). The two notions of
reflection agree: for a morphism from a presheaf to a model, being a reflection into models is
being a reflection into the presheaves sending the chosen cocones to limits
(`isReflection_iff_tableCoconeData`). Nothing is asked of `E`.

The construction is stated for finite cocone data in a small category
(`Prerequisites/ReflectStep.lean`, `Prerequisites/ReflectStepLift.lean`,
`Prerequisites/Reflect.lean`), since its proof uses nothing about the chosen cocones beyond their
being cocones, and of their diagrams only that they are indexed by free categories on finite
graphs; in particular it does not use that the chosen cocones are colimit cocones.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- The model `LX` reflecting the presheaf `X` (blueprint def:refl-model): the colimit `L_Φ X` of
the tower of `Prerequisites/Reflect.lean` (`CoconeData.reflColim`) at the finite cocone data
`Φ = tableCoconeData E` of the chosen colimit cocones of the table diagrams. It is a model
because it sends these cocones to limits (`CoconeData.sendsAllToLimits_reflColim`,
`tableCoconeData_isFinite`, `isModel_iff_sendsAllToLimits`). -/
noncomputable def reflectModel (E : GlobularExtension) (X : Presheaf E.cat) : Mod E :=
  ⟨(tableCoconeData E).reflColim X, (isModel_iff_sendsAllToLimits E _).mpr
    ((tableCoconeData E).sendsAllToLimits_reflColim (tableCoconeData_isFinite E) X)⟩

/-- The underlying presheaf of `LX` is `L_Φ X` at the cocone data `Φ = tableCoconeData E`; an
unfolding equation, by `rfl`. No blueprint node. -/
theorem reflectModel_val (E : GlobularExtension) (X : Presheaf E.cat) :
    (reflectModel E X).val = (tableCoconeData E).reflColim X := rfl

/-- The unit `η_X : X → LX` (blueprint def:refl-model): the unit `CoconeData.reflUnit` of
`Prerequisites/Reflect.lean` at the cocone data `tableCoconeData E`, the leg of the colimit at
stage zero. -/
noncomputable def reflectUnit (E : GlobularExtension) (X : Presheaf E.cat) :
    PresheafHom X (reflectModel E X).val :=
  (tableCoconeData E).reflUnit X

/-- The two notions of reflection agree (blueprint lem:reflection-iff-cocone-data). Let `E` be a
globular extension, `X` a presheaf on `E`, `L` a model of `E` and `η : X → L` a morphism of
presheaves. Then `η` exhibits `L` as a reflection of `X` into models if and only if it exhibits
`L` as a reflection of `X` into the presheaves sending the cocone data `tableCoconeData E` to
limits. The two conditions quantify over the same targets, since a presheaf is a model exactly
when it sends the chosen cocones to limits (`isModel_iff_sendsAllToLimits`), and over the same
factorizations, since a morphism of models is a morphism of the underlying presheaves
(`modelCat_Hom`); and `L`, being a model, sends the chosen cocones to limits. -/
theorem isReflection_iff_tableCoconeData {E : GlobularExtension} {X : Presheaf E.cat}
    {L : Mod E} (η : PresheafHom X L.val) :
    IsReflection η ↔ (tableCoconeData E).IsReflection η :=
  Iff.intro
    (fun h => ⟨(isModel_iff_sendsAllToLimits E L.val).mp L.property,
      fun Y hY g => h ⟨Y, (isModel_iff_sendsAllToLimits E Y).mpr hY⟩ g⟩)
    (fun h Y g => h.universal Y.val ((isModel_iff_sendsAllToLimits E Y.val).mp Y.property) g)

/-- Every presheaf has a reflection into models (blueprint thm:reflection, first statement): for
every globular extension `E` and every presheaf `X` on `E`, the unit `η_X : X → LX` exhibits `LX`
as a reflection of `X` into models. It is the case of the finite cocone data `tableCoconeData E`
of `CoconeData.isReflection_reflUnit`, read through `isReflection_iff_tableCoconeData`. No
hypothesis on `E`. -/
theorem isReflection_reflectUnit (E : GlobularExtension) (X : Presheaf E.cat) :
    IsReflection (reflectUnit E X) :=
  (isReflection_iff_tableCoconeData (reflectUnit E X)).mpr
    ((tableCoconeData E).isReflection_reflUnit (tableCoconeData_isFinite E) X)

end HomotopyHypothesis.Model
