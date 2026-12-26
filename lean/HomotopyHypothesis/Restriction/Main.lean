import HomotopyHypothesis.Restriction.Restrict
import HomotopyHypothesis.Restriction.FreeModel
import HomotopyHypothesis.Restriction.FreeFunctor
import HomotopyHypothesis.Restriction.EndExtension
import HomotopyHypothesis.Restriction.ModelOfEnd
import HomotopyHypothesis.Restriction.Operations
import HomotopyHypothesis.Restriction.OperationsHom
import HomotopyHypothesis.Restriction.ReceivesGlobe
import HomotopyHypothesis.Restriction.LaxSystem
import HomotopyHypothesis.Restriction.GlueStages
import HomotopyHypothesis.Restriction.GlueAction
import HomotopyHypothesis.Restriction.GlueActionLaws
import HomotopyHypothesis.Restriction.GlueModel
import HomotopyHypothesis.Restriction.GlueLegs
import HomotopyHypothesis.Restriction.GlueUniversal
import HomotopyHypothesis.Restriction.GlueHom

/-!
# Restriction and free models

This is the front file of the blueprint chapter "Restriction and free models"
(`ch:restriction`).

The chapter is about how a morphism `F : C → D` of globular extensions relates the models
of `C` and of `D`: restriction `F^*` of models along `F`, and free models along every
morphism, which form a left adjoint `F_!` of `F^*`; the category `End(X)` of restriction
functions of a model `X` of `C`, through which a morphism `V : D → End(X)` with `V ∘ F = X̂`
gives a model of `D` whose restriction along `F` is isomorphic to `X`; the models of an extension
that adjoins fillers, described as the models of its source with operations; the objects
that receive a globe along a relative cellular morphism; and gluing a lax system of models
along a tower.

Principal definitions (in the files imported above): restriction of models along a
morphism of globular extensions, as a functor (`restrictModel`, `restrictModelHom`,
`restrictFunctor`), and of cell data (`CellData.restrictAlong`); free models along a
morphism `IsFreeModel`, the free model on a model `freeModel` with its unit
`freeModelUnit`, the free model functor `F_! : Mod(C) → Mod(D)` (`freeModelFunctor`), the
adjunction `F_! ⊣ F^*` (`freeModelAdjunction`, an adjunction in the sense of
Prerequisites/Adjunction.lean, `Adjunction`), whose unit is `freeModelUnit`
(`freeModelAdjunction_unit_app`), and the comparison `y_C(c) → F^* y_D(F c)` at a representable
(`yonedaToRestrict`), which exhibits the representable `y_D(F c)` as the free model on
`y_C(c)`; the globular extensions of restriction functions `End(X)` of a model and `End(β)`
of a morphism of models (`endExt`, `endSquareExt`), with the morphism `X̂ : E → End(X)`
(`endGlobular`) and the comparison `End(F^*Y) → End(Y)` (`restrictEndGlobular`); the model
of a morphism into `End(X)` (`modelOfEnd`); operations on a presheaf for a family of
parallel pairs, and morphisms commuting with them (`Operations`, `CommutesWithOps`); the
operations of the fillers on a restriction (`fillerOpsOf`); for a morphism adjoining exactly
the fillers of filler data, the model of its target built from a model of its source with
operations (`modelOfOps`, `modelOfOpsIso`); lax systems of models along a chain of globular
extensions, their restriction to the bottom, and compatible families of morphisms out of
them (`LaxSystem`, `LaxSystem.restrictObj`, `LaxSystem.restrictLeg`,
`LaxSystem.IsCompatible`); and the glued model of a lax system along the tower of a
presentation of a relative cellular morphism, with its legs (`LaxSystem.glueModel`,
`LaxSystem.glueLeg`).

Headline results, restated here with one-line proofs; the blueprint's `\lean` tags for them
point at these names: free models exist along every morphism of globular extensions
(`exists_freeModel`); the free model functor is left adjoint to restriction of models, by the
bijection that sends `u : F_!X → Y` to `F^*(u) ∘ η_X` (`exists_freeModelAdjunction`); for a
morphism adjoining exactly the fillers of filler data, every model of the source with
operations is, up to an isomorphism compatible with the operations, the restriction of a
model of the target (`exists_model_of_operations`), the
morphisms between models of the target are exactly the morphisms between their restrictions
that commute with the operations of the fillers (`exists_unique_hom_of_commutesWithOps`),
and so are the isomorphisms (`exists_unique_iso_of_commutesWithOps`); along a relative
cellular morphism, an object receives a globe exactly when its image does
(`receivesGlobe_iff`, declared in the namespace `HomotopyHypothesis.Globular` of the notions
it is about); every lax system along the tower of a presentation of a relative cellular
morphism glues to a model of the target (`exists_glue`), with the universal property of a
gluing (`glue_universal`); and the morphisms between two models of the target are exactly
the compatible families of morphisms between their restrictions to the stages of the tower
(`exists_hom_of_legs`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open HomotopyHypothesis.Globular

/-- **Free models exist** (blueprint `thm:free-model-exists`). For every morphism
`F : C → D` of globular extensions and every model `X` of `C` there are a model `Z` of `D` and a
morphism of models `η : X → F^*Z` such that every morphism of models `X → F^*W`, for `W` a model
of `D`, is `F^*(u) ∘ η` for exactly one morphism of models `u : Z → W`. The witnesses are
`freeModel F X` and `freeModelUnit F X` (Restriction/FreeModel.lean). -/
theorem exists_freeModel {C D : GlobularExtension} (F : GlobularFunctor C D) (X : Mod C) :
    ∃ (Z : Mod D) (η : (modelCat C).Hom X (restrictModel F Z)), IsFreeModel F η :=
  ⟨freeModel F X, freeModelUnit F X, isFreeModel_freeModelUnit F X⟩

open CategoryTheory in
/-- **Free models are left adjoint to restriction** (blueprint `thm:free-model-adjunction`).
For every morphism `F : C → D` of globular extensions there is an adjunction (`def:adjunction`)
with the free model functor `F_! : Mod(C) → Mod(D)` (`def:free-model-functor`) as left adjoint
and restriction of models `F^* : Mod(D) → Mod(C)` as right adjoint, whose bijection
`Hom(F_!X, Y) → Hom(X, F^*Y)` sends `u` to `F^*(u) ∘ η_X`, where `η_X : X → F^*(F_!X)` is the unit
of the free model on `X`. The witness is the adjunction `freeModelAdjunction F`
(`def:free-model-adjunction`, Restriction/FreeFunctor.lean), whose unit is `η`
(`freeModelAdjunction_unit_app`, `lem:free-model-adjunction-unit`). -/
theorem exists_freeModelAdjunction {C D : GlobularExtension} (F : GlobularFunctor C D) :
    ∃ adj : Adjunction (freeModelFunctor F) (restrictFunctor F),
      ∀ (X : Mod C) (Y : Mod D) (u : (modelCat D).Hom (freeModel F X) Y),
        adj.transpose X Y u = (modelCat C).comp (restrictModelHom F u) (freeModelUnit F X) :=
  ⟨freeModelAdjunction F, freeModelAdjunction_transpose F⟩

open CategoryTheory in
/-- **The models of a filling extension: objects** (blueprint `thm:filling-model-objects`).
Let `F : E → E'` be a morphism of globular extensions adjoining exactly the fillers of filler
data `K` (`def:is-filling-by`), let `X` be a model of `E` and `h` operations on `X` for the pairs
of `K` (`def:operations`). Then there are a model `Y` of `E'` and an isomorphism of models
`e : F^*Y ≅ X` carrying the operations of the fillers on `F^*Y` (`def:filler-operations`) to `h`:
`e(h^Y_j(w)) = h_j(e(w))` for all `j` and `w`. The witnesses are `modelOfOps hK X h` and the
inverse of `modelOfOpsIso hK X h` (Restriction/Operations.lean). The model is unique up to a
unique isomorphism compatible with the operations (`exists_unique_iso_of_commutesWithOps`). -/
theorem exists_model_of_operations {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    {K : FillerData F} (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair) :
    ∃ (Y : Mod E') (e : Iso (C := modelCat E) (restrictModel F Y) X),
      CommutesWithOps e.hom (fillerOpsOf K Y.val) h :=
  ⟨modelOfOps hK X h, (modelOfOpsIso hK X h).symm,
    CommutesWithOps.inv (modelOfOpsIso hK X h) (modelOfOpsIso_commutesWithOps hK X h)⟩

/-- **The models of a filling extension: morphisms** (blueprint
`thm:filling-model-morphisms`). Let `F : E → E'` be a morphism of globular extensions adjoining
exactly the fillers of filler data `K`, and let `Y₁`, `Y₂` be models of `E'`. Then every morphism
of models `β : F^*Y₁ → F^*Y₂` that commutes with the operations of the fillers on `F^*Y₁` and on
`F^*Y₂` (`def:filler-operations`) is `F^*α` for exactly one morphism of models `α : Y₁ → Y₂`
(`CommutesWithOps.exists_unique_hom`, Restriction/OperationsHom.lean). -/
theorem exists_unique_hom_of_commutesWithOps {E E' : GlobularExtension}
    {F : GlobularFunctor E E'} {K : FillerData F} (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (β : (modelCat E).Hom (restrictModel F Y₁) (restrictModel F Y₂))
    (hβ : CommutesWithOps β (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val)) :
    ∃ α : (modelCat E').Hom Y₁ Y₂, restrictModelHom F α = β ∧
      ∀ α' : (modelCat E').Hom Y₁ Y₂, restrictModelHom F α' = β → α' = α :=
  CommutesWithOps.exists_unique_hom hK β hβ

open CategoryTheory in
/-- **The models of a filling extension: isomorphisms** (blueprint `cor:filling-model-iso`).
Let `F : E → E'` be a morphism of globular extensions adjoining exactly the fillers of filler
data `K`, and let `Y₁`, `Y₂` be models of `E'`. Then every isomorphism of models
`e : F^*Y₁ ≅ F^*Y₂` that commutes with the operations of the fillers (`def:filler-operations`)
is `F^*e'` for exactly one isomorphism of models `e' : Y₁ ≅ Y₂`
(`CommutesWithOps.exists_unique_iso`, Restriction/OperationsHom.lean). -/
theorem exists_unique_iso_of_commutesWithOps {E E' : GlobularExtension}
    {F : GlobularFunctor E E'} {K : FillerData F} (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (e : Iso (C := modelCat E) (restrictModel F Y₁) (restrictModel F Y₂))
    (he : CommutesWithOps e.hom (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val)) :
    ∃ e' : Iso (C := modelCat E') Y₁ Y₂, restrictModelHom F e'.hom = e.hom ∧
      ∀ e'' : Iso (C := modelCat E') Y₁ Y₂, restrictModelHom F e''.hom = e.hom → e'' = e' :=
  CommutesWithOps.exists_unique_iso hK e he

end HomotopyHypothesis.Model

namespace HomotopyHypothesis.Globular

/-- **Objects receiving a globe** (blueprint `thm:receives-globe`). For a relative cellular
morphism `F : C → D` of globular extensions (`def:is-rel-cellular`) and an object `e` of `C`,
`e` receives a globe if and only if `F(e)` receives a globe (`def:receives-globe`). The case of
one morphism adjoining fillers is `IsFilling.receivesGlobe_iff` (Restriction/ReceivesGlobe.lean). -/
theorem receivesGlobe_iff {C D : GlobularExtension} {F : GlobularFunctor C D}
    (hF : IsRelativeCellular F) (e : C.cat.Obj) :
    ReceivesGlobe C e ↔ ReceivesGlobe D (F.obj e) :=
  hF.receivesGlobe_iff e

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.Model

open HomotopyHypothesis.Globular

open CategoryTheory in
/-- **Gluing a lax system along a tower** (blueprint `thm:glue-exists` (2)). Let `F : C → D`
be a relative cellular morphism with a presentation `P`: a cellular tower `C = C_0 → C_1 → ⋯`
with steps `F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` in globular extensions with `λ_0 = F`. Let
`S` be a lax system along the tower: models `X^{(ℓ)}` of the stages `C_ℓ` with morphisms of
models `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}` (`def:lax-system`). Then there are a model `X` of `D` and
morphisms of models `v_ℓ : X^{(ℓ)} → λ_ℓ^* X` such that `v` is compatible,
`v_ℓ = F_ℓ^*(v_{ℓ+1}) ∘ i_ℓ` for every `ℓ` (`def:lax-compatible-family`), and the restrictions
`F_{<ℓ}^*(v_ℓ) : F_{<ℓ}^* X^{(ℓ)} → F^* X` along the composites `F_{<ℓ} : C → C_ℓ` of the first `ℓ`
steps form a colimit cocone of the restriction of `S` to the bottom
(`def:chain-colimit-unbundled`). The witnesses are `LaxSystem.glueModel` and
`LaxSystem.glueLeg` (Restriction/GlueModel.lean). -/
theorem exists_glue {C D : GlobularExtension} {F : GlobularFunctor C D} (P : RelCellular F)
    (S : LaxSystem P.tower.chain) :
    ∃ (X : Mod D) (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
        (restrictModel (P.cocone.leg ℓ) X)),
      S.IsCompatible P v ∧ IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v) :=
  LaxSystem.exists_glue P S

open CategoryTheory in
/-- **The universal property of a gluing** (blueprint `thm:glue-universal`). Let `F : C → D`
be a relative cellular morphism with a presentation `P`: a cellular tower with steps `F_ℓ` and a
colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`. Let `S` be a lax system along the tower
(`def:lax-system`), `X` a model of `D` and `v_ℓ : X^{(ℓ)} → λ_ℓ^* X` morphisms of models whose
restrictions `F_{<ℓ}^*(v_ℓ)` to the bottom form a colimit cocone of the restriction of `S`. Then
for every model `T` of `D` and every compatible family `f_ℓ : X^{(ℓ)} → λ_ℓ^* T`
(`def:lax-compatible-family`) there is exactly one morphism of models `t : X → T` with
`λ_ℓ^*(t) ∘ v_ℓ = f_ℓ` for every `ℓ`. The family `v` need not be compatible
(`rem:glue-no-compatibility`). The proof is `LaxSystem.glue_universal`
(Restriction/GlueUniversal.lean). -/
theorem glue_universal {C D : GlobularExtension} {F : GlobularFunctor C D} (P : RelCellular F)
    (S : LaxSystem P.tower.chain) {X : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) X))
    (hX : IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v)) (T : Mod D)
    (f : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) T))
    (hf : S.IsCompatible P f) :
    ∃ t : (modelCat D).Hom X T,
      (∀ ℓ : Nat, (modelCat _).comp (restrictModelHom (P.cocone.leg ℓ) t) (v ℓ) = f ℓ) ∧
        ∀ t' : (modelCat D).Hom X T,
          (∀ ℓ : Nat, (modelCat _).comp (restrictModelHom (P.cocone.leg ℓ) t') (v ℓ) = f ℓ) →
            t' = t :=
  LaxSystem.glue_universal P S v hX T f hf

open CategoryTheory in
/-- **Morphisms between models of the top of a tower** (blueprint `cor:glue-hom`). Let
`F : C → D` be a relative cellular morphism with a presentation `P`: a cellular tower with steps
`F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`. Let `A`, `B` be models of `D`, and
`β_ℓ : λ_ℓ^* A → λ_ℓ^* B` morphisms of models of the stages with `β_ℓ = F_ℓ^*(β_{ℓ+1})` for
every `ℓ`, through the transports along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` on both sides. Then there is
exactly one morphism of models `u : A → B` with `λ_ℓ^*(u) = β_ℓ` for every `ℓ`. The proof is
`RelCellular.exists_hom_of_legs` (Restriction/GlueHom.lean). -/
theorem exists_hom_of_legs {C D : GlobularExtension} {F : GlobularFunctor C D}
    (P : RelCellular F) (A : Mod D) {B : Mod D}
    (β : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (restrictModel (P.cocone.leg ℓ) A)
      (restrictModel (P.cocone.leg ℓ) B))
    (hβ : ∀ ℓ : Nat, β ℓ = (modelCat _).comp
      (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G B) (P.cocone.leg_step ℓ)))
      ((modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (β (ℓ + 1)))
        (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G A) (P.cocone.leg_step ℓ)).symm))) :
    ∃ u : (modelCat D).Hom A B, (∀ ℓ : Nat, restrictModelHom (P.cocone.leg ℓ) u = β ℓ) ∧
      ∀ u' : (modelCat D).Hom A B, (∀ ℓ : Nat, restrictModelHom (P.cocone.leg ℓ) u' = β ℓ) →
        u' = u :=
  P.exists_hom_of_legs A β hβ

end HomotopyHypothesis.Model
