import HomotopyHypothesis.Restriction.Operations
import HomotopyHypothesis.Cellular.Objects

/-!
# Morphisms of the models of a filling extension

This file formalizes the second part of the blueprint section "Models of a filling extension"
(`sec:filling-models`, chapter/restriction/operations.tex) of the chapter "Restriction and free
models": `lem:hom-of-end-square`, `thm:filling-model-morphisms` and `cor:filling-model-iso`.
These two results are restated in Restriction/Main.lean as
`exists_unique_hom_of_commutesWithOps` and `exists_unique_iso_of_commutesWithOps`.

Let `F : E → E'` adjoin exactly the fillers of filler data `K = (I, p, h)`, and let `Y₁`, `Y₂`
be models of `E'`. Restriction along `F` is a bijection from the morphisms of models
`Y₁ → Y₂` onto the morphisms of models `F^*Y₁ → F^*Y₂` that commute with the operations of
the fillers (`thm:filling-model-morphisms`). The restriction of a morphism commutes with them
(`lem:restrict-commutes-operations`, Restriction/Operations.lean), and conversely:

* Faithfulness holds along every morphism surjective on objects (`restrictModelHom_injective`,
  `lem:restrict-faithful`, Restriction/Restrict.lean), and a morphism adjoining fillers is
  surjective on objects (`lem:filling-bijective`).
* Fullness (`exists_hom_of_commutesWithOps`). Let `β : F^*Y₁ → F^*Y₂` commute with the
  operations. The pairs of operations `(h^{Y₁}_j, h^{Y₂}_j)` are fillers in `End(β)` of the
  images of the pairs of `K` (`squareFillers`), so the universal property of `F` extends
  `β̂ : E → End(β)` to `U : E' → End(β)` carrying `h_j` to them. Each projection of `U`,
  followed by the comparison `End(F^*Y_i) → End(Y_i)`, is `Ŷ_i` itself
  (`comp_fst_eq_endGlobular`, `comp_snd_eq_endGlobular`): both extend `Ŷ_i ∘ F` along `F`
  carrying `h_j` to the same fillers, by `lem:extends-postcomp` on one side and because `h_j`
  acts on `Y_i` by restriction on the other, and that extension is unique. Then the morphism
  with component `β_{U(a')}` at `a'`, read through the transport of `F(U a') = a'`, is a
  morphism of models `Y₁ → Y₂` whose restriction is `β` (`exists_hom_of_endSquare`,
  `lem:hom-of-end-square`, which needs no filling hypothesis and, of the equation `U ∘ F = β̂`,
  only its part on objects, `U(F a) = a`).

Isomorphisms (`CommutesWithOps.exists_unique_iso`, `cor:filling-model-iso`): an isomorphism
`F^*Y₁ ≅ F^*Y₂` that commutes with the operations lifts, and so does its inverse, which
commutes with them too (`CommutesWithOps.inv`); the two composites of the lifts restrict to
identities, hence are identities. So the model of `thm:filling-model-objects` is unique up to a
unique isomorphism compatible with the operations.

No inverse of `F` on objects is formed: the comparison `End(F^*Y) → End(Y)` goes in the
direction of `F`, and of the bijectivity of `F` on objects only surjectivity is used, for
faithfulness.

## Background

`End(β)` for a morphism of models `β`, its projections to `End(X_i)` and the comparison
`End(F^*Y) → End(Y)` are in Restriction/EndExtension.lean (`def:end-square-extension`,
`def:end-square-extension-projections`, `def:end-comparison`). Recall from Cellular/Filling.lean
that `F` adjoins exactly the fillers of `K` (`IsFillingBy K`) when every morphism `G` out of
`E` with fillers `k` for the images of the pairs has exactly one extension `U` along `F`
carrying the fillers of `K` to `k` (`Extends K k U`: `U ∘ F = G`, and `U(h_j) = k_j` through
the identification of objects given by that equation). Recall from Cellular/Lift.lean that
`FillerFamily.mapAlong K V k` carries a family of fillers `k` along a morphism `V`
(`def:carried-fillers`) and that `Extends.postcomp` (`lem:extends-postcomp`) says that if `U`
extends `G` along `F` carrying the fillers of `K` to `k`, then `V ∘ U` extends `V ∘ G`
carrying them to `V(k)`; and from Cellular/Objects.lean that a morphism adjoining fillers is
surjective on objects (`IsFilling.obj_surjective`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension} {F : GlobularFunctor E E'}

/-- Let `V : E' → End(F^*Y)` be a morphism of globular extensions whose composite with the
comparison `End(F^*Y) → End(Y)` is `Ŷ`. Read on objects, this says `F(V a') = a'` for every object
`a'` of `E'`. No blueprint node of its own: it is used in the proof of
`lem:hom-of-end-square`. -/
theorem obj_of_restrictEnd_comp {Y : Mod E'} {V : GlobularFunctor E' (endExt (restrictModel F Y))}
    (hV : GlobularFunctor.comp (restrictEndGlobular F Y) V = endGlobular Y) (a' : E'.cat.Obj) :
    F.obj (V.obj a') = a' :=
  Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor hV) a'

/-- The equation of `obj_of_restrictEnd_comp` read on morphisms: for `f' : a' → b'` in `E'`,
`V(f')` is `Y(f')` read through the transports of `F(V a') = a'` and `F(V b') = b'`. No
blueprint node of its own: it is used in the proof of `lem:hom-of-end-square`. -/
theorem map_of_restrictEnd_comp {Y : Mod E'} {V : GlobularFunctor E' (endExt (restrictModel F Y))}
    (hV : GlobularFunctor.comp (restrictEndGlobular F Y) V = endGlobular Y) {a' b' : E'.cat.Obj}
    (f' : E'.cat.Hom a' b') (y : Y.val.obj b') :
    V.functor.map f' (Y.val.restrict (eqToHom (C := E'.cat) (obj_of_restrictEnd_comp hV b')) y)
      = Y.val.restrict (eqToHom (C := E'.cat) (obj_of_restrictEnd_comp hV a'))
          (Y.val.restrict f' y) := by
  have hm := congrFun (Functor.map_eq_of_eq (congrArg GlobularFunctor.functor hV) f') y
  rw [endExt_eqToHom Y, endExt_eqToHom Y] at hm
  exact hm

variable {K : FillerData F}

/-- Let `θ` on `X₁` and `θ'` on `X₂` be operations for the pairs of `K` (the arguments `h₁` and
`h₂`), and let a morphism of models `β : X₁ → X₂` commute with them. Then the commuting squares
`(θ_j, θ'_j)` are fillers in `End(β)` of the images of the pairs under `β̂`. No blueprint node of
its own: it is used in the proof of `thm:filling-model-morphisms`. -/
def squareFillers {X₁ X₂ : Mod E} (β : (modelCat E).Hom X₁ X₂) (h₁ : Operations X₁.val K.pair)
    (h₂ : Operations X₂.val K.pair) (hβ : CommutesWithOps β h₁ h₂) :
    FillerFamily K (endSquareGlobular β) :=
  fun j => ⟨⟨h₁.op j, h₂.op j, hβ j⟩,
    ⟨EndSquare.ext (funext (h₁.src_op j)) (funext (h₂.src_op j)),
      EndSquare.ext (funext (h₁.tgt_op j)) (funext (h₂.tgt_op j))⟩⟩

/-- Let `U : E' → End(β)` extend `β̂` along `F`, carrying the fillers of `K` to the pairs of
operations of the fillers. Then the first projection of `U` followed by the comparison
`End(F^*Y₁) → End(Y₁)` is `Ŷ₁`. Both extend `Ŷ₁ ∘ F` along `F` carrying the fillers to the same
family (`lem:extends-postcomp` on one side; on the other, `h_j` acts on `Y₁` by restriction),
and `F` adjoins exactly the fillers of `K`. No blueprint node of its own: it is used in the proof
of `thm:filling-model-morphisms`. -/
theorem comp_fst_eq_endGlobular (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (β : (modelCat E).Hom (restrictModel F Y₁) (restrictModel F Y₂))
    (hβ : CommutesWithOps β (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val))
    (U : GlobularFunctor E' (endSquareExt β))
    (hU : Extends K (squareFillers β _ _ hβ) U) :
    GlobularFunctor.comp (restrictEndGlobular F Y₁)
        (GlobularFunctor.comp (endSquareFstGlobular β) U) = endGlobular Y₁ := by
  have hext : Extends K (FillerFamily.mapAlong K
      (GlobularFunctor.comp (restrictEndGlobular F Y₁) (endSquareFstGlobular β))
      (squareFillers β _ _ hβ)) (endGlobular Y₁) :=
    ⟨rfl, fun j => funext (fun w =>
      Eq.trans (Y₁.val.cellOfRestrict_cellToRestrict F _).symm
        (congrFun (endExt_eqToHom Y₁ _) _).symm)⟩
  exact (hK (endExt Y₁) _ _).right _ _ (Extends.postcomp K hU _) hext

/-- The statement of `comp_fst_eq_endGlobular` for the second projection, the comparison
`End(F^*Y₂) → End(Y₂)` and `Ŷ₂`. No blueprint node of its own: it is used in the proof of
`thm:filling-model-morphisms`. -/
theorem comp_snd_eq_endGlobular (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (β : (modelCat E).Hom (restrictModel F Y₁) (restrictModel F Y₂))
    (hβ : CommutesWithOps β (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val))
    (U : GlobularFunctor E' (endSquareExt β))
    (hU : Extends K (squareFillers β _ _ hβ) U) :
    GlobularFunctor.comp (restrictEndGlobular F Y₂)
        (GlobularFunctor.comp (endSquareSndGlobular β) U) = endGlobular Y₂ := by
  have hext : Extends K (FillerFamily.mapAlong K
      (GlobularFunctor.comp (restrictEndGlobular F Y₂) (endSquareSndGlobular β))
      (squareFillers β _ _ hβ)) (endGlobular Y₂) :=
    ⟨rfl, fun j => funext (fun w =>
      Eq.trans (Y₂.val.cellOfRestrict_cellToRestrict F _).symm
        (congrFun (endExt_eqToHom Y₂ _) _).symm)⟩
  exact (hK (endExt Y₂) _ _).right _ _ (Extends.postcomp K hU _) hext

/-- **A morphism of models from an action on commuting squares** (blueprint
`lem:hom-of-end-square`). Let `F : E → E'` be a morphism of globular extensions, `Y₁`, `Y₂`
models of `E'`, `β : F^*Y₁ → F^*Y₂` a morphism of models, and `U : E' → End(β)` a morphism of
globular extensions such that `U(F a) = a` for every object `a` of `E` (as holds when
`U ∘ F = β̂`) and whose projections followed by the comparisons `End(F^*Y_i) → End(Y_i)` are `Ŷ₁`
and `Ŷ₂`. Then `β = F^*α` for some morphism of models `α : Y₁ → Y₂`. On objects `F(U a') = a'`;
the component of `α` at `a'` is `β_{U(a')}` read through the transports of that equation, and it
is natural because the square `U(f')` commutes with `β`. Its restriction is `β` by the
naturality of `β` at the transport of `U(F a) = a`. No filling hypothesis is needed. -/
theorem exists_hom_of_endSquare {Y₁ Y₂ : Mod E'}
    (β : (modelCat E).Hom (restrictModel F Y₁) (restrictModel F Y₂))
    (U : GlobularFunctor E' (endSquareExt β))
    (hU : ∀ a : E.cat.Obj, U.obj (F.obj a) = a)
    (h₁ : GlobularFunctor.comp (restrictEndGlobular F Y₁)
      (GlobularFunctor.comp (endSquareFstGlobular β) U) = endGlobular Y₁)
    (h₂ : GlobularFunctor.comp (restrictEndGlobular F Y₂)
      (GlobularFunctor.comp (endSquareSndGlobular β) U) = endGlobular Y₂) :
    ∃ α : (modelCat E').Hom Y₁ Y₂, restrictModelHom F α = β := by
  -- `F(U a') = a'`, from the first projection (the second gives the same equation)
  have hobj : ∀ a' : E'.cat.Obj, F.obj (U.obj a') = a' := obj_of_restrictEnd_comp h₁
  -- `α` at `a'` is `β` at `U a'`, transported along `F(U a') = a'`
  let α : (modelCat E').Hom Y₁ Y₂ :=
    { app := fun a' y => Y₂.val.restrict (eqToHom (C := E'.cat) (hobj a').symm)
        (β.app (U.obj a') (Y₁.val.restrict (eqToHom (C := E'.cat) (hobj a')) y))
      naturality := fun {a' b'} f' y => by
        have hm₁ := map_of_restrictEnd_comp h₁ f' y
        have hσ := Presheaf.restrict_eqToHom_symm Y₂.val (hobj b')
          (β.app (U.obj b') (Y₁.val.restrict (eqToHom (C := E'.cat) (hobj b')) y))
        have hm₂ := map_of_restrictEnd_comp h₂ f'
          (Y₂.val.restrict (eqToHom (C := E'.cat) (hobj b').symm)
            (β.app (U.obj b') (Y₁.val.restrict (eqToHom (C := E'.cat) (hobj b')) y)))
        show Y₂.val.restrict (eqToHom (C := E'.cat) (hobj a').symm)
            (β.app (U.obj a') (Y₁.val.restrict (eqToHom (C := E'.cat) (hobj a'))
              (Y₁.val.restrict f' y)))
          = Y₂.val.restrict f' (Y₂.val.restrict (eqToHom (C := E'.cat) (hobj b').symm)
              (β.app (U.obj b') (Y₁.val.restrict (eqToHom (C := E'.cat) (hobj b')) y)))
        refine Eq.trans (congrArg (fun t => Y₂.val.restrict (eqToHom (C := E'.cat) (hobj a').symm)
          (β.app (U.obj a') t)) hm₁.symm) ?_
        refine Eq.trans (congrArg (Y₂.val.restrict (eqToHom (C := E'.cat) (hobj a').symm))
          ((U.functor.map f').comm _)) ?_
        refine Eq.trans (congrArg (fun t => Y₂.val.restrict (eqToHom (C := E'.cat) (hobj a').symm)
          ((U.functor.map f').snd t)) hσ.symm) ?_
        refine Eq.trans (congrArg (Y₂.val.restrict (eqToHom (C := E'.cat) (hobj a').symm))
          hm₂) ?_
        exact Presheaf.restrict_eqToHom_symm Y₂.val (hobj a').symm _ }
  refine ⟨α, PresheafHom.ext (fun a x => ?_)⟩
  -- at `F a`, the transport along `F(U(F a)) = F a` is the image of the transport along
  -- `U(F a) = a`, with which `β` commutes
  have hρ₁ : Y₁.val.restrict (F.functor.map (eqToHom (C := E.cat) (hU a))) x
      = Y₁.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a))) x :=
    congrArg (fun t => Y₁.val.restrict t x) (Functor.map_eqToHom F.functor (hU a))
  have hρ₂ : Y₂.val.restrict (F.functor.map (eqToHom (C := E.cat) (hU a))) (β.app a x)
      = Y₂.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a))) (β.app a x) :=
    congrArg (fun t => Y₂.val.restrict t (β.app a x)) (Functor.map_eqToHom F.functor (hU a))
  have hnat := β.naturality (eqToHom (C := E.cat) (hU a)) x
  show Y₂.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a)).symm)
      (β.app (U.obj (F.obj a)) (Y₁.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a))) x))
    = β.app a x
  refine Eq.trans (congrArg (fun t => Y₂.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a)).symm)
    (β.app (U.obj (F.obj a)) t)) hρ₁.symm) ?_
  refine Eq.trans (congrArg (Y₂.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a)).symm))
    hnat) ?_
  refine Eq.trans (congrArg (Y₂.val.restrict (eqToHom (C := E'.cat) (hobj (F.obj a)).symm))
    hρ₂) ?_
  exact Presheaf.restrict_eqToHom_symm Y₂.val (hobj (F.obj a)).symm _

/-- **The models of a filling extension: morphisms**, existence part (blueprint
`thm:filling-model-morphisms`). Let `F : E → E'` adjoin exactly the fillers of filler data `K`
and let `Y₁`, `Y₂` be models of `E'`. Every morphism of models `β : F^*Y₁ → F^*Y₂` that commutes
with the operations `h^{Y₁}` and `h^{Y₂}` of the fillers is `F^*α` for some morphism of models
`α : Y₁ → Y₂`. The universal property of `F` extends `β̂` to `U : E' → End(β)`, carrying the
fillers to the pairs of operations. Its projections, followed by the comparisons, are `Ŷ₁` and
`Ŷ₂` (`comp_fst_eq_endGlobular`, `comp_snd_eq_endGlobular`), and `lem:hom-of-end-square`
applies, with `U(F a) = a` read on objects from `U ∘ F = β̂`. -/
theorem exists_hom_of_commutesWithOps (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (β : (modelCat E).Hom (restrictModel F Y₁) (restrictModel F Y₂))
    (hβ : CommutesWithOps β (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val)) :
    ∃ α : (modelCat E').Hom Y₁ Y₂, restrictModelHom F α = β := by
  refine Exists.elim (hK (endSquareExt β) (endSquareGlobular β) (squareFillers β _ _ hβ)).left
    (fun U hU => ?_)
  refine Exists.elim hU (fun hUF _ => ?_)
  exact exists_hom_of_endSquare β U (fun a => Functor.obj_eq_of_eq hUF a)
    (comp_fst_eq_endGlobular hK β hβ U hU) (comp_snd_eq_endGlobular hK β hβ U hU)

/-- **The models of a filling extension: morphisms** (blueprint
`thm:filling-model-morphisms`). Let `F : E → E'` adjoin exactly the fillers of filler data `K`
and let `Y₁`, `Y₂` be models of `E'`. Every morphism of models `β : F^*Y₁ → F^*Y₂` that commutes
with the operations `h^{Y₁}` and `h^{Y₂}` of the fillers is `F^*α` for exactly one morphism of
models `α : Y₁ → Y₂`. Existence is `exists_hom_of_commutesWithOps`; uniqueness is
`lem:restrict-faithful`, since `F` is surjective on objects (`lem:filling-bijective`). Restated
as `exists_unique_hom_of_commutesWithOps` (Restriction/Main.lean). -/
theorem CommutesWithOps.exists_unique_hom (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (β : (modelCat E).Hom (restrictModel F Y₁) (restrictModel F Y₂))
    (hβ : CommutesWithOps β (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val)) :
    ∃ α : (modelCat E').Hom Y₁ Y₂, restrictModelHom F α = β ∧
      ∀ α' : (modelCat E').Hom Y₁ Y₂, restrictModelHom F α' = β → α' = α := by
  refine Exists.elim (exists_hom_of_commutesWithOps hK β hβ) (fun α hα => ⟨α, hα, ?_⟩)
  intro α' hα'
  exact restrictModelHom_injective (IsFilling.obj_surjective ⟨K, hK⟩) α' α
    (Eq.trans hα' hα.symm)

/-- The inverse of an isomorphism of models that commutes with operations commutes with them:
for `e : X₁ ≅ X₂` with `e(θ_j(w)) = θ'_j(e(w))`, the equation `e⁻¹(θ'_j(v)) = θ_j(e⁻¹(v))`
follows by applying the injective map `e` to both sides. No blueprint node of its own: it is used
for `thm:filling-model-objects` (in `exists_model_of_operations`) and in the proof of
`cor:filling-model-iso`. -/
theorem CommutesWithOps.inv {X₁ X₂ : Mod E} {I : Type} {pair : I → ParallelPair E}
    {h₁ : Operations X₁.val pair} {h₂ : Operations X₂.val pair}
    (e : Iso (C := modelCat E) X₁ X₂) (he : CommutesWithOps e.hom h₁ h₂) :
    CommutesWithOps e.inv h₂ h₁ := by
  intro j v
  have hinj : ∀ (a : E.cat.Obj) (x x' : X₁.val.obj a), e.hom.app a x = e.hom.app a x' → x = x' :=
    fun a x x' hx =>
      Eq.trans (congrFun (congrFun (congrArg PresheafHom.app e.inv_hom) a) x).symm
        (Eq.trans (congrArg (e.inv.app a) hx)
          (congrFun (congrFun (congrArg PresheafHom.app e.inv_hom) a) x'))
  refine hinj (E.incl.obj ((pair j).dim + 1)) _ _ ?_
  refine Eq.trans (congrFun (congrFun (congrArg PresheafHom.app e.hom_inv) _) _) ?_
  refine Eq.trans ?_ (he j (e.inv.app _ v)).symm
  exact congrArg (h₂.op j) (congrFun (congrFun (congrArg PresheafHom.app e.hom_inv) _) v).symm

/-- **The models of a filling extension: isomorphisms** (blueprint `cor:filling-model-iso`).
Let `F : E → E'` adjoin exactly the fillers of filler data `K` and let `Y₁`, `Y₂` be models of
`E'`. Every isomorphism of models `e : F^*Y₁ ≅ F^*Y₂` that commutes with the operations of the
fillers is `F^*e'` for exactly one isomorphism of models `e' : Y₁ ≅ Y₂`. The proof lifts `e` and
`e⁻¹` (which commutes with the operations, `CommutesWithOps.inv`) by
`exists_hom_of_commutesWithOps`; the composites of the lifts restrict to identities, hence are
identities (`lem:restrict-faithful`). Restated as `exists_unique_iso_of_commutesWithOps`
(Restriction/Main.lean). -/
theorem CommutesWithOps.exists_unique_iso (hK : IsFillingBy K) {Y₁ Y₂ : Mod E'}
    (e : Iso (C := modelCat E) (restrictModel F Y₁) (restrictModel F Y₂))
    (he : CommutesWithOps e.hom (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val)) :
    ∃ e' : Iso (C := modelCat E') Y₁ Y₂, restrictModelHom F e'.hom = e.hom ∧
      ∀ e'' : Iso (C := modelCat E') Y₁ Y₂, restrictModelHom F e''.hom = e.hom → e'' = e' := by
  have hsurj : Function.Surjective F.functor.obj := IsFilling.obj_surjective ⟨K, hK⟩
  refine Exists.elim (exists_hom_of_commutesWithOps hK e.hom he) (fun u hu => ?_)
  refine Exists.elim (exists_hom_of_commutesWithOps hK e.inv (CommutesWithOps.inv e he))
    (fun v hv => ?_)
  have hvu : (modelCat E').comp v u = (modelCat E').id Y₁ :=
    restrictModelHom_injective hsurj _ _
      (Eq.trans (congrArg (fun t => (modelCat E).comp t (restrictModelHom F u)) hv)
        (Eq.trans (congrArg (fun t => (modelCat E).comp e.inv t) hu) e.inv_hom))
  have huv : (modelCat E').comp u v = (modelCat E').id Y₂ :=
    restrictModelHom_injective hsurj _ _
      (Eq.trans (congrArg (fun t => (modelCat E).comp t (restrictModelHom F v)) hu)
        (Eq.trans (congrArg (fun t => (modelCat E).comp e.hom t) hv) e.hom_inv))
  refine ⟨⟨u, v, hvu, huv⟩, hu, fun e'' he'' => Iso.ext ?_⟩
  exact restrictModelHom_injective hsurj _ _ (Eq.trans he'' hu.symm)

end HomotopyHypothesis.Model
