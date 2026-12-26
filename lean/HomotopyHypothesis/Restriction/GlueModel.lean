import HomotopyHypothesis.Restriction.GlueActionLaws
import HomotopyHypothesis.Restriction.ModelOfEnd

/-!
# The glued model of a lax system

This file formalizes `def:glue-top` and `def:glue-model` of the blueprint section "Gluing
models along a tower" (`sec:models-glue`, chapter/restriction/glue.tex) of the chapter
"Restriction and free models": the glued model of a lax system along the tower of a relative
cellular morphism, and its legs. Their properties (`thm:glue-exists`) are in
Restriction/GlueLegs.lean.

Let `c` be a chain of globular extensions from `C`, with stages `C_ℓ`, steps `F_ℓ` and composites
`F_{<ℓ} : C → C_ℓ`, let `r_ℓ` be inverses on objects of the `F_{<ℓ}`, `(X^{(ℓ)}, i_ℓ)` a lax system
along `c` and `Y` the objectwise colimit of its restriction to the bottom. The action
`A_ℓ : C_ℓ → End(Y)` of each stage (Restriction/GlueAction.lean) satisfies `A_ℓ ∘ F_{<ℓ} = Ŷ`
(Restriction/GlueActionLaws.lean), so it is a morphism of globular extensions `C_ℓ → End(Y)`
(`actGlobular`, by `def:end-functor-globular`), and `A_{ℓ+1} ∘ F_ℓ = A_ℓ` makes these a cocone under
the chain in the category of globular extensions (`actCocone`). The action `A_ℓ(φ)` of a morphism
`φ` of `C_ℓ` is restriction along `φ` on the class of an element of the stage `ℓ` (`actFun_leg`).

Now let `c` be the tower of a presentation of a relative cellular morphism `F : C → D`, with legs
`λ_ℓ : C_ℓ → D`, a colimit cocone in globular extensions with `λ_0 = F`. The cocone of actions
factors through it: there is a morphism `A : D → End(Y)` with `A ∘ λ_ℓ = A_ℓ` (`glueEnd`,
`glueEnd_leg`), and `A ∘ F = A_0 ∘ F_{<0} = Ŷ` (`glueEnd_comp`). The glued model is the model
`X^{(∞)} = ev_Y ∘ A` of `D` of this morphism (`glueModel`, by `def:model-of-end`), with the
isomorphism `e_A : Y ≅ F^* X^{(∞)}` (`glueIso`). Its leg `v_ℓ : X^{(ℓ)} → λ_ℓ^* X^{(∞)}` (`glueLeg`)
sends `x ∈ X^{(ℓ)}(b)` to the class `μ_ℓ(x)` in `Y(r_ℓ b)`, read at `A(λ_ℓ b) = r_ℓ b`
(`glueEnd_obj`): `x` is first moved to `X^{(ℓ)}(F_{<ℓ}(r_ℓ b))` along `F_{<ℓ}(r_ℓ b) = b`, where it
is an element of the stage `ℓ` of the restriction. It is natural because `A(λ_ℓ φ)` is the action
`A_ℓ(φ)` (`glueEnd_map`), which on a representative of the stage `ℓ` is restriction along `φ`
(`actFun_leg`).

## Background

Recall from Restriction/EndExtension.lean that `endExt Y` is the category `End(Y)` of
restriction functions of `Y`, as a globular extension, and `globularOfEnd U G hU` the functor
`U : D' → End(Y)` as a morphism of globular extensions, given `U ∘ G = Ŷ` for a morphism
`G : C → D'`; and from Restriction/ModelOfEnd.lean that `modelOfEnd F V hV` is the model
`ev_Y ∘ V` of `D` of a morphism `V : D → End(Y)` with `V ∘ F = Ŷ`, with the isomorphism
`modelOfEndIso F V hV : Y ≅ F^*(ev_Y ∘ V)` whose component at `a` is restriction along the
transport of `V(F a) = a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C : GlobularExtension}

section Act

variable {c : ChainFrom extCat C} (σ : ObjSect c) (S : LaxSystem c)

/-- **The action of a stage as a morphism of globular extensions** (blueprint
`def:glue-top` (1)). The action `A_ℓ : C_ℓ → End(Y)` of the stage `C_ℓ` on the colimit `Y` of
the restriction to the bottom restricts to `Ŷ` along `F_{<ℓ}` (`actFunctor_upTo`), so
`def:end-functor-globular` (1) makes it a morphism of globular extensions. -/
noncomputable def LaxSystem.actGlobular (ℓ : Nat) :
    GlobularFunctor (c.obj ℓ) (endExt S.restrictColim) :=
  globularOfEnd (S.actFunctor σ ℓ) (chainUpTo c ℓ) (S.actFunctor_upTo σ ℓ)

/-- **The cocone of the actions** (blueprint `def:glue-top` (2)). The actions of the stages form
a cocone under the chain, with vertex `End(Y)`, in the category of globular extensions; the
cocone condition is `A_{ℓ+1} ∘ F_ℓ = A_ℓ` (`actFunctor_step`). -/
noncomputable def LaxSystem.actCocone : c.CoconeAt (C := extCat) (endExt S.restrictColim) where
  leg ℓ := S.actGlobular σ ℓ
  leg_step ℓ := GlobularFunctor.ext (S.actFunctor_step σ ℓ)

/-- A morphism `φ : b → b'` of the stage `C_ℓ` acts on the colimit, at the class of an element
of the stage `ℓ`, as the restriction map along `φ`. For `x ∈ X^{(ℓ)}(b')`, moved to
`X^{(ℓ)}(F_{<ℓ}(r_ℓ b'))` along `F_{<ℓ}(r_ℓ b') = b'`, the action of `φ` on `μ_ℓ(x)` is
`μ_ℓ(X^{(ℓ)}(φ)(x))`, moved along `F_{<ℓ}(r_ℓ b) = b`. The proof computes the action at the stage
`ℓ` itself (`actFun_mk`), where the carried morphism `φ_ℓ` is `φ`, transported. No blueprint
node of its own: it is the naturality step of the proof of `def:glue-model`. -/
theorem LaxSystem.actFun_leg (ℓ : Nat) {b b' : (c.obj ℓ).cat.Obj}
    (φ : (c.obj ℓ).cat.Hom b b') (x : (S.obj ℓ).val.obj b') :
    S.actFun σ ℓ φ ((S.leg ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b')) x))
      = (S.leg ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b))
          ((S.obj ℓ).val.restrict φ x)) := by
  refine Eq.trans (S.actFun_mk σ ℓ φ ℓ _ ℓ (Nat.le_refl ℓ) (Nat.le_refl ℓ)) ?_
  refine congrArg ((S.leg ℓ).app _) ?_
  have hup : (S.up (Nat.le_refl ℓ)).app _
        ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b')) x)
      = (S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b')) x :=
    congrArg (fun t : PresheafHom (S.restrictObj ℓ).val (S.restrictObj ℓ).val =>
      t.app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b')) x))
      (chainUp_refl (C := presheafCat C.cat) (fun m => (S.restrictObj m).val) S.restrictStep ℓ)
  refine Eq.trans (congrArg (S.act σ (Nat.le_refl ℓ) φ) hup) ?_
  -- the morphism carried from the stage `ℓ` to itself is the morphism, transported
  have hpsi : σ.psi (Nat.le_refl ℓ) φ = conj (σ.upTo_r ℓ b).symm (σ.upTo_r ℓ b').symm φ :=
    conj_map_congr (congrArg GlobularFunctor.functor
      (chainUp_refl (C := extCat) c.obj c.step ℓ)) φ
      (σ.tau (Nat.le_refl ℓ) b) (σ.tau (Nat.le_refl ℓ) b') (σ.upTo_r ℓ b) (σ.upTo_r ℓ b')
  refine Eq.trans (congrArg (fun t => (S.obj ℓ).val.restrict t
    ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b')) x)) hpsi) ?_
  refine Eq.trans ((S.obj ℓ).val.restrict_comp _ _ _) ?_
  refine Eq.trans (congrArg (fun z => (S.obj ℓ).val.restrict
    ((c.obj ℓ).cat.comp φ (eqToHom (σ.upTo_r ℓ b).symm.symm)) z)
    (Presheaf.restrict_eqToHom_symm (S.obj ℓ).val (σ.upTo_r ℓ b').symm x)) ?_
  exact (S.obj ℓ).val.restrict_comp _ _ x

end Act

section Top

variable {D : GlobularExtension} {F : GlobularFunctor C D} (P : RelCellular F)
  (σ : ObjSect P.tower.chain) (S : LaxSystem P.tower.chain)

/-- **The action of the top** (blueprint `def:glue-top` (3)). The morphism of globular
extensions `A : D → End(Y)` with `A ∘ λ_ℓ = A_ℓ` for every `ℓ`: the mediating morphism from the
colimit cocone `λ` of the tower to the cocone of the actions of the stages. -/
noncomputable def LaxSystem.glueEnd : GlobularFunctor D (endExt S.restrictColim) :=
  P.isColimit.desc (S.actCocone σ)

/-- The action of the top after the leg `λ_ℓ` is the action of the stage `C_ℓ`:
`A ∘ λ_ℓ = A_ℓ` (the defining property in `def:glue-top` (3); no blueprint node of its own). -/
theorem LaxSystem.glueEnd_leg (ℓ : Nat) :
    GlobularFunctor.comp (S.glueEnd P σ) (P.cocone.leg ℓ) = S.actGlobular σ ℓ :=
  P.isColimit.desc_leg (S.actCocone σ) ℓ

/-- The action of the top restricts to `Ŷ` along `F`: `A ∘ F = Ŷ`. Indeed `F = λ_0` and
`A ∘ λ_0 = A_0`, which restricts to `Ŷ` along `F_{<0} = id`. No blueprint node of its own: it is
Step 1 of the proof of `def:glue-model`. -/
theorem LaxSystem.glueEnd_comp :
    Functor.comp (S.glueEnd P σ).functor F.functor = endFunctor S.restrictColim.val := by
  have h0 := S.glueEnd_leg P σ 0
  rw [P.leg_zero] at h0
  exact Eq.trans (congrArg GlobularFunctor.functor h0) (S.actFunctor_upTo σ 0)

/-- **The glued model** (blueprint `def:glue-model` (1)). For a lax system along the tower of
a presentation of a relative cellular morphism `F : C → D`, the glued model `X^{(∞)}` is the
model `ev_Y ∘ A` of `D` of the action `A` of the top on `Y` (`def:model-of-end`). -/
noncomputable def LaxSystem.glueModel : Mod D :=
  modelOfEnd F (S.glueEnd P σ) (S.glueEnd_comp P σ)

/-- **The isomorphism of the glued model** (blueprint `def:glue-model` (1)). The restriction of
the glued model to the bottom is the colimit `Y` of the restriction of the lax system, through
the isomorphism of models `e_A : Y ≅ F^* X^{(∞)}` of `def:model-of-end`. -/
noncomputable def LaxSystem.glueIso :
    Iso (C := modelCat C) S.restrictColim (restrictModel F (S.glueModel P σ)) :=
  modelOfEndIso F (S.glueEnd P σ) (S.glueEnd_comp P σ)

/-- The action of the top sends the image `λ_ℓ(b)` of an object `b` of the stage `C_ℓ` to
`r_ℓ b`: `A(λ_ℓ b) = r_ℓ b`, the equation `A ∘ λ_ℓ = A_ℓ` at `b` (no blueprint node of its
own). -/
theorem LaxSystem.glueEnd_obj (ℓ : Nat) (b : (P.tower.chain.obj ℓ).cat.Obj) :
    (S.glueEnd P σ).obj ((P.cocone.leg ℓ).obj b) = σ.r ℓ b :=
  Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (S.glueEnd_leg P σ ℓ)) b

/-- The action of the top on the image `λ_ℓ(φ)` of a morphism `φ` of the stage `C_ℓ` is the
action `A_ℓ(φ)` of the stage, read along `A(λ_ℓ b) = r_ℓ b`: the equation `A ∘ λ_ℓ = A_ℓ` at `φ`,
with the transport morphisms of `End(Y)` computed by `endExt_eqToHom` (no blueprint node of its
own). -/
theorem LaxSystem.glueEnd_map (ℓ : Nat) {b b' : (P.tower.chain.obj ℓ).cat.Obj}
    (φ : (P.tower.chain.obj ℓ).cat.Hom b b') (y : S.restrictColim.val.obj (σ.r ℓ b')) :
    (S.glueEnd P σ).functor.map ((P.cocone.leg ℓ).functor.map φ)
        (S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b')) y)
      = S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b)) (S.actFun σ ℓ φ y) := by
  have hm := congrFun (Functor.map_eq_of_eq
    (congrArg GlobularFunctor.functor (S.glueEnd_leg P σ ℓ)) φ) y
  rw [endExt_eqToHom, endExt_eqToHom] at hm
  exact hm

/-- **The legs of the glued model** (blueprint `def:glue-model` (2)). The leg
`v_ℓ : X^{(ℓ)} → λ_ℓ^* X^{(∞)}` is the morphism of models of the stage `C_ℓ` that sends
`x ∈ X^{(ℓ)}(b)` to the class `μ_ℓ(x)` of `x` moved to `X^{(ℓ)}(F_{<ℓ}(r_ℓ b))`. This class is an
element of `Y(r_ℓ b)`, read in `X^{(∞)}(λ_ℓ b) = Y(A(λ_ℓ b))` along `A(λ_ℓ b) = r_ℓ b`. The leg is
natural because the action of the top on `λ_ℓ(φ)` is the action of the stage (`glueEnd_map`),
which on the class of an element of the stage `ℓ` is the restriction map along `φ`
(`actFun_leg`). -/
noncomputable def LaxSystem.glueLeg (ℓ : Nat) :
    (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) (S.glueModel P σ)) where
  app b x := S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b))
    ((chainColimModelLeg S.restrictObj S.restrictStep ℓ).app _
      ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b)) x))
  naturality {b b'} φ x := by
    show S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b))
        ((S.leg ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b))
          ((S.obj ℓ).val.restrict φ x)))
      = (S.glueEnd P σ).functor.map ((P.cocone.leg ℓ).functor.map φ)
          (S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b'))
            ((S.leg ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b')) x)))
    refine Eq.trans ?_ (S.glueEnd_map P σ ℓ φ _).symm
    exact congrArg (S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b)))
      (S.actFun_leg σ ℓ φ x).symm

end Top

end HomotopyHypothesis.Model
