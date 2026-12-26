import HomotopyHypothesis.Restriction.GlueModel
import HomotopyHypothesis.Prerequisites.ChainColimitUnique

/-!
# Gluing a lax system along a tower

This file formalizes `thm:glue-exists` of the blueprint section "Gluing models along a tower"
(`sec:models-glue`, chapter/restriction/glue.tex) of the chapter "Restriction and free models":
the legs of the glued model are compatible and restrict to a colimit cocone, so every lax
system along the tower of a relative cellular morphism glues.

Let `F : C → D` be a relative cellular morphism with a presentation: a cellular tower
`C = C_0 → C_1 → ⋯` with steps `F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`; let
`F_{<ℓ} : C → C_ℓ` be the composites of the first steps, `r_ℓ` inverses on objects of the `F_{<ℓ}`,
`(X^{(ℓ)}, i_ℓ)` a lax system along the tower, and `Y` the objectwise colimit of its restriction to
the bottom, with legs `μ_ℓ`. The glued model `X^{(∞)}` and its legs `v_ℓ : X^{(ℓ)} → λ_ℓ^* X^{(∞)}`
(Restriction/GlueModel.lean) have the two properties of `thm:glue-exists` (1).

* The legs are compatible, `v_ℓ = F_ℓ^*(v_{ℓ+1}) ∘ i_ℓ` (`glueLeg_isCompatible`): at an element
  `x` this is `μ_{ℓ+1}(i_ℓ(x)) = μ_ℓ(x)`, the cocone equation of the colimit, once the
  transports are composed (a transport in `X^{(∞)}` is a transport in `Y`,
  `glueModel_restrict_eqToHom`).
* The restriction to the bottom `F_{<ℓ}^*(v_ℓ)` of the legs is the colimit leg `μ_ℓ` followed by
  the isomorphism `Y ≅ F^* X^{(∞)}` (`restrictLeg_glueLeg`), so it is a colimit cocone of the
  restriction of the lax system (`glueLeg_isChainColimit`), a colimit pushed along an
  isomorphism being a colimit.

With the inverses on objects chosen once for the tower (`CellularTower.objSect`), this gives
the existence statement `LaxSystem.exists_glue`, part (2) of `thm:glue-exists`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

section Legs

variable (P : RelCellular F) (σ : ObjSect P.tower.chain) (S : LaxSystem P.tower.chain)

/-- A transport in the glued model is a transport in the colimit `Y`. For an equation `d = d'`
of objects of `D`, the restriction map of `X^{(∞)}` along its transport morphism is the
restriction map of `Y` along the transport morphism of `A(d) = A(d')`, where `A : D → End(Y)` is
the action of the top. No blueprint node of its own (`rem:glue-transports`). -/
theorem LaxSystem.glueModel_restrict_eqToHom {d d' : D.cat.Obj} (h : d = d')
    (z : (S.glueModel P σ).val.obj d') :
    (S.glueModel P σ).val.restrict (eqToHom h) z
      = S.restrictColim.val.restrict (eqToHom (congrArg (S.glueEnd P σ).functor.obj h)) z := by
  cases h
  exact Eq.trans (congrArg (fun t => (S.glueEnd P σ).functor.map t z) (eqToHom_of_refl _))
    (Eq.trans (congrFun ((S.glueEnd P σ).functor.map_id d) z)
      (Presheaf.restrict_eqToHom_self S.restrictColim.val _ z).symm)

/-- **The legs of the glued model are compatible** (blueprint `thm:glue-exists` (1)). The legs
satisfy `v_ℓ = F_ℓ^*(v_{ℓ+1}) ∘ i_ℓ` for every `ℓ` (`def:lax-compatible-family`). At an element
`x` of `X^{(ℓ)}(b)`, the proof first uses the cocone equation `μ_{ℓ+1}(i_ℓ(x)) = μ_ℓ(x)`, then
the equation `r_{ℓ+1}(F_ℓ b) = r_ℓ b` of objects of the bottom; the remaining transports
compose. -/
theorem LaxSystem.glueLeg_isCompatible : S.IsCompatible P (S.glueLeg P σ) := by
  intro ℓ
  refine PresheafHom.ext (fun b x => ?_)
  show (S.glueLeg P σ ℓ).app b x
    = (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G (S.glueModel P σ)) (P.cocone.leg_step ℓ))).app b
      ((S.glueLeg P σ (ℓ + 1)).app ((P.tower.chain.step ℓ).obj b) ((S.map ℓ).app b x))
  refine Eq.trans ?_
    (eqToHom_restrictModel_app (P.cocone.leg_step ℓ) (S.glueModel P σ) b _).symm
  refine Eq.trans ?_ (S.glueModel_restrict_eqToHom P σ _ _).symm
  -- the leg at `ℓ` through the leg at `ℓ + 1`
  have hx : (S.leg ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b)) x)
      = (S.leg (ℓ + 1)).app _ ((S.obj (ℓ + 1)).val.restrict
          (eqToHom (congrArg (P.tower.chain.step ℓ).functor.obj (σ.upTo_r ℓ b)))
          ((S.map ℓ).app b x)) := by
    refine Eq.trans (chainColimLeg_step_app (fun m => (S.restrictObj m).val) S.restrictStep ℓ
      _ _).symm ?_
    refine congrArg ((S.leg (ℓ + 1)).app _) ?_
    refine Eq.trans ((S.map ℓ).naturality (eqToHom (σ.upTo_r ℓ b)) x) ?_
    exact congrArg (fun t => (S.obj (ℓ + 1)).val.restrict t ((S.map ℓ).app b x))
      (Functor.map_eqToHom (P.tower.chain.step ℓ).functor (σ.upTo_r ℓ b))
  -- the other name of the object of the bottom at `ℓ + 1`
  have hy : (S.leg (ℓ + 1)).app _ ((S.obj (ℓ + 1)).val.restrict
        (eqToHom (σ.upTo_r (ℓ + 1) ((P.tower.chain.step ℓ).obj b))) ((S.map ℓ).app b x))
      = S.restrictColim.val.restrict (eqToHom (σ.r_step ℓ b))
          ((S.leg (ℓ + 1)).app _ ((S.obj (ℓ + 1)).val.restrict
            (eqToHom (congrArg (P.tower.chain.step ℓ).functor.obj (σ.upTo_r ℓ b)))
            ((S.map ℓ).app b x))) := by
    refine congrArg ((S.leg (ℓ + 1)).app _) ?_
    refine Eq.trans ?_ (congrArg (fun t => (S.obj (ℓ + 1)).val.restrict t _)
      (Functor.map_eqToHom (chainUpTo P.tower.chain (ℓ + 1)).functor (σ.r_step ℓ b))).symm
    exact (Presheaf.restrict_eqToHom_trans (S.obj (ℓ + 1)).val _ _ _).symm
  show S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b))
      ((S.leg ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom (σ.upTo_r ℓ b)) x))
    = S.restrictColim.val.restrict (eqToHom _)
      (S.restrictColim.val.restrict
        (eqToHom (S.glueEnd_obj P σ (ℓ + 1) ((P.tower.chain.step ℓ).obj b)))
        ((S.leg (ℓ + 1)).app _ ((S.obj (ℓ + 1)).val.restrict
          (eqToHom (σ.upTo_r (ℓ + 1) ((P.tower.chain.step ℓ).obj b))) ((S.map ℓ).app b x))))
  refine Eq.trans
    (congrArg (S.restrictColim.val.restrict (eqToHom (S.glueEnd_obj P σ ℓ b))) hx) ?_
  refine Eq.trans ?_ (congrArg (fun w => S.restrictColim.val.restrict (eqToHom _)
    (S.restrictColim.val.restrict
      (eqToHom (S.glueEnd_obj P σ (ℓ + 1) ((P.tower.chain.step ℓ).obj b))) w)) hy).symm
  refine Eq.trans ?_ (congrArg (S.restrictColim.val.restrict (eqToHom _))
    (Presheaf.restrict_eqToHom_trans S.restrictColim.val _ _ _)).symm
  exact (Presheaf.restrict_eqToHom_trans S.restrictColim.val _ _ _).symm

/-- The restriction to the bottom of the legs of the glued model is the colimit leg followed by
the isomorphism `e_A : Y ≅ F^* X^{(∞)}` of the model of the action `A` of the top (`glueIso`):
`F_{<ℓ}^*(v_ℓ) = e_A ∘ μ_ℓ`, through
`λ_ℓ ∘ F_{<ℓ} = F` (`LaxSystem.restrictLeg`). At an element the transports compose. No
blueprint node of its own: it is a step of the proof of `thm:glue-exists`. -/
theorem LaxSystem.restrictLeg_glueLeg (ℓ : Nat) :
    S.restrictLeg P (S.glueLeg P σ) ℓ = (modelCat C).comp (S.glueIso P σ).hom (S.leg ℓ) := by
  refine PresheafHom.ext (fun a x => ?_)
  show (eqToHom (C := modelCat C)
      (congrArg (fun G => restrictModel G (S.glueModel P σ)) (P.legUpTo ℓ))).app a
        ((S.glueLeg P σ ℓ).app ((chainUpTo P.tower.chain ℓ).obj a) x)
    = (S.glueIso P σ).hom.app a ((S.leg ℓ).app a x)
  refine Eq.trans (eqToHom_restrictModel_app (P.legUpTo ℓ) (S.glueModel P σ) a _) ?_
  refine Eq.trans (S.glueModel_restrict_eqToHom P σ _ _) ?_
  have hx : (S.leg ℓ).app _ ((S.obj ℓ).val.restrict
        (eqToHom (σ.upTo_r ℓ ((chainUpTo P.tower.chain ℓ).obj a))) x)
      = S.restrictColim.val.restrict (eqToHom (σ.r_upTo ℓ a)) ((S.leg ℓ).app a x) :=
    congrArg ((S.leg ℓ).app _) (congrArg (fun t => (S.obj ℓ).val.restrict t x)
      (Functor.map_eqToHom (chainUpTo P.tower.chain ℓ).functor (σ.r_upTo ℓ a)).symm)
  show S.restrictColim.val.restrict (eqToHom _)
      (S.restrictColim.val.restrict
        (eqToHom (S.glueEnd_obj P σ ℓ ((chainUpTo P.tower.chain ℓ).obj a)))
        ((S.leg ℓ).app _ ((S.obj ℓ).val.restrict
          (eqToHom (σ.upTo_r ℓ ((chainUpTo P.tower.chain ℓ).obj a))) x)))
    = S.restrictColim.val.restrict
        (eqToHom (C := C.cat) (Functor.obj_eq_of_eq (S.glueEnd_comp P σ) a))
        ((S.leg ℓ).app a x)
  refine Eq.trans (congrArg (fun w => S.restrictColim.val.restrict (eqToHom _)
    (S.restrictColim.val.restrict
      (eqToHom (S.glueEnd_obj P σ ℓ ((chainUpTo P.tower.chain ℓ).obj a))) w)) hx) ?_
  refine Eq.trans (congrArg (S.restrictColim.val.restrict (eqToHom _))
    (Presheaf.restrict_eqToHom_trans S.restrictColim.val _ _ _)) ?_
  exact Presheaf.restrict_eqToHom_trans S.restrictColim.val _ _ _

/-- **The legs of the glued model restrict to a colimit cocone** (blueprint
`thm:glue-exists` (1)). The restriction to the bottom of the legs of the glued model is a
colimit cocone of the restriction of the lax system to the bottom. It is the colimit cocone of
the objectwise colimit `Y` (`lem:model-chain-steps-colimit`) pushed along the isomorphism
`Y ≅ F^* X^{(∞)}` (`restrictLeg_glueLeg`, `IsChainColimit.push`). -/
theorem LaxSystem.glueLeg_isChainColimit :
    IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P (S.glueLeg P σ)) := by
  have h := (isChainColimit_chainColimModel S.restrictObj S.restrictStep).push (S.glueIso P σ)
  have he : (fun i => (modelCat C).comp (S.glueIso P σ).hom
      (chainColimModelLeg S.restrictObj S.restrictStep i))
      = S.restrictLeg P (S.glueLeg P σ) :=
    funext (fun i => (S.restrictLeg_glueLeg P σ i).symm)
  exact Eq.subst (motive := fun l => IsChainColimit S.restrictObj S.restrictStep l) he h

end Legs

/-- **Gluing a lax system along a tower** (blueprint `thm:glue-exists` (2)). Let `F : C → D`
be a relative cellular morphism with a presentation `P`: a cellular tower `C = C_0 → C_1 → ⋯`
with steps `F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`. Let `S` be a lax system
along the tower: models `X^{(ℓ)}` of `C_ℓ` with morphisms `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}`
(`def:lax-system`). Then there are a model `X` of `D` and morphisms of models
`v_ℓ : X^{(ℓ)} → λ_ℓ^* X` such that `v` is compatible, `v_ℓ = F_ℓ^*(v_{ℓ+1}) ∘ i_ℓ`
(`def:lax-compatible-family`), and the restrictions `F_{<ℓ}^*(v_ℓ) : F_{<ℓ}^* X^{(ℓ)} → F^* X`
form a colimit cocone of the restriction of `S` to the bottom (`def:chain-colimit-unbundled`).
The witnesses are the glued model and its legs (`glueModel`, `glueLeg`), for the inverses on
objects `CellularTower.objSect` of the tower. -/
theorem LaxSystem.exists_glue (P : RelCellular F) (S : LaxSystem P.tower.chain) :
    ∃ (X : Mod D) (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
        (restrictModel (P.cocone.leg ℓ) X)),
      S.IsCompatible P v ∧ IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v) :=
  ⟨S.glueModel P P.tower.objSect, S.glueLeg P P.tower.objSect,
    S.glueLeg_isCompatible P P.tower.objSect, S.glueLeg_isChainColimit P P.tower.objSect⟩

end HomotopyHypothesis.Model
