import HomotopyHypothesis.Restriction.GlueAction

/-!
# The laws of the action of the stages on the colimit

This file formalizes `lem:glue-action` of the blueprint section "Gluing models along a tower"
(`sec:models-glue`, chapter/restriction/glue.tex) of the chapter "Restriction and free models":
the action of the stage `C_ℓ` restricts to `Ŷ` along `F_{<ℓ}`, and the actions of consecutive
stages are compatible.

Let `c` be a chain `C = C_0 → C_1 → ⋯` of globular extensions with steps `F_ℓ`, composites
`F_{<ℓ} : C → C_ℓ` and inverses `r_ℓ` on objects of the `F_{<ℓ}`, let `(X^{(ℓ)}, i_ℓ)` be a lax
system along `c` and `Y` the objectwise colimit of its restriction to the bottom. The stage `C_ℓ`
acts on `Y` by the functor `A_ℓ : C_ℓ → End(Y)`, `b ↦ r_ℓ b` (`LaxSystem.actFunctor`,
Restriction/GlueAction.lean). Two laws make the `A_ℓ` a cocone under the tower that restricts to `Y`
itself on the bottom.

* On the images of `C`: the image `F_{<ℓ}(f)` of a morphism `f : a → a'` of `C` acts as the
  restriction `Y(f)`, read between `r_ℓ(F_{<ℓ} a) = a` and `r_ℓ(F_{<ℓ} a') = a'` (`act_upTo` on a
  stage, `actFun_upTo` on `Y`). So `A_ℓ ∘ F_{<ℓ} = Ŷ`, the functor `C → End(Y)` of `Y`
  (`actFunctor_upTo`).
* For consecutive stages: the image `F_ℓ(φ)` of a morphism `φ` of `C_ℓ` acts at the stage
  `ℓ + 1` as `φ` acts at the stage `ℓ`, read between the other names
  `r_{ℓ+1}(F_ℓ b) = r_ℓ b` of the objects (`act_step`, `actFun_step`). So
  `A_{ℓ+1} ∘ F_ℓ = A_ℓ` (`actFunctor_step`).

Both equations of functors are proved with `Functor.ext_eqToHom` (Prerequisites/Iso.lean):
two functors are equal when they agree on objects, through given equations, and on morphisms
through the transports along those equations; in `End(Y)` a transport along an equation of
objects of `C` is restriction of `Y` along the corresponding transport of `C`
(`endCat_eqToHom`, Prerequisites/EndCat.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C : GlobularExtension}

section Act

variable {c : ChainFrom extCat C} (σ : ObjSect c) (S : LaxSystem c)

/-- The image `F_{<ℓ}(f)` of a morphism `f : a → a'` of `C` acts on a stage `s ≥ ℓ` of the
restriction to the bottom as the restriction map of that stage along `f`, read between
`r_ℓ(F_{<ℓ} a) = a` and `r_ℓ(F_{<ℓ} a') = a'`. It follows from `ObjSect.psi_upTo`. No blueprint
node of its own: it is a step of the proof of `lem:glue-action` (1). -/
theorem LaxSystem.act_upTo {ℓ s : Nat} (h : ℓ ≤ s) {a a' : C.cat.Obj} (f : C.cat.Hom a a')
    (y : (S.restrictObj s).val.obj (σ.r ℓ ((chainUpTo c ℓ).obj a'))) :
    S.act σ h ((chainUpTo c ℓ).functor.map f) y
      = (S.restrictObj s).val.restrict (conj (σ.r_upTo ℓ a).symm (σ.r_upTo ℓ a').symm f) y :=
  congrArg (fun t => (S.obj s).val.restrict t y)
    (Eq.trans (σ.psi_upTo h f)
      (Functor.map_conj (chainUpTo c s).functor (σ.r_upTo ℓ a).symm
        (σ.r_upTo ℓ a').symm f).symm)

/-- The image `F_{<ℓ}(f)` of a morphism `f : a → a'` of `C` acts on the colimit `Y` as the
restriction map `Y(f)`, read between `r_ℓ(F_{<ℓ} a) = a` and `r_ℓ(F_{<ℓ} a') = a'`. On a
representative this is `act_upTo`, since the restriction maps of `Y` are computed on
representatives. No blueprint node of its own: it is a step of the proof of
`lem:glue-action` (1). -/
theorem LaxSystem.actFun_upTo (ℓ : Nat) {a a' : C.cat.Obj} (f : C.cat.Hom a a')
    (z : S.restrictColim.val.obj (σ.r ℓ ((chainUpTo c ℓ).obj a'))) :
    S.actFun σ ℓ ((chainUpTo c ℓ).functor.map f) z
      = S.restrictColim.val.restrict (conj (σ.r_upTo ℓ a).symm (σ.r_upTo ℓ a').symm f) z := by
  induction z using Quot.ind with
  | mk p =>
    refine Eq.trans (congrArg ((S.leg (p.1 + ℓ)).app _)
      (S.act_upTo σ (Nat.le_add_left ℓ p.1) f _)) ?_
    refine Eq.trans (congrArg ((S.leg (p.1 + ℓ)).app _)
      ((S.up (Nat.le_add_right p.1 ℓ)).naturality _ p.2).symm) ?_
    exact chainColimLeg_up (fun m => (S.restrictObj m).val) S.restrictStep
      (Nat.le_add_right p.1 ℓ) _ _

/-- **The actions restrict to the colimit** (blueprint `lem:glue-action` (1)). The action of
the stage `C_ℓ` restricts to `Y` itself along `F_{<ℓ}`: `A_ℓ ∘ F_{<ℓ} = Ŷ` as functors
`C → End(Y)`. On objects the equations are `r_ℓ(F_{<ℓ} a) = a`; on morphisms it is
`actFun_upTo`, with the transport morphisms of `End(Y)` computed by `endCat_eqToHom`. -/
theorem LaxSystem.actFunctor_upTo (ℓ : Nat) :
    Functor.comp (S.actFunctor σ ℓ) (chainUpTo c ℓ).functor = endFunctor S.restrictColim.val := by
  refine Functor.ext_eqToHom _ _ (fun a => σ.r_upTo ℓ a) (fun {a a'} f => ?_)
  refine funext (fun z => ?_)
  show S.actFun σ ℓ ((chainUpTo c ℓ).functor.map f)
      (eqToHom (C := endCat S.restrictColim.val) (σ.r_upTo ℓ a') z)
    = eqToHom (C := endCat S.restrictColim.val) (σ.r_upTo ℓ a)
        (S.restrictColim.val.restrict f z)
  refine Eq.trans (congrArg (S.actFun σ ℓ ((chainUpTo c ℓ).functor.map f))
    (congrFun (endCat_eqToHom S.restrictColim.val (σ.r_upTo ℓ a')) z)) ?_
  refine Eq.trans ?_ (congrFun (endCat_eqToHom S.restrictColim.val (σ.r_upTo ℓ a)) _).symm
  refine Eq.trans (S.actFun_upTo σ ℓ f _) ?_
  refine Eq.trans (S.restrictColim.val.restrict_comp _ _ z).symm ?_
  refine Eq.trans ?_ (S.restrictColim.val.restrict_comp _ _ z)
  refine congrArg (fun t => S.restrictColim.val.restrict t z) ?_
  show C.cat.comp (eqToHom (σ.r_upTo ℓ a'))
      (C.cat.comp (eqToHom (σ.r_upTo ℓ a').symm)
        (C.cat.comp f (eqToHom (σ.r_upTo ℓ a).symm.symm)))
    = C.cat.comp f (eqToHom (σ.r_upTo ℓ a))
  refine Eq.trans (C.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => C.cat.comp t (C.cat.comp f (eqToHom (σ.r_upTo ℓ a))))
    (eqToHom_comp_symm (σ.r_upTo ℓ a'))) ?_
  exact C.cat.id_comp _

/-- The image `F_ℓ(φ)` of a morphism `φ : b → b'` of `C_ℓ`, as a morphism of the stage `ℓ + 1`,
acts on a stage `s ≥ ℓ + 1` of the restriction to the bottom as `φ` does as a morphism of the
stage `ℓ`, read between `r_{ℓ+1}(F_ℓ b) = r_ℓ b` and `r_{ℓ+1}(F_ℓ b') = r_ℓ b'`. It follows from
`ObjSect.psi_step`. No blueprint node of its own: it is a step of the proof of
`lem:glue-action` (2). -/
theorem LaxSystem.act_step {ℓ s : Nat} (h : ℓ + 1 ≤ s) {b b' : (c.obj ℓ).cat.Obj}
    (φ : (c.obj ℓ).cat.Hom b b')
    (y : (S.restrictObj s).val.obj (σ.r (ℓ + 1) ((c.step ℓ).obj b'))) :
    S.act σ h ((c.step ℓ).functor.map φ) y
      = (S.restrictObj s).val.restrict (eqToHom (σ.r_step ℓ b))
          (S.act σ (Nat.le_of_succ_le h) φ
            ((S.restrictObj s).val.restrict (eqToHom (σ.r_step ℓ b').symm) y)) := by
  refine Eq.trans (congrArg (fun t => (S.obj s).val.restrict t y)
    (σ.psi_step h φ)) ?_
  refine Eq.trans ((S.obj s).val.restrict_comp _ _ y) ?_
  refine Eq.trans ((S.obj s).val.restrict_comp _ _ _) ?_
  have e1 : (chainUpTo c s).functor.map (eqToHom (σ.r_step ℓ b))
      = eqToHom (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b)) :=
    Functor.map_eqToHom _ _
  have e2 : (chainUpTo c s).functor.map (eqToHom (σ.r_step ℓ b').symm)
      = eqToHom (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b').symm) :=
    Functor.map_eqToHom _ _
  exact congr (congrArg (fun t => (S.obj s).val.restrict t) e1.symm)
    (congrArg (fun t => (S.obj s).val.restrict (σ.psi (Nat.le_of_succ_le h) φ)
      ((S.obj s).val.restrict t y)) e2.symm)

/-- The image `F_ℓ(φ)` of a morphism `φ : b → b'` of `C_ℓ`, as a morphism of the stage `ℓ + 1`,
acts on the colimit `Y` as `φ` does as a morphism of the stage `ℓ`, read between
`r_{ℓ+1}(F_ℓ b) = r_ℓ b` and `r_{ℓ+1}(F_ℓ b') = r_ℓ b'`. On a representative this is `act_step`.
No blueprint node of its own: it is a step of the proof of `lem:glue-action` (2). -/
theorem LaxSystem.actFun_step (ℓ : Nat) {b b' : (c.obj ℓ).cat.Obj} (φ : (c.obj ℓ).cat.Hom b b')
    (z : S.restrictColim.val.obj (σ.r (ℓ + 1) ((c.step ℓ).obj b'))) :
    S.actFun σ (ℓ + 1) ((c.step ℓ).functor.map φ) z
      = S.restrictColim.val.restrict (eqToHom (σ.r_step ℓ b))
          (S.actFun σ ℓ φ (S.restrictColim.val.restrict (eqToHom (σ.r_step ℓ b').symm) z)) := by
  induction z using Quot.ind with
  | mk p =>
    refine Eq.trans (congrArg ((S.leg (p.1 + (ℓ + 1))).app _)
      (S.act_step σ (Nat.le_add_left (ℓ + 1) p.1) φ _)) ?_
    refine Eq.trans ?_ (congrArg (S.restrictColim.val.restrict (eqToHom (σ.r_step ℓ b)))
      (S.actFun_mk σ ℓ φ p.1 _ (p.1 + (ℓ + 1))
        (Nat.le_of_succ_le (Nat.le_add_left (ℓ + 1) p.1))
        (Nat.le_add_right p.1 (ℓ + 1)))).symm
    refine congrArg (fun w => (S.leg (p.1 + (ℓ + 1))).app _
      ((S.restrictObj (p.1 + (ℓ + 1))).val.restrict (eqToHom (σ.r_step ℓ b))
        (S.act σ (Nat.le_of_succ_le (Nat.le_add_left (ℓ + 1) p.1)) φ w))) ?_
    exact ((S.up (Nat.le_add_right p.1 (ℓ + 1))).naturality _ p.2).symm

/-- **The actions agree along the steps** (blueprint `lem:glue-action` (2)). The actions of
consecutive stages are compatible: `A_{ℓ+1} ∘ F_ℓ = A_ℓ` as functors `C_ℓ → End(Y)`. On objects
the equations are `r_{ℓ+1}(F_ℓ b) = r_ℓ b` (`ObjSect.r_step`); on morphisms it is
`actFun_step`, with the transport morphisms of `End(Y)` computed by `endCat_eqToHom`. -/
theorem LaxSystem.actFunctor_step (ℓ : Nat) :
    Functor.comp (S.actFunctor σ (ℓ + 1)) (c.step ℓ).functor = S.actFunctor σ ℓ := by
  refine Functor.ext_eqToHom _ _ (fun b => σ.r_step ℓ b) (fun {b b'} φ => ?_)
  refine funext (fun z => ?_)
  show S.actFun σ (ℓ + 1) ((c.step ℓ).functor.map φ)
      (eqToHom (C := endCat S.restrictColim.val) (σ.r_step ℓ b') z)
    = eqToHom (C := endCat S.restrictColim.val) (σ.r_step ℓ b) (S.actFun σ ℓ φ z)
  refine Eq.trans (congrArg (S.actFun σ (ℓ + 1) ((c.step ℓ).functor.map φ))
    (congrFun (endCat_eqToHom S.restrictColim.val (σ.r_step ℓ b')) z)) ?_
  refine Eq.trans ?_ (congrFun (endCat_eqToHom S.restrictColim.val (σ.r_step ℓ b)) _).symm
  refine Eq.trans (S.actFun_step σ ℓ φ _) ?_
  refine congrArg (fun w => S.restrictColim.val.restrict (eqToHom (σ.r_step ℓ b))
    (S.actFun σ ℓ φ w)) ?_
  exact Presheaf.restrict_eqToHom_symm S.restrictColim.val (σ.r_step ℓ b').symm z

end Act

end HomotopyHypothesis.Model
