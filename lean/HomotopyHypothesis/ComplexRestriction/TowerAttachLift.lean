import HomotopyHypothesis.ComplexRestriction.TowerAttachGlue

/-!
# Morphisms out of the attachment tower

This file formalizes the first step ("First, a family") of the proof of the blueprint theorem
`thm:attachment-tower` (subsection "The attachment tower", `sec:restriction-towers-attach`); the
theorem is in `TowerAttachUniversal.lean`.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with stages `C_ℓ`, steps `F_ℓ`
and legs `λ_ℓ`; suppose that attaching cells to models of `C` is injective at the objects receiving
a globe, and let `X'^{(ℓ)}`, `b_ℓ : λ_ℓ^* X → X'^{(ℓ)}` and `x_ℓ : X'^{(ℓ)} → F_ℓ^* X'^{(ℓ+1)}` be
the attachment tower of cell data `L` on a model `X` of `D` (code variable `z`), with boundary data
`β_a`. A morphism of models `g : X → W` of `D` and cells `y_a` of `W` with `∂y_a = g(β_a)` give, by
recursion on `ℓ`, morphisms of models `f_ℓ : X'^{(ℓ)} → λ_ℓ^* W` with `f_ℓ ∘ b_ℓ = λ_ℓ^* g`
(`glueLift`).
* `f_0 = λ_0^* g`, since `b_0` is the identity.
* `f_{ℓ+1}` is the morphism out of the operation model of level `ℓ` given by
  `thm:operation-model-universal` for the base map `τ⁻¹ ∘ f_ℓ` and, at level `0`, the cells `y_a`
  read in the restriction (`glueExtraFill`, `glueExtraFill_bdry`). The base map carries the given
  values to the operations of the fillers, because the given values are the operations `θ^{X,ℓ}`
  read through `b_ℓ`, and `λ_ℓ^* g` commutes with them (`glueLift_ops`, `lem:attachment-tower-lift`
  (2)). The invariant passes to `f_{ℓ+1}`, because the restrictions along `F_ℓ` of
  `f_{ℓ+1} ∘ b_{ℓ+1}` and of `λ_{ℓ+1}^* g` agree by the lift equation, and restriction along `F_ℓ`
  is faithful (`glueLift_base_of`, `lem:restrict-faithful`).

The family `(f_ℓ)_ℓ` is compatible (`glueLift_compatible`, `def:lax-compatible-family`), and each
`f_{ℓ+1}` is the only morphism with its two defining properties (`glueLift_succ_spec`); the
existence and the uniqueness parts of the proof of `thm:attachment-tower` use these.

## Background

The universal property of the operation model `Op(B)` of an operation base `B`, with unit
`η_B : Z → F^* Op(B)` and extra cells `e_B⁻¹(λ_1(c_a))` (`opModel_universal`,
`thm:operation-model-universal`, in `OpUniversal.lean`): for a model `W` of the target, a morphism
of models `g : Z → F^* W` that carries the given values to the operations of the fillers, and cells
`y_a` of `F^* W` with `∂y_a = g(β_a)`, there is exactly one morphism `u : Op(B) → W` with
`F^* u ∘ η_B = g` and `(F^* u)(e_B⁻¹(λ_1(c_a))) = y_a`. A family `f_ℓ : X^{(ℓ)} → λ_ℓ^* W` out of a
lax system with maps `i_ℓ` is compatible (`LaxSystem.IsCompatible`, in `Restriction/LaxSystem.lean`)
if `f_ℓ = F_ℓ^* f_{ℓ+1} ∘ i_ℓ` for every `ℓ`, read along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Lift

variable {C D : GlobularExtension} {F : GlobularFunctor C D}
  (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D) (z : CellData X.val)
  (W : Mod D) (g : (modelCat D).Hom X W) (y : (a : z.Index) → W.val.Cell (z.dim a))

/-- The cells assigned to the extra cells of level `ℓ`, cells of `F_ℓ^*(λ_{ℓ+1}^* W)`, from the
proof of blueprint `thm:attachment-tower`: at level `0` the given cells `y_a`, read in the
restriction along `λ_1 ∘ F_0`; nothing at later levels, which have no extra cells. -/
noncomputable def glueExtraFill : (ℓ : Nat) → (a : (attachLevel hC P X z ℓ).opBase.extra.Index) →
    (restrictModel (P.tower.chain.step ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) W)).val.Cell
      ((attachLevel hC P X z ℓ).opBase.extra.dim a)
  | 0 => fun a => W.val.cellToRestrict
      (GlobularFunctor.comp (P.cocone.leg 1) (P.tower.chain.step 0)) (y a)
  | _ + 1 => fun a => Empty.elim a

variable (hy : ∀ a : z.Index,
  W.val.bdryOf (z.dim a) (y a) = Presheaf.Bdry.map g (z.dim a) (z.bdry a))

include hy in
/-- The cells `glueExtraFill` have the boundaries that `thm:operation-model-universal` requires: if
`∂y_a = g(β_a)` for every `a`, and `f : X'^{(ℓ)} → λ_ℓ^* W` satisfies `f ∘ b_ℓ = λ_ℓ^* g`, then at
level `0` the boundary of `y_a`, read in the restriction, is the image of `β_a`, read in `λ_0^* X`,
under `τ⁻¹ ∘ f = τ⁻¹ ∘ λ_0^* g`; at later levels there is nothing to check. -/
theorem glueExtraFill_bdry (ℓ : Nat)
    (f : (modelCat (P.tower.chain.obj ℓ)).Hom (attachLevel hC P X z ℓ).obj
      (restrictModel (P.cocone.leg ℓ) W))
    (hf : (modelCat _).comp f (attachLevel hC P X z ℓ).base = restrictModelHom (P.cocone.leg ℓ) g)
    (a : (attachLevel hC P X z ℓ).opBase.extra.Index) :
    (restrictModel (P.tower.chain.step ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) W)).val.bdryOf _
        (glueExtraFill hC P X z W y ℓ a)
      = Presheaf.Bdry.map ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) f) _
        ((attachLevel hC P X z ℓ).opBase.extra.bdry a) := by
  match ℓ, f, hf, a with
  | 0, f, hf, a =>
    have hf' : f = restrictModelHom (P.cocone.leg 0) g := hf
    subst hf'
    show (W.val.restrictAlong (GlobularFunctor.comp (P.cocone.leg 1)
        (P.tower.chain.step 0)).functor).bdryOf (z.dim a) (W.val.cellToRestrict
          (GlobularFunctor.comp (P.cocone.leg 1) (P.tower.chain.step 0)) (y a))
      = Presheaf.Bdry.map ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj 0))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step 0)).symm)
          (restrictModelHom (P.cocone.leg 0) g)) (z.dim a)
        (X.val.bdryToRestrict (P.cocone.leg 0) (z.dim a) (z.bdry a))
    refine Eq.trans (Presheaf.bdryOf_cellToRestrict
      (GlobularFunctor.comp (P.cocone.leg 1) (P.tower.chain.step 0)) W.val (z.dim a) (y a)) ?_
    refine Eq.trans (congrArg (W.val.bdryToRestrict
      (GlobularFunctor.comp (P.cocone.leg 1) (P.tower.chain.step 0)) (z.dim a)) (hy a)) ?_
    refine Eq.trans ?_ (Presheaf.Bdry.map_comp (eqToHom (C := modelCat (P.tower.chain.obj 0))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step 0)).symm)
      (restrictModelHom (P.cocone.leg 0) g) (z.dim a) _).symm
    refine Eq.trans ?_ (congrArg (Presheaf.Bdry.map (eqToHom (C := modelCat (P.tower.chain.obj 0))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step 0)).symm) (z.dim a))
      (Presheaf.bdryToRestrict_map (P.cocone.leg 0) g (z.dim a) (z.bdry a))).symm
    exact (bdryMap_eqToHom_bdryToRestrict (P.cocone.leg_step 0).symm W (z.dim a) _).symm
  | _ + 1, _, _, a => exact Empty.elim a

/-- The base map `τ⁻¹ ∘ f` carries the given values of level `ℓ` to the operations of the fillers:
if `f ∘ b_ℓ = λ_ℓ^* g`, then at an element `w = b_ℓ(x)` carrying a given value, the value
`b_ℓ(θ^{X,ℓ}_j(x))` goes to `τ⁻¹(λ_ℓ^* g(θ^{X,ℓ}_j(x)))`, which is the operation of the fillers at
the image of `w`, since `λ_ℓ^* g` commutes with the operations of step `ℓ` (`legOps_natural`,
`lem:attachment-tower-lift` (2)). From the proof of blueprint `thm:attachment-tower`. -/
theorem glueLift_ops (ℓ : Nat)
    (f : (modelCat (P.tower.chain.obj ℓ)).Hom (attachLevel hC P X z ℓ).obj
      (restrictModel (P.cocone.leg ℓ) W))
    (hf : (modelCat _).comp f (attachLevel hC P X z ℓ).base = restrictModelHom (P.cocone.leg ℓ) g)
    (j : (P.tower.fillers ℓ).Index)
    (w : (attachLevel hC P X z ℓ).opBase.base.val.obj ((P.tower.fillers ℓ).pair j).obj)
    (h : (attachLevel hC P X z ℓ).opBase.old j w) :
    ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) f).app _
        ((attachLevel hC P X z ℓ).opBase.op j w h)
      = (fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) W).val).op j
          (((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
            (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) f).app _ w) := by
  have hfx : ∀ (b : (P.tower.chain.obj ℓ).cat.Obj)
      (x : (restrictModel (P.cocone.leg ℓ) X).val.obj b),
      f.app b ((attachLevel hC P X z ℓ).base.app b x)
        = (restrictModelHom (P.cocone.leg ℓ) g).app b x := fun b x => PresheafHom.congr_app hf b x
  have hx := Classical.choose_spec h
  refine Eq.trans (congrArg ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm).app _) (hfx _ _)) ?_
  refine Eq.trans (congrArg ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm).app _)
      (legOps_natural P g ℓ j _)) ?_
  refine Eq.trans (PresheafHom.congr_app (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ))) _ _) ?_
  refine congrArg (fun t => (fillerOpsOf (P.tower.fillers ℓ)
    (restrictModel (P.cocone.leg (ℓ + 1)) W).val).op j
      ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm).app _ t)) ?_
  exact Eq.trans (hfx _ _).symm (congrArg (f.app _) hx)

/-- The invariant passes to the next level: if `f ∘ b_ℓ = λ_ℓ^* g` and a morphism
`u' : X'^{(ℓ+1)} → λ_{ℓ+1}^* W` satisfies `F_ℓ^* u' ∘ x_ℓ = τ⁻¹ ∘ f`, then
`u' ∘ b_{ℓ+1} = λ_{ℓ+1}^* g`. After restriction along `F_ℓ` both sides are `τ⁻¹ ∘ λ_ℓ^* g ∘ τ`, by
the lift equation (`lem:attachment-tower-lift` (1)), and restriction along `F_ℓ` is faithful
(`lem:restrict-faithful`). From the proof of blueprint `thm:attachment-tower`. -/
theorem glueLift_base_of (ℓ : Nat)
    (f : (modelCat (P.tower.chain.obj ℓ)).Hom (attachLevel hC P X z ℓ).obj
      (restrictModel (P.cocone.leg ℓ) W))
    (hf : (modelCat _).comp f (attachLevel hC P X z ℓ).base = restrictModelHom (P.cocone.leg ℓ) g)
    (u' : (modelCat (P.tower.chain.obj (ℓ + 1))).Hom
      ((attachLevel hC P X z ℓ).nextObj (P.tower.stepInjective hC ℓ))
      (restrictModel (P.cocone.leg (ℓ + 1)) W))
    (hu' : (modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) u')
        ((attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ))
      = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) f) :
    (modelCat _).comp u' ((attachLevel hC P X z ℓ).nextBase (P.tower.stepInjective hC ℓ))
      = restrictModelHom (P.cocone.leg (ℓ + 1)) g := by
  let τX := eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))
  let τW := eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm
  refine restrictModelHom_injective
    (IsFilling.obj_surjective ⟨P.tower.fillers ℓ, P.tower.free ℓ⟩) _ _ ?_
  refine Eq.trans (congrArg
    (fun t => (modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) u') t)
    ((attachLevel hC P X z ℓ).nextBase_spec (P.tower.stepInjective hC ℓ))) ?_
  refine Eq.trans (congrArg (fun t => (modelCat _).comp t ((modelCat _).comp
    (attachLevel hC P X z ℓ).base τX)) hu') ?_
  refine Eq.trans (congrArg (fun t => (modelCat _).comp τW ((modelCat _).comp t τX)) hf) ?_
  refine Eq.trans (congrArg (fun t => (modelCat _).comp τW t)
    (restrictModelHom_eqToHom (P.cocone.leg_step ℓ) g).symm) ?_
  exact congrArg (fun t => (modelCat _).comp t (restrictModelHom
    (GlobularFunctor.comp (P.cocone.leg (ℓ + 1)) (P.tower.chain.step ℓ)) g))
    (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)))

/-- The step of the recursion of `glueLift`: from `f_ℓ : X'^{(ℓ)} → λ_ℓ^* W` with
`f_ℓ ∘ b_ℓ = λ_ℓ^* g`, the morphism `f_{ℓ+1}` out of the operation model of level `ℓ` given by
`thm:operation-model-universal` for the base map `τ⁻¹ ∘ f_ℓ` and the cells `glueExtraFill`, together
with the same property at `ℓ + 1`. -/
noncomputable def glueLiftStep (ℓ : Nat)
    (f : {f : (modelCat (P.tower.chain.obj ℓ)).Hom (attachLevel hC P X z ℓ).obj
      (restrictModel (P.cocone.leg ℓ) W) //
        (modelCat _).comp f (attachLevel hC P X z ℓ).base = restrictModelHom (P.cocone.leg ℓ) g}) :
    {f' : (modelCat (P.tower.chain.obj (ℓ + 1))).Hom (attachLevel hC P X z (ℓ + 1)).obj
      (restrictModel (P.cocone.leg (ℓ + 1)) W) //
        (modelCat _).comp f' (attachLevel hC P X z (ℓ + 1)).base
          = restrictModelHom (P.cocone.leg (ℓ + 1)) g} :=
  ⟨Classical.choose (opModel_universal (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase
      (P.tower.free ℓ) ((attachLevel hC P X z ℓ).opSteps_injective (P.tower.stepInjective hC ℓ))
      (restrictModel (P.cocone.leg (ℓ + 1)) W) (glueExtraFill hC P X z W y ℓ)
      ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) f.val)
      (glueExtraFill_bdry hC P X z W g y hy ℓ f.val f.property)
      (glueLift_ops hC P X z W g ℓ f.val f.property)),
    glueLift_base_of hC P X z W g ℓ f.val f.property _
      (Classical.choose_spec (opModel_universal (P.tower.fillers ℓ)
        (attachLevel hC P X z ℓ).opBase (P.tower.free ℓ)
        ((attachLevel hC P X z ℓ).opSteps_injective (P.tower.stepInjective hC ℓ))
        (restrictModel (P.cocone.leg (ℓ + 1)) W) (glueExtraFill hC P X z W y ℓ)
        ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) f.val)
        (glueExtraFill_bdry hC P X z W g y hy ℓ f.val f.property)
        (glueLift_ops hC P X z W g ℓ f.val f.property))).left.left⟩

/-- **The family of a morphism out of `X`** from the proof of blueprint `thm:attachment-tower`: for
a morphism of models `g : X → W` and cells `y_a` of `W` with `∂y_a = g(β_a)`, the morphisms
`f_ℓ : X'^{(ℓ)} → λ_ℓ^* W` with `f_ℓ ∘ b_ℓ = λ_ℓ^* g`, by recursion: `f_0 = λ_0^* g`, and
`glueLiftStep` at each level. -/
noncomputable def glueLift : (ℓ : Nat) →
    {f : (modelCat (P.tower.chain.obj ℓ)).Hom (attachLevel hC P X z ℓ).obj
      (restrictModel (P.cocone.leg ℓ) W) //
        (modelCat _).comp f (attachLevel hC P X z ℓ).base = restrictModelHom (P.cocone.leg ℓ) g}
  | 0 => ⟨restrictModelHom (P.cocone.leg 0) g, rfl⟩
  | ℓ + 1 => glueLiftStep hC P X z W g y hy ℓ (glueLift ℓ)

/-- The defining property of `f_{ℓ+1}`, from `thm:operation-model-universal` for the operation model
of level `ℓ`, the base map `τ⁻¹ ∘ f_ℓ` and the cells `glueExtraFill`:
`F_ℓ^* f_{ℓ+1} ∘ x_ℓ = τ⁻¹ ∘ f_ℓ`, `F_ℓ^* f_{ℓ+1}` sends the extra cells to the cells
`glueExtraFill`, and every morphism with these two properties is `f_{ℓ+1}`. -/
theorem glueLift_succ_spec (ℓ : Nat) :
    ((modelCat _).comp
        (restrictModelHom (P.tower.chain.step ℓ) (glueLift hC P X z W g y hy (ℓ + 1)).val)
        ((attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ))
      = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
          (glueLift hC P X z W g y hy ℓ).val ∧
      ∀ a, (restrictModelHom (P.tower.chain.step ℓ)
          (glueLift hC P X z W g y hy (ℓ + 1)).val).app _
          (opExtraCell (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase (P.tower.free ℓ)
            ((attachLevel hC P X z ℓ).opSteps_injective (P.tower.stepInjective hC ℓ)) a)
          = glueExtraFill hC P X z W y ℓ a) ∧
    ∀ u' : (modelCat (P.tower.chain.obj (ℓ + 1))).Hom
        ((attachLevel hC P X z ℓ).nextObj (P.tower.stepInjective hC ℓ))
        (restrictModel (P.cocone.leg (ℓ + 1)) W),
      ((modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) u')
          ((attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ))
          = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
              (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
              (glueLift hC P X z W g y hy ℓ).val ∧
        ∀ a, (restrictModelHom (P.tower.chain.step ℓ) u').app _
          (opExtraCell (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase (P.tower.free ℓ)
            ((attachLevel hC P X z ℓ).opSteps_injective (P.tower.stepInjective hC ℓ)) a)
          = glueExtraFill hC P X z W y ℓ a) →
        u' = (glueLift hC P X z W g y hy (ℓ + 1)).val :=
  Classical.choose_spec (opModel_universal (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase
    (P.tower.free ℓ) ((attachLevel hC P X z ℓ).opSteps_injective (P.tower.stepInjective hC ℓ))
    (restrictModel (P.cocone.leg (ℓ + 1)) W) (glueExtraFill hC P X z W y ℓ)
    ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
      (glueLift hC P X z W g y hy ℓ).val)
    (glueExtraFill_bdry hC P X z W g y hy ℓ _ (glueLift hC P X z W g y hy ℓ).property)
    (glueLift_ops hC P X z W g ℓ _ (glueLift hC P X z W g y hy ℓ).property))

/-- The family `(f_ℓ)_ℓ` is compatible (`def:lax-compatible-family`):
`f_ℓ = τ ∘ F_ℓ^* f_{ℓ+1} ∘ x_ℓ`, since `F_ℓ^* f_{ℓ+1} ∘ x_ℓ = τ⁻¹ ∘ f_ℓ`. From the proof of
blueprint `thm:attachment-tower`. -/
theorem glueLift_compatible :
    (attachTower hC P X z).IsCompatible P (fun ℓ => (glueLift hC P X z W g y hy ℓ).val) := by
  intro ℓ
  refine Eq.trans ?_ (congrArg (fun t => (modelCat _).comp (eqToHom
    (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ))) t)
      (glueLift_succ_spec hC P X z W g y hy ℓ).left.left).symm
  exact (congrArg (fun t => (modelCat _).comp t (glueLift hC P X z W g y hy ℓ).val)
    (eqToHom_comp_symm (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)))).symm

end Lift

end HomotopyHypothesis.Model
