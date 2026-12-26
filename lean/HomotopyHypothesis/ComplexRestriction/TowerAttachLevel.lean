import HomotopyHypothesis.ComplexRestriction.FiniteTower
import HomotopyHypothesis.Restriction.LaxSystem

/-!
# A level of the attachment tower

This file formalizes the first part of the subsection "The attachment tower"
(`sec:restriction-towers-attach`) of the blueprint section "Towers": the operations of a step on the
restriction of a model (`def:attachment-step-operations`), a level and its operation base
(`def:attachment-level`), its next stage (`def:attachment-level-next`), its next base map
(`def:attachment-level-next-base`), the lift equation (`lem:attachment-tower-lift` (1)) and the
injectivity of the next base map (`lem:attachment-tower-injective`). The recursion of the levels
(`def:attachment-tower-levels`) and the tower (`def:attachment-tower`) are in `TowerAttach.lean`.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with chain `C = C_0 → C_1 → ⋯`,
steps `F_ℓ` adjoining exactly the fillers `h_{ℓ,j}` of filler data `K_ℓ` at pairs `p_{ℓ,j}` with
objects `S_{ℓ,j}`, and legs `λ_ℓ : C_ℓ → D`, and let `X` be a model of `D`. Write `τ` for the
identification `F_ℓ^*(λ_{ℓ+1}^* X) = λ_ℓ^* X` given by `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`. The operations
`θ^{X,ℓ}` of step `ℓ` on `λ_ℓ^* X` are the operations of the fillers of `K_ℓ` on
`F_ℓ^*(λ_{ℓ+1}^* X)`, read through `τ` (`legOps`). A level at `ℓ` (`AttachLevel`) is a triple
`(X', b, L)` of a model `X'` of `C_ℓ`, a base map `b : λ_ℓ^* X → X'` injective at every object of
`C_ℓ` receiving a globe, and cell data `L` on `X'`. From a level:
* the operation base `B` of the level (`attachBase`, `AttachLevel.opBase`) has base `X'`, the
  elements `b(x)` as the elements carrying a given value, the value `b(θ^{X,ℓ}_j(x))` at `b(x)` for
  a preimage `x` chosen once, and extra cell data `L`; the next stage is the operation model
  `Op(B)`, a model of `C_{ℓ+1}` (`AttachLevel.nextObj`), and the unit `x_ℓ = η_B : X' → F_ℓ^* Op(B)`
  (`AttachLevel.unit`);
* the next base map `b' : λ_{ℓ+1}^* X → Op(B)` (`AttachLevel.nextBase`) is the morphism of models of
  `C_{ℓ+1}` with `F_ℓ^* b' = η_B ∘ b ∘ τ` (`AttachLevel.liftMap`, `AttachLevel.nextBase_spec`). It
  exists because `η_B ∘ b ∘ τ` commutes with the operations of the fillers
  (`AttachLevel.liftMap_commutesWithOps`): `b` is injective at `S_{ℓ,j}`, which receives a globe, so
  the chosen preimage of `b(x)` is `x`;
* `b'` is injective at every object of `C_{ℓ+1}` receiving a globe
  (`AttachLevel.nextBase_injective`), not only at the objects of the pairs of `K_{ℓ+1}`, which are
  not images of those of `K_ℓ`. Such an object is `F_ℓ(c_0)` with `c_0` receiving a globe
  (`lem:filling-bijective`, `thm:receives-globe`), and at `c_0` the map is `η_B ∘ b ∘ τ`, where
  `η_B = e_B⁻¹ ∘ λ_0` and `λ_0` is presented by the operation complex, hence injective at `c_0`
  (`lem:complex-injective-invariant`).

A level involves only its stage `C_ℓ`, so these declarations take hypotheses on `C_ℓ` only: the next
stage, the unit, the lifted base map and the next base map need attaching cells to models of `C_ℓ`
to be injective at the objects `S_{ℓ,j}`, and the injectivity of the next base map needs it at every
object of `C_ℓ` receiving a globe. In the code the variable for a level is `L`, and its cell data
are `L.extra`.

## Background

An operation base for filler data `K` over `F : C → C'` (`OpBase`, `def:operation-base`, in
`OpTower.lean`) is a model `Z` of `C` with subsets `O_j ⊆ Z(S_j)`, given values `o_j(w)` with the
boundary data `∂_{p_j} w`, and extra cell data; its operation model `Op(B)` (`opModel`,
`def:operation-model`, in `OpModel.lean`) is a model of `C'` with a unit `η_B : Z → F^* Op(B)`
(`opUnit`, `def:operation-model-unit`) that carries the given values to the operations of the
fillers (`opUnit_op`, `lem:operation-model-unit-ops`). The operations `h_j^*` of the fillers on a
restriction `F^* Y` are `fillerOpsOf` (`def:filler-operations`, in `Restriction/Operations.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section AttachLevel

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The operations of step `ℓ` on the restriction of a model** `θ^{X,ℓ}` (blueprint
`def:attachment-step-operations`): for a presentation `P` of `F : C → D` and a model `X` of `D`, the
operations `h_{ℓ,j}^*` of the fillers of `K_ℓ` on `F_ℓ^*(λ_{ℓ+1}^* X)` (`def:filler-operations`),
read on `λ_ℓ^* X` through the identification `τ : F_ℓ^*(λ_{ℓ+1}^* X) = λ_ℓ^* X` of the cocone
equation `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`: `θ^{X,ℓ}_j(x) = τ(h_{ℓ,j}^*(τ⁻¹(x)))`. -/
noncomputable def legOps (P : RelCellular F) (X : Mod D) (ℓ : Nat) :
    Operations (restrictModel (P.cocone.leg ℓ) X).val (P.tower.fillers ℓ).pair :=
  Operations.ofBdry
    (fun j x => (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))).app _
      ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X).val).op j
        ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)).symm).app _ x)))
    (fun j x => by
      refine Eq.trans (Presheaf.bdryOf_map (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))) _ _).symm ?_
      refine Eq.trans (congrArg (Presheaf.Bdry.map _ _)
        ((fillerOpsOf (P.tower.fillers ℓ)
          (restrictModel (P.cocone.leg (ℓ + 1)) X).val).bdryOf_op j _)) ?_
      refine Eq.trans (Presheaf.pairBdry_map _ _ _) ?_
      exact congrArg (Presheaf.pairBdry _ _)
        (congrArg (fun t : (modelCat (P.tower.chain.obj ℓ)).Hom _ _ => t.app _ x)
          (eqToHom_comp_symm (C := modelCat (P.tower.chain.obj ℓ))
            (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)))))

/-- The identification `τ` carries the operations of the fillers on `F_ℓ^*(λ_{ℓ+1}^* X)` to the
operations of step `ℓ`: `τ(h_{ℓ,j}^* w) = θ^{X,ℓ}_j(τ(w))` (`rem:restrict-transport-encoding`). -/
theorem legOps_eqToHom (P : RelCellular F) (X : Mod D) (ℓ : Nat)
    (j : (P.tower.fillers ℓ).Index)
    (w : (restrictModel (P.tower.chain.step ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X)).val.obj
      ((P.tower.fillers ℓ).pair j).obj) :
    (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))).app _
      ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X).val).op j w)
      = (legOps P X ℓ).op j ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))).app _ w) :=
  congrArg (fun t => (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))).app _
    ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X).val).op j t))
    (congrArg (fun t : (modelCat (P.tower.chain.obj ℓ)).Hom _ _ => t.app _ w)
      (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)))).symm

/-- **The operation base of a triple** (blueprint `def:attachment-level` (2)): for a model `Φ` of
`C_ℓ`, a morphism of models `b : λ_ℓ^* X → Φ` and cell data `extra` on `Φ`, the operation base for
`K_ℓ` with base `Φ`, in which the elements carrying a given value are the elements `b(x)`, the given
value at `w = b(x)` being `b(θ^{X,ℓ}_j(x))` for a preimage `x` chosen once, and whose extra cell
data are `extra` (`def:operation-base`). -/
noncomputable def attachBase (P : RelCellular F) (X : Mod D) (ℓ : Nat)
    (Φ : Mod (P.tower.chain.obj ℓ))
    (b : (modelCat (P.tower.chain.obj ℓ)).Hom (restrictModel (P.cocone.leg ℓ) X) Φ)
    (extra : CellData Φ.val) : OpBase (P.tower.fillers ℓ) where
  base := Φ
  old _ w := ∃ x, b.app _ x = w
  op j _ h := b.app _ ((legOps P X ℓ).op j (Classical.choose h))
  bdry_op j w h := by
    refine Eq.trans (Presheaf.bdryOf_map b _ _).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map b _) ((legOps P X ℓ).bdryOf_op j _)) ?_
    refine Eq.trans (Presheaf.pairBdry_map b _ _) ?_
    exact congrArg (Presheaf.pairBdry _ _) (Classical.choose_spec h)
  extra := extra

/-- **A level of the attachment tower** (blueprint `def:attachment-level` (1)): a triple
`(X', b, L)` of a model `X'` of `C_ℓ` (`obj`), a base map `b : λ_ℓ^* X → X'` (`base`) whose
component at every object of `C_ℓ` receiving a globe is injective (`base_injective`), and cell data
`L` on `X'`, the cells to attach at the next step (`extra`). -/
structure AttachLevel (P : RelCellular F) (X : Mod D) (ℓ : Nat) : Type 1 where
  obj : Mod (P.tower.chain.obj ℓ)
  base : (modelCat (P.tower.chain.obj ℓ)).Hom (restrictModel (P.cocone.leg ℓ) X) obj
  extra : CellData obj.val
  base_injective : ∀ b : (P.tower.chain.obj ℓ).cat.Obj, ReceivesGlobe (P.tower.chain.obj ℓ) b →
    Function.Injective (base.app b)

variable {P : RelCellular F} {X : Mod D} {ℓ : Nat}

/-- **The operation base of a level** (blueprint `def:attachment-level` (2)): `attachBase` of its
model, its base map and its cell data. -/
noncomputable def AttachLevel.opBase (L : AttachLevel P X ℓ) : OpBase (P.tower.fillers ℓ) :=
  attachBase P X ℓ L.obj L.base L.extra

/-- The steps of the operation tower of a level are injective at the objects `S_{ℓ,j}` of the pairs
of `K_ℓ` if attaching cells to models of `C_ℓ` is injective there (`lem:operation-tower-injective`),
as in the proof of blueprint `def:attachment-level-next`. The hypothesis holds at every `S_{ℓ,j}` if
attaching cells to models of `C` is injective at the objects receiving a globe
(`cor:tower-step-injective`). -/
theorem AttachLevel.opSteps_injective
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) :
    ∀ (j : (P.tower.fillers ℓ).Index) (m : Nat), Function.Injective
      (((opChain (P.tower.fillers ℓ) L.opBase).step m).app ((P.tower.fillers ℓ).pair j).obj) :=
  opChain_step_injective (P.tower.fillers ℓ) L.opBase hinj

/-- **The next stage of a level** (blueprint `def:attachment-level-next` (1)): the operation model
`Op(B)` of the operation base `B` of the level, a model of `C_{ℓ+1}` (`def:operation-model`), when
attaching cells to models of `C_ℓ` is injective at the objects `S_{ℓ,j}`. -/
noncomputable def AttachLevel.nextObj
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) : Mod (P.tower.chain.obj (ℓ + 1)) :=
  opModel (P.tower.fillers ℓ) L.opBase (P.tower.free ℓ) (L.opSteps_injective hinj)

/-- **The unit of a level** (blueprint `def:attachment-level-next` (2)): the unit
`η_B : X' → F_ℓ^* Op(B)` of the operation model (`def:operation-model-unit`), written `x_ℓ` in the
attachment tower. -/
noncomputable def AttachLevel.unit
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) :
    (modelCat (P.tower.chain.obj ℓ)).Hom L.obj
      (restrictModel (P.tower.chain.step ℓ) (L.nextObj hinj)) :=
  opUnit (P.tower.fillers ℓ) L.opBase (P.tower.free ℓ) (L.opSteps_injective hinj)

/-- **The lifted base map of a level** (blueprint `def:attachment-level-next-base` (1)): the
composite `η_B ∘ b ∘ τ : F_ℓ^*(λ_{ℓ+1}^* X) → F_ℓ^* Op(B)` of morphisms of models of `C_ℓ`. -/
noncomputable def AttachLevel.liftMap
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) :
    (modelCat (P.tower.chain.obj ℓ)).Hom
      (restrictModel (P.tower.chain.step ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X))
      (restrictModel (P.tower.chain.step ℓ) (L.nextObj hinj)) :=
  (modelCat _).comp (L.unit hinj) ((modelCat _).comp L.base
    (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))))

/-- **The lifted base map commutes with the operations of the fillers** (blueprint
`lem:attachment-tower-lift` (1), first half). If attaching cells to models of `C_ℓ` is injective at
the objects `S_{ℓ,j}`, then for a level `(X', b, L)` the composite `η_B ∘ b ∘ τ` commutes with the
operations of the fillers of `K_ℓ` on `F_ℓ^*(λ_{ℓ+1}^* X)` and on `F_ℓ^* Op(B)`. The identification
`τ` carries the operations of the fillers to `θ^{X,ℓ}`; `b` carries `θ^{X,ℓ}_j(x)` to the given
value at `b(x)`, since `b` is injective at `S_{ℓ,j}`, which receives a globe, so that the chosen
preimage of `b(x)` is `x`; and `η_B` carries given values to the operations of the fillers
(`lem:operation-model-unit-ops`). -/
theorem AttachLevel.liftMap_commutesWithOps
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) :
    CommutesWithOps (L.liftMap hinj)
      (fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X).val)
      (fillerOpsOf (P.tower.fillers ℓ) (L.nextObj hinj).val) := by
  intro j w
  let τ := eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))
  have hold : L.opBase.old j (L.base.app _ (τ.app _ w)) := ⟨τ.app _ w, rfl⟩
  have hpre : Classical.choose hold = τ.app _ w :=
    L.base_injective _ (ParallelPair.receivesGlobe_obj _) (Classical.choose_spec hold)
  show (L.unit hinj).app _ (L.base.app _ (τ.app _
      ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X).val).op j w)))
    = (fillerOpsOf (P.tower.fillers ℓ) (L.nextObj hinj).val).op j
        ((L.unit hinj).app _ (L.base.app _ (τ.app _ w)))
  refine Eq.trans ?_
    (opUnit_op (P.tower.fillers ℓ) L.opBase (P.tower.free ℓ) (L.opSteps_injective hinj) j _ hold)
  refine congrArg ((L.unit hinj).app _) ?_
  refine Eq.trans (congrArg (L.base.app _) (legOps_eqToHom P X ℓ j w)) ?_
  exact congrArg (fun t => L.base.app _ ((legOps P X ℓ).op j t)) hpre.symm

/-- **The next base map of a level** (blueprint `def:attachment-level-next-base` (2)): the morphism
of models `b' : λ_{ℓ+1}^* X → Op(B)` of `C_{ℓ+1}` with `F_ℓ^* b' = η_B ∘ b ∘ τ`, chosen once. It
exists because `η_B ∘ b ∘ τ` commutes with the operations of the fillers
(`thm:filling-model-morphisms`), and it is unique because restriction along `F_ℓ` is faithful
(`lem:restrict-faithful`). -/
noncomputable def AttachLevel.nextBase
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) :
    (modelCat (P.tower.chain.obj (ℓ + 1))).Hom (restrictModel (P.cocone.leg (ℓ + 1)) X)
      (L.nextObj hinj) :=
  Classical.choose (exists_hom_of_commutesWithOps (Y₁ := restrictModel (P.cocone.leg (ℓ + 1)) X)
    (Y₂ := L.nextObj hinj) (P.tower.free ℓ) (L.liftMap hinj) (L.liftMap_commutesWithOps hinj))

/-- **The lift equation** (blueprint `lem:attachment-tower-lift` (1), second half): if attaching
cells to models of `C_ℓ` is injective at the objects `S_{ℓ,j}`, then the next base map `b'` of a
level satisfies `F_ℓ^* b' = η_B ∘ b ∘ τ`. -/
theorem AttachLevel.nextBase_spec
    (hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (L : AttachLevel P X ℓ) :
    restrictModelHom (P.tower.chain.step ℓ) (L.nextBase hinj) = L.liftMap hinj :=
  Classical.choose_spec (exists_hom_of_commutesWithOps
    (Y₁ := restrictModel (P.cocone.leg (ℓ + 1)) X) (Y₂ := L.nextObj hinj) (P.tower.free ℓ)
    (L.liftMap hinj) (L.liftMap_commutesWithOps hinj))

/-- **The next base map is injective at the objects receiving a globe** (blueprint
`lem:attachment-tower-injective`). Suppose that attaching cells to models of `C_ℓ` is injective at
the objects receiving a globe; then it is injective at the objects `S_{ℓ,j}`, which receive globes,
and the next base map `b'` of a level `(X', b, L)` is defined. Then `b'` is injective at every
object `c` of `C_{ℓ+1}` that receives a globe. Such an object is `F_ℓ(c_0)`
(`lem:filling-bijective`) with `c_0` receiving a globe (`thm:receives-globe` (1)), and at `c_0` the
component of `F_ℓ^* b'` is `η_B ∘ b ∘ τ`: `τ` is a bijection, `b` is injective at `c_0` by the
definition of a level, and `η_B = e_B⁻¹ ∘ λ_0` is injective at `c_0` because `λ_0` is presented by
the operation complex of `B` (`lem:complex-injective-invariant`). -/
theorem AttachLevel.nextBase_injective (hℓ : AttachInjectiveAtGlobes (P.tower.chain.obj ℓ))
    (L : AttachLevel P X ℓ) (b : (P.tower.chain.obj (ℓ + 1)).cat.Obj)
    (hb : ReceivesGlobe (P.tower.chain.obj (ℓ + 1)) b) :
    Function.Injective ((L.nextBase (fun _ => hℓ _ (ParallelPair.receivesGlobe_obj _))).app b) := by
  have hinj : ∀ j, AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj :=
    fun _ => hℓ _ (ParallelPair.receivesGlobe_obj _)
  refine Exists.elim (IsFilling.obj_surjective ⟨P.tower.fillers ℓ, P.tower.free ℓ⟩ b)
    (fun T hT => ?_)
  subst hT
  have hT' : ReceivesGlobe (P.tower.chain.obj ℓ) T :=
    (IsFilling.receivesGlobe_iff ⟨P.tower.fillers ℓ, P.tower.free ℓ⟩ T).mpr hb
  let K := P.tower.fillers ℓ
  let B := L.opBase
  let hs := L.opSteps_injective hinj
  let τ := eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))
  -- The three factors `τ`, `b` and `η_B = e_B⁻¹ ∘ λ_0` are injective at `c_0`.
  have hτ : Function.Injective (τ.app T) := fun x x' hxx =>
    Eq.trans (congrArg (fun t : (modelCat (P.tower.chain.obj ℓ)).Hom _ _ => t.app T x)
        (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)))).symm
      (Eq.trans (congrArg ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)).symm).app T) hxx)
        (congrArg (fun t : (modelCat (P.tower.chain.obj ℓ)).Hom _ _ => t.app T x')
          (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
            (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)))))
  have hleg : Function.Injective ((opLeg K B 0).app T) :=
    (opComplex K B).injective_of_attachInjectiveAt (hℓ T hT')
  have hiso : Function.Injective ((opIso K B (P.tower.free ℓ) hs).inv.app T) :=
    fun y y' hyy => Eq.trans (Iso.hom_inv_app (opIso K B (P.tower.free ℓ) hs) T y).symm
      (Eq.trans (congrArg ((opIso K B (P.tower.free ℓ) hs).hom.app T) hyy)
        (Iso.hom_inv_app (opIso K B (P.tower.free ℓ) hs) T y'))
  have hspec : ∀ y, (L.nextBase hinj).app ((P.tower.chain.step ℓ).functor.obj T) y
      = (L.liftMap hinj).app T y := fun y =>
    congrArg (fun t : (modelCat (P.tower.chain.obj ℓ)).Hom
      (restrictModel (P.tower.chain.step ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X))
      (restrictModel (P.tower.chain.step ℓ) (L.nextObj hinj)) => t.app T y) (L.nextBase_spec hinj)
  intro x x' hxx
  have h₁ : (L.liftMap hinj).app T x = (L.liftMap hinj).app T x' :=
    Eq.trans (hspec x).symm (Eq.trans hxx (hspec x'))
  exact hτ (L.base_injective T hT' (hleg (hiso h₁)))

end AttachLevel

end HomotopyHypothesis.Model
