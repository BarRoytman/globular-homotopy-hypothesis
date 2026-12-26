import HomotopyHypothesis.ComplexRestriction.TowerAttach
import HomotopyHypothesis.ComplexRestriction.TowerCounting
import HomotopyHypothesis.Restriction.GlueHom

/-!
# The base map and the cells of a gluing of the attachment tower

This file formalizes the glued base map and the glued cells (`def:attachment-tower-glue`), their
properties (`lem:attachment-tower-glue`), and the naturality of the operations of a step
(`lem:attachment-tower-lift` (2)), from the subsection "The attachment tower"
(`sec:restriction-towers-attach`) of the blueprint section "Towers". The attachment property,
`thm:attachment-tower`, is in `TowerAttachUniversal.lean`.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with stages `C_ℓ`, steps `F_ℓ`
and legs `λ_ℓ : C_ℓ → D`; suppose that attaching cells to models of `C` is injective at the objects
receiving a globe, and let `X'^{(ℓ)}`, `b_ℓ : λ_ℓ^* X → X'^{(ℓ)}` and
`x_ℓ : X'^{(ℓ)} → F_ℓ^* X'^{(ℓ+1)}` be the attachment tower of cell data `L` on a model `X` of `D`
(code variable `z`), with set `A`, dimensions `dim a` and boundary data `β_a`. Let `Z` be a model of
`D` with a compatible family `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z` (`def:lax-compatible-family`), as a gluing
of the tower provides (`thm:glue-exists`).
* The operations `θ^{X,ℓ}` of step `ℓ` are natural in the model (`legOps_natural`).
* The family `v_ℓ ∘ b_ℓ : λ_ℓ^* X → λ_ℓ^* Z` is compatible along the tower, by the lift equation
  `F_ℓ^* b_{ℓ+1} = x_ℓ ∘ b_ℓ ∘ τ` (`attachTower_base_compat`), so it is the family of restrictions
  of exactly one morphism `b_∞ : X → Z` (`glueBase`, `glueBase_spec`, by `cor:glue-hom`).
* For `a ∈ A`, the extra cell of the operation model of level `0`, carried into `F^* Z` by the
  restricted leg at `1` and read in `Z`, is the glued cell `c_{∞,a}` of `Z` (`glueCell`).
* `F_{<0}^* v_0` is `F^* b_∞` up to the identification `F^* X = F_{<0}^* X'^{(0)}`
  (`attachTower_restrictLeg_zero`), and `∂c_{∞,a} = b_∞(β_a)` (`glueCell_bdry`); a morphism
  `t : Z → T` carries `c_{∞,a}` to the cell read from the extra cell through `λ_1^* t ∘ v_1`
  (`glueCell_map`).

The boundary of an extra cell of an operation model is the image of its boundary datum under the
unit (`opExtraCell_bdry`), since the cell is attached at step `0` of the operation tower.

## Background

A family `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` out of a lax system with maps `i_ℓ` is compatible
(`LaxSystem.IsCompatible`, in `Restriction/LaxSystem.lean`) if `v_ℓ = F_ℓ^* v_{ℓ+1} ∘ i_ℓ` for every
`ℓ`, read along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`; its restriction to the bottom is the family
`F_{<ℓ}^* v_ℓ : F_{<ℓ}^* X^{(ℓ)} → F^* Z` (`LaxSystem.restrictLeg`). For models `Y` and `W` of
`D`, a family of morphisms `u_ℓ : λ_ℓ^* Y → λ_ℓ^* W` compatible along the tower is the family of
restrictions of exactly one morphism `Y → W` (`RelCellular.exists_hom_of_legs`, `cor:glue-hom`, in
`Restriction/GlueHom.lean`).
A cell of `F^* Y` is read as a cell of `Y` by `Y.cellOfRestrict F`, and back by `Y.cellToRestrict F`
(`def:cell-to-restrict`, in `Globular/RestrictCell.lean`); `Y.bdryToRestrict F n` reads a boundary
datum of `Y` in `F^* Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Transport

variable {A B : GlobularExtension} {G G' : GlobularFunctor A B}

/-- The identification `G^* T = G'^* T` along equal morphisms `h : G = G'`, at a cell `c` of
`G^* T`, reads `c` in `T` and then in `G'^* T` (`rem:restrict-transport-encoding`). -/
theorem eqToHom_restrictModel_cell (h : G = G') (T : Mod B) {n : Nat}
    (c : (restrictModel G T).val.Cell n) :
    (eqToHom (C := modelCat A) (congrArg (fun H => restrictModel H T) h)).app _ c
      = T.val.cellToRestrict G' (T.val.cellOfRestrict G c) := by
  subst h
  exact (T.val.cellToRestrict_cellOfRestrict G c).symm

/-- The same identification carries a boundary datum of `T` read along `G` to the same boundary
datum read along `G'` (`rem:restrict-transport-encoding`). -/
theorem bdryMap_eqToHom_bdryToRestrict (h : G = G') (T : Mod B) (n : Nat) (β : T.val.Bdry n) :
    Presheaf.Bdry.map (eqToHom (C := modelCat A) (congrArg (fun H => restrictModel H T) h)) n
        (T.val.bdryToRestrict G n β)
      = T.val.bdryToRestrict G' n β := by
  subst h
  exact Presheaf.Bdry.map_id _ n _

end Transport

section OpExtra

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)

/-- The boundary of an extra cell of an operation model is the image of its boundary datum under the
unit: for an index `a` of the extra cell data of `B`, with boundary datum `β_a`, the boundary of
`e_B⁻¹(λ_1(c_a))` in `F^* Op(B)` is `η_B(β_a)`, since `c_a` is attached at step `0` along `β_a` and
`e_B⁻¹ ∘ λ_1 ∘ i_0 = e_B⁻¹ ∘ λ_0 = η_B`. Used in the proof of blueprint `lem:attachment-tower-glue`
(3). -/
theorem opExtraCell_bdry (B : OpBase K) (hK : IsFillingBy K)
    (hs : ∀ (j : K.Index) (m : Nat), Function.Injective (((opChain K B).step m).app (K.pair j).obj))
    (a : B.extra.Index) :
    (restrictModel F (opModel K B hK hs)).val.bdryOf (B.extra.dim a) (opExtraCell K B hK hs a)
      = Presheaf.Bdry.map (opUnit K B hK hs) (B.extra.dim a) (B.extra.bdry a) := by
  refine Eq.trans (Presheaf.bdryOf_map (opIso K B hK hs).inv (B.extra.dim a) _).symm ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (opIso K B hK hs).inv (B.extra.dim a))
    (Presheaf.bdryOf_map (opLeg K B 1) (B.extra.dim a) _).symm) ?_
  refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map (opIso K B hK hs).inv (B.extra.dim a)
    (Presheaf.Bdry.map (opLeg K B 1) (B.extra.dim a) t)) ((opAttach K B 0).bdry_cell (Sum.inl a)))
        ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (opIso K B hK hs).inv (B.extra.dim a))
    (Presheaf.Bdry.map_comp (opLeg K B 1) ((opChain K B).step 0) (B.extra.dim a) _).symm) ?_
  refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map (opIso K B hK hs).inv (B.extra.dim a)
    (Presheaf.Bdry.map t (B.extra.dim a) (B.extra.bdry a)))
      ((modelChainCocone (opChain K B)).leg_step 0)) ?_
  exact (Presheaf.Bdry.map_comp (opIso K B hK hs).inv (opLeg K B 0) (B.extra.dim a) _).symm

end OpExtra

section Glue

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The operations of a step are natural** (blueprint `lem:attachment-tower-lift` (2)): for a
morphism of models `g : X → W` of `D`, the restriction `λ_ℓ^* g` commutes with the operations
`θ^{X,ℓ}` and `θ^{W,ℓ}` of step `ℓ`. The identifications `τ` are natural
(`rem:restrict-transport-encoding`), and `F_ℓ^*(λ_{ℓ+1}^* g)` commutes with the operations of the
fillers (`lem:restrict-commutes-operations`). -/
theorem legOps_natural (P : RelCellular F) {X W : Mod D} (g : (modelCat D).Hom X W)
    (ℓ : Nat) :
    CommutesWithOps (restrictModelHom (P.cocone.leg ℓ) g) (legOps P X ℓ) (legOps P W ℓ) := by
  intro j x
  have h1 := PresheafHom.congr_app (restrictModelHom_eqToHom (P.cocone.leg_step ℓ) g)
  have h2 := PresheafHom.congr_app (restrictModelHom_eqToHom (P.cocone.leg_step ℓ).symm g)
  show (restrictModelHom (P.cocone.leg ℓ) g).app _ ((eqToHom (C := modelCat _)
      (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))).app _
        ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) X).val).op j
          ((eqToHom (C := modelCat _)
            (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)).symm).app _ x)))
    = (eqToHom (C := modelCat _)
        (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ))).app _
        ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) W).val).op j
          ((eqToHom (C := modelCat _)
            (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm).app _
              ((restrictModelHom (P.cocone.leg ℓ) g).app _ x)))
  refine Eq.trans (h1 _ _).symm ?_
  refine congrArg ((eqToHom (C := modelCat _)
    (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ))).app _) ?_
  refine Eq.trans (restrictModelHom_commutesWithOps (P.tower.fillers ℓ)
    (restrictModelHom (P.cocone.leg (ℓ + 1)) g) j _) ?_
  exact congrArg
    ((fillerOpsOf (P.tower.fillers ℓ) (restrictModel (P.cocone.leg (ℓ + 1)) W).val).op j)
    (h2 _ _).symm

variable (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D) (z : CellData X.val)

/-- The family `v_ℓ ∘ b_ℓ : λ_ℓ^* X → λ_ℓ^* Z` is compatible along the tower, for a compatible
family `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z` out of the attachment tower:
`v_ℓ ∘ b_ℓ = F_ℓ^*(v_{ℓ+1} ∘ b_{ℓ+1})`, read through `τ`, from `v_ℓ = F_ℓ^* v_{ℓ+1} ∘ x_ℓ` and the
lift equation `F_ℓ^* b_{ℓ+1} = x_ℓ ∘ b_ℓ ∘ τ` (`lem:attachment-tower-lift` (1)). This is the proof
of blueprint `def:attachment-tower-glue`. -/
theorem attachTower_base_compat {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : (attachTower hC P X z).IsCompatible P v) (ℓ : Nat) :
    (modelCat _).comp (v ℓ) (attachLevel hC P X z ℓ).base = (modelCat _).comp
      (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)))
      ((modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ)
          ((modelCat _).comp (v (ℓ + 1)) (attachLevel hC P X z (ℓ + 1)).base))
        (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)).symm)) := by
  refine PresheafHom.ext (fun b x => ?_)
  have h1 := PresheafHom.congr_app
    ((attachLevel hC P X z ℓ).nextBase_spec (P.tower.stepInjective hC ℓ)) b
    ((eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ)).symm).app b x)
  have h2 := PresheafHom.congr_app (eqToHom_comp_symm (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G X) (P.cocone.leg_step ℓ))) b x
  refine Eq.trans (PresheafHom.congr_app (hv ℓ) b ((attachLevel hC P X z ℓ).base.app b x)) ?_
  refine congrArg (fun y => (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ))).app b
      ((v (ℓ + 1)).app _ y)) ?_
  refine Eq.trans ?_ h1.symm
  exact congrArg (fun y => ((attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ)).app b
    ((attachLevel hC P X z ℓ).base.app b y)) h2.symm

/-- **The glued base map** `b_∞ : X → Z` (blueprint `def:attachment-tower-glue` (1)): for a
compatible family `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z`, the morphism of models of `D` with
`λ_ℓ^* b_∞ = v_ℓ ∘ b_ℓ` for every `ℓ` (`cor:glue-hom`), chosen once. -/
noncomputable def glueBase {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : (attachTower hC P X z).IsCompatible P v) : (modelCat D).Hom X Z :=
  Classical.choose (RelCellular.exists_hom_of_legs P X
    (fun ℓ => (modelCat _).comp (v ℓ) (attachLevel hC P X z ℓ).base)
    (attachTower_base_compat hC P X z v hv))

/-- **The restrictions of the glued base map** (blueprint `lem:attachment-tower-glue` (1)):
`λ_ℓ^* b_∞ = v_ℓ ∘ b_ℓ` for every `ℓ`, for a compatible family `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z`. -/
theorem glueBase_spec {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : (attachTower hC P X z).IsCompatible P v) (ℓ : Nat) :
    restrictModelHom (P.cocone.leg ℓ) (glueBase hC P X z v hv)
      = (modelCat _).comp (v ℓ) (attachLevel hC P X z ℓ).base :=
  (Classical.choose_spec (RelCellular.exists_hom_of_legs P X
    (fun ℓ => (modelCat _).comp (v ℓ) (attachLevel hC P X z ℓ).base)
    (attachTower_base_compat hC P X z v hv))).left ℓ

/-- **The glued cells** (blueprint `def:attachment-tower-glue` (2)): for `a ∈ A`, the extra cell of
the operation model of the operation base of level `0`, a cell of
`F_0^* X'^{(1)} = F_{<1}^* X'^{(1)}`, carried into `F^* Z` by the restricted leg `F_{<1}^* v_1` and
read as a cell `c_{∞,a}` of `Z` of dimension `dim a`. -/
noncomputable def glueCell {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) (a : z.Index) : Z.val.Cell (z.dim a) :=
  Z.val.cellOfRestrict F (((attachTower hC P X z).restrictLeg P v 1).app _
    (opExtraCell (P.tower.fillers 0) (attachLevel hC P X z 0).opBase (P.tower.free 0)
      ((attachLevel hC P X z 0).opSteps_injective (P.tower.stepInjective hC 0)) a))

/-- **The restricted leg at `0` is the restriction of the glued base map** (blueprint
`lem:attachment-tower-glue` (2)): for a compatible family `v_ℓ`, `F_{<0}^* v_0 = F^* b_∞`, read
through the identification `F^* X = F_{<0}^* X'^{(0)}` of `λ_0 ∘ F_{<0} = F`. The base map of level
`0` is the identity, so `v_0 = λ_0^* b_∞` by `glueBase_spec`, and the identifications are natural
(`rem:restrict-transport-encoding`). -/
theorem attachTower_restrictLeg_zero {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : (attachTower hC P X z).IsCompatible P v) :
    (attachTower hC P X z).restrictLeg P v 0
      = (modelCat C).comp (restrictModelHom F (glueBase hC P X z v hv))
          (eqToHom (C := modelCat C) (congrArg (fun H => restrictModel H X) (P.legUpTo 0))) := by
  show (modelCat C).comp (eqToHom (C := modelCat C)
      (congrArg (fun G => restrictModel G Z) (P.legUpTo 0)))
      (restrictModelHom (chainUpTo P.tower.chain 0) (v 0)) = _
  refine Eq.trans (congrArg (fun u : (modelCat (P.tower.chain.obj 0)).Hom
      (restrictModel (P.cocone.leg 0) X) (restrictModel (P.cocone.leg 0) Z) =>
    (modelCat C).comp (eqToHom (C := modelCat C)
      (congrArg (fun G => restrictModel G Z) (P.legUpTo 0)))
      (restrictModelHom (chainUpTo P.tower.chain 0) u)) (glueBase_spec hC P X z v hv 0).symm) ?_
  exact restrictModelHom_eqToHom (P.legUpTo 0) (glueBase hC P X z v hv)

/-- **The boundaries of the glued cells** (blueprint `lem:attachment-tower-glue` (3)): for a
compatible family `v_ℓ`, `∂c_{∞,a} = b_∞(β_a)`. Read in `F^* Z`: the extra cell has as boundary the
image of `β_a` under the unit `x_0` (`opExtraCell_bdry`); the restricted leg at `1` after the
restriction of `x_0` is the restricted leg at `0` (`lem:lax-compatible-family-cocone`), which is
`F^* b_∞` (`attachTower_restrictLeg_zero`). -/
theorem glueCell_bdry {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : (attachTower hC P X z).IsCompatible P v) (a : z.Index) :
    Z.val.bdryOf (z.dim a) (glueCell hC P X z v a)
      = Presheaf.Bdry.map (glueBase hC P X z v hv) (z.dim a) (z.bdry a) := by
  refine Presheaf.bdryOf_cellOfRestrict F Z.val (z.dim a) _ _ ?_
  refine Eq.trans
    (Presheaf.bdryOf_map ((attachTower hC P X z).restrictLeg P v 1) (z.dim a) _).symm ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map ((attachTower hC P X z).restrictLeg P v 1) (z.dim a))
    (opExtraCell_bdry (P.tower.fillers 0) (attachLevel hC P X z 0).opBase (P.tower.free 0)
      ((attachLevel hC P X z 0).opSteps_injective (P.tower.stepInjective hC 0)) a)) ?_
  refine Eq.trans (Presheaf.Bdry.map_comp ((attachTower hC P X z).restrictLeg P v 1)
    ((attachLevel hC P X z 0).unit (P.tower.stepInjective hC 0)) (z.dim a) _).symm ?_
  refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t (z.dim a)
    ((attachLevel hC P X z 0).opBase.extra.bdry a))
    (LaxSystem.restrictLeg_step P (attachTower hC P X z) hv 0)) ?_
  refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t (z.dim a)
    ((attachLevel hC P X z 0).opBase.extra.bdry a)) (attachTower_restrictLeg_zero hC P X z v hv)) ?_
  refine Eq.trans (Presheaf.Bdry.map_comp (restrictModelHom F (glueBase hC P X z v hv))
    (eqToHom (C := modelCat C) (congrArg (fun H => restrictModel H X) (P.legUpTo 0))) (z.dim a)
      _) ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (restrictModelHom F (glueBase hC P X z v hv))
    (z.dim a)) (bdryMap_eqToHom_bdryToRestrict (P.legUpTo 0) X (z.dim a) (z.bdry a))) ?_
  exact Presheaf.bdryToRestrict_map F (glueBase hC P X z v hv) (z.dim a) (z.bdry a)

/-- A morphism of models `t : Z → T` of `D` carries a glued cell `c_{∞,a}` to the cell of `T` read
from the extra cell of level `0` through the restriction along `F_0` of `λ_1^* t ∘ v_1`, read along
`λ_1 ∘ F_{<1} = F`. Used in the existence part of the proof of blueprint `thm:attachment-tower`. -/
theorem glueCell_map {Z T : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) (t : (modelCat D).Hom Z T) (a : z.Index) :
    t.app _ (glueCell hC P X z v a)
      = T.val.cellOfRestrict (GlobularFunctor.comp (P.cocone.leg 1) (chainUpTo P.tower.chain 1))
          ((restrictModelHom (P.tower.chain.step 0)
            ((modelCat _).comp (restrictModelHom (P.cocone.leg 1) t) (v 1))).app _
            (opExtraCell (P.tower.fillers 0) (attachLevel hC P X z 0).opBase (P.tower.free 0)
              ((attachLevel hC P X z 0).opSteps_injective (P.tower.stepInjective hC 0)) a)) := by
  refine Eq.trans (Presheaf.cellOfRestrict_map F t _) ?_
  refine Eq.trans (congrArg (T.val.cellOfRestrict F)
    (PresheafHom.congr_app (LaxSystem.restrictLeg_comp P (attachTower hC P X z) v t 1) _ _)) ?_
  refine Eq.trans (congrArg (T.val.cellOfRestrict F)
    (eqToHom_restrictModel_cell (P.legUpTo 1) T _)) ?_
  exact T.val.cellOfRestrict_cellToRestrict F _

end Glue

end HomotopyHypothesis.Model
