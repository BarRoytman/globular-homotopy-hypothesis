import HomotopyHypothesis.ComplexRestriction.TowerAttachLevel

/-!
# The attachment tower

This file formalizes the levels of the attachment tower (`def:attachment-tower-levels`) and the
attachment tower with its presentations (`def:attachment-tower`), from the subsection "The
attachment tower" (`sec:restriction-towers-attach`) of the blueprint section "Towers". A level is in
`TowerAttachLevel.lean`.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with chain `C = C_0 → C_1 → ⋯`,
steps `F_ℓ`, filler data `K_ℓ` and legs `λ_ℓ : C_ℓ → D`; suppose that attaching cells to models of
`C` is injective at the objects receiving a globe, and let `L` be cell data on a model `X` of `D`
(the variable `z` in the code). The attachment tower is the lax system of models `X'^{(ℓ)}` of the
stages `C_ℓ`, with maps `x_ℓ : X'^{(ℓ)} → F_ℓ^* X'^{(ℓ+1)}` and base maps
`b_ℓ : λ_ℓ^* X → X'^{(ℓ)}`, built by recursion on its levels.
* Level `0` is the triple of `λ_0^* X`, its identity, and the restriction `λ_0^* L`, the cells to
  attach at the first step (`AttachLevel.zero`).
* Level `ℓ + 1` is the next level of level `ℓ`: its next stage, its next base map, which is
  injective at the objects receiving a globe, and the empty cell data (`AttachLevel.next`,
  `attachLevel`).
* The maps `x_ℓ` are the units of the operation models (`attachTower`), presented by the operation
  complexes pushed to the operation models (`attachTowerComplex`).

Carrying the cells to attach inside a level makes the recursion uniform. The recursion carries the
injectivity of `b_ℓ` at every object of `C_ℓ` receiving a globe, which the next level needs
(`lem:attachment-tower-injective`). The declarations of a level take hypotheses on its stage only;
the recursion derives them from the hypothesis on `C`: attaching cells to models of every stage
`C_ℓ` is injective at the objects receiving a globe (`thm:restriction-finite-tower` (2)), in
particular at the objects `S_{ℓ,j}` of the pairs of `K_ℓ` (`cor:tower-step-injective`).

## Background

Lax systems along a tower are `LaxSystem` (`def:lax-system`, in `Restriction/LaxSystem.lean`). The
operation complex `opComplex K B` presents the leg `λ_0` of the operation tower of an operation base
`B` (`def:operation-tower-complex`, in `OpTower.lean`); it is pushed along the inverse of the
isomorphism `opIso` of the operation model (`def:operation-model`, in `OpModel.lean`;
`def:presentation-push`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section AttachTower

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

variable {P : RelCellular F} {X : Mod D} {ℓ : Nat}

/-- **The next level** of a level `(X', b, L)` at `ℓ` (blueprint `def:attachment-tower-levels`),
when attaching cells to models of `C_ℓ` is injective at the objects receiving a globe: the triple of
the next stage `Op(B)`, the next base map `b'`, which is injective at the objects receiving a globe
(`lem:attachment-tower-injective`), and the empty cell data. -/
noncomputable def AttachLevel.next (hℓ : AttachInjectiveAtGlobes (P.tower.chain.obj ℓ))
    (L : AttachLevel P X ℓ) : AttachLevel P X (ℓ + 1) where
  obj := L.nextObj (fun _ => hℓ _ (ParallelPair.receivesGlobe_obj _))
  base := L.nextBase (fun _ => hℓ _ (ParallelPair.receivesGlobe_obj _))
  extra := CellData.empty _
  base_injective := L.nextBase_injective hℓ

/-- **Level `0` of the attachment tower** (blueprint `def:attachment-tower-levels`): the triple of
the model `λ_0^* X`, its identity, and the restriction `λ_0^* L` of the cell data `L` on `X`
(`def:cell-data-restrict`). -/
def AttachLevel.zero (P : RelCellular F) (X : Mod D) (z : CellData X.val) :
    AttachLevel P X 0 where
  obj := restrictModel (P.cocone.leg 0) X
  base := (modelCat _).id _
  extra := CellData.restrictAlong (P.cocone.leg 0) z
  base_injective _ _ _ _ h := h

/-- **The levels of the attachment tower** of cell data `L` on a model `X` of `D` (blueprint
`def:attachment-tower-levels`), when attaching cells to models of `C` is injective at the objects
receiving a globe, by recursion: level `0`, then the next level of each level, which is defined
because attaching cells to models of every stage is injective at the objects receiving a globe
(`thm:restriction-finite-tower` (2)). -/
noncomputable def attachLevel (hC : AttachInjectiveAtGlobes C) (P : RelCellular F)
    (X : Mod D) (z : CellData X.val) : (ℓ : Nat) → AttachLevel P X ℓ
  | 0 => AttachLevel.zero P X z
  | ℓ + 1 => (attachLevel hC P X z ℓ).next (P.tower.attachInjective_upTo hC ℓ)

/-- **The attachment tower** of `L` on `X` (blueprint `def:attachment-tower` (1)): the lax system
along the chain of `P` (`def:lax-system`) with the models `X'^{(ℓ)}` of the levels and the units
`x_ℓ : X'^{(ℓ)} → F_ℓ^* X'^{(ℓ+1)}`. -/
noncomputable def attachTower (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D)
    (z : CellData X.val) : LaxSystem P.tower.chain where
  obj ℓ := (attachLevel hC P X z ℓ).obj
  map ℓ := (attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ)

/-- **The presentation of `x_ℓ`** (blueprint `def:attachment-tower` (2)): the operation complex of
the operation base of level `ℓ` (`def:operation-tower-complex`), pushed along the inverse
`e_B⁻¹ : (X'^{(ℓ)})^{(∞)} ≅ F_ℓ^* X'^{(ℓ+1)}` of the isomorphism of its operation model
(`def:presentation-push`). It presents `e_B⁻¹ ∘ λ_0`, which is `x_ℓ` by definition. -/
noncomputable def attachTowerComplex (hC : AttachInjectiveAtGlobes C) (P : RelCellular F)
    (X : Mod D) (z : CellData X.val) (ℓ : Nat) :
    RelCellComplex ((attachTower hC P X z).map ℓ) :=
  (opComplex (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase).pushIso
    (opIso (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase (P.tower.free ℓ)
      ((attachLevel hC P X z ℓ).opSteps_injective (P.tower.stepInjective hC ℓ))).symm

end AttachTower

end HomotopyHypothesis.Model
