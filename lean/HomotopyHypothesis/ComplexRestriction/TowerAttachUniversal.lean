import HomotopyHypothesis.ComplexRestriction.TowerAttachLift

/-!
# A gluing of the attachment tower is an attachment

This file proves the blueprint theorem `thm:attachment-tower` (subsection "The attachment tower",
`sec:restriction-towers-attach`).

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with stages `C_ℓ`, steps `F_ℓ`
and legs `λ_ℓ`; suppose that attaching cells to models of `C` is injective at the objects receiving
a globe, and let `X'^{(ℓ)}`, `b_ℓ`, `x_ℓ` be the attachment tower of cell data `L` on a model `X` of
`D` (code variable `z`), with set `A` and boundary data `β_a`. Let `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z` be a
compatible family whose restrictions `F_{<ℓ}^* v_ℓ` form a colimit cocone (a gluing provides one,
`thm:glue-exists`). Then the glued base map `b_∞ : X → Z` attaches the glued cells `c_{∞,a}`,
`a ∈ A`, to `X` along `L` (`isAttachment_glue`; `b_∞` and `c_{∞,a}` are those of
`def:attachment-tower-glue`, in `TowerAttachGlue.lean`).

The proof is that of the blueprint. The boundaries are `glueCell_bdry`. For the universal property,
a morphism of models `g : X → W` and cells `y_a` of `W` with `∂y_a = g(β_a)` give the compatible
family `f_ℓ : X'^{(ℓ)} → λ_ℓ^* W` with `f_ℓ ∘ b_ℓ = λ_ℓ^* g` (`glueLift`, in
`TowerAttachLift.lean`), which glues to a morphism `t : Z → W` (`thm:glue-universal`). Existence:
`t ∘ b_∞ = g`, read at the leg `λ_0`, and `t(c_{∞,a}) = y_a` by the clause on the extra cells at
level `0`. Uniqueness: a morphism `t'` with both properties satisfies `λ_ℓ^* t' ∘ v_ℓ = f_ℓ` for
every `ℓ`, by the uniqueness clause of `thm:operation-model-universal` at each level, so `t' = t`.

## Background

The universal property of a gluing (`LaxSystem.glue_universal`, `thm:glue-universal`, in
`Restriction/GlueUniversal.lean`): for a family `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` out of a lax system whose
restrictions to the bottom form a colimit cocone, every compatible family `f_ℓ : X^{(ℓ)} → λ_ℓ^* T`
is `λ_ℓ^* t ∘ v_ℓ` for exactly one morphism `t : Z → T`. A morphism `i : X → X''` attaches cells
`c_a` along cell data `L` (`IsAttachment`, `def:is-attachment`, in `Models/Attach.lean`) if
`∂c_a = i(β_a)` for every `a`, and for every morphism `g : X → W` and all cells `y_a` of `W` with
`∂y_a = g(β_a)` there is exactly one `t : X'' → W` with `t ∘ i = g` and `t(c_a) = y_a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Main

variable {C D : GlobularExtension} {F : GlobularFunctor C D}
  (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D) (z : CellData X.val)

/-- **A gluing of the attachment tower is an attachment** (blueprint `thm:attachment-tower`). Let
`C` be a globular extension such that attaching cells to models of `C` is injective at the objects
receiving a globe, `P` a presentation of a relative cellular morphism `F : C → D`, `X` a model of
`D` and `L` cell data on `X`. Let `Z` be a model of `D` and `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z` a compatible
family out of the attachment tower of `L` on `X` whose restrictions `F_{<ℓ}^* v_ℓ` form a colimit
cocone of the restriction of the attachment tower to the bottom (`def:chain-colimit-unbundled`).
Then the glued base map `b_∞ : X → Z` attaches the glued cells `c_{∞,a}` to `X` along `L`
(`def:attachment-tower-glue`, `def:is-attachment`).

The boundaries are `glueCell_bdry`. Existence: the family `glueLift` of a morphism `g : X → W` and
cells `y_a` glues to `t : Z → W` (`thm:glue-universal`); `t ∘ b_∞ = g` holds after restriction along
`λ_0 = F`, which is faithful because `F` is surjective on objects (`thm:rel-cellular-bijective`,
`lem:restrict-faithful`), and `t(c_{∞,a}) = y_a` by the clause on the extra cells at level `0`.
Uniqueness: a morphism `t'` with both properties has the family `glueLift`, level by level, by the
uniqueness clause of each operation model, so `t' = t`. -/
theorem isAttachment_glue {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : (attachTower hC P X z).IsCompatible P v)
    (hZ : IsChainColimit (attachTower hC P X z).restrictObj (attachTower hC P X z).restrictStep
      ((attachTower hC P X z).restrictLeg P v)) :
    IsAttachment (glueBase hC P X z v hv) z (glueCell hC P X z v) := by
  refine ⟨glueCell_bdry hC P X z v hv, fun W g y hy => ?_⟩
  refine Exists.elim (LaxSystem.glue_universal P (attachTower hC P X z) v hZ W
    (fun ℓ => (glueLift hC P X z W g y hy ℓ).val) (glueLift_compatible hC P X z W g y hy))
    (fun t ht => ⟨t, ⟨?_, fun a => ?_⟩, fun t' ht' => ht.right t' (fun ℓ => ?_)⟩)
  · -- Existence: `t ∘ b_∞ = g`, after restriction along the leg `λ_0`.
    have hsurj0 : Function.Surjective (P.cocone.leg 0).functor.obj :=
      Eq.subst (motive := fun G : GlobularFunctor C D => Function.Surjective G.functor.obj)
        P.leg_zero.symm (IsRelativeCellular.obj_surjective ⟨P⟩)
    refine restrictModelHom_injective hsurj0 _ _ ?_
    refine Eq.trans (congrArg (fun u => (modelCat _).comp (restrictModelHom (P.cocone.leg 0) t) u)
      (glueBase_spec hC P X z v hv 0)) ?_
    exact Eq.trans (congrArg (fun u => (modelCat _).comp u (attachLevel hC P X z 0).base)
      (ht.left 0)) (glueLift hC P X z W g y hy 0).property
  · -- Existence: `t(c_{∞,a}) = y_a`, by the clause on the extra cells at level `0`.
    refine Eq.trans (glueCell_map hC P X z v t a) ?_
    refine Eq.trans (congrArg (fun u : (modelCat (P.tower.chain.obj 1)).Hom
        ((attachTower hC P X z).obj 1) (restrictModel (P.cocone.leg 1) W) =>
      W.val.cellOfRestrict (GlobularFunctor.comp (P.cocone.leg 1) (chainUpTo P.tower.chain 1))
        ((restrictModelHom (P.tower.chain.step 0) u).app _
          (opExtraCell (P.tower.fillers 0) (attachLevel hC P X z 0).opBase (P.tower.free 0)
            ((attachLevel hC P X z 0).opSteps_injective (P.tower.stepInjective hC 0)) a)))
        (ht.left 1)) ?_
    refine Eq.trans (congrArg (W.val.cellOfRestrict
      (GlobularFunctor.comp (P.cocone.leg 1) (chainUpTo P.tower.chain 1)))
        ((glueLift_succ_spec hC P X z W g y hy 0).left.right a)) ?_
    exact W.val.cellOfRestrict_cellToRestrict _ (y a)
  · -- Uniqueness: `λ_ℓ^* t' ∘ v_ℓ = f_ℓ`, by induction on `ℓ`.
    induction ℓ with
    | zero =>
      refine Eq.trans (congrArg
        (fun u => (modelCat _).comp (restrictModelHom (P.cocone.leg 0) t') u)
        (glueBase_spec hC P X z v hv 0).symm) ?_
      exact congrArg (restrictModelHom (P.cocone.leg 0)) ht'.left
    | succ ℓ ih =>
      refine (glueLift_succ_spec hC P X z W g y hy ℓ).right _ ⟨?_, fun a => ?_⟩
      · -- `F_ℓ^*(λ_{ℓ+1}^* t' ∘ v_{ℓ+1}) ∘ x_ℓ = τ⁻¹ ∘ λ_ℓ^* t' ∘ v_ℓ = τ⁻¹ ∘ f_ℓ`, by the
        -- compatibility of `v` at `ℓ` and the induction hypothesis.
        have hvℓ : (modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (v (ℓ + 1)))
            ((attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ))
            = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
                (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)).symm) (v ℓ) := by
          refine Eq.trans ?_ (congrArg (fun u => (modelCat _).comp (eqToHom
            (C := modelCat (P.tower.chain.obj ℓ))
              (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)).symm) u) (hv ℓ)).symm
          exact (congrArg (fun u => (modelCat _).comp u ((modelCat _).comp
            (restrictModelHom (P.tower.chain.step ℓ) (v (ℓ + 1)))
              ((attachLevel hC P X z ℓ).unit (P.tower.stepInjective hC ℓ))))
            (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
              (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)))).symm
        refine Eq.trans (congrArg (fun u => (modelCat _).comp
          (restrictModelHom (P.tower.chain.step ℓ)
            (restrictModelHom (P.cocone.leg (ℓ + 1)) t')) u) hvℓ) ?_
        refine Eq.trans (congrArg (fun u => (modelCat _).comp u (v ℓ))
          (restrictModelHom_eqToHom (P.cocone.leg_step ℓ).symm t').symm) ?_
        exact congrArg (fun u => (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) u) ih
      · -- The extra cells, which exist at level `0` only.
        cases ℓ with
        | zero =>
          have hya := Eq.trans (ht'.right a).symm (glueCell_map hC P X z v t' a)
          refine Eq.trans (W.val.cellToRestrict_cellOfRestrict
            (GlobularFunctor.comp (P.cocone.leg 1) (chainUpTo P.tower.chain 1)) _).symm ?_
          exact congrArg (W.val.cellToRestrict
            (GlobularFunctor.comp (P.cocone.leg 1) (chainUpTo P.tower.chain 1))) hya.symm
        | succ _ => exact Empty.elim a

end Main

end HomotopyHypothesis.Model
