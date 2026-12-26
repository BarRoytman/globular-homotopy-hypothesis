import HomotopyHypothesis.ComplexRestriction.TowerAttachReindex

/-!
# The reindexing of the restricted attachment tower is surjective

This file proves the surjectivity half of Step 5 of the proof of the blueprint theorem
`thm:restriction-tower-attachment` (subsection "The attachment tower",
`sec:restriction-towers-attach`), in the notation of `TowerAttachReindex.lean`.

The indices of `L` are reached by the cells attached at level `0`. Let `g = (k, j)` be a generator
of the tower and `w ∈ Z(F(a_g))` an element not of the form `b_∞(x)`, read at the arity
`b = F_{<k}^{-1}(S_{k,j})` of `g`. Counting from stage `k + 1` of the restriction of the tower to
the bottom (`lem:count-from-stage`; the steps are injective at `b`, which receives a globe), `w` is
one of the following (`attachTowerReindex_surjective`).
* The image of an element `x` of stage `k + 1`, the target `F_k^* X'^{(k+1)}` of the presentation of
  `x_k`, read at `S_{k,j}` along `F_{<k}(b) = S_{k,j}`. By `lem:new-elements` for the operation
  tower of level `k`, `e_B(x)` is the image in the colimit of an element of stage `0` or of a new
  element of a later stage, and the element of the corresponding pair cell is `w`
  (`attachPairElt_eq_of_leg`). In the first case the element of stage `0` carries no given value,
  since the element of the pair cell of an element carrying a given value is of the form `b_∞(x)`
  (`attachPairElt_old`, by the lift equation), so `w` comes from a pair cell of step `0`; in the
  second case it comes from a pair cell of a later step.
* The image of a new element of a stage `k + 1 + n + 1`: the element of a generated index of level
  `ℓ = k + 1 + n` whose generator `g''` of `Γ_{<ℓ}` has `gen_ℓ(g'') = g` (`genUpToEquiv_surjective`,
  `lem:finite-tower-generators` (3)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section AttachCount

variable {C D : GlobularExtension} {F : GlobularFunctor C D}
  (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D) (z : CellData X.val)
  {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
    (restrictModel (P.cocone.leg ℓ) Z))
  (hv : (attachTower hC P X z).IsCompatible P v)
  (hZ : IsChainColimit (attachTower hC P X z).restrictObj (attachTower hC P X z).restrictStep
    ((attachTower hC P X z).restrictLeg P v))

/-- If an element `w₁` of the operation tower of level `k` at `S_{k,j}` has, in the colimit, the
image under `e_B` of an element `x` of the target `F_k^* X'^{(k+1)}` of the presentation of `x_k`,
moved to `S_{k,j}` along `F_{<k}(F_{<k}^{-1}(S_{k,j})) = S_{k,j}`, then the element `attachPairElt`
of its pair cell is the image of `x` under the restricted leg at `k + 1`, read at the arity. Step 5
of the proof of blueprint `thm:restriction-tower-attachment`. -/
theorem attachPairElt_eq_of_leg (k m : Nat) (j : (P.tower.fillers k).Index)
    (w₁ : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj)
    (x : ((attachTower hC P X z).restrictObj (k + 1)).val.obj
      (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj))
    (hq : (opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m).app _ w₁
      = (opIso (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
          ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k))).hom.app _
          ((restrictModel (P.tower.chain.step k)
            ((attachTower hC P X z).obj (k + 1))).val.restrict
            (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj).symm) x)) :
    attachPairElt hC P X z v k m j w₁ = (restrictModel F Z).val.restrict
      (eqToHom (P.genArity_eq k j)) (((attachTower hC P X z).restrictLeg P v (k + 1)).app _ x) := by
  refine Eq.trans (attachPairElt_eq_restrictLeg hC P X z v k m j w₁) ?_
  refine congrArg (fun t => (restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j))
    (((attachTower hC P X z).restrictLeg P v (k + 1)).app _ t)) ?_
  let e := opIso (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
    ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k))
  refine Eq.trans (((attachTowerComplex hC P X z k).cocone.leg m).naturality _ w₁) ?_
  refine Eq.trans (congrArg ((restrictModel (P.tower.chain.step k)
    ((attachTower hC P X z).obj (k + 1))).val.restrict
      (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)))
    (Eq.trans (congrArg (e.inv.app _) hq) (Iso.inv_hom_app e _
      ((restrictModel (P.tower.chain.step k) ((attachTower hC P X z).obj (k + 1))).val.restrict
        (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj).symm) x)))) ?_
  exact Presheaf.restrict_eqToHom_symm
    (restrictModel (P.tower.chain.step k) ((attachTower hC P X z).obj (k + 1))).val
    (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj) x

/-- The element of the pair cell of an element carrying a given value is of the form `b_∞(x)`: such
an element is `b_k(x')`, its image under the unit `x_k` is `b_{k+1}` of `x'` moved along
`λ_{k+1} ∘ F_k = λ_k` (the lift equation, `lem:attachment-tower-lift` (1)), and
`v_{k+1} ∘ b_{k+1} = λ_{k+1}^* b_∞` (`lem:attachment-tower-glue` (1)). Step 5 of the proof of
blueprint `thm:restriction-tower-attachment`. -/
theorem attachPairElt_old (k : Nat) (j : (P.tower.fillers k).Index)
    (w₁ : (attachLevel hC P X z k).opBase.base.val.obj ((P.tower.fillers k).pair j).obj)
    (hold : (attachLevel hC P X z k).opBase.old j w₁) :
    ∃ x'', (glueBase hC P X z v hv).app _ x'' = attachPairElt hC P X z v k 0 j w₁ := by
  obtain ⟨x', hx'⟩ := hold
  subst hx'
  let x'' := (eqToHom (C := modelCat (P.tower.chain.obj k))
    (congrArg (fun G => restrictModel G X) (P.cocone.leg_step k)).symm).app _ x'
  refine ⟨X.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩).symm) x'', ?_⟩
  refine Eq.trans ((glueBase hC P X z v hv).naturality _ x'') ?_
  refine congrArg (Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩).symm)) ?_
  refine Eq.trans (PresheafHom.congr_app (glueBase_spec hC P X z v hv (k + 1)) _ x'') ?_
  refine congrArg ((v (k + 1)).app _) ?_
  refine Eq.trans (PresheafHom.congr_app
    ((attachLevel hC P X z k).nextBase_spec (P.tower.stepInjective hC k)) _ x'') ?_
  exact congrArg (fun t => ((attachLevel hC P X z k).unit (P.tower.stepInjective hC k)).app _
    ((attachLevel hC P X z k).base.app _ t))
    (PresheafHom.congr_app (eqToHom_comp_symm (C := modelCat (P.tower.chain.obj k))
      (congrArg (fun G => restrictModel G X) (P.cocone.leg_step k))) _ x')

include hZ in
/-- **The reindexing of the restricted attachment tower is surjective** (Step 5 of the proof of
blueprint `thm:restriction-tower-attachment`). -/
theorem attachTowerReindex_surjective :
    Function.Surjective (attachTowerReindex hC P X z v hv hZ) := by
  intro t
  match t with
  | Sum.inl e => exact ⟨⟨0, Sum.inl ⟨0, Sum.inl e⟩⟩, rfl⟩
  | Sum.inr ⟨⟨k, j⟩, ⟨w, hw⟩⟩ =>
    have hb := P.objSect_pair_receivesGlobe k j
    have hcount := count_from_stage hZ (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj)
      (k + 1) (fun n _ => attachTower_restrictStep_injective hC P X z n
        ((P.tower.restrictsComplexes_upTo hC n).right _ (GlobularFunctor.receivesGlobe_obj _ hb)))
    obtain ⟨s₀, hs₀⟩ := hcount.right
      ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j).symm) w)
    match s₀, hs₀ with
    | Sum.inl x, hx =>
      have hwx : w = (restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j))
          (((attachTower hC P X z).restrictLeg P v (k + 1)).app _ x) :=
        Eq.trans (Presheaf.restrict_eqToHom_symm (restrictModel F Z).val (P.genArity_eq k j) w).symm
          (congrArg ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j))) hx.symm)
      have hspec := newEltMap_spec (modelChainCocone_isColimit
        (opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase))
        ((P.tower.fillers k).pair j).obj
        (fun n _ => (attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k) j n)
      by_cases hq : ∃ w₁, (opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase 0).app _ w₁
          = (opIso (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
              ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k))).hom.app _
              ((restrictModel (P.tower.chain.step k)
                ((attachTower hC P X z).obj (k + 1))).val.restrict
                (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj).symm) x)
      · obtain ⟨w₁, hw₁⟩ := hq
        by_cases hold : (attachLevel hC P X z k).opBase.old j w₁
        · refine (hw ?_).elim
          obtain ⟨x'', hx''⟩ := attachPairElt_old hC P X z v hv k j w₁ hold
          exact ⟨x'', Eq.trans hx'' (Eq.trans (attachPairElt_eq_of_leg hC P X z v k 0 j w₁ x hw₁)
            hwx.symm)⟩
        · refine ⟨⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w₁, hold⟩⟩⟩⟩, ?_⟩
          refine Eq.trans (attachTowerReindex_pair_zero hC P X z v hv hZ k j w₁ hold) ?_
          refine attachIdx_inr_eq (Γ := P.genSystem) (j := glueBase hC P X z v hv) (z := z)
            rfl _ _ ?_
          exact Eq.trans (Presheaf.restrict_eqToHom_self _ _ _)
            (Eq.trans hwx (attachPairElt_eq_of_leg hC P X z v k 0 j w₁ x hw₁).symm)
      · obtain ⟨⟨m', ⟨w₁, hw₁⟩⟩, hu⟩ := hspec.right.right _ hq
        have hw₁' : ¬ imageAt (P.tower.fillers k)
            (opStep (P.tower.fillers k) (attachLevel hC P X z k).opBase m').map j w₁ :=
          fun h' => hw₁ ((image_step_iff (P.tower.fillers k) (attachLevel hC P X z k).opBase
            m' j w₁).mpr h')
        refine ⟨⟨k, Sum.inl ⟨m' + 1, ⟨j, ⟨w₁, hw₁'⟩⟩⟩⟩, ?_⟩
        refine Eq.trans (attachTowerReindex_pair_succ hC P X z v hv hZ k m' j w₁ hw₁') ?_
        refine attachIdx_inr_eq (Γ := P.genSystem) (j := glueBase hC P X z v hv) (z := z)
          rfl _ _ ?_
        exact Eq.trans (Presheaf.restrict_eqToHom_self _ _ _)
          (Eq.trans hwx (attachPairElt_eq_of_leg hC P X z v k (m' + 1) j w₁ x hu).symm)
    | Sum.inr ⟨n, ⟨x₂, hx₂⟩⟩, hx =>
      have hk : k < k + 1 + n :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) n)
      obtain ⟨g', hg'⟩ := P.tower.genUpToEquiv_surjective (k + 1 + n) ⟨k, j⟩ hk
      have harity : (P.tower.genUpTo (k + 1 + n)).arity g'
          = P.tower.objSect.r k ((P.tower.fillers k).pair j).obj :=
        Eq.trans (P.tower.genUpToEquiv_arity (k + 1 + n) g')
          (congrArg (fun g : P.tower.Gen => P.tower.objSect.r g.1 g.pair.obj) hg')
      have hw₂ : ¬ ∃ x, ((attachTower hC P X z).map (k + 1 + n)).app _ x
          = ((attachTower hC P X z).restrictObj (k + 1 + n + 1)).val.restrict
              (eqToHom harity) x₂ := fun h' =>
        hx₂ (PresheafHom.exists_app_of_restrict_eqToHom
          ((attachTower hC P X z).restrictStep (k + 1 + n)) harity x₂ h')
      refine ⟨⟨k + 1 + n, Sum.inr ⟨g', ⟨_, hw₂⟩⟩⟩, ?_⟩
      refine Eq.trans (attachTowerReindex_gen hC P X z v hv hZ (k + 1 + n) g' _ hw₂) ?_
      refine attachIdx_inr_eq (Γ := P.genSystem) (j := glueBase hC P X z v hv) (z := z)
        hg' _ _ ?_
      refine Eq.trans ?_ (congrArg ((restrictModel F Z).val.restrict (eqToHom (Eq.trans
        (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity (k + 1 + n) g').symm)))
        (Eq.trans (((attachTower hC P X z).restrictLeg P v (k + 1 + n + 1)).naturality
          (eqToHom harity) x₂)
          (congrArg ((restrictModel F Z).val.restrict (eqToHom harity)) hx))).symm
      refine Eq.trans ?_ (Presheaf.restrict_eqToHom_trans (restrictModel F Z).val _ _ _).symm
      refine Eq.trans ?_ (Presheaf.restrict_eqToHom_trans (restrictModel F Z).val _ _ _).symm
      exact (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ w).symm

end AttachCount

end HomotopyHypothesis.Model
