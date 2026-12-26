import HomotopyHypothesis.ComplexRestriction.TowerAttachReindex

/-!
# The reindexing of the restricted attachment tower is injective

This file proves the injectivity half of Step 5 of the proof of the blueprint theorem
`thm:restriction-tower-attachment` (subsection "The attachment tower",
`sec:restriction-towers-attach`), in the notation of `TowerAttachReindex.lean`.

Two indices of the tower index set with the same image under the reindexing are either indices of
`L`, which are told apart by themselves, or have the same generator `g = (k, j)` and, read at its
arity `b = F_{<k}^{-1}(S_{k,j})`, the same element of `F^* Z` (`attachTowerReindex_injective`).
* Two pair cells of level `k`: their elements in the operation tower have the same image in its
  colimit, since `v_{k+1}` and the isomorphism of the operation model are injective
  (`attachPairElt_leg_eq`); so they are the same pair cell, because the leg `λ_0` is injective at
  `S_{k,j}` and the new elements of the stages are carried injectively, outside the image of `λ_0`
  (`lem:new-elements`).
* A pair cell of level `k` and a generated index of a level `ℓ`, which is greater than `k`
  (`lem:finite-tower-generators` (1)): the first element lies in stage `k + 1` of the restriction to
  the bottom and the second is new at stage `ℓ + 1`, which is impossible since the restricted legs
  are injective at `b` (`attachPair_ne_gen`).
* Two generated indices of levels `ℓ` and `ℓ'`: both elements are new, at the stages `ℓ + 1` and
  `ℓ' + 1`, so `ℓ = ℓ'`, and the generators of `Γ_{<ℓ}` (`lem:finite-tower-generators` (2)) and the
  elements agree (`attachGen_eq`).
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

include hZ in
/-- Two pair cells of level `k` for the same index `j` whose elements `attachPairElt` agree have
elements `w`, `w'` in the operation tower with `λ_m(w) = λ_{m'}(w')` in its colimit: `v_{k+1}` is
injective at `F_k(S_{k,j})` (`attachTower_v_injective`), and so is the isomorphism of the operation
model. Step 5 of the proof of blueprint `thm:restriction-tower-attachment`. -/
theorem attachPairElt_leg_eq (k : Nat) (j : (P.tower.fillers k).Index) {m m' : Nat}
    {w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj}
    {w' : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m').val.obj
      ((P.tower.fillers k).pair j).obj}
    (h : attachPairElt hC P X z v k m j w = attachPairElt hC P X z v k m' j w') :
    (opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m).app _ w
      = (opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m').app _ w' := by
  have h1 := Eq.trans (attachPairElt_spec hC P X z v k m j w).symm
    (Eq.trans (congrArg (Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩))) h)
      (attachPairElt_spec hC P X z v k m' j w'))
  have h2 := attachTower_v_injective hC P X z v hZ k j h1
  let e := opIso (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
    ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k))
  exact Eq.trans (Iso.hom_inv_app e _
      ((opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m).app _ w)).symm
    (Eq.trans (congrArg (e.hom.app _) h2) (Iso.hom_inv_app e _
      ((opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m').app _ w')))

include hZ in
/-- A pair cell and a generated index are never sent to the same index (Step 5 of the proof of
blueprint `thm:restriction-tower-attachment`): read at `b = F_{<k}^{-1}(S_{k,j})`, the element of
the pair cell of level `k` lies in stage `k + 1` of the restriction to the bottom, and the element
of the generated index of level `ℓ > k` is new at stage `ℓ + 1`; but an element of stage `ℓ + 1`
with the same image as an element of stage `k + 1` comes from stage `ℓ`, since the restricted legs
are injective at `b`, which receives a globe. -/
theorem attachPair_ne_gen (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj)
    (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w₂ : (restrictModel (P.tower.chain.step ℓ) ((attachTower hC P X z).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (hw₂ : ¬ ∃ x, ((attachTower hC P X z).map ℓ).app _ x = w₂)
    (hg : (⟨k, j⟩ : P.tower.Gen) = P.tower.genUpToEquiv ℓ g')
    (hww : Z.val.restrict (eqToHom (congrArg (fun g => F.obj (P.genSystem.arity g)) hg))
      (attachGenElt hC P X z v ℓ g' w₂) = attachPairElt hC P X z v k m j w) : False := by
  have hk : k < ℓ :=
    Eq.subst (motive := fun g : P.tower.Gen => g.1 < ℓ) hg.symm (P.tower.genUpToEquiv_level ℓ g')
  have harity : (P.tower.genUpTo ℓ).arity g'
      = P.tower.objSect.r k ((P.tower.fillers k).pair j).obj :=
    Eq.trans (P.tower.genUpToEquiv_arity ℓ g')
      (congrArg (fun g : P.tower.Gen => P.tower.objSect.r g.1 g.pair.obj) hg.symm)
  have hb := P.objSect_pair_receivesGlobe k j
  -- The two elements, read at `b` in the restriction of the tower to the bottom.
  have hx : ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
        (((attachTowerComplex hC P X z k).cocone.leg m).app _
          (((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.restrict
            (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)) w))
      = ((attachTower hC P X z).restrictLeg P v (ℓ + 1)).app _
          (((attachTower hC P X z).restrictObj (ℓ + 1)).val.restrict (eqToHom harity.symm) w₂) := by
    refine Eq.trans (Presheaf.restrict_eqToHom_back (restrictModel F Z).val (P.genArity_eq k j)
      (attachPairElt_eq_restrictLeg hC P X z v k m j w).symm).symm ?_
    refine Eq.trans (congrArg ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j).symm))
      hww.symm) ?_
    refine Eq.trans (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _) ?_
    refine Eq.trans (Presheaf.restrict_eqToHom_trans Z.val _ _ _) ?_
    refine Eq.trans (congrArg (Z.val.restrict _)
      (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _)) ?_
    refine Eq.trans (Presheaf.restrict_eqToHom_trans Z.val _ _ _) ?_
    refine Eq.trans ?_ (((attachTower hC P X z).restrictLeg P v (ℓ + 1)).naturality _ w₂).symm
    exact (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val harity.symm _).symm
  refine Exists.elim (exists_step_of_leg_eq hZ.leg_step (Nat.succ_le_of_lt hk)
    (hZ.leg_injective _ (ℓ + 1) (fun n _ => attachTower_restrictStep_injective hC P X z n
      ((P.tower.restrictsComplexes_upTo hC n).right _ (GlobularFunctor.receivesGlobe_obj _ hb))))
    _ _ hx) (fun x' hx' => hw₂ ?_)
  exact PresheafHom.exists_app_of_restrict_eqToHom ((attachTower hC P X z).restrictStep ℓ)
    harity.symm w₂ ⟨x', hx'⟩

include hZ in
/-- Two generated indices sent to the same index are equal (Step 5 of the proof of blueprint
`thm:restriction-tower-attachment`): read at the arity `b` of their common generator, both elements
are new, at the stages `ℓ + 1` and `ℓ' + 1`; the restricted legs are injective at `b`, so `ℓ = ℓ'`,
the generators of `Γ_{<ℓ}` agree (`genUpToEquiv_injective`, `lem:finite-tower-generators` (2)), and
so do the elements. -/
theorem attachGen_eq (ℓ ℓ' : Nat) (g' : (P.tower.genUpTo ℓ).Gen) (g'' : (P.tower.genUpTo ℓ').Gen)
    (w₂ : (restrictModel (P.tower.chain.step ℓ) ((attachTower hC P X z).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (w₂' : (restrictModel (P.tower.chain.step ℓ') ((attachTower hC P X z).obj (ℓ' + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ').obj ((P.tower.genUpTo ℓ').arity g'')))
    (hw₂ : ¬ ∃ x, ((attachTower hC P X z).map ℓ).app _ x = w₂)
    (hw₂' : ¬ ∃ x, ((attachTower hC P X z).map ℓ').app _ x = w₂')
    (hg : P.tower.genUpToEquiv ℓ g' = P.tower.genUpToEquiv ℓ' g'')
    (hww : Z.val.restrict (eqToHom (congrArg (fun g => F.obj (P.genSystem.arity g)) hg))
      (attachGenElt hC P X z v ℓ' g'' w₂') = attachGenElt hC P X z v ℓ g' w₂) :
    (⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩ :
        (attachTower hC P X z).towerIdx P (attachTowerComplex hC P X z))
      = ⟨ℓ', Sum.inr ⟨g'', ⟨w₂', hw₂'⟩⟩⟩ := by
  have harity₁ : (P.tower.genUpTo ℓ).arity g'
      = P.tower.objSect.r (P.tower.genUpToEquiv ℓ g').1 (P.tower.genUpToEquiv ℓ g').pair.obj :=
    P.tower.genUpToEquiv_arity ℓ g'
  have harity₂ : (P.tower.genUpTo ℓ').arity g''
      = P.tower.objSect.r (P.tower.genUpToEquiv ℓ g').1 (P.tower.genUpToEquiv ℓ g').pair.obj :=
    Eq.trans (P.tower.genUpToEquiv_arity ℓ' g'')
      (congrArg (fun g : P.tower.Gen => P.tower.objSect.r g.1 g.pair.obj) hg.symm)
  have hb : ReceivesGlobe C
      (P.tower.objSect.r (P.tower.genUpToEquiv ℓ g').1 (P.tower.genUpToEquiv ℓ g').pair.obj) :=
    Eq.subst (motive := fun c => ReceivesGlobe C c) (P.genArity_eq _ _)
      (P.genArity_receivesGlobe (P.tower.genUpToEquiv ℓ g'))
  have hx : ((attachTower hC P X z).restrictLeg P v (ℓ + 1)).app _
        (((attachTower hC P X z).restrictObj (ℓ + 1)).val.restrict (eqToHom harity₁.symm) w₂)
      = ((attachTower hC P X z).restrictLeg P v (ℓ' + 1)).app _
        (((attachTower hC P X z).restrictObj (ℓ' + 1)).val.restrict
          (eqToHom harity₂.symm) w₂') := by
    refine Eq.trans (((attachTower hC P X z).restrictLeg P v (ℓ + 1)).naturality _ w₂) ?_
    refine Eq.trans (congrArg ((restrictModel F Z).val.restrict (eqToHom harity₁.symm))
      (Presheaf.restrict_eqToHom_back (restrictModel F Z).val
        (Eq.trans (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity ℓ g').symm) rfl).symm) ?_
    refine Eq.trans (congrArg (fun y => (restrictModel F Z).val.restrict (eqToHom harity₁.symm)
      ((restrictModel F Z).val.restrict
        (eqToHom (Eq.trans (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity ℓ g').symm).symm) y))
      hww.symm) ?_
    refine Eq.trans (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _) ?_
    refine Eq.trans (congrArg (Z.val.restrict _)
      (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _)) ?_
    refine Eq.trans (congrArg (fun y => Z.val.restrict _ (Z.val.restrict _ (Z.val.restrict _ y)))
      (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _)) ?_
    refine Eq.trans (congrArg (fun y => Z.val.restrict _ (Z.val.restrict _ y))
      (Presheaf.restrict_eqToHom_trans Z.val _ _ _)) ?_
    refine Eq.trans (congrArg (Z.val.restrict _) (Presheaf.restrict_eqToHom_trans Z.val _ _ _)) ?_
    refine Eq.trans (Presheaf.restrict_eqToHom_trans Z.val _ _ _) ?_
    refine Eq.trans ?_ (((attachTower hC P X z).restrictLeg P v (ℓ' + 1)).naturality _ w₂').symm
    exact (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val harity₂.symm _).symm
  have hinj := fun N : Nat => hZ.leg_injective _ (N + 1)
    (fun n _ => attachTower_restrictStep_injective hC P X z n
      ((P.tower.restrictsComplexes_upTo hC n).right _ (GlobularFunctor.receivesGlobe_obj _ hb)))
  rcases Nat.lt_trichotomy ℓ ℓ' with hlt | heq | hgt
  · refine (hw₂' ?_).elim
    refine Exists.elim
      (exists_step_of_leg_eq hZ.leg_step (Nat.succ_le_of_lt hlt) (hinj ℓ') _ _ hx)
      (fun x' hx' => ?_)
    exact PresheafHom.exists_app_of_restrict_eqToHom ((attachTower hC P X z).restrictStep ℓ')
      harity₂.symm w₂' ⟨x', hx'⟩
  · subst heq
    have hg' : g' = g'' := P.tower.genUpToEquiv_injective ℓ hg
    subst hg'
    have hw : w₂ = w₂' :=
      Eq.trans (Presheaf.restrict_eqToHom_symm ((attachTower hC P X z).restrictObj (ℓ + 1)).val
        harity₁ w₂).symm
        (Eq.trans (congrArg (((attachTower hC P X z).restrictObj (ℓ + 1)).val.restrict
          (eqToHom harity₁)) (hinj ℓ hx))
          (Presheaf.restrict_eqToHom_symm ((attachTower hC P X z).restrictObj (ℓ + 1)).val
            harity₁ w₂'))
    subst hw
    rfl
  · refine (hw₂ ?_).elim
    refine Exists.elim
      (exists_step_of_leg_eq hZ.leg_step (Nat.succ_le_of_lt hgt) (hinj ℓ) _ _ hx.symm)
      (fun x' hx' => ?_)
    exact PresheafHom.exists_app_of_restrict_eqToHom ((attachTower hC P X z).restrictStep ℓ)
      harity₁.symm w₂ ⟨x', hx'⟩

include hZ in
/-- **The reindexing of the restricted attachment tower is injective** (Step 5 of the proof of
blueprint `thm:restriction-tower-attachment`). -/
theorem attachTowerReindex_injective :
    Function.Injective (attachTowerReindex hC P X z v hv hZ) := by
  intro s s' h
  match s, s', h with
  | ⟨0, Sum.inl ⟨0, Sum.inl e⟩⟩, ⟨0, Sum.inl ⟨0, Sum.inl e'⟩⟩, h =>
    have he : e = e' := Sum.inl.inj h
    subst he
    rfl
  | ⟨_ + 1, Sum.inl ⟨0, Sum.inl e⟩⟩, _, _ => exact Empty.elim e
  | _, ⟨_ + 1, Sum.inl ⟨0, Sum.inl e⟩⟩, _ => exact Empty.elim e
  | ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, ⟨_, Sum.inl ⟨0, Sum.inr _⟩⟩, h => exact absurd h Sum.inl_ne_inr
  | ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, ⟨_, Sum.inl ⟨_ + 1, _⟩⟩, h => exact absurd h Sum.inl_ne_inr
  | ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, ⟨_, Sum.inr _⟩, h => exact absurd h Sum.inl_ne_inr
  | ⟨_, Sum.inl ⟨0, Sum.inr _⟩⟩, ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, h => exact absurd h Sum.inr_ne_inl
  | ⟨_, Sum.inl ⟨_ + 1, _⟩⟩, ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, h => exact absurd h Sum.inr_ne_inl
  | ⟨_, Sum.inr _⟩, ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, h => exact absurd h Sum.inr_ne_inl
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨k', Sum.inl ⟨0, Sum.inr ⟨j', ⟨w', _⟩⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_pair_zero hC P X z v hv hZ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_pair_zero hC P X z v hv hZ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := attachPairElt_leg_eq hC P X z v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    have hw : w = w' := (opComplex (P.tower.fillers k)
      (attachLevel hC P X z k).opBase).injective_of_attachInjectiveAt
        (P.tower.stepInjective hC k j) hleg
    subst hw
    rfl
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨k', Sum.inl ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_pair_zero hC P X z v hv hZ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_pair_succ hC P X z v hv hZ _ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := attachPairElt_leg_eq hC P X z v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    exact absurd ⟨w, hleg⟩ ((newEltMap_spec (modelChainCocone_isColimit
      (opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase))
      ((P.tower.fillers k).pair j).obj
      (fun n _ => (attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k) j n)).left
      ⟨m', ⟨w', fun h' => hw' ((image_step_iff (P.tower.fillers k)
        (attachLevel hC P X z k).opBase m' j w').mp h')⟩⟩)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩, ⟨k', Sum.inl ⟨0, Sum.inr ⟨j', ⟨w', _⟩⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_pair_succ hC P X z v hv hZ _ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_pair_zero hC P X z v hv hZ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := attachPairElt_leg_eq hC P X z v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    exact absurd ⟨w', hleg.symm⟩ ((newEltMap_spec (modelChainCocone_isColimit
      (opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase))
      ((P.tower.fillers k).pair j).obj
      (fun n _ => (attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k) j n)).left
      ⟨m, ⟨w, fun h' => hw ((image_step_iff (P.tower.fillers k)
        (attachLevel hC P X z k).opBase m j w).mp h')⟩⟩)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩, ⟨k', Sum.inl ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_pair_succ hC P X z v hv hZ _ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_pair_succ hC P X z v hv hZ _ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := attachPairElt_leg_eq hC P X z v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    have h₃ := (newEltMap_spec (modelChainCocone_isColimit
      (opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase))
      ((P.tower.fillers k).pair j).obj
      (fun n _ => (attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k) j n)
      ).right.left
      (a₁ := ⟨m, ⟨w, fun h' => hw ((image_step_iff (P.tower.fillers k)
        (attachLevel hC P X z k).opBase m j w).mp h')⟩⟩)
      (a₂ := ⟨m', ⟨w', fun h' => hw' ((image_step_iff (P.tower.fillers k)
        (attachLevel hC P X z k).opBase m' j w').mp h')⟩⟩) hleg
    cases h₃
    rfl
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_pair_zero hC P X z v hv hZ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_gen hC P X z v hv hZ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    exact (attachPair_ne_gen hC P X z v hZ k 0 j w ℓ g' w₂ hw₂ hg hww).elim
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_pair_succ hC P X z v hv hZ _ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_gen hC P X z v hv hZ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    exact (attachPair_ne_gen hC P X z v hZ k (m + 1) j w ℓ g' w₂ hw₂ hg hww).elim
  | ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_gen hC P X z v hv hZ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_pair_zero hC P X z v hv hZ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    exact (attachPair_ne_gen hC P X z v hZ k 0 j w ℓ g' w₂ hw₂ hg.symm
      (Presheaf.restrict_eqToHom_back Z.val _ hww)).elim
  | ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_gen hC P X z v hv hZ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_pair_succ hC P X z v hv hZ _ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    exact (attachPair_ne_gen hC P X z v hZ k (m + 1) j w ℓ g' w₂ hw₂ hg.symm
      (Presheaf.restrict_eqToHom_back Z.val _ hww)).elim
  | ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, ⟨ℓ', Sum.inr ⟨g'', ⟨w₂', hw₂'⟩⟩⟩, h =>
    have h := Eq.trans (attachTowerReindex_gen hC P X z v hv hZ _ _ _ _).symm
      (Eq.trans h (attachTowerReindex_gen hC P X z v hv hZ _ _ _ _))
    obtain ⟨hg, hww⟩ := attachIdx_inr_inj (Γ := P.genSystem) (j := glueBase hC P X z v hv)
      (z := z) h
    exact attachGen_eq hC P X z v hZ ℓ ℓ' g' g'' w₂ w₂' hw₂ hw₂' hg hww

end AttachCount

end HomotopyHypothesis.Model
