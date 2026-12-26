import HomotopyHypothesis.ComplexRestriction.TowerFreeCells

/-!
# The units of free models along a tower, part 3: the reindexing is injective

This file proves the injectivity half of Step 4 of the proof of the blueprint theorem
`thm:free-unit-tower` (subsection "The free tower", `sec:restriction-towers-free`), in the notation
of `TowerFreeIndex.lean`.

Suppose that attaching cells to models of `C` is injective at the objects receiving a globe, so that
the same holds for every stage `C_ℓ` (`thm:restriction-finite-tower` (2)), and that the
`F_{<ℓ}^* v_ℓ` form a colimit cocone. Two indices with the same image under `freeTowerReindex` have
the same generator `g = (k, j)`, and their elements, read at `b = F_{<k}^{-1}(S_{k,j})` in the
restriction of the free tower to the bottom, have the same image in `F^* Z`. The restricted steps
are injective at `b`, which receives a globe, so the restricted legs are injective there
(`lem:model-chain-steps-injective`). There are three cases.
* Two pair cells of level `k`: their elements in the operation tower of level `k` have the same
  image in its colimit, since `v_{k+1}` and the isomorphism of the operation model are injective
  (`freePairElt_leg_eq`); so they are the same pair cell, because the leg at `0` of the operation
  tower is injective at `S_{k,j}` and its new elements are carried injectively, outside the image of
  that leg (`lem:new-elements`).
* A pair cell of level `k` and a generated index of a level `ℓ`, which is greater than `k`
  (`lem:finite-tower-generators` (1)): the first element lies in stage `k + 1` of the restriction to
  the bottom and the second is new at stage `ℓ + 1 > k + 1`, which is impossible (`freePair_ne_gen`,
  by `exists_step_of_leg_eq`).
* Two generated indices of levels `ℓ` and `ℓ'`: both elements are new, at the stages `ℓ + 1` and
  `ℓ' + 1`, so `ℓ = ℓ'`, and then the generators (`lem:finite-tower-generators` (2)) and the
  elements agree (`freeGen_eq`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section FreeCount

variable {C D : GlobularExtension} {F : GlobularFunctor C D} (hC : AttachInjectiveAtGlobes C)
  (P : RelCellular F) (X : Mod C) {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom
    ((freeTower P.tower (P.tower.stepInjective hC) X).obj ℓ) (restrictModel (P.cocone.leg ℓ) Z))
  (hZ : IsChainColimit (freeTower P.tower (P.tower.stepInjective hC) X).restrictObj
    (freeTower P.tower (P.tower.stepInjective hC) X).restrictStep
    ((freeTower P.tower (P.tower.stepInjective hC) X).restrictLeg P v))

include hZ in
/-- Two pair cells of level `k` for the same index `j`, at elements `w` and `w'` of the operation
tower whose elements `freePairElt` in `Z` agree, have `λ_m(w) = λ_{m'}(w')` in the colimit of the
operation tower: `v_{k+1}` is injective at `F_k(S_{k,j})` (`freeTower_v_injective`), and so is the
isomorphism of the operation model. Step 4 of the proof of blueprint `thm:free-unit-tower`. -/
theorem freePairElt_leg_eq (k : Nat) (j : (P.tower.fillers k).Index) {m m' : Nat}
    {w : ((opChain (P.tower.fillers k)
      (freeBase (P.tower.fillers k)
          (freeStage P.tower (P.tower.stepInjective hC) X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj}
    {w' : ((opChain (P.tower.fillers k)
      (freeBase (P.tower.fillers k)
          (freeStage P.tower (P.tower.stepInjective hC) X k))).obj m').val.obj
      ((P.tower.fillers k).pair j).obj}
    (h : freePairElt P (P.tower.stepInjective hC) X v k m j w
      = freePairElt P (P.tower.stepInjective hC) X v k m' j w') :
    (opLeg (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower (P.tower.stepInjective hC) X k)) m).app _ w
      = (opLeg (P.tower.fillers k)
          (freeBase (P.tower.fillers k)
              (freeStage P.tower (P.tower.stepInjective hC) X k)) m').app _ w' := by
  -- Attaching cells to models of `C_k` is injective at `S_{k,j}` (`cor:tower-step-injective`).
  have hinj := P.tower.stepInjective hC
  have h1 := Eq.trans (freePairElt_spec P hinj X v k m j w).symm
    (Eq.trans (congrArg (Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩))) h)
      (freePairElt_spec P hinj X v k m' j w'))
  have h2 := freeTower_v_injective hC P X v hZ k j h1
  let e := opIso (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))
      (P.tower.free k) (freeTower_opSteps_injective P.tower hinj X k)
  exact Eq.trans (Iso.hom_inv_app e _
      ((opLeg (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k)) m).app _ w)).symm
    (Eq.trans (congrArg (e.hom.app _) h2) (Iso.hom_inv_app e _
      ((opLeg (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k)) m').app _ w')))

include hZ in
/-- A pair cell and a generated index are never sent to the same index by the reindexing (Step 4 of
the proof of blueprint `thm:free-unit-tower`): read at `b = F_{<k}^{-1}(S_{k,j})`, the first element
lies in stage `k + 1` of the restriction of the free tower to the bottom, and the second is new at
stage `ℓ + 1 > k + 1`. -/
theorem freePair_ne_gen (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k)
      (freeBase (P.tower.fillers k)
          (freeStage P.tower (P.tower.stepInjective hC) X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj)
    (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w₂ : (restrictModel (P.tower.chain.step ℓ)
      ((freeTower P.tower (P.tower.stepInjective hC) X).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (hw₂ : ¬ ∃ x, ((freeTower P.tower (P.tower.stepInjective hC) X).map ℓ).app _ x = w₂)
    (hg : (⟨k, j⟩ : P.tower.Gen) = P.tower.genUpToEquiv ℓ g')
    (hww : Z.val.restrict (eqToHom (congrArg (fun g => F.obj (P.genSystem.arity g)) hg))
      (freeGenElt P (P.tower.stepInjective hC) X v ℓ g' w₂)
        = freePairElt P (P.tower.stepInjective hC) X v k m j w) : False := by
  -- The hypotheses on the stages: `cor:tower-step-injective` and `thm:restriction-finite-tower`
  -- (2).
  have hinj := P.tower.stepInjective hC
  have hD : ∀ n : Nat, AttachInjectiveAtGlobes (P.tower.chain.obj n) :=
    fun n => (P.tower.restrictsComplexes_upTo hC n).right
  have hk : k < ℓ :=
    Eq.subst (motive := fun g : P.tower.Gen => g.1 < ℓ) hg.symm (P.tower.genUpToEquiv_level ℓ g')
  have harity : (P.tower.genUpTo ℓ).arity g'
      = P.tower.objSect.r k ((P.tower.fillers k).pair j).obj :=
    Eq.trans (P.tower.genUpToEquiv_arity ℓ g')
      (congrArg (fun g : P.tower.Gen => P.tower.objSect.r g.1 g.pair.obj) hg.symm)
  have hb := P.objSect_pair_receivesGlobe k j
  -- The two elements, read at `b` in the restriction of the free tower to the bottom.
  have hx : ((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _
        (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _
          (((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
              (freeStage P.tower hinj X k))).obj m).val.restrict
            (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)) w))
      = ((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).app _
          (((freeTower P.tower hinj X).restrictObj (ℓ + 1)).val.restrict (eqToHom harity.symm)
            w₂) := by
    refine Eq.trans (Presheaf.restrict_eqToHom_back (restrictModel F Z).val (P.genArity_eq k j)
      (freePairElt_eq_restrictLeg P hinj X v k m j w).symm).symm ?_
    refine Eq.trans (congrArg ((restrictModel F Z).val.restrict
      (eqToHom (P.genArity_eq k j).symm)) hww.symm) ?_
    refine Eq.trans (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _) ?_
    refine Eq.trans (Presheaf.restrict_eqToHom_trans Z.val _ _ _) ?_
    refine Eq.trans (congrArg (Z.val.restrict _)
      (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ _)) ?_
    refine Eq.trans (Presheaf.restrict_eqToHom_trans Z.val _ _ _) ?_
    refine Eq.trans ?_ (((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).naturality _ w₂).symm
    exact (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val harity.symm _).symm
  refine Exists.elim (exists_step_of_leg_eq hZ.leg_step (Nat.succ_le_of_lt hk)
    (hZ.leg_injective _ (ℓ + 1) (fun n _ => freeTower_restrictStep_injective P.tower hinj X n
      (hD n _ (GlobularFunctor.receivesGlobe_obj _ hb))))
    _ _ hx) (fun x' hx' => hw₂ ?_)
  exact PresheafHom.exists_app_of_restrict_eqToHom ((freeTower P.tower hinj X).restrictStep ℓ)
    harity.symm w₂ ⟨x', hx'⟩

include hZ in
/-- Two generated indices sent to the same index by the reindexing are equal (Step 4 of the proof of
blueprint `thm:free-unit-tower`): read at `b`, both elements are new, at the stages `ℓ + 1` and
`ℓ' + 1`; the restricted legs are injective at `b`, so `ℓ = ℓ'`, the generators of `Γ_{<ℓ}` agree
(`lem:finite-tower-generators` (2)), and so do the elements. -/
theorem freeGen_eq (ℓ ℓ' : Nat) (g' : (P.tower.genUpTo ℓ).Gen) (g'' : (P.tower.genUpTo ℓ').Gen)
    (w₂ : (restrictModel (P.tower.chain.step ℓ)
      ((freeTower P.tower (P.tower.stepInjective hC) X).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (w₂' : (restrictModel (P.tower.chain.step ℓ')
      ((freeTower P.tower (P.tower.stepInjective hC) X).obj (ℓ' + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ').obj ((P.tower.genUpTo ℓ').arity g'')))
    (hw₂ : ¬ ∃ x, ((freeTower P.tower (P.tower.stepInjective hC) X).map ℓ).app _ x = w₂)
    (hw₂' : ¬ ∃ x, ((freeTower P.tower (P.tower.stepInjective hC) X).map ℓ').app _ x = w₂')
    (hg : P.tower.genUpToEquiv ℓ g' = P.tower.genUpToEquiv ℓ' g'')
    (hww : Z.val.restrict (eqToHom (congrArg (fun g => F.obj (P.genSystem.arity g)) hg))
      (freeGenElt P (P.tower.stepInjective hC) X v ℓ' g'' w₂')
        = freeGenElt P (P.tower.stepInjective hC) X v ℓ g' w₂) :
    (⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩ : (freeTower P.tower (P.tower.stepInjective hC) X).towerIdx P
        (freeTowerComplex P.tower (P.tower.stepInjective hC) X))
      = ⟨ℓ', Sum.inr ⟨g'', ⟨w₂', hw₂'⟩⟩⟩ := by
  -- The hypotheses on the stages: `cor:tower-step-injective` and `thm:restriction-finite-tower`
  -- (2).
  have hinj := P.tower.stepInjective hC
  have hD : ∀ n : Nat, AttachInjectiveAtGlobes (P.tower.chain.obj n) :=
    fun n => (P.tower.restrictsComplexes_upTo hC n).right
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
  have hx : ((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).app _
        (((freeTower P.tower hinj X).restrictObj (ℓ + 1)).val.restrict (eqToHom harity₁.symm) w₂)
      = ((freeTower P.tower hinj X).restrictLeg P v (ℓ' + 1)).app _
        (((freeTower P.tower hinj X).restrictObj (ℓ' + 1)).val.restrict (eqToHom harity₂.symm)
          w₂') := by
    refine Eq.trans (((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).naturality _ w₂) ?_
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
    refine Eq.trans ?_
      (((freeTower P.tower hinj X).restrictLeg P v (ℓ' + 1)).naturality _ w₂').symm
    exact (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val harity₂.symm _).symm
  have hinjN := fun N : Nat => hZ.leg_injective _ (N + 1)
    (fun n _ => freeTower_restrictStep_injective P.tower hinj X n
      (hD n _ (GlobularFunctor.receivesGlobe_obj _ hb)))
  rcases Nat.lt_trichotomy ℓ ℓ' with hlt | heq | hgt
  · refine (hw₂' ?_).elim
    refine Exists.elim (exists_step_of_leg_eq hZ.leg_step (Nat.succ_le_of_lt hlt) (hinjN ℓ') _ _
      hx) (fun x' hx' => ?_)
    exact PresheafHom.exists_app_of_restrict_eqToHom ((freeTower P.tower hinj X).restrictStep ℓ')
      harity₂.symm w₂' ⟨x', hx'⟩
  · subst heq
    have hg' : g' = g'' := P.tower.genUpToEquiv_injective ℓ hg
    subst hg'
    have hw : w₂ = w₂' :=
      Eq.trans (Presheaf.restrict_eqToHom_symm ((freeTower P.tower hinj X).restrictObj (ℓ + 1)).val
        harity₁ w₂).symm
        (Eq.trans (congrArg (((freeTower P.tower hinj X).restrictObj (ℓ + 1)).val.restrict
          (eqToHom harity₁)) (hinjN ℓ hx))
          (Presheaf.restrict_eqToHom_symm ((freeTower P.tower hinj X).restrictObj (ℓ + 1)).val
            harity₁ w₂'))
    subst hw
    rfl
  · refine (hw₂ ?_).elim
    refine Exists.elim (exists_step_of_leg_eq hZ.leg_step (Nat.succ_le_of_lt hgt) (hinjN ℓ) _ _
      hx.symm) (fun x' hx' => ?_)
    exact PresheafHom.exists_app_of_restrict_eqToHom ((freeTower P.tower hinj X).restrictStep ℓ)
      harity₁.symm w₂ ⟨x', hx'⟩

include hZ in
/-- **The reindexing of the restricted free tower is injective** (Step 4 of the proof of blueprint
`thm:free-unit-tower`), when attaching cells to models of `C` is injective at the objects receiving
a globe and the `F_{<ℓ}^* v_ℓ` form a colimit cocone. -/
theorem freeTowerReindex_injective :
    Function.Injective (freeTowerReindex P (P.tower.stepInjective hC) X v) := by
  -- Attaching cells to models of each `C_k` is injective at the `S_{k,j}`
  -- (`cor:tower-step-injective`).
  have hinj := P.tower.stepInjective hC
  intro s s' h
  match s, s', h with
  | ⟨_, Sum.inl ⟨0, Sum.inl e⟩⟩, _, _ => exact Empty.elim e
  | _, ⟨_, Sum.inl ⟨0, Sum.inl e⟩⟩, _ => exact Empty.elim e
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨k', Sum.inl ⟨0, Sum.inr ⟨j', ⟨w', _⟩⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := freePairElt_leg_eq hC P X v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    have hw : w = w' := (opComplex (P.tower.fillers k)
      (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k))).injective_of_attachInjectiveAt (hinj k j) hleg
    subst hw
    rfl
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨k', Sum.inl ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := freePairElt_leg_eq hC P X v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    exact absurd ⟨w, hleg⟩ ((newEltMap_spec (modelChainCocone_isColimit
      (opChain (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))))
      ((P.tower.fillers k).pair j).obj
      (fun n _ => freeTower_opSteps_injective P.tower hinj X k j n)).left
      ⟨m', ⟨w', fun h' => hw' ((image_step_iff (P.tower.fillers k)
        (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k)) m' j w').mp h')⟩⟩)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩, ⟨k', Sum.inl ⟨0, Sum.inr ⟨j', ⟨w', _⟩⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := freePairElt_leg_eq hC P X v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    exact absurd ⟨w', hleg.symm⟩ ((newEltMap_spec (modelChainCocone_isColimit
      (opChain (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))))
      ((P.tower.fillers k).pair j).obj
      (fun n _ => freeTower_opSteps_injective P.tower hinj X k j n)).left
      ⟨m, ⟨w, fun h' => hw ((image_step_iff (P.tower.fillers k)
        (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k)) m j w).mp h')⟩⟩)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩, ⟨k', Sum.inl ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    have hk : k = k' := (Sigma.mk.inj hg).left
    subst hk
    have hj : j = j' := eq_of_heq (Sigma.mk.inj hg).right
    subst hj
    have hleg := freePairElt_leg_eq hC P X v hZ k j
      (Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww).symm
    have h₃ := (newEltMap_spec (modelChainCocone_isColimit
      (opChain (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))))
      ((P.tower.fillers k).pair j).obj
      (fun n _ => freeTower_opSteps_injective P.tower hinj X k j n)).right.left
      (a₁ := ⟨m, ⟨w, fun h' => hw ((image_step_iff (P.tower.fillers k)
        (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k)) m j w).mp h')⟩⟩)
      (a₂ := ⟨m', ⟨w', fun h' => hw' ((image_step_iff (P.tower.fillers k)
        (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k)) m' j w').mp h')⟩⟩) hleg
    cases h₃
    rfl
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    exact (freePair_ne_gen hC P X v hZ k 0 j w ℓ g' w₂ hw₂ hg hww).elim
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩⟩, ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    exact (freePair_ne_gen hC P X v hZ k (m + 1) j w ℓ g' w₂ hw₂ hg hww).elim
  | ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    exact (freePair_ne_gen hC P X v hZ k 0 j w ℓ g' w₂ hw₂ hg.symm
      (Presheaf.restrict_eqToHom_back Z.val _ hww)).elim
  | ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    exact (freePair_ne_gen hC P X v hZ k (m + 1) j w ℓ g' w₂ hw₂ hg.symm
      (Presheaf.restrict_eqToHom_back Z.val _ hww)).elim
  | ⟨ℓ, Sum.inr ⟨g', ⟨w₂, hw₂⟩⟩⟩, ⟨ℓ', Sum.inr ⟨g'', ⟨w₂', hw₂'⟩⟩⟩, h =>
    obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := P.genSystem) (Z := Z) h
    exact freeGen_eq hC P X v hZ ℓ ℓ' g' g'' w₂ w₂' hw₂ hw₂' hg hww

end FreeCount

end HomotopyHypothesis.Model
