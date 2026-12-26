import HomotopyHypothesis.ComplexRestriction.TowerFreeIndex

/-!
# The units of free models along a tower, part 2: the cells and the stage clauses

This file proves that the reindexing of `TowerFreeIndex.lean` carries the cells and the stage
clauses, the last part of Step 3 of the proof of the blueprint theorem `thm:free-unit-tower`
(subsection "The free tower", `sec:restriction-towers-free`). The notation is that of
`TowerFreeIndex.lean`.

The reindexing `freeTowerReindex`, from the tower index set (`def:tower-index`) to `E_{Γ_P}(Z)`
(`def:free-index`), carries the cells (`freeTowerReindex_cell`).
* The cell of a pair `(j, w)` of level `k` is `h_{k,j}^* y` in the target `F_k^* X^{⟨k+1⟩}` of the
  presentation of `η_k`, for `y` the image of `w` there (`opPush_cellOf_zero`,
  `opPush_cellOf_succ`). Read in `C` and carried by the restricted leg `F_{<k+1}^* v_{k+1}`, it is
  the cell `λ_{k+1}(h_{k,j})^* v_{k+1}(y)` of `Z`, read in `C`
  (`LaxSystem.restrictLeg_cellToRestrict`), which is the generated cell `φ_g^* w''` of `g = (k, j)`
  at the element `w''` of `freePairElt` (`freePair_cell`).
* The cell of a generated index `(g', w)` of level `ℓ` is `λ_{ℓ+1}(F_ℓ(φ_{g'}))^* v_{ℓ+1}(w)`, read
  in `C`, and `λ_{ℓ+1}(F_ℓ(φ_{g'})) = λ_ℓ(φ_{g'})` is the cell of the generator `gen_ℓ(g')` of the
  tower up to the equations of the objects (`lem:finite-tower-generator-fillers` (2)).

It also carries the stage clauses (`freeTowerReindex_stage`): the image in `F^* Z` of the dependency
of a pair cell, at `F_{<k}^{-1}(S_{k,j})`, is the element of the reindexed cell moved to that object
(`freePairElt_eq_restrictLeg`); the image of the element of a generated index is the element of the
reindexed cell moved to another object; and the stages of a presentation are closed under
restriction (`RelCellComplex.InStage.restrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section FreeCount

variable {C D : GlobularExtension} {F : GlobularFunctor C D} (P : RelCellular F)
  (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
    AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
  (X : Mod C) {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((freeTower P.tower hinj X).obj ℓ)
    (restrictModel (P.cocone.leg ℓ) Z))

/-- The element `freePairElt` of a pair cell, moved to `F_{<k}^{-1}(S_{k,j})`, is the image under
the restricted leg `F_{<k+1}^* v_{k+1}` of the element `w` moved to
`F_{<k}(F_{<k}^{-1}(S_{k,j})) = S_{k,j}` and carried to the target of the presentation of `η_k`;
this is the image of the dependency of the cell. Used in Step 3 of the proof of blueprint
`thm:free-unit-tower` for the stage clauses. -/
theorem freePairElt_eq_restrictLeg (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj) :
    freePairElt P hinj X v k m j w = (restrictModel F Z).val.restrict
      (eqToHom (P.genArity_eq k j)) (((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _
        (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _
          (((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
              (freeStage P.tower hinj X k))).obj m).val.restrict
            (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)) w))) := by
  have hT : (chainUpTo P.tower.chain (k + 1)).obj
      (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj)
        = (P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj :=
    congrArg (P.tower.chain.step k).functor.obj
      (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)
  have hleg : ((freeTowerComplex P.tower hinj X k).cocone.leg m).app _
      (((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k))).obj m).val.restrict
        (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)) w)
      = ((freeTower P.tower hinj X).obj (k + 1)).val.restrict (eqToHom hT)
          (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _ w) :=
    Eq.trans (((freeTowerComplex P.tower hinj X k).cocone.leg m).naturality _ w)
      (congrArg (fun t => ((freeTower P.tower hinj X).obj (k + 1)).val.restrict t
        (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _ w))
        (Functor.map_eqToHom (P.tower.chain.step k).functor
          (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)))
  refine Eq.trans ?_ (congrArg (fun t => (restrictModel F Z).val.restrict
    (eqToHom (P.genArity_eq k j)) (((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _ t))
      hleg).symm
  refine Eq.trans ?_ (congrArg ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j)))
    (LaxSystem.restrictLeg_restrict_eqToHom P (freeTower P.tower hinj X) v (k + 1) hT _)).symm
  refine Eq.trans ?_ (congrArg (fun t => Z.val.restrict t _)
    (Functor.map_eqToHom F.functor (P.genArity_eq k j))).symm
  exact (Presheaf.restrict_eqToHom_trans Z.val _ _ _).symm

/-- A pair cell `(j, w)` of level `k` attached at step `m`, carried to `F^* Z`, is the generated
cell of `(k, j)` at the element `freePairElt`, provided that its cell in the presentation of `η_k`
is the operation of the fillers at the image of `w` (`opPush_cellOf_zero`, `opPush_cellOf_succ`).
Step 3 of the proof of blueprint `thm:free-unit-tower`. -/
theorem freePair_cell (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj)
    (a : (freeTowerComplex P.tower hinj X k).Idx)
    (ha : (freeTowerComplex P.tower hinj X k).cellOf a
      = ⟨((P.tower.fillers k).pair j).dim + 1,
          (fillerOpsOf (P.tower.fillers k) ((freeTower P.tower hinj X).obj (k + 1)).val).op j
            (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _ w)⟩) :
    freeIdxCell P.genSystem Z ⟨⟨k, j⟩, freePairElt P hinj X v k m j w⟩
      = (freeTower P.tower hinj X).towerIdxCell P (freeTowerComplex P.tower hinj X) v
          ⟨k, Sum.inl a⟩ := by
  show (⟨((P.tower.fillers k).pair j).dim + 1, Z.val.cellToRestrict F
        (Z.val.restrict (P.genSystem.fill ⟨k, j⟩) (freePairElt P hinj X v k m j w))⟩ :
      Σ n : Nat, (restrictModel F Z).val.Cell n)
    = ⟨((freeTowerComplex P.tower hinj X k).cellOf a).1,
        ((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _
          ((restrictModel (P.tower.chain.step k)
            ((freeTower P.tower hinj X).obj (k + 1))).val.cellToRestrict
            (chainUpTo P.tower.chain k) ((freeTowerComplex P.tower hinj X k).cellOf a).2)⟩
  refine Eq.trans ?_ (congrArg (fun c : Σ n : Nat,
      (restrictModel (P.tower.chain.step k) ((freeTower P.tower hinj X).obj (k + 1))).val.Cell n =>
    (⟨c.1, ((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _
      ((restrictModel (P.tower.chain.step k)
        ((freeTower P.tower hinj X).obj (k + 1))).val.cellToRestrict
        (chainUpTo P.tower.chain k) c.2)⟩ : Σ n : Nat, (restrictModel F Z).val.Cell n)) ha).symm
  refine congrArg (Sigma.mk _) ?_
  refine Eq.trans (congrArg (Z.val.cellToRestrict F)
    (Eq.trans (Z.val.restrict_comp _ _ _)
      (congrArg (Z.val.restrict _) (freePairElt_spec P hinj X v k m j w)))) ?_
  refine Eq.trans (LaxSystem.restrictLeg_cellToRestrict P (freeTower P.tower hinj X) v (k + 1)
    ((P.tower.fillers k).filler j).cell _).symm ?_
  exact congrArg (((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _)
    (Presheaf.cellToRestrict_comp (P.tower.chain.step k) (chainUpTo P.tower.chain k)
      ((freeTower P.tower hinj X).obj (k + 1)).val _)

/-- **The reindexing carries the cells** (Step 3 of the proof of blueprint `thm:free-unit-tower`):
the cell of every index of the tower index set, read in `F^* Z`, is the generated cell of its image
in `E_{Γ_P}(Z)`. -/
theorem freeTowerReindex_cell :
    ∀ s : (freeTower P.tower hinj X).towerIdx P (freeTowerComplex P.tower hinj X),
      freeIdxCell P.genSystem Z (freeTowerReindex P hinj X v s)
        = (freeTower P.tower hinj X).towerIdxCell P (freeTowerComplex P.tower hinj X) v s
  | ⟨_, Sum.inl ⟨0, Sum.inl e⟩⟩ => Empty.elim e
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩⟩ =>
    freePair_cell P hinj X v k 0 j w ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩
      (opPush_cellOf_zero (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k)) (P.tower.free k)
        (freeTower_opSteps_injective P.tower hinj X k) j w hw)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩ =>
    freePair_cell P hinj X v k (m + 1) j w ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩
      (opPush_cellOf_succ (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k)) (P.tower.free k)
        (freeTower_opSteps_injective P.tower hinj X k) m j w hw)
  | ⟨ℓ, Sum.inr ⟨g', ⟨w, hw⟩⟩⟩ => by
    show (⟨(P.tower.genUpToEquiv ℓ g').pair.dim + 1, Z.val.cellToRestrict F
          (Z.val.restrict (P.genSystem.fill (P.tower.genUpToEquiv ℓ g'))
            (freeGenElt P hinj X v ℓ g' w))⟩ : Σ n : Nat, (restrictModel F Z).val.Cell n)
      = ⟨(P.tower.genUpTo ℓ).pairDim g' + 1,
          ((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).app _
          ((restrictModel (P.tower.chain.step ℓ)
            ((freeTower P.tower hinj X).obj (ℓ + 1))).val.cellToRestrict (chainUpTo P.tower.chain ℓ)
            ((restrictModel (P.tower.chain.step ℓ)
              ((freeTower P.tower hinj X).obj (ℓ + 1))).val.restrict
              ((P.tower.genUpTo ℓ).fill g') w))⟩
    have ha : P.genArity (P.tower.genUpToEquiv ℓ g') = (P.tower.genUpTo ℓ).arity g' :=
      Eq.trans (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity ℓ g').symm
    have hge := Eq.trans (congrArg ((restrictModel F Z).val.restrict (eqToHom ha))
        (eqToHom_restrictModel_app (P.legUpTo (ℓ + 1)) Z _ ((v (ℓ + 1)).app _ w)))
      (Eq.trans (congrArg (fun t => Z.val.restrict t _) (Functor.map_eqToHom F.functor ha))
        (Presheaf.restrict_eqToHom_trans Z.val _ _ _))
    have htri := Eq.trans (cell_triple_congr (P.cocone.leg_step ℓ) ((P.tower.genUpTo ℓ).fill g'))
      (P.genUpTo_fill ℓ g')
    have hcell := congrArg (fun c : Σ n : Nat, Z.val.Cell n =>
      (⟨c.1, Z.val.cellToRestrict F c.2⟩ : Σ n : Nat, (restrictModel F Z).val.Cell n))
      (gen_elt_of_triple htri ((v (ℓ + 1)).app _ w))
    refine Eq.trans (congrArg (fun y => (⟨(P.tower.genUpToEquiv ℓ g').pair.dim + 1,
      Z.val.cellToRestrict F (Z.val.restrict (P.genSystem.fill (P.tower.genUpToEquiv ℓ g')) y)⟩ :
        Σ n : Nat, (restrictModel F Z).val.Cell n)) hge) ?_
    refine Eq.trans hcell.symm ?_
    refine congrArg (Sigma.mk _) ?_
    refine Eq.trans (congrArg (fun t => Z.val.cellToRestrict F (Z.val.restrict t _))
      (GlobularFunctor.comp_cell (P.cocone.leg (ℓ + 1)) (P.tower.chain.step ℓ)
        ((P.tower.genUpTo ℓ).fill g'))) ?_
    refine Eq.trans (LaxSystem.restrictLeg_cellToRestrict P (freeTower P.tower hinj X) v (ℓ + 1)
      ((P.tower.chain.step ℓ).cell ((P.tower.genUpTo ℓ).fill g')) w).symm ?_
    refine congrArg (((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).app _) ?_
    refine Eq.trans (Presheaf.cellToRestrict_comp (P.tower.chain.step ℓ)
      (chainUpTo P.tower.chain ℓ) ((freeTower P.tower hinj X).obj (ℓ + 1)).val _) ?_
    exact congrArg ((restrictModel (P.tower.chain.step ℓ)
      ((freeTower P.tower hinj X).obj (ℓ + 1))).val.cellToRestrict (chainUpTo P.tower.chain ℓ))
      (Presheaf.cellToRestrict_restrict_cell (P.tower.chain.step ℓ)
        ((freeTower P.tower hinj X).obj (ℓ + 1)).val ((P.tower.genUpTo ℓ).fill g') w)

/-- **The reindexing carries the stage clauses** (Step 3 of the proof of blueprint
`thm:free-unit-tower`): for a presentation `R` of `F_{<0}^* v_0`, the image in `F^* Z` of the
dependency of a pair cell, and the image of the element of a generated index, are the elements of
the reindexed generated cells moved to other objects, and the stages of `R` are closed under
restriction. -/
theorem freeTowerReindex_stage
    (R : RelCellComplex ((freeTower P.tower hinj X).restrictLeg P v 0)) :
    ∀ (s : (freeTower P.tower hinj X).towerIdx P (freeTowerComplex P.tower hinj X)) (n : Nat),
      (freeTower P.tower hinj X).towerIdxStage P (freeTowerComplex P.tower hinj X)
          (freeTowerDep P.tower hinj X) v R s n →
        freeIdxStage P.genSystem R (freeTowerReindex P hinj X v s) n
  | ⟨_, Sum.inl ⟨0, Sum.inl e⟩⟩, _, _ => Empty.elim e
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, n, h =>
    Eq.subst (motive := fun y => R.InStage n y)
      (freePairElt_eq_restrictLeg P hinj X v k 0 j w).symm ((h _ rfl).restrict _)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩⟩, n, h =>
    Eq.subst (motive := fun y => R.InStage n y)
      (freePairElt_eq_restrictLeg P hinj X v k (m + 1) j w).symm ((h _ rfl).restrict _)
  | ⟨_, Sum.inr ⟨_, ⟨_, _⟩⟩⟩, _, h => h.restrict _

end FreeCount

end HomotopyHypothesis.Model
