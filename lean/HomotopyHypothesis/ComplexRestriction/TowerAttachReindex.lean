import HomotopyHypothesis.ComplexRestriction.TowerAttachElements
import HomotopyHypothesis.ComplexRestriction.TowerRestrict

/-!
# The reindexing of the restricted attachment tower

This file formalizes the rest of Step 4 of the proof of the blueprint theorem
`thm:restriction-tower-attachment` (subsection "The attachment tower",
`sec:restriction-towers-attach`): the reindexing, and the fact that it carries the cells and the
stage clauses. The theorem is in `TowerComplex.lean`.

In the notation of `TowerAttachElements.lean` (the attachment tower `X'^{(ℓ)}`, `b_ℓ`, `x_ℓ` of cell
data `L` on a model `X` of `D`, code variable `z`, and a compatible family
`v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z` whose restrictions to the bottom form a colimit cocone, with glued base
map `b_∞` and glued cells `c_{∞,a}`, `def:attachment-tower-glue`), the reindexing
`attachTowerReindex` goes from the tower index set of the presentations `attachTowerComplex`
(`def:tower-index`) to `R_{Γ_P}(b_∞, L)` (`def:attachment-index`). It sends the cells of `L`,
attached at level `0`, to themselves; the cell of a pair `(j, w)` of level `k` to the generated
index of `(k, j)` at the element `attachPairElt`; and a generated index `(g', w)` of level `ℓ` to
the generated index of `gen_ℓ(g')` at the element `attachGenElt`. It carries the cells
(`attachTowerReindex_cell`).
* The cells of `L`, read in `F^* Z`, are the glued cells `c_{∞,a}` read in `F^* Z`.
* The cell of a pair `(j, w)` of level `k` is `h_{k,j}^* y` in `F_k^* X'^{(k+1)}`, for `y` the image
  of `w` in the target of the presentation of `x_k` (`opPush_cellOf_zero`, `opPush_cellOf_succ`);
  read in `C` and carried by the restricted leg at `k + 1`, it is `λ_{k+1}(h_{k,j})^* v_{k+1}(y)`,
  read in `C` (`LaxSystem.restrictLeg_cellToRestrict`), which is the generated cell at
  `attachPairElt`, since the cell of the generator is `λ_{k+1}(h_{k,j})` read at `F(a_g)`.
* The cell of a generated index `(g', w)` of level `ℓ` is `φ_{g'}^* w`; carried by the restricted
  leg at `ℓ + 1`, it is `λ_{ℓ+1}(F_ℓ(φ_{g'}))^* v_{ℓ+1}(w)`, and `λ_{ℓ+1}(F_ℓ(φ_{g'}))` is the cell
  of `gen_ℓ(g')`, read along the equations of the objects (`RelCellular.genUpTo_fill`,
  `lem:finite-tower-generator-fillers` (2)).

It carries the stage clauses (`attachTowerReindex_stage`): the image in `F^* Z` of the dependency of
a pair cell, and that of the element of a generated index, are the elements of the reindexed
generated indices moved to other objects (`attachPairElt_eq_restrictLeg`), and the stages of a
presentation are closed under restriction. The target stage clauses are those of
`def:attachment-index` (3), for a presentation whose source is the bottom stage `λ_0^* X` of the lax
system (`attachIdxStageOf`).

## Background

From `TowerRestrict.lean`: the tower index set of a lax system of presentations
(`LaxSystem.towerIdx`, `def:tower-index`), with its cells read in `F^* Z` (`towerIdxCell`) and its
stage clauses (`towerIdxStage`). From `RestrictComplexes.lean`: the cells of `R_Γ(j, L)`
(`attachIdxCell`, `def:attachment-index`), the attached cells and the generated cells `φ_g^* w`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Stage

variable {C D : GlobularExtension} {G : GlobularFunctor C D} {Γ : GenSystem G}
  {X X'' : Mod D} {j : (modelCat D).Hom X X''} {z : CellData X.val}

/-- The stage clauses of `R_Γ(j, L)` (blueprint `def:attachment-index` (3)) for a presentation `R`
of any morphism of models `X₀ → G^* X''`: the clause of an index of `L` holds for every `n`, and
that of a generated index `(g, w)` at `n` says that `w` lies in stage `n` of `R`. The definition
`attachIdxStage` asks `R` to present `G^* j`; here the source of `R` is left free, so that it
applies to the presentation of `F_{<0}^* v_0`, whose source is `λ_0^* X`. -/
def attachIdxStageOf {X₀ : Mod C} {i₀ : (modelCat C).Hom X₀ (restrictModel G X'')}
    (R : RelCellComplex i₀) : attachIdx Γ j z → Nat → Prop
  | Sum.inl _, _ => True
  | Sum.inr ⟨_, w⟩, n => R.InStage n w.val

end Stage

section AttachCount

variable {C D : GlobularExtension} {F : GlobularFunctor C D}
  (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D) (z : CellData X.val)
  {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
    (restrictModel (P.cocone.leg ℓ) Z))
  (hv : (attachTower hC P X z).IsCompatible P v)
  (hZ : IsChainColimit (attachTower hC P X z).restrictObj (attachTower hC P X z).restrictStep
    ((attachTower hC P X z).restrictLeg P v))

/-- The reindexing of the extra cells of level `k`: at level `0` an index of `L` goes to itself; the
later levels have no extra cells. Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`. -/
def attachExtraReindex :
    (k : Nat) → (attachLevel hC P X z k).opBase.extra.Index
      → attachIdx P.genSystem (glueBase hC P X z v hv) z
  | 0, e => Sum.inl e
  | _ + 1, e => Empty.elim e

/-- The reindexing of the cells of the presentation of `x_k`: the extra cells to the indices of `L`,
and the cell of a pair `(j, w)` to the generated index of `(k, j)` at the element `attachPairElt`.
The definition inspects the step before the summand, and the level only for the extra cells, so that
it reduces at every pair cell of a variable level. Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`. -/
noncomputable def attachCellReindex (k : Nat) :
    (attachTowerComplex hC P X z k).Idx → attachIdx P.genSystem (glueBase hC P X z v hv) z :=
  fun a => match a with
  | ⟨0, Sum.inl e⟩ => attachExtraReindex hC P X z v hv k e
  | ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩ =>
    Sum.inr ⟨⟨k, j⟩, ⟨attachPairElt hC P X z v k 0 j w,
      attachPairElt_not_zero hC P X z v hv hZ k j w hw⟩⟩
  | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩ =>
    Sum.inr ⟨⟨k, j⟩, ⟨attachPairElt hC P X z v k (m + 1) j w,
      attachPairElt_not_succ hC P X z v hv hZ k m j w hw⟩⟩

/-- **The reindexing of the restricted attachment tower** onto `R_{Γ_P}(b_∞, L)`, from Step 4 of the
proof of blueprint `thm:restriction-tower-attachment`: the cells of the presentations of the `x_k`
by `attachCellReindex`, and a generated index `(g', w)` of level `ℓ` to the generated index of
`gen_ℓ(g')` at the element `attachGenElt`. -/
noncomputable def attachTowerReindex :
    (attachTower hC P X z).towerIdx P (attachTowerComplex hC P X z)
      → attachIdx P.genSystem (glueBase hC P X z v hv) z := fun s =>
  match s with
  | ⟨k, Sum.inl a⟩ => attachCellReindex hC P X z v hv hZ k a
  | ⟨ℓ, Sum.inr ⟨g', ⟨w, hw⟩⟩⟩ =>
    Sum.inr ⟨P.tower.genUpToEquiv ℓ g', ⟨attachGenElt hC P X z v ℓ g' w,
      attachGenElt_not hC P X z v hv hZ ℓ g' w hw⟩⟩

/-- The reindexing at an index of `L`; this holds by definition. -/
theorem attachTowerReindex_extra (e : (attachLevel hC P X z 0).opBase.extra.Index) :
    attachTowerReindex hC P X z v hv hZ ⟨0, Sum.inl ⟨0, Sum.inl e⟩⟩ = Sum.inl e := rfl

/-- The reindexing at a pair cell attached at step `0`; this holds by definition. -/
theorem attachTowerReindex_pair_zero (k : Nat) (j : (P.tower.fillers k).Index)
    (w : (attachLevel hC P X z k).opBase.base.val.obj ((P.tower.fillers k).pair j).obj)
    (hw : ¬ (attachLevel hC P X z k).opBase.old j w) :
    attachTowerReindex hC P X z v hv hZ ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩⟩
      = Sum.inr ⟨⟨k, j⟩, ⟨attachPairElt hC P X z v k 0 j w,
          attachPairElt_not_zero hC P X z v hv hZ k j w hw⟩⟩ := rfl

/-- The reindexing at a pair cell attached at a later step; this holds by definition. -/
theorem attachTowerReindex_pair_succ (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj (m + 1)).val.obj
      ((P.tower.fillers k).pair j).obj)
    (hw : ¬ imageAt (P.tower.fillers k)
      (opStep (P.tower.fillers k) (attachLevel hC P X z k).opBase m).map j w) :
    attachTowerReindex hC P X z v hv hZ ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩
      = Sum.inr ⟨⟨k, j⟩, ⟨attachPairElt hC P X z v k (m + 1) j w,
          attachPairElt_not_succ hC P X z v hv hZ k m j w hw⟩⟩ := rfl

/-- The reindexing at a generated index; this holds by definition. -/
theorem attachTowerReindex_gen (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w : (restrictModel (P.tower.chain.step ℓ) ((attachTower hC P X z).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (hw : ¬ ∃ x, ((attachTower hC P X z).map ℓ).app _ x = w) :
    attachTowerReindex hC P X z v hv hZ ⟨ℓ, Sum.inr ⟨g', ⟨w, hw⟩⟩⟩
      = Sum.inr ⟨P.tower.genUpToEquiv ℓ g', ⟨attachGenElt hC P X z v ℓ g' w,
          attachGenElt_not hC P X z v hv hZ ℓ g' w hw⟩⟩ := rfl

/-- The element `attachPairElt` of a pair cell, moved to `F_{<k}^{-1}(S_{k,j})` (the arity, by
`genArity_eq`), is the image under the restricted leg at `k + 1` of the element `w`, moved along
`F_{<k}(F_{<k}^{-1}(S_{k,j})) = S_{k,j}` and carried to the target of the presentation of `x_k`;
this follows from the naturality of the leg of the presentation and of the identifications. Used for
the stage clauses in Step 4 of the proof of blueprint `thm:restriction-tower-attachment`. -/
theorem attachPairElt_eq_restrictLeg (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj) :
    attachPairElt hC P X z v k m j w = (restrictModel F Z).val.restrict
      (eqToHom (P.genArity_eq k j)) (((attachTower hC P X z).restrictLeg P v (k + 1)).app _
        (((attachTowerComplex hC P X z k).cocone.leg m).app _
          (((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.restrict
            (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)) w))) := by
  have hT : (chainUpTo P.tower.chain (k + 1)).obj
      (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj)
        = (P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj :=
    congrArg (P.tower.chain.step k).functor.obj
      (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)
  have hleg : ((attachTowerComplex hC P X z k).cocone.leg m).app _
      (((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.restrict
        (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)) w)
      = ((attachTower hC P X z).obj (k + 1)).val.restrict (eqToHom hT)
          (((attachTowerComplex hC P X z k).cocone.leg m).app _ w) :=
    Eq.trans (((attachTowerComplex hC P X z k).cocone.leg m).naturality _ w)
      (congrArg (fun t => ((attachTower hC P X z).obj (k + 1)).val.restrict t
        (((attachTowerComplex hC P X z k).cocone.leg m).app _ w))
        (Functor.map_eqToHom (P.tower.chain.step k).functor
          (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)))
  refine Eq.trans ?_ (congrArg (fun t => (restrictModel F Z).val.restrict
    (eqToHom (P.genArity_eq k j)) (((attachTower hC P X z).restrictLeg P v (k + 1)).app _ t))
      hleg).symm
  refine Eq.trans ?_ (congrArg ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j)))
    (LaxSystem.restrictLeg_restrict_eqToHom P (attachTower hC P X z) v (k + 1) hT _)).symm
  refine Eq.trans ?_ (congrArg (fun t => Z.val.restrict t _)
    (Functor.map_eqToHom F.functor (P.genArity_eq k j))).symm
  exact (Presheaf.restrict_eqToHom_trans Z.val _ _ _).symm

include hZ in
/-- **The reindexing carries the cells** (Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`): the cell in `R_{Γ_P}(b_∞, L)` of the image of an index, with
the glued cells `c_{∞,a}` as the cells of `L` (`attachIdxCell`), is the cell of the index in the
tower index set (`towerIdxCell`). -/
theorem attachTowerReindex_cell :
    ∀ s : (attachTower hC P X z).towerIdx P (attachTowerComplex hC P X z),
      attachIdxCell P.genSystem (glueBase hC P X z v hv) z (glueCell hC P X z v)
          (attachTowerReindex hC P X z v hv hZ s)
        = (attachTower hC P X z).towerIdxCell P (attachTowerComplex hC P X z) v s
  | ⟨0, Sum.inl ⟨0, Sum.inl e⟩⟩ => by
    show (⟨z.dim e, Z.val.cellToRestrict F (glueCell hC P X z v e)⟩ :
        Σ n : Nat, (restrictModel F Z).val.Cell n)
      = ⟨z.dim e, ((attachTower hC P X z).restrictLeg P v 1).app _
          ((restrictModel (P.tower.chain.step 0)
            ((attachTower hC P X z).obj 1)).val.cellToRestrict (chainUpTo P.tower.chain 0)
            (opExtraCell (P.tower.fillers 0) (attachLevel hC P X z 0).opBase (P.tower.free 0)
              ((attachLevel hC P X z 0).opSteps_injective (P.tower.stepInjective hC 0)) e))⟩
    refine congrArg (Sigma.mk _) ?_
    refine Eq.trans (Z.val.cellToRestrict_cellOfRestrict F _) ?_
    exact congrArg (((attachTower hC P X z).restrictLeg P v 1).app _)
      (Presheaf.cellToRestrict_id C
        (restrictModel (P.tower.chain.step 0) ((attachTower hC P X z).obj 1)).val _).symm
  | ⟨_ + 1, Sum.inl ⟨0, Sum.inl e⟩⟩ => Empty.elim e
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩⟩ => by
    show (⟨((P.tower.fillers k).pair j).dim + 1, Z.val.cellToRestrict F
          (Z.val.restrict (P.genSystem.fill ⟨k, j⟩) (attachPairElt hC P X z v k 0 j w))⟩ :
        Σ n : Nat, (restrictModel F Z).val.Cell n)
      = ⟨((attachTowerComplex hC P X z k).cellOf ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩).1,
          ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
            ((restrictModel (P.tower.chain.step k)
              ((attachTower hC P X z).obj (k + 1))).val.cellToRestrict
              (chainUpTo P.tower.chain k)
              ((attachTowerComplex hC P X z k).cellOf ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩).2)⟩
    refine Eq.trans ?_ (congrArg (fun c : Σ n : Nat,
        (restrictModel (P.tower.chain.step k) ((attachTower hC P X z).obj (k + 1))).val.Cell n =>
      (⟨c.1, ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
        ((restrictModel (P.tower.chain.step k)
          ((attachTower hC P X z).obj (k + 1))).val.cellToRestrict
          (chainUpTo P.tower.chain k) c.2)⟩ : Σ n : Nat, (restrictModel F Z).val.Cell n))
      (opPush_cellOf_zero (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
        ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k)) j w hw)).symm
    refine congrArg (Sigma.mk _) ?_
    refine Eq.trans (congrArg (Z.val.cellToRestrict F)
      (Eq.trans (Z.val.restrict_comp _ _ _)
        (congrArg (Z.val.restrict _) (attachPairElt_spec hC P X z v k 0 j w)))) ?_
    refine Eq.trans (LaxSystem.restrictLeg_cellToRestrict P (attachTower hC P X z) v (k + 1)
      ((P.tower.fillers k).filler j).cell _).symm ?_
    exact congrArg (((attachTower hC P X z).restrictLeg P v (k + 1)).app _)
      (Presheaf.cellToRestrict_comp (P.tower.chain.step k) (chainUpTo P.tower.chain k)
        ((attachTower hC P X z).obj (k + 1)).val _)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩ => by
    show (⟨((P.tower.fillers k).pair j).dim + 1, Z.val.cellToRestrict F
          (Z.val.restrict (P.genSystem.fill ⟨k, j⟩) (attachPairElt hC P X z v k (m + 1) j w))⟩ :
        Σ n : Nat, (restrictModel F Z).val.Cell n)
      = ⟨((attachTowerComplex hC P X z k).cellOf ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩).1,
          ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
            ((restrictModel (P.tower.chain.step k)
              ((attachTower hC P X z).obj (k + 1))).val.cellToRestrict
              (chainUpTo P.tower.chain k)
              ((attachTowerComplex hC P X z k).cellOf ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩).2)⟩
    refine Eq.trans ?_ (congrArg (fun c : Σ n : Nat,
        (restrictModel (P.tower.chain.step k) ((attachTower hC P X z).obj (k + 1))).val.Cell n =>
      (⟨c.1, ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
        ((restrictModel (P.tower.chain.step k)
          ((attachTower hC P X z).obj (k + 1))).val.cellToRestrict
          (chainUpTo P.tower.chain k) c.2)⟩ : Σ n : Nat, (restrictModel F Z).val.Cell n))
      (opPush_cellOf_succ (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
        ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k)) m j w hw)).symm
    refine congrArg (Sigma.mk _) ?_
    refine Eq.trans (congrArg (Z.val.cellToRestrict F)
      (Eq.trans (Z.val.restrict_comp _ _ _)
        (congrArg (Z.val.restrict _) (attachPairElt_spec hC P X z v k (m + 1) j w)))) ?_
    refine Eq.trans (LaxSystem.restrictLeg_cellToRestrict P (attachTower hC P X z) v (k + 1)
      ((P.tower.fillers k).filler j).cell _).symm ?_
    exact congrArg (((attachTower hC P X z).restrictLeg P v (k + 1)).app _)
      (Presheaf.cellToRestrict_comp (P.tower.chain.step k) (chainUpTo P.tower.chain k)
        ((attachTower hC P X z).obj (k + 1)).val _)
  | ⟨ℓ, Sum.inr ⟨g', ⟨w, hw⟩⟩⟩ => by
    show (⟨(P.tower.genUpToEquiv ℓ g').pair.dim + 1, Z.val.cellToRestrict F
          (Z.val.restrict (P.genSystem.fill (P.tower.genUpToEquiv ℓ g'))
            (attachGenElt hC P X z v ℓ g' w))⟩ : Σ n : Nat, (restrictModel F Z).val.Cell n)
      = ⟨(P.tower.genUpTo ℓ).pairDim g' + 1,
          ((attachTower hC P X z).restrictLeg P v (ℓ + 1)).app _
          ((restrictModel (P.tower.chain.step ℓ)
            ((attachTower hC P X z).obj (ℓ + 1))).val.cellToRestrict (chainUpTo P.tower.chain ℓ)
            ((restrictModel (P.tower.chain.step ℓ)
              ((attachTower hC P X z).obj (ℓ + 1))).val.restrict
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
    refine Eq.trans (LaxSystem.restrictLeg_cellToRestrict P (attachTower hC P X z) v (ℓ + 1)
      ((P.tower.chain.step ℓ).cell ((P.tower.genUpTo ℓ).fill g')) w).symm ?_
    refine congrArg (((attachTower hC P X z).restrictLeg P v (ℓ + 1)).app _) ?_
    refine Eq.trans (Presheaf.cellToRestrict_comp (P.tower.chain.step ℓ)
      (chainUpTo P.tower.chain ℓ) ((attachTower hC P X z).obj (ℓ + 1)).val _) ?_
    exact congrArg ((restrictModel (P.tower.chain.step ℓ)
      ((attachTower hC P X z).obj (ℓ + 1))).val.cellToRestrict (chainUpTo P.tower.chain ℓ))
      (Presheaf.cellToRestrict_restrict_cell (P.tower.chain.step ℓ)
        ((attachTower hC P X z).obj (ℓ + 1)).val ((P.tower.genUpTo ℓ).fill g') w)

/-- **The reindexing carries the stage clauses** (Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`): for every presentation `R` of `F_{<0}^* v_0`, the stage clause
of an index of the tower index set, for the dependencies `attachTowerDep`, implies the stage clause
of its image (`attachIdxStageOf`). The image in `F^* Z` of the dependency of a pair cell, and that
of the element of a generated index, are the elements of the reindexed generated indices moved to
other objects (`attachPairElt_eq_restrictLeg`), and the stages of `R` are closed under restriction.
-/
theorem attachTowerReindex_stage (R : RelCellComplex ((attachTower hC P X z).restrictLeg P v 0)) :
    ∀ (s : (attachTower hC P X z).towerIdx P (attachTowerComplex hC P X z)) (n : Nat),
      (attachTower hC P X z).towerIdxStage P (attachTowerComplex hC P X z)
          (attachTowerDep hC P X z) v R s n →
        attachIdxStageOf (Γ := P.genSystem) (j := glueBase hC P X z v hv) (z := z) R
          (attachTowerReindex hC P X z v hv hZ s) n
  | ⟨0, Sum.inl ⟨0, Sum.inl _⟩⟩, _, _ => trivial
  | ⟨_ + 1, Sum.inl ⟨0, Sum.inl e⟩⟩, _, _ => Empty.elim e
  | ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩⟩, n, h =>
    Eq.subst (motive := fun y => R.InStage n y)
      (attachPairElt_eq_restrictLeg hC P X z v k 0 j w).symm ((h _ rfl).restrict _)
  | ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩⟩, n, h =>
    Eq.subst (motive := fun y => R.InStage n y)
      (attachPairElt_eq_restrictLeg hC P X z v k (m + 1) j w).symm ((h _ rfl).restrict _)
  | ⟨_, Sum.inr ⟨_, ⟨_, _⟩⟩⟩, _, h => h.restrict _

end AttachCount

end HomotopyHypothesis.Model
