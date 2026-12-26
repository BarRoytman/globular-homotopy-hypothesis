import HomotopyHypothesis.ComplexRestriction.OpModel
import HomotopyHypothesis.Restriction.LaxSystem

/-!
# Reading elements and cells through the restricted legs of a lax system

This file collects facts used in Steps 3 and 4 of the proofs of the blueprint theorems
`thm:free-unit-tower` and `thm:restriction-tower-attachment` (section "Towers",
`sec:restriction-towers`), where the cells of the flattened presentation of a lax system of
operation models are identified with the generated cells `φ_g^* w` of the restriction. They have no
blueprint node of their own: they are the transports of `rem:restrict-transport-encoding` and small
facts about operation models.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with chain `C = C_0 → C_1 → ⋯`,
steps `F_ℓ`, composites `F_{<ℓ} : C → C_ℓ` and legs `λ_ℓ : C_ℓ → D`. The identification passes
between three readings of an element: in a stage `X^{(ℓ+1)}` at an object of `C_{ℓ+1}`, in the
restriction to `C` at an object of `C`, and in the model `Z` of `D` at the image `F(a_g)` of an
arity. This file proves:
* the identification `G^* T = G'^* T` along equal morphisms `G = G'` carries a cell read along `G`
  to the same cell read along `G'` (`eqToHom_restrictModel_cellToRestrict`);
* the restricted leg `F_{<ℓ}^* v_ℓ` of a family `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` carries the cell `f^* y`
  of `X^{(ℓ)}`, read in `C`, to the cell `λ_ℓ(f)^* v_ℓ(y)` of `Z`, read in `C`
  (`LaxSystem.restrictLeg_cellToRestrict`), and an element moved along an equation of objects
  `F_{<ℓ}(b) = T` to the correspondingly moved image (`LaxSystem.restrictLeg_restrict_eqToHom`);
* the cells attached for the pairs in the operation complex, pushed to the restriction of the
  operation model, are operations of the fillers (`opPush_cellOf_zero`, `opPush_cellOf_succ`), and
  the unit of an operation model is injective at every object at which attaching cells is injective
  (`opUnit_injective`).

Other facts used in the same proofs are stated in the files of the notions they concern: moving
elements along equations of objects (`Presheaf.restrict_eqToHom_back` and
`PresheafHom.exists_app_of_restrict_eqToHom`, in `Prerequisites/Presheaf.lean`, and
`Presheaf.restrictAlong_restrict_eqToHom`, in `Prerequisites/PresheafRestrict.lean`); an element of
a later stage of a chain of models with the same image as an element of an earlier stage comes from
the stage before when the legs are injective (`exists_step_of_leg_eq`, in
`Models/NewElements.lean`); and the stages of a presentation are closed under restriction
(`RelCellComplex.InStage.restrict`, in `Models/Complex.lean`).

## Background

A lax system along the chain (`LaxSystem`, `def:lax-system`, in `Restriction/LaxSystem.lean`) has
models `X^{(ℓ)}` of the stages and maps `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}`, and a family of morphisms
`v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` restricts to the family `F_{<ℓ}^* v_ℓ : F_{<ℓ}^* X^{(ℓ)} → F^* Z`, read in
`F^* Z` along `λ_ℓ ∘ F_{<ℓ} = F` (`LaxSystem.restrictLeg`, `def:lax-compatible-family`). A cell `y`
of a presheaf `Y` on `D` is read as a cell of `F^* Y` by `Y.cellToRestrict F y`
(`def:cell-to-restrict`, in `Globular/RestrictCell.lean`). For an operation base `B` for filler data
`K`: the operation complex `opComplex K B` presents the leg `λ_0` of the operation tower into its
colimit (`def:operation-tower-complex`, in `OpTower.lean`); the isomorphism `e_B` of the operation
model (`opIso`, `def:operation-model`) and the unit `η_B = e_B⁻¹ ∘ λ_0` (`opUnit`,
`def:operation-model-unit`) are in `OpModel.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Transport

variable {A B : GlobularExtension} {G G' : GlobularFunctor A B}

/-- The identification `G^* T = G'^* T` of the restrictions of a model `T` along equal morphisms
`h : G = G'` carries a cell of `T` read along `G` to the same cell read along `G'`
(`rem:restrict-transport-encoding`). -/
theorem eqToHom_restrictModel_cellToRestrict (h : G = G') (T : Mod B) {n : Nat}
    (c : T.val.Cell n) :
    (eqToHom (C := modelCat A) (congrArg (fun H => restrictModel H T) h)).app _
        (T.val.cellToRestrict G c) = T.val.cellToRestrict G' c := by
  subst h
  rfl

end Transport

section Legs

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- The restricted leg `F_{<ℓ}^* v_ℓ` of a family `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` out of a lax system
carries the cell `f^* y` of `X^{(ℓ)}`, for an `n`-cell `f` of `C_ℓ` at an object `T` and
`y ∈ X^{(ℓ)}(T)`, read in `F_{<ℓ}^* X^{(ℓ)}`, to the cell `λ_ℓ(f)^* v_ℓ(y)` of `Z`, read in `F^* Z`.
This follows from the naturality of `v_ℓ` at `f`, and from reading a cell along `λ_ℓ` and then along
`F_{<ℓ}` being reading it along `λ_ℓ ∘ F_{<ℓ} = F` (`lem:cell-to-restrict-comp`). -/
theorem LaxSystem.restrictLeg_cellToRestrict (P : RelCellular F) (S : LaxSystem P.tower.chain)
    {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) (ℓ : Nat) {n : Nat}
    {T : (P.tower.chain.obj ℓ).cat.Obj} (f : (P.tower.chain.obj ℓ).Cell n T)
    (y : (S.obj ℓ).val.obj T) :
    (S.restrictLeg P v ℓ).app _
        ((S.obj ℓ).val.cellToRestrict (chainUpTo P.tower.chain ℓ) ((S.obj ℓ).val.restrict f y))
      = Z.val.cellToRestrict F (Z.val.restrict ((P.cocone.leg ℓ).cell f) ((v ℓ).app T y)) := by
  show (eqToHom (C := modelCat C) (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app _
      ((restrictModelHom (chainUpTo P.tower.chain ℓ) (v ℓ)).app _
        ((S.obj ℓ).val.cellToRestrict (chainUpTo P.tower.chain ℓ) ((S.obj ℓ).val.restrict f y)))
    = _
  refine Eq.trans (congrArg ((eqToHom (C := modelCat C)
    (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app _)
      (Presheaf.cellToRestrict_map (chainUpTo P.tower.chain ℓ) (v ℓ) _)) ?_
  refine Eq.trans (congrArg (fun t => (eqToHom (C := modelCat C)
    (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app _
      ((restrictModel (P.cocone.leg ℓ) Z).val.cellToRestrict (chainUpTo P.tower.chain ℓ) t))
    (Eq.trans ((v ℓ).naturality f y)
      (Presheaf.cellToRestrict_restrict_cell (P.cocone.leg ℓ) Z.val f ((v ℓ).app T y)).symm)) ?_
  refine Eq.trans (congrArg ((eqToHom (C := modelCat C)
    (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app _)
      (Presheaf.cellToRestrict_comp (P.cocone.leg ℓ) (chainUpTo P.tower.chain ℓ) Z.val _).symm) ?_
  exact eqToHom_restrictModel_cellToRestrict (P.legUpTo ℓ) Z _

/-- The restricted leg `F_{<ℓ}^* v_ℓ` carries an element `y ∈ X^{(ℓ)}(T)`, moved to `F_{<ℓ}(b)`
along an equation of objects `hT : F_{<ℓ}(b) = T`, to `v_ℓ(y)` moved in `Z` to `F(b)` along the
equation `F(b) = λ_ℓ(F_{<ℓ}(b)) = λ_ℓ(T)` (`rem:restrict-transport-encoding`). -/
theorem LaxSystem.restrictLeg_restrict_eqToHom (P : RelCellular F) (S : LaxSystem P.tower.chain)
    {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) (ℓ : Nat) {b : C.cat.Obj}
    {T : (P.tower.chain.obj ℓ).cat.Obj} (hT : (chainUpTo P.tower.chain ℓ).obj b = T)
    (y : (S.obj ℓ).val.obj T) :
    (S.restrictLeg P v ℓ).app b ((S.obj ℓ).val.restrict (eqToHom hT) y)
      = Z.val.restrict (eqToHom (Eq.trans
          (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (P.legUpTo ℓ)) b).symm
          (congrArg (P.cocone.leg ℓ).functor.obj hT))) ((v ℓ).app T y) := by
  subst hT
  show (eqToHom (C := modelCat C) (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app b
      ((v ℓ).app _ ((S.obj ℓ).val.restrict (eqToHom rfl) y)) = _
  refine Eq.trans (congrArg ((eqToHom (C := modelCat C)
    (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app b)
      (congrArg ((v ℓ).app _) (Presheaf.restrict_eqToHom_self (S.obj ℓ).val rfl y))) ?_
  exact eqToHom_restrictModel_app (P.legUpTo ℓ) Z b _

end Legs

section OpPush

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)
  (B : OpBase K) (hK : IsFillingBy K)
  (hs : ∀ (j : K.Index) (m : Nat), Function.Injective (((opChain K B).step m).app (K.pair j).obj))

/-- A cell attached at step `0` of the operation complex for the pair `p_j` at an element `w ∉ O_j`,
pushed to the restriction of the operation model along `e_B⁻¹`, is the operation `h_j^*` of the
fillers at `e_B⁻¹(λ_0(w))`: the cell is the operation value `o^{(0)}_j(w)` (`opNewCell_pair_zero`),
and `e_B⁻¹` carries the operations of the colimit to those of the fillers (`opIso_inv_op`). -/
theorem opPush_cellOf_zero (j : K.Index) (w : B.base.val.obj (K.pair j).obj) (hw : ¬ B.old j w) :
    ((opComplex K B).pushIso (opIso K B hK hs).symm).cellOf ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩
      = ⟨(K.pair j).dim + 1, (fillerOpsOf K (opModel K B hK hs).val).op j
          ((opIso K B hK hs).inv.app _ ((opLeg K B 0).app _ w))⟩ := by
  refine congrArg (Sigma.mk ((K.pair j).dim + 1)) ?_
  show (opIso K B hK hs).inv.app _ ((opLeg K B 1).app _ (opNewCell K B 0 (Sum.inr ⟨j, ⟨w, hw⟩⟩)))
    = _
  refine Eq.trans ?_ (opIso_inv_op K B hK hs j ((opLeg K B 0).app _ w))
  exact congrArg (fun t => (opIso K B hK hs).inv.app _ ((opLeg K B 1).app _ t))
    (opNewCell_pair_zero K B j w hw)

/-- A cell attached at step `m + 1` of the operation complex for the pair `p_j` at an element
`w ∈ Z^{(m+1)}(S_j)` not in the image of `i_m`, pushed to the restriction of the operation model
along `e_B⁻¹`, is the operation `h_j^*` of the fillers at `e_B⁻¹(λ_{m+1}(w))`, as in
`opPush_cellOf_zero` (`opNewCell_pair_succ`). -/
theorem opPush_cellOf_succ (m : Nat) (j : K.Index)
    (w : ((opChain K B).obj (m + 1)).val.obj (K.pair j).obj)
    (hw : ¬ imageAt K (opStep K B m).map j w) :
    ((opComplex K B).pushIso (opIso K B hK hs).symm).cellOf ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩
      = ⟨(K.pair j).dim + 1, (fillerOpsOf K (opModel K B hK hs).val).op j
          ((opIso K B hK hs).inv.app _ ((opLeg K B (m + 1)).app _ w))⟩ := by
  refine congrArg (Sigma.mk ((K.pair j).dim + 1)) ?_
  show (opIso K B hK hs).inv.app _ ((opLeg K B (m + 2)).app _
      (opNewCell K B (m + 1) ⟨j, ⟨w, hw⟩⟩)) = _
  refine Eq.trans ?_ (opIso_inv_op K B hK hs j ((opLeg K B (m + 1)).app _ w))
  exact congrArg (fun t => (opIso K B hK hs).inv.app _ ((opLeg K B (m + 2)).app _ t))
    (opNewCell_pair_succ K B m j w hw)

/-- The unit `η_B = e_B⁻¹ ∘ λ_0` of an operation model is injective at every object `b` of `C` at
which attaching cells to models of `C` is injective (`def:attach-injective`): `λ_0` is presented by
the operation complex, so it is injective at `b` (`lem:complex-injective-invariant`), and `e_B⁻¹` is
an isomorphism. Step 4 of the proof of blueprint `thm:free-unit-tower` uses this. -/
theorem opUnit_injective {b : C.cat.Obj} (hb : AttachInjectiveAt C b) :
    Function.Injective ((opUnit K B hK hs).app b) := by
  intro x x' hxx
  refine (opComplex K B).injective_of_attachInjectiveAt hb ?_
  exact Eq.trans (Iso.hom_inv_app (opIso K B hK hs) b ((opLeg K B 0).app b x)).symm
    (Eq.trans (congrArg ((opIso K B hK hs).hom.app b) hxx)
      (Iso.hom_inv_app (opIso K B hK hs) b ((opLeg K B 0).app b x')))

end OpPush

end HomotopyHypothesis.Model
