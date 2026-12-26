import HomotopyHypothesis.ComplexRestriction.OpUniversal

/-!
# The operation model of the restriction base is an attachment

This file formalizes the first part of the blueprint section "One filling step"
(`sec:filling-step`): the restriction base (`def:restriction-base`), the inclusion into its
operation model (`def:restriction-step-inclusion`), and the theorem that this inclusion attaches
cells (`thm:restriction-step-attachment`). The consequence for the restriction of an attachment,
`thm:restriction-step`, is in `StepRestrictCells.lean`.

Let `F : C → C'` adjoin exactly the fillers `h_j` of filler data `K`, let `X` be a model of `C'` and
`L` cell data on `X`, with boundary data `β_a`; the variable for `L` is `z` in the code. The
restriction base `B = B^res_{X,L}` (`restrictBase`) is the operation base with base `F^*X`, in which
every element `w ∈ (F^*X)(S_j) = X(F(S_j))` carries the given value `h_j^* w`, and whose extra cell
data are the restriction `F^*L` of `L` (`CellData.restrictAlong`). Its operation tower therefore
attaches the cells of `L` at step `0`, and at each later step a cell for each new element of the
stage. Suppose that every step of that tower is injective at every `S_j`, and let `Op(B)` be the
operation model, with unit `η_B : F^*X → F^*Op(B)`.

The unit commutes with the operations of the fillers (`opUnit_restrictBase_op`), so
`η_B = F^*inc_{X,L}` for a morphism of models `inc_{X,L} : X → Op(B)` of `C'` (`restrictIncl`), and
the extra cells of `F^*Op(B)`, read in `Op(B)`, are cells `c'_a` of `Op(B)` (`restrictCellTop`).
Then `inc_{X,L}` attaches the cells `c'_a` to `X` along `L` (`isAttachment_restrictIncl`). The
boundaries are read off step `0` of the tower; morphisms out of `Op(B)` come from the universal
property of the operation model (`thm:operation-model-universal`), applied to the restriction `F^*g`
of a morphism of models `g : X → Y` and to the cells `y_a` of `Y` read in `F^*Y`. The given values
are the operations of the fillers of `X`, which `F^*g` carries to those of `Y`
(`lem:restrict-commutes-operations`).

## Background

A cell `y` of a presheaf `Y` on `C'` is read as a cell of `F^*Y` (`Y.cellToRestrict F y`,
`def:cell-to-restrict`, in `Globular/RestrictCell.lean`), with inverse `Y.cellOfRestrict F`, and
boundary data are moved in the same way (`Y.bdryToRestrict F`, `def:bdry-to-restrict`). A cell of
`F^*Y` whose boundary datum is the image of `β` is, read in `Y`, a cell with boundary datum `β`
(`Presheaf.bdryOf_cellOfRestrict`, `lem:bdry-to-restrict-bdry`). Cell data `L` on `Y` restrict to
cell data `F^*L` on `F^*Y` with the same indices and dimensions and the boundary data moved in this
way (`CellData.restrictAlong`, `def:cell-data-restrict`, in `Restriction/Restrict.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)

/-- **The restriction base** `B^res_{X,L}` of a model `X` of `C'` and cell data `L` on `X`
(blueprint `def:restriction-base`): the operation base for `K` with base `F^*X`, in which every
element `w ∈ (F^*X)(S_j) = X(F(S_j))` carries the given value `h_j^* w` of the operation of the
fillers of `X`, so that `O_j` is all of `(F^*X)(S_j)`, and whose extra cell data are the restriction
`F^*L`. -/
def restrictBase (X : Mod C') (z : CellData X.val) : OpBase K where
  base := restrictModel F X
  old _ _ := True
  op j w _ := (fillerOpsOf K X.val).op j w
  bdry_op j w _ := (fillerOpsOf K X.val).bdryOf_op j w
  extra := z.restrictAlong F

variable (hK : IsFillingBy K) (X : Mod C') (z : CellData X.val)
  (hs : ∀ (j : K.Index) (m : Nat),
    Function.Injective (((opChain K (restrictBase K X z)).step m).app (K.pair j).obj))

/-- The unit of the operation model of the restriction base commutes with the operations of the
fillers: `η_B(h_j^* w) = h_j^*(η_B(w))` for every index `j` and every `w ∈ X(F(S_j))`. Every `w`
carries the given value `h_j^* w`, and the unit carries given values to the operations of the
fillers (`lem:operation-model-unit-ops`). This is the first step of the proof of blueprint
`def:restriction-step-inclusion`. -/
theorem opUnit_restrictBase_op (j : K.Index) (w : X.val.obj (F.obj (K.pair j).obj)) :
    (opUnit K (restrictBase K X z) hK hs).app _ ((fillerOpsOf K X.val).op j w)
      = (fillerOpsOf K (opModel K (restrictBase K X z) hK hs).val).op j
          ((opUnit K (restrictBase K X z) hK hs).app _ w) :=
  opUnit_op K (restrictBase K X z) hK hs j w trivial

/-- **The inclusion into the operation model of the restriction base** (blueprint
`def:restriction-step-inclusion` (1)): the morphism of models `inc_{X,L} : X → Op(B)` of `C'`, for
`B = B^res_{X,L}`, whose restriction along `F` is the unit `η_B`. It exists because `η_B` commutes
with the operations of the fillers (`thm:filling-model-morphisms`), and it is chosen once. -/
noncomputable def restrictIncl :
    (modelCat C').Hom X (opModel K (restrictBase K X z) hK hs) :=
  Classical.choose (exists_hom_of_commutesWithOps (Y₁ := X)
    (Y₂ := opModel K (restrictBase K X z) hK hs) hK (opUnit K (restrictBase K X z) hK hs)
    (opUnit_restrictBase_op K hK X z hs))

/-- The restriction of the inclusion is the unit, `F^*inc_{X,L} = η_B`: the defining property of
blueprint `def:restriction-step-inclusion` (1), recorded as a separate equation since the inclusion
is chosen. -/
theorem restrictModelHom_restrictIncl :
    restrictModelHom F (restrictIncl K hK X z hs) = opUnit K (restrictBase K X z) hK hs :=
  Classical.choose_spec (exists_hom_of_commutesWithOps (Y₁ := X)
    (Y₂ := opModel K (restrictBase K X z) hK hs) hK (opUnit K (restrictBase K X z) hK hs)
    (opUnit_restrictBase_op K hK X z hs))

/-- **The attached cells of the inclusion** (blueprint `def:restriction-step-inclusion` (2)): for an
index `a` of `L`, the extra cell `e_B⁻¹(λ_1(c_a))` of `F^*Op(B)` read as a cell `c'_a` of `Op(B)`
(`Presheaf.cellOfRestrict`, `def:cell-to-restrict`). -/
noncomputable def restrictCellTop (a : z.Index) :
    (opModel K (restrictBase K X z) hK hs).val.Cell (z.dim a) :=
  (opModel K (restrictBase K X z) hK hs).val.cellOfRestrict F
    (opExtraCell K (restrictBase K X z) hK hs a)

/-- **The operation model of the restriction base is an attachment** (blueprint
`thm:restriction-step-attachment`). Let `F : C → C'` adjoin exactly the fillers of filler data `K`
(`def:is-filling-by`), let `X` be a model of `C'` and `L` cell data on `X`, and suppose that every
step of the operation tower of `B = B^res_{X,L}` is injective at every `S_j`. Then the inclusion
`inc_{X,L} : X → Op(B)` attaches the cells `c'_a` to `X` along `L`.

First, the boundaries: read in `F^*Op(B)`, the boundary of `c'_a` is the image under `e_B⁻¹ ∘ λ_1`
of the boundary of the cell `c_a` attached at step `0`, which is `(e_B⁻¹ ∘ λ_0)(β_a) =
(F^*inc_{X,L})(β_a)`. Next, the universal property: for a morphism of models `g : X → Y` and cells
`y_a` of `Y` with `∂y_a = g(β_a)`, `thm:operation-model-universal`, applied to `F^*g` and to the
`y_a` read in `F^*Y`, gives exactly one morphism `u : Op(B) → Y` with `F^*u ∘ η_B = F^*g` and
`(F^*u)(e_B⁻¹(λ_1(c_a))) = y_a`; then `u ∘ inc_{X,L} = g` because restriction along `F` is faithful
(`lem:restrict-faithful`), and `u(c'_a) = y_a`. -/
theorem isAttachment_restrictIncl :
    IsAttachment (restrictIncl K hK X z hs) z (restrictCellTop K hK X z hs) := by
  let B := restrictBase K X z
  let Y' := opModel K B hK hs
  let i' := restrictIncl K hK X z hs
  have hi' : restrictModelHom F i' = opUnit K B hK hs := restrictModelHom_restrictIncl K hK X z hs
  refine ⟨fun a => ?_, fun Y g y hy => ?_⟩
  · -- First, the boundaries: read in the restriction, the boundary of `c'_a` is the image under
    -- `e_B⁻¹ ∘ λ_1` of the boundary of the cell `c_a` attached at step `0`, which is the image of
    -- `β_a` under the unit.
    refine Presheaf.bdryOf_cellOfRestrict F Y'.val (z.dim a) _ _ ?_
    refine Eq.trans ?_ (Presheaf.bdryToRestrict_map F i' (z.dim a) (z.bdry a))
    refine Eq.trans (Presheaf.bdryOf_map (opIso K B hK hs).inv (z.dim a) _).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map (opIso K B hK hs).inv (z.dim a))
      (Presheaf.bdryOf_map (opLeg K B 1) (z.dim a) _).symm) ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map (opIso K B hK hs).inv (z.dim a)
      (Presheaf.Bdry.map (opLeg K B 1) (z.dim a) t)) ((opAttach K B 0).bdry_cell (Sum.inl a))) ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map (opIso K B hK hs).inv (z.dim a))
      (Presheaf.Bdry.map_comp (opLeg K B 1) ((opChain K B).step 0) (z.dim a) _).symm) ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map (opIso K B hK hs).inv (z.dim a)
      (Presheaf.Bdry.map t (z.dim a) (B.extra.bdry a)))
      ((modelChainCocone (opChain K B)).leg_step 0)) ?_
    refine Eq.trans
      (Presheaf.Bdry.map_comp (opIso K B hK hs).inv (opLeg K B 0) (z.dim a) _).symm ?_
    exact congrArg (fun t => Presheaf.Bdry.map t (z.dim a) (B.extra.bdry a)) hi'.symm
  · -- Next, the universal property, from that of the operation model applied to the restriction of
    -- `g` and to the cells `y_a` read in the restriction of `Y`.
    have hy' : ∀ a : B.extra.Index, (restrictModel F Y).val.bdryOf _ (Y.val.cellToRestrict F (y a))
        = Presheaf.Bdry.map (restrictModelHom F g) _ (B.extra.bdry a) :=
      fun a => Presheaf.bdryOf_cellToRestrict_of_eq_map F g (z.dim a) (z.bdry a) (y a) (hy a)
    refine Exists.elim (opModel_universal K B hK hs Y (fun a => Y.val.cellToRestrict F (y a))
      (restrictModelHom F g) hy' (fun j w _ => restrictModelHom_commutesWithOps K g j w))
      (fun u hu => ⟨u, ⟨?_, fun a => ?_⟩, fun u' hu' => hu.right u' ⟨?_, fun a => ?_⟩⟩)
    · refine restrictModelHom_injective (IsFilling.obj_surjective ⟨K, hK⟩) _ _ ?_
      exact Eq.trans (congrArg (fun t => (modelCat C).comp (restrictModelHom F u) t) hi')
        hu.left.left
    · refine Eq.trans (Presheaf.cellOfRestrict_map F u _) ?_
      refine Eq.trans (congrArg (Y.val.cellOfRestrict F) (hu.left.right a)) ?_
      exact Presheaf.cellOfRestrict_cellToRestrict F Y.val (y a)
    · refine Eq.trans
        (congrArg (fun t => (modelCat C).comp (restrictModelHom F u') t) hi'.symm) ?_
      exact congrArg (restrictModelHom F) hu'.left
    · refine Eq.trans (congrArg ((restrictModelHom F u').app _)
        (Presheaf.cellToRestrict_cellOfRestrict F Y'.val (opExtraCell K B hK hs a))).symm ?_
      refine Eq.trans (Presheaf.cellToRestrict_map F u' _) ?_
      exact congrArg (Y.val.cellToRestrict F) (hu'.right a)

end HomotopyHypothesis.Model
