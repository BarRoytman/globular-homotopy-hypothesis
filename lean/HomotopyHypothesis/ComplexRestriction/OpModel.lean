import HomotopyHypothesis.ComplexRestriction.OpColimit
import HomotopyHypothesis.Restriction.Operations

/-!
# The operation model

This file formalizes the operation model of an operation base, its unit and its extra cells, from
the blueprint section "The operation tower" (`sec:operation-tower`): `def:operation-model`,
`def:operation-model-unit` and `lem:operation-model-unit-ops`. It also builds the morphisms out of
the stages of the operation tower used in the proof of `thm:operation-model-universal`, which is
in `OpUniversal.lean`.

Let `F : C → C'` be a morphism of globular extensions, `K` filler data over `F` with pairs `p_j`
of `n_j`-cells at objects `S_j` and fillers `h_j`, and `B = (Z, O, o, L)` an operation base for
`K`, where `L` has boundary data `β_a`, with operation tower `Z = Z^{(0)} → Z^{(1)} → ⋯`, steps
`i_m`, attached cells `c_a` and `c_{j,w}`, and colimit `Z^{(∞)}` with legs `λ_m`
(`OpTower.lean`). Suppose that every step is injective at every `S_j`, which holds when attaching
cells to models of `C` is injective at every `S_j` (`opChain_step_injective`), and that `F`
adjoins exactly the fillers of `K`. Then:
* the maps `o^{(∞)}_j` of `def:colimit-operations` are operations on `Z^{(∞)}` for the pairs of
  `K` (`opTop`, `def:operation-model` (1));
* `Z^{(∞)}` with these operations defines a model `Op(B)` of `C'`, the operation model (`opModel`,
  `def:operation-model` (2)), by `def:filling-model`; the isomorphism `e_B : F^*Op(B) ≅ Z^{(∞)}`
  (`opIso`, `def:operation-model` (3)) is the inverse of the isomorphism of `def:filling-model`,
  and it carries the operations `h_j^*` of the fillers to the `o^{(∞)}_j` (`opIso_hom_op`,
  `opIso_inv_op`, from `thm:filling-model-objects`);
* the unit is `η_B = e_B⁻¹ ∘ λ_0 : Z → F^*Op(B)` (`opUnit`), and the extra cell of an index `a`
  of `L` is the cell `e_B⁻¹(λ_1(c_a))` of `F^*Op(B)` (`opExtraCell`), as in
  `def:operation-model-unit`; the unit carries the given values to the operations of the
  fillers, `η_B(o_j(w)) = h_j^*(η_B(w))` (`opUnit_op`, `lem:operation-model-unit-ops`).

The second part of the file builds the morphisms out of the stages of the tower that the proof
of `thm:operation-model-universal` uses (its first step). For a model `W` of `C'`, a morphism of
models `g : Z → F^*W` and cells `y_a` of `F^*W` with `∂y_a = g(β_a)`, the stage maps
`g_m : Z^{(m)} → F^*W` (`opLiftStage`) are `g_0 = g` and, for `g_{m+1}`, the morphism out of the
attachment `i_m` that restricts to `g_m` and sends `c_a` to `y_a` and `c_{j,w}` to
`h_j^*(g_m(w))` (`opFillers`). If `g` carries the given values to the operations of the fillers,
then `g_{m+1}(o^{(m)}_j(w)) = h_j^*(g_m(w))` for every `m` (`opLiftStage_op`). The stage maps form
a cocone and define a morphism `g_∞` out of the colimit (`opLiftTop`). None of this uses the
injectivity of the steps.

## Background

* Operations on a presheaf for a family of pairs (`Operations`, `def:operations`); the
  operations `h^Y_j(w) = h_j^* w` of the fillers on the restriction `F^*Y` of a presheaf `Y` on
  `C'` (`fillerOpsOf`, `def:filler-operations`); and, when `F` adjoins exactly the fillers of
  `K`, the model `modelOfOps hK X h` of `C'` given by a model `X` of `C` with operations `h` for
  the pairs of `K`, with the isomorphism `X ≅ F^*(modelOfOps hK X h)` (`modelOfOpsIso`,
  `def:filling-model`), which carries `h` to the operations of the fillers
  (`modelOfOpsIso_commutesWithOps`, `thm:filling-model-objects`). All of these are in
  `Restriction/Operations.lean`.
* The chosen morphism out of an attachment with a given base morphism and given fillers
  (`IsAttachment.lift`, `def:attachment-lift`, in `Models/Attach.lean`).
* The operations `o^{(m)}_j` on the stages, with values in the next stage (`opAt`,
  `def:stage-operations`), and the maps `o^{(∞)}_j` on the colimit (`opTopFun`,
  `def:colimit-operations`), in `OpColimit.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)
  (B : OpBase K) (hK : IsFillingBy K)
  (hs : ∀ (j : K.Index) (m : Nat), Function.Injective (((opChain K B).step m).app (K.pair j).obj))

/-- **The operations of the colimit** (blueprint `def:operation-model` (1)). If every step `i_m`
of the operation tower is injective at every `S_j`, the operations `o^{(∞)}` on `Z^{(∞)}` for the
pairs of `K` given by the maps `o^{(∞)}_j` of `def:colimit-operations` (`opTopFun`); their values
have the required boundary data by `lem:colimit-operations` (`opTopFun_bdry`). -/
noncomputable def opTop : Operations (opColim K B).val K.pair :=
  Operations.ofBdry (fun j => opTopFun K B j (hs j)) (fun j => opTopFun_bdry K B j (hs j))

/-- **The operation model** (blueprint `def:operation-model` (2)). Let `F` adjoin exactly the
fillers of `K` (`def:is-filling-by`), and let every step of the operation tower of `B` be
injective at every `S_j`. The operation model `Op(B)` is the model of `C'` given by the colimit
`Z^{(∞)}` and the operations `o^{(∞)}_j` (`modelOfOps`, `def:filling-model`). -/
noncomputable def opModel : Mod C' :=
  modelOfOps hK (opColim K B) (opTop K B hs)

/-- **The isomorphism of the operation model** (blueprint `def:operation-model` (3)): the
isomorphism of models `e_B : F^*Op(B) ≅ Z^{(∞)}` of `C`, inverse to the isomorphism
`Z^{(∞)} ≅ F^*Op(B)` of `def:filling-model`. -/
noncomputable def opIso :
    Iso (C := modelCat C) (restrictModel F (opModel K B hK hs)) (opColim K B) :=
  Iso.symm (modelOfOpsIso hK (opColim K B) (opTop K B hs))

/-- The inverse `e_B⁻¹ : Z^{(∞)} → F^*Op(B)` carries the operations of the colimit to the
operations of the fillers: `e_B⁻¹(o^{(∞)}_j(q)) = h_j^*(e_B⁻¹(q))` for every index `j` and every
`q ∈ Z^{(∞)}(S_j)`. This is `thm:filling-model-objects` for `Z^{(∞)}` with its operations, as used
in the proof of `lem:operation-model-unit-ops`. -/
theorem opIso_inv_op (j : K.Index) (q : (opColim K B).val.obj (K.pair j).obj) :
    (opIso K B hK hs).inv.app _ ((opTop K B hs).op j q)
      = (fillerOpsOf K (opModel K B hK hs).val).op j ((opIso K B hK hs).inv.app _ q) :=
  modelOfOpsIso_commutesWithOps hK (opColim K B) (opTop K B hs) j q

/-- The isomorphism `e_B : F^*Op(B) → Z^{(∞)}` carries the operations of the fillers to those of
the colimit: `e_B(h_j^* w) = o^{(∞)}_j(e_B(w))` for every index `j` and every
`w ∈ (F^*Op(B))(S_j)`. It follows from `opIso_inv_op` at `e_B(w)`, since `e_B ∘ e_B⁻¹` is the
identity; the existence part of the proof of `thm:operation-model-universal` uses it. -/
theorem opIso_hom_op (j : K.Index) (w : (opModel K B hK hs).val.obj (F.obj (K.pair j).obj)) :
    (opIso K B hK hs).hom.app _ ((fillerOpsOf K (opModel K B hK hs).val).op j w)
      = (opTop K B hs).op j ((opIso K B hK hs).hom.app _ w) := by
  refine Eq.trans (congrArg (fun t => (opIso K B hK hs).hom.app _
    ((fillerOpsOf K (opModel K B hK hs).val).op j t))
    (Iso.inv_hom_app (opIso K B hK hs) _ w).symm) ?_
  refine Eq.trans (congrArg ((opIso K B hK hs).hom.app _) (opIso_inv_op K B hK hs j _).symm) ?_
  exact Iso.hom_inv_app (opIso K B hK hs) _ _

/-- **The unit of the operation model** (blueprint `def:operation-model-unit`): the morphism of
models `η_B = e_B⁻¹ ∘ λ_0 : Z → F^*Op(B)` of `C`. -/
noncomputable def opUnit : (modelCat C).Hom B.base (restrictModel F (opModel K B hK hs)) :=
  (modelCat C).comp (opIso K B hK hs).inv (opLeg K B 0)

/-- **The extra cells of the operation model** (blueprint `def:operation-model-unit`): for an
index `a` of the extra cell data `L` of `B`, the cell `e_B⁻¹(λ_1(c_a))` of `F^*Op(B)`, the image of
the cell `c_a` attached at step `0`. -/
noncomputable def opExtraCell (a : B.extra.Index) :
    (restrictModel F (opModel K B hK hs)).val.Cell (B.extra.dim a) :=
  (opIso K B hK hs).inv.app _ ((opLeg K B 1).app _ (opNewCell K B 0 (Sum.inl a)))

/-- **The unit carries the given values to the operations of the fillers** (blueprint
`lem:operation-model-unit-ops`): `η_B(o_j(w)) = h_j^*(η_B(w))` for every index `j` and every
`w ∈ O_j`. The step `i_0` carries `o_j(w)` to `o^{(0)}_j(w)`, so by the cocone equation
`λ_0(o_j(w)) = λ_1(o^{(0)}_j(w)) = o^{(∞)}_j(λ_0(w))`, and `e_B⁻¹` carries this to
`h_j^*(e_B⁻¹(λ_0(w)))` (`opIso_inv_op`). -/
theorem opUnit_op (j : K.Index) (w : B.base.val.obj (K.pair j).obj) (h : B.old j w) :
    (opUnit K B hK hs).app _ (B.op j w h)
      = (fillerOpsOf K (opModel K B hK hs).val).op j ((opUnit K B hK hs).app _ w) := by
  show (opIso K B hK hs).inv.app _ ((opLeg K B 0).app _ (B.op j w h)) = _
  refine Eq.trans ?_ (opIso_inv_op K B hK hs j ((opLeg K B 0).app _ w))
  refine congrArg ((opIso K B hK hs).inv.app _) ?_
  show _ = (opLeg K B 1).app _ (opAt K B 0 j w)
  refine Eq.trans ?_ (congrArg ((opLeg K B 1).app _) (opAt_zero_old K B j w h)).symm
  exact (congrArg (fun t : (modelCat C).Hom _ _ => t.app _ (B.op j w h))
    ((modelChainCocone (opChain K B)).leg_step 0)).symm

/-- For `w ∈ Z(S_j)` outside `O_j`, the cell `c_{j,w}` attached at step `0` is the operation value
`o^{(0)}_j(w)` (blueprint `def:stage-operations` (1), second case, read from right to left). -/
theorem opNewCell_pair_zero (j : K.Index) (w : B.base.val.obj (K.pair j).obj) (h : ¬ B.old j w) :
    opNewCell K B 0 (Sum.inr ⟨j, ⟨w, h⟩⟩) = opAt K B 0 j w :=
  (opAt_zero_new K B j w h).symm

/-- For `w ∈ Z^{(m+1)}(S_j)` not in the image of `i_m`, the cell `c_{j,w}` attached at step
`m + 1` is the operation value `o^{(m+1)}_j(w)` (blueprint `def:stage-operations` (2), second case,
read from right to left). -/
theorem opNewCell_pair_succ (m : Nat) (j : K.Index)
    (w : ((opChain K B).obj (m + 1)).val.obj (K.pair j).obj)
    (h : ¬ imageAt K (opStep K B m).map j w) :
    opNewCell K B (m + 1) ⟨j, ⟨w, h⟩⟩ = opAt K B (m + 1) j w :=
  (opAt_succ_new K B m j w h).symm

/-! ### Morphisms out of the stages of the tower -/

section Lift

variable (W : Mod C') (y : (a : B.extra.Index) → (restrictModel F W).val.Cell (B.extra.dim a))

/-- The fillers at step `m` for a morphism of models `G : Z^{(m)} → F^*W`, used to define the
stage maps of the proof of blueprint `thm:operation-model-universal`: at step `0`, the given cell
`y_a` for the cell `c_a` of an index `a` of `L`; at every step, the operation value `h_j^*(G(w))`
of the fillers of `W` for the cell `c_{j,w}`. -/
def opFillers : (n : Nat) → (G : (modelCat C).Hom ((opChain K B).obj n) (restrictModel F W)) →
    (a : (opCells K B n).Index) → (restrictModel F W).val.Cell ((opCells K B n).dim a)
  | 0, _, Sum.inl a => y a
  | 0, G, Sum.inr ⟨j, w⟩ => (fillerOpsOf K W.val).op j (G.app _ w.val)
  | _ + 1, G, ⟨j, w⟩ => (fillerOpsOf K W.val).op j (G.app _ w.val)

/-- The fillers of step `0` have the boundaries required for a morphism out of the attachment
`i_0`: if `∂y_a = G(β_a)` for every index `a` of `L`, then the filler of every cell attached at
step `0` has as boundary datum the image under `G` of the boundary datum of that cell. For
`c_{j,w}` this holds because `∂(h_j^*(G(w))) = ∂_{p_j}(G(w)) = G(∂_{p_j} w)`
(`lem:operations-boundary`, `lem:pair-boundary-natural`). -/
theorem bdryOf_opFillers_zero (G : (modelCat C).Hom B.base (restrictModel F W))
    (hy : ∀ a : B.extra.Index,
      (restrictModel F W).val.bdryOf _ (y a) = Presheaf.Bdry.map G _ (B.extra.bdry a)) :
    ∀ a : (opCells K B 0).Index, (restrictModel F W).val.bdryOf _ (opFillers K B W y 0 G a)
      = Presheaf.Bdry.map G _ ((opCells K B 0).bdry a)
  | Sum.inl a => hy a
  | Sum.inr ⟨j, w⟩ => Eq.trans ((fillerOpsOf K W.val).bdryOf_op j _)
      (Presheaf.pairBdry_map G (K.pair j) w.val).symm

/-- The fillers of a step `m + 1` have the boundaries required for a morphism out of the
attachment `i_{m+1}`, with no condition, as in `bdryOf_opFillers_zero` for the cells `c_{j,w}`. -/
theorem bdryOf_opFillers_succ (m : Nat)
    (G : (modelCat C).Hom ((opChain K B).obj (m + 1)) (restrictModel F W)) :
    ∀ a : (opCells K B (m + 1)).Index,
      (restrictModel F W).val.bdryOf _ (opFillers K B W y (m + 1) G a)
        = Presheaf.Bdry.map G _ ((opCells K B (m + 1)).bdry a)
  | ⟨j, w⟩ => Eq.trans ((fillerOpsOf K W.val).bdryOf_op j _)
      (Presheaf.pairBdry_map G (K.pair j) w.val).symm

variable (g : (modelCat C).Hom B.base (restrictModel F W))
  (hy : ∀ a : B.extra.Index,
    (restrictModel F W).val.bdryOf _ (y a) = Presheaf.Bdry.map g _ (B.extra.bdry a))

/-- **The stage maps** `g_m : Z^{(m)} → F^*W` of the first step of the proof of blueprint
`thm:operation-model-universal`: `g_0 = g`, and `g_{m+1}` is the chosen morphism out of the
attachment `i_m` (`def:attachment-lift`) that restricts to `g_m` and has the fillers
`opFillers`. The recursion treats `1` apart from `m + 2` because the fillers of step `0` need the
hypothesis `∂y_a = g(β_a)`. -/
noncomputable def opLiftStage :
    (n : Nat) → (modelCat C).Hom ((opChain K B).obj n) (restrictModel F W)
  | 0 => g
  | 1 => (opAttach K B 0).lift _ g (opFillers K B W y 0 g) (bdryOf_opFillers_zero K B W y g hy)
  | m + 2 => (opAttach K B (m + 1)).lift _ (opLiftStage (m + 1))
      (opFillers K B W y (m + 1) (opLiftStage (m + 1)))
      (bdryOf_opFillers_succ K B W y m (opLiftStage (m + 1)))

/-- The stage maps form a cocone: `g_{m+1} ∘ i_m = g_m` (`lem:attachment-lift`). -/
theorem opLiftStage_step : ∀ m : Nat,
    (modelCat C).comp (opLiftStage K B W y g hy (m + 1)) ((opChain K B).step m)
      = opLiftStage K B W y g hy m
  | 0 => IsAttachment.lift_comp _ _ _ _ _
  | _ + 1 => IsAttachment.lift_comp _ _ _ _ _

/-- The stage map `g_{m+1}` sends each cell attached at step `m` to its filler of `opFillers`
(`lem:attachment-lift`). -/
theorem opLiftStage_cell : ∀ (m : Nat) (a : (opCells K B m).Index),
    (opLiftStage K B W y g hy (m + 1)).app _ (opNewCell K B m a)
      = opFillers K B W y m (opLiftStage K B W y g hy m) a
  | 0, a => IsAttachment.lift_cell _ _ _ _ _ a
  | _ + 1, a => IsAttachment.lift_cell _ _ _ _ _ a

/-- The cocone equation at an element: `g_{m+1}(i_m(x)) = g_m(x)` for every `x ∈ Z^{(m)}(b)`. -/
theorem opLiftStage_step_app (m : Nat) {b : C.cat.Obj} (x : ((opChain K B).obj m).val.obj b) :
    (opLiftStage K B W y g hy (m + 1)).app b (((opChain K B).step m).app b x)
      = (opLiftStage K B W y g hy m).app b x :=
  congrArg (fun t : (modelCat C).Hom _ _ => t.app b x) (opLiftStage_step K B W y g hy m)

/-- **The stage maps carry the operation values to the operations of the fillers** (the second
step of the proof of blueprint `thm:operation-model-universal`). If `g(o_j(w)) = h_j^*(g(w))` for
every index `j` and every `w ∈ O_j`, then `g_{m+1}(o^{(m)}_j(w)) = h_j^*(g_m(w))` for every `m`,
every `j` and every `w ∈ Z^{(m)}(S_j)`. The proof is by induction on `m`, following the cases of
`opAt`: a given value `i_0(o_j(w))` goes to `g_0(o_j(w))` since `g_1 ∘ i_0 = g`; an attached cell
`c_{j,w}` goes to its filler; and a value at `w = i_m(x)`, for the chosen `x`, is carried by the
induction hypothesis and the cocone equation. -/
theorem opLiftStage_op
    (hg : ∀ (j : K.Index) (w : B.base.val.obj (K.pair j).obj) (h : B.old j w),
      g.app _ (B.op j w h) = (fillerOpsOf K W.val).op j (g.app _ w)) :
    ∀ (m : Nat) (j : K.Index) (w : ((opChain K B).obj m).val.obj (K.pair j).obj),
      (opLiftStage K B W y g hy (m + 1)).app _ (opAt K B m j w)
        = (fillerOpsOf K W.val).op j ((opLiftStage K B W y g hy m).app _ w)
  | 0, j, w => by
    by_cases h : B.old j w
    · rw [opAt_zero_old K B j w h]
      exact Eq.trans (opLiftStage_step_app K B W y g hy 0 _) (hg j w h)
    · rw [opAt_zero_new K B j w h]
      exact opLiftStage_cell K B W y g hy 0 (Sum.inr ⟨j, ⟨w, h⟩⟩)
  | m + 1, j, w => by
    by_cases h : ∃ x : ((opChain K B).obj m).val.obj (K.pair j).obj,
        ((opChain K B).step m).app _ x = w
    · refine Eq.trans (congrArg _ (dite_eq_left h)) ?_
      refine Eq.trans (opLiftStage_step_app K B W y g hy (m + 1) _) ?_
      refine Eq.trans (opLiftStage_op hg m j _) ?_
      refine congrArg ((fillerOpsOf K W.val).op j) ?_
      refine Eq.trans (opLiftStage_step_app K B W y g hy m _).symm ?_
      exact congrArg _ (Classical.choose_spec h)
    · have h' : ¬ imageAt K (opStep K B m).map j w :=
        fun h' => h ((image_step_iff K B m j w).mpr h')
      rw [opAt_succ_new K B m j w h']
      exact opLiftStage_cell K B W y g hy (m + 1) ⟨j, ⟨w, h'⟩⟩

/-- The morphism `g_∞ : Z^{(∞)} → F^*W` defined by the stage maps: the class of `(m, x)` goes to
`g_m(x)` (`chainColimDesc`, `def:presheaf-chain-colimit-desc`). -/
noncomputable def opLiftTop : (modelCat C).Hom (opColim K B) (restrictModel F W) :=
  chainColimDesc (fun n => ((opChain K B).obj n).val) (opChain K B).step
    (fun n => opLiftStage K B W y g hy n) (fun n => opLiftStage_step K B W y g hy n)

/-- The morphism `g_∞` out of the colimit restricts to the stage maps, `g_∞ ∘ λ_m = g_m`; this
holds by definition. -/
theorem opLiftTop_leg (n : Nat) :
    (modelCat C).comp (opLiftTop K B W y g hy) (opLeg K B n) = opLiftStage K B W y g hy n := rfl

end Lift

end HomotopyHypothesis.Model
