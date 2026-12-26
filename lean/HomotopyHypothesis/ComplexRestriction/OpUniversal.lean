import HomotopyHypothesis.ComplexRestriction.OpModel
import HomotopyHypothesis.Restriction.OperationsHom

/-!
# The universal property of the operation model

This file proves the universal property of the operation model (blueprint
`thm:operation-model-universal`, in the section "The operation tower", `sec:operation-tower`).
The operation model, its unit, its extra cells and the stage maps are in `OpModel.lean`.

Let `F : C → C'` adjoin exactly the fillers `h_j` of filler data `K`, and let `B = (Z, O, o, L)` be
an operation base for `K`, where `L` has boundary data `β_a`, whose operation tower has every step
injective at every `S_j`, with operation model `Op(B)`, unit `η_B : Z → F^*Op(B)` and extra cells
`e_B⁻¹(λ_1(c_a))`. For every model `W` of `C'`, every morphism of models `g : Z → F^*W` of `C` that
carries the given values to the operations of the fillers, and all cells `y_a` of `F^*W` with
`∂y_a = g(β_a)`, there is exactly one morphism of models `u : Op(B) → W` with `F^*u ∘ η_B = g` and
`(F^*u)(e_B⁻¹(λ_1(c_a))) = y_a` for every index `a` of `L` (`opModel_universal`).

The proof is that of the blueprint. Existence: the stage maps `g_m` define
`g_∞ : Z^{(∞)} → F^*W` (`opLiftTop`), which carries the operations of the colimit to the
operations of the fillers (`opLiftTop_op`), so `g_∞ ∘ e_B` commutes with the operations of the
fillers and is the restriction of a morphism `u : Op(B) → W` (`thm:filling-model-morphisms`).
Uniqueness: for another such `u'`, the composite `F^*u' ∘ e_B⁻¹` agrees with every stage map, by
induction on the stage; then `F^*u' ∘ e_B⁻¹ = g_∞`, hence `F^*u' = F^*u`, and `u' = u` since
restriction along `F` is faithful.

## Background

A morphism of models `F^*Y₁ → F^*Y₂` of `C` that commutes with the operations of the fillers is
the restriction of a morphism `Y₁ → Y₂` of models of `C'` (`exists_hom_of_commutesWithOps`,
`thm:filling-model-morphisms`, in `Restriction/OperationsHom.lean`). Restriction of morphisms of
models along a morphism of globular extensions that is surjective on objects, such as `F`
(`IsFilling.obj_surjective`, `lem:filling-bijective`, in `Cellular/Objects.lean`), is injective
(`restrictModelHom_injective`, `lem:restrict-faithful`, in `Restriction/Restrict.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)
  (B : OpBase K) (hK : IsFillingBy K)
  (hs : ∀ (j : K.Index) (m : Nat), Function.Injective (((opChain K B).step m).app (K.pair j).obj))
  (W : Mod C') (y : (a : B.extra.Index) → (restrictModel F W).val.Cell (B.extra.dim a))
  (g : (modelCat C).Hom B.base (restrictModel F W))
  (hy : ∀ a : B.extra.Index,
    (restrictModel F W).val.bdryOf _ (y a) = Presheaf.Bdry.map g _ (B.extra.bdry a))
  (hg : ∀ (j : K.Index) (w : B.base.val.obj (K.pair j).obj) (h : B.old j w),
    g.app _ (B.op j w h) = (fillerOpsOf K W.val).op j (g.app _ w))

include hg in
/-- **The morphism out of the colimit carries the operations of the colimit to those of the
fillers** (the second step of the proof of blueprint `thm:operation-model-universal`). If every
step of the tower is injective at every `S_j` and `g(o_j(w)) = h_j^*(g(w))` for every index `j`
and every `w ∈ O_j`, then `g_∞(o^{(∞)}_j(q)) = h_j^*(g_∞(q))` for every `q ∈ Z^{(∞)}(S_j)`. At the
class `q = λ_m(w)` this is `opLiftStage_op`. -/
theorem opLiftTop_op (j : K.Index) (q : (opColim K B).val.obj (K.pair j).obj) :
    (opLiftTop K B W y g hy).app _ ((opTop K B hs).op j q)
      = (fillerOpsOf K W.val).op j ((opLiftTop K B W y g hy).app _ q) := by
  induction q using Quot.ind with
  | mk u => exact opLiftStage_op K B W y g hy hg u.1 j u.2

include hy hg in
/-- **The universal property of the operation model** (blueprint
`thm:operation-model-universal`). Let `F : C → C'` adjoin exactly the fillers `h_j` of filler data
`K` (`def:is-filling-by`), and let `B = (Z, O, o, L)` be an operation base for `K`, where `L` has
dimensions `dim a` and boundary data `β_a`, whose operation tower has every step injective at
every `S_j`; write `Op(B)` for its operation model, `η_B : Z → F^*Op(B)` for its unit and
`e_B⁻¹(λ_1(c_a))` for its extra cell at an index `a` of `L` (`def:operation-model`,
`def:operation-model-unit`). Let `W` be a model of `C'`, `g : Z → F^*W` a morphism of models of
`C` with `g(o_j(w)) = h_j^*(g(w))` for every `j` and every `w ∈ O_j`, and `y_a` a `(dim a)`-cell
of `F^*W` with `∂y_a = g(β_a)` for every `a`. Then there is exactly one morphism of models
`u : Op(B) → W` of `C'` with `F^*u ∘ η_B = g` and `(F^*u)(e_B⁻¹(λ_1(c_a))) = y_a` for every `a`.

Existence: `g_∞ ∘ e_B` commutes with the operations of the fillers (`opLiftTop_op`,
`opIso_hom_op`), hence is `F^*u` for a morphism `u` (`thm:filling-model-morphisms`). Uniqueness:
`F^*u' ∘ e_B⁻¹` agrees with every stage map, by induction on the stage, since each cell `c_{j,w}`
attached for a pair is an operation value (`opNewCell_pair_zero`, `opNewCell_pair_succ`); then
`u' = u` by faithfulness (`lem:restrict-faithful`). -/
theorem opModel_universal :
    ∃ u : (modelCat C').Hom (opModel K B hK hs) W,
      ((modelCat C).comp (restrictModelHom F u) (opUnit K B hK hs) = g ∧
        ∀ a : B.extra.Index, (restrictModelHom F u).app _ (opExtraCell K B hK hs a) = y a) ∧
      ∀ u' : (modelCat C').Hom (opModel K B hK hs) W,
        ((modelCat C).comp (restrictModelHom F u') (opUnit K B hK hs) = g ∧
          ∀ a : B.extra.Index, (restrictModelHom F u').app _ (opExtraCell K B hK hs a) = y a) →
          u' = u := by
  let e := opIso K B hK hs
  let top := opLiftTop K B W y g hy
  -- Existence: `g_∞ ∘ e_B` commutes with the operations of the fillers, so it is `F^*u`.
  have hcomm : ∀ (j : K.Index) (w : (opModel K B hK hs).val.obj (F.obj (K.pair j).obj)),
      ((modelCat C).comp top e.hom).app _ ((fillerOpsOf K (opModel K B hK hs).val).op j w)
        = (fillerOpsOf K W.val).op j (((modelCat C).comp top e.hom).app _ w) := by
    intro j w
    refine Eq.trans (congrArg (top.app _) (opIso_hom_op K B hK hs j w)) ?_
    exact opLiftTop_op K B hs W y g hy hg j _
  refine Exists.elim (exists_hom_of_commutesWithOps hK ((modelCat C).comp top e.hom) hcomm)
    (fun u hu => ⟨u, ⟨?_, fun a => ?_⟩, fun u' hu' => ?_⟩)
  · -- `F^*u ∘ η_B = g_∞ ∘ e_B ∘ e_B⁻¹ ∘ λ_0 = g_∞ ∘ λ_0 = g`.
    refine PresheafHom.ext (fun b x => ?_)
    show (restrictModelHom F u).app b (e.inv.app b ((opLeg K B 0).app b x)) = g.app b x
    refine Eq.trans (congrArg (fun t : (modelCat C).Hom _ _ => t.app b _) hu) ?_
    exact congrArg (top.app b) (Iso.hom_inv_app e b ((opLeg K B 0).app b x))
  · show (restrictModelHom F u).app _
        (e.inv.app _ ((opLeg K B 1).app _ (opNewCell K B 0 (Sum.inl a)))) = y a
    refine Eq.trans (congrArg (fun t : (modelCat C).Hom _ _ => t.app _ _) hu) ?_
    refine Eq.trans (congrArg (top.app _)
      (Iso.hom_inv_app e _ ((opLeg K B 1).app _ (opNewCell K B 0 (Sum.inl a))))) ?_
    exact opLiftStage_cell K B W y g hy 0 (Sum.inl a)
  · -- Uniqueness: `F^*u' ∘ e_B⁻¹ ∘ λ_m = g_m` for every `m`, by induction on `m`.
    have hstage : ∀ n : Nat,
        (modelCat C).comp ((modelCat C).comp (restrictModelHom F u') e.inv) (opLeg K B n)
          = opLiftStage K B W y g hy n := by
      intro n
      induction n with
      | zero => exact hu'.left
      | succ m ih =>
        refine (opAttach K B m).hom_ext _ _ ?_ (fun a => ?_)
        · refine Eq.trans ?_ (opLiftStage_step K B W y g hy m).symm
          refine Eq.trans ?_ ih
          exact congrArg
            (fun t => (modelCat C).comp ((modelCat C).comp (restrictModelHom F u') e.inv) t)
            ((modelChainCocone (opChain K B)).leg_step m)
        · refine Eq.trans ?_ (opLiftStage_cell K B W y g hy m a).symm
          -- At a cell `c_{j,w}`, which is the operation value `o^{(m)}_j(w)`: `e_B⁻¹` carries it
          -- to an operation of the fillers, and `F^*u'` commutes with those
          -- (`lem:restrict-commutes-operations`).
          have hih : ∀ (j : K.Index) (w : ((opChain K B).obj m).val.obj (K.pair j).obj),
              ((modelCat C).comp ((modelCat C).comp (restrictModelHom F u') e.inv)
                (opLeg K B (m + 1))).app _ (opAt K B m j w)
                = (fillerOpsOf K W.val).op j ((opLiftStage K B W y g hy m).app _ w) := by
            intro j w
            show (restrictModelHom F u').app _
                (e.inv.app _ ((opTop K B hs).op j ((opLeg K B m).app _ w))) = _
            refine Eq.trans
              (congrArg ((restrictModelHom F u').app _) (opIso_inv_op K B hK hs j _)) ?_
            refine Eq.trans (restrictModelHom_commutesWithOps K u' j _) ?_
            exact congrArg ((fillerOpsOf K W.val).op j)
              (congrArg (fun t : (modelCat C).Hom _ _ => t.app _ w) ih)
          cases m with
          | zero =>
            match a with
            | Sum.inl a' => exact hu'.right a'
            | Sum.inr ⟨j, ⟨w, h⟩⟩ =>
              refine Eq.trans (congrArg _ (opNewCell_pair_zero K B j w h)) ?_
              exact hih j w
          | succ k =>
            match a with
            | ⟨j, ⟨w, h⟩⟩ =>
              refine Eq.trans (congrArg _ (opNewCell_pair_succ K B k j w h)) ?_
              exact hih j w
    have htop : (modelCat C).comp (restrictModelHom F u') e.inv = top :=
      chainColim_hom_ext (fun n => ((opChain K B).obj n).val) (opChain K B).step _ _
        (fun n => Eq.trans (hstage n) (opLiftTop_leg K B W y g hy n).symm)
    refine restrictModelHom_injective (IsFilling.obj_surjective ⟨K, hK⟩) u' u
      (Eq.trans ?_ hu.symm)
    refine PresheafHom.ext (fun b x => ?_)
    show (restrictModelHom F u').app b x = top.app b (e.hom.app b x)
    refine Eq.trans (congrArg ((restrictModelHom F u').app b) (Iso.inv_hom_app e b x)).symm ?_
    exact congrArg (fun t : (modelCat C).Hom _ _ => t.app b (e.hom.app b x)) htop

end HomotopyHypothesis.Model
