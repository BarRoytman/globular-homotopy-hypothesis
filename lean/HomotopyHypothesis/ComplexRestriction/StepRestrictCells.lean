import HomotopyHypothesis.ComplexRestriction.StepRestrict
import HomotopyHypothesis.Models.NewElements

/-!
# Restriction of an attachment along one filling step

This file formalizes the index set of an attachment along one filling step
(`def:restriction-step-index`) and the restriction theorem for one filling step
(`thm:restriction-step`), from the blueprint section "One filling step" (`sec:filling-step`). The
operation model of the restriction base and its attachment property are in `StepRestrict.lean`.

Let `F : C → C'` adjoin exactly the fillers `h_j` of filler data `K`, and suppose that attaching
cells to models of `C` is injective at every object `S_j` of a pair of `K`. Let `i : X → X''` attach
cells `c_a` to a model `X` of `C'` along cell data `L` (the variable `z` in the code). Then the
restriction `F^*i` has a presentation as a relative cell complex of models of `C` that attaches
exactly the following cells (`restrict_attachment`):
* the cells `c_a`, read in `F^*X''`, each at step `0`;
* for each index `j` and each `w ∈ X''(F(S_j))` that is not `i(x)` for any `x ∈ X(F(S_j))`, the cell
  `h_j^* w`, at a step `n` such that `w` lies in stage `n` of the presentation.

The index set, the cells and the stage clauses are `attachRestrictIdx`, `attachRestrictCell` and
`attachRestrictStage`. They are those of the generator system of `K` (`def:attachment-index`, in
`RestrictComplexes.lean`), except that the cells of `L` are required to be attached at step `0`
(`rem:filling-step-index`).

The proof is that of the blueprint. The inclusion `inc_{X,L} : X → Op(B)` of `X` into the operation
model of its restriction base `B` attaches the cells of `L` (`thm:restriction-step-attachment`), so
there is an isomorphism `α : Op(B) ≅ X''` under `X` matching the attached cells
(`lem:attachment-unique`). The operation complex presents `λ_0 : F^*X → Z^{(∞)}`
(`def:operation-tower-complex`); pushed along `e' = F^*α ∘ e_B⁻¹ : Z^{(∞)} ≅ F^*X''` it presents
`e' ∘ λ_0 = F^*α ∘ η_B = F^*(α ∘ inc_{X,L}) = F^*i` (`RelCellComplex.pushIso`,
`RelCellComplex.ofEq`, `def:presentation-push`). Its cells are, at step `0`, the cells of `L`, since
every element of the restriction base carries a given value, and, at a step `m + 1`, a cell
`c_{j,w}` for each new element `w` of the stage `m + 1` at `S_j`, whose image in `F^*X''` is
`h_j^* e'(λ_{m+1}(w))`. The steps of the tower are injective at every `S_j`, so the new elements
correspond, under the legs, exactly to the elements of `Z^{(∞)}(S_j)` outside the image of `λ_0`
(`lem:new-elements`), and these correspond under `e'` exactly to the elements of `X''(F(S_j))` that
are not of the form `i(x)`.

## Background

From `Models/Complex.lean`: the index set `Q.Idx` of a presentation `Q`, of pairs of a step and an
index of the cells attached at that step, and the cell `Q.cellOf a` of an index, read in the target
(`def:presentation-index`); the proposition `Q.InStage n y` that an element `y` of the target lies
in stage `n`, that is, is the image of an element of stage `n` under the leg (`def:in-stage`); and
`Q.AttachesExactly cell stage` (`def:attaches-exactly`): there is a bijection from `Q.Idx` onto the
index set of the family `cell` that carries each attached cell to the cell of its image index, the
step of attachment satisfying the stage clause `stage`. From `Models/NewElements.lean`: the map
`newEltMap` that sends a new element `w` of a stage `n + 1`, one that is not the image of an element
of stage `n`, to its image in the colimit (`def:new-elements`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)

section Index

variable {X X'' : Mod C'} (i : (modelCat C').Hom X X'') (z : CellData X.val)
  (c : (a : z.Index) → X''.val.Cell (z.dim a))

/-- **The index set of the restriction of an attachment along one filling step** (blueprint
`def:restriction-step-index` (1)): the disjoint union of the index set of `L` and the set of pairs
`(j, w)` of an index `j` of `K` and an element `w ∈ X''(F(S_j))` that is not `i(x)` for any
`x ∈ X(F(S_j))`. -/
def attachRestrictIdx : Type :=
  Sum z.Index (Σ j : K.Index, {w : X''.val.obj (F.obj (K.pair j).obj) // ¬ ∃ x, i.app _ x = w})

/-- **The cell of an index**, with its dimension (blueprint `def:restriction-step-index` (2)): the
cell `c_a` read in `F^*X''`, of dimension `dim a`, for an index `a` of `L`, and the `(n_j + 1)`-cell
`h_j^* w` of `F^*X''` for a pair `(j, w)`. -/
def attachRestrictCell : attachRestrictIdx K i z → Σ k : Nat, (restrictModel F X'').val.Cell k
  | Sum.inl a => ⟨z.dim a, X''.val.cellToRestrict F (c a)⟩
  | Sum.inr ⟨j, w⟩ => ⟨(K.pair j).dim + 1, (fillerOpsOf K X''.val).op j w.val⟩

/-- **The stage clauses** (blueprint `def:restriction-step-index` (3)), for a presentation `Q` of
`F^*i`: the clause of an index `a` of `L` at `n` says that `n = 0`, and that of a pair `(j, w)` at
`n` says that `w ∈ (F^*X'')(S_j)` lies in stage `n` of `Q`. -/
def attachRestrictStage (Q : RelCellComplex (restrictModelHom F i)) :
    attachRestrictIdx K i z → Nat → Prop
  | Sum.inl _, n => n = 0
  | Sum.inr ⟨_, w⟩, n => Q.InStage n w.val

end Index

/-- **Restriction of an attachment along one filling step** (blueprint `thm:restriction-step`). Let
`F : C → C'` adjoin exactly the fillers `h_j` of filler data `K` (`def:is-filling-by`), and suppose
that attaching cells to models of `C` is injective at `S_j` for every index `j` of `K`
(`def:attach-injective`). Let `i : X → X''` be a morphism of models of `C'` that attaches cells
`c_a` to `X` along cell data `L` (`def:is-attachment`). Then `F^*i` has a presentation `Q` as a
relative cell complex of models of `C` that attaches exactly the cells of the index set of
`attachRestrictIdx`, with the stage clauses of `attachRestrictStage` for `Q`
(`def:attaches-exactly`).

The presentation is the operation complex of the restriction base, pushed along the isomorphism `e'`
of its colimit with `F^*X''` (`thm:restriction-step-attachment`, `lem:attachment-unique`,
`def:presentation-push`); its attached cells are counted by the new elements of the stages of the
tower (`lem:new-elements`), the steps being injective at every `S_j`
(`lem:operation-tower-injective`). -/
theorem restrict_attachment (hK : IsFillingBy K)
    (hinj : ∀ j : K.Index, AttachInjectiveAt C (K.pair j).obj) {X X'' : Mod C'}
    (i : (modelCat C').Hom X X'') (z : CellData X.val)
    (c : (a : z.Index) → X''.val.Cell (z.dim a)) (h : IsAttachment i z c) :
    ∃ Q : RelCellComplex (restrictModelHom F i),
      Q.AttachesExactly (attachRestrictCell K i z c) (attachRestrictStage K i z Q) := by
  let B := restrictBase K X z
  have hsteps : ∀ (j : K.Index) (n : Nat),
      Function.Injective (((opChain K B).step n).app (K.pair j).obj) :=
    opChain_step_injective K B hinj
  let i' := restrictIncl K hK X z hsteps
  have hi' : restrictModelHom F i' = opUnit K B hK hsteps :=
    restrictModelHom_restrictIncl K hK X z hsteps
  refine Exists.elim (IsAttachment.exists_iso (isAttachment_restrictIncl K hK X z hsteps) h)
    (fun ε hε => ?_)
  let e₁ : Iso (C := modelCat C) (opColim K B) (restrictModel F X'') :=
    Iso.trans (opIso K B hK hsteps).symm ((restrictFunctor F).mapIso ε)
  have hi : (modelCat C).comp e₁.hom (opLeg K B 0) = restrictModelHom F i := by
    refine Eq.trans
      (congrArg (fun t => (modelCat C).comp (restrictModelHom F ε.hom) t) hi'.symm) ?_
    exact congrArg (restrictModelHom F) hε.left.left
  let Q := ((opComplex K B).pushIso e₁).ofEq hi
  have hspec := fun j : K.Index => newEltMap_spec (modelChainCocone_isColimit (opChain K B))
    (K.pair j).obj (fun n _ => hsteps j n)
  have he₁ : ∀ {b : C.cat.Obj} {q q' : (opColim K B).val.obj b},
      e₁.hom.app b q = e₁.hom.app b q' → q = q' := fun {b q q'} hq =>
    Eq.trans (Iso.inv_hom_app e₁ b q).symm
      (Eq.trans (congrArg (e₁.inv.app b) hq) (Iso.inv_hom_app e₁ b q'))
  -- A new element `w` of a stage `m + 1` is carried by `e' ∘ λ_{m+1}` to an element that is not of
  -- the form `i(x)`.
  have hnot : ∀ (m : Nat) (j : K.Index) (w : ((opChain K B).next m).val.obj (K.pair j).obj)
      (hw : ¬ imageAt K (opStep K B m).map j w),
      ¬ ∃ x, i.app _ x = e₁.hom.app _ ((opLeg K B (m + 1)).app _ w) := by
    intro m j w hw hx
    refine Exists.elim hx (fun x hx' => (hspec j).left
      ⟨m, ⟨w, fun h' => hw ((image_step_iff K B m j w).mp h')⟩⟩ ⟨x, he₁ ?_⟩)
    refine Eq.trans ?_ hx'
    exact (congrArg (fun t : (modelCat C).Hom _ _ => t.app _ x) hi)
  let e : Q.Idx → attachRestrictIdx K i z := fun a =>
    match a with
    | ⟨0, Sum.inl a⟩ => Sum.inl a
    | ⟨0, Sum.inr ⟨_, ⟨_, hw⟩⟩⟩ => absurd trivial hw
    | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩ =>
      Sum.inr ⟨j, ⟨e₁.hom.app _ ((opLeg K B (m + 1)).app _ w), hnot m j w hw⟩⟩
  refine ⟨Q, e, ?_, ?_, ?_⟩
  · -- The map of indices is injective: the indices of `L` are told apart by themselves, and the
    -- pairs by `lem:new-elements`, through the isomorphism `e'`.
    intro a a' haa'
    match a, a', haa' with
    | ⟨0, Sum.inl a⟩, ⟨0, Sum.inl a'⟩, h =>
      have ha : a = a' := Sum.inl.inj h
      subst ha
      rfl
    | ⟨0, Sum.inl _⟩, ⟨0, Sum.inr ⟨_, ⟨_, hw⟩⟩⟩, _ => exact absurd trivial hw
    | ⟨0, Sum.inl _⟩, ⟨_ + 1, _⟩, h => exact absurd h Sum.inl_ne_inr
    | ⟨0, Sum.inr ⟨_, ⟨_, hw⟩⟩⟩, _, _ => exact absurd trivial hw
    | ⟨_ + 1, _⟩, ⟨0, Sum.inl _⟩, h => exact absurd h Sum.inr_ne_inl
    | ⟨_ + 1, _⟩, ⟨0, Sum.inr ⟨_, ⟨_, hw⟩⟩⟩, _ => exact absurd trivial hw
    | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩, ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩, h =>
      have h₁ := Sigma.mk.inj (Sum.inr.inj h)
      have hj : j = j' := h₁.left
      subst hj
      have h₂ := he₁ (congrArg Subtype.val (eq_of_heq h₁.right))
      have h₃ := (hspec j).right.left
        (a₁ := ⟨m, ⟨w, fun h' => hw ((image_step_iff K B m j w).mp h')⟩⟩)
        (a₂ := ⟨m', ⟨w', fun h' => hw' ((image_step_iff K B m' j w').mp h')⟩⟩) h₂
      cases h₃
      rfl
  · -- It is surjective: an index of `L` comes from step `0`, and an element that is not of the form
    -- `i(x)` corresponds to a new element of some stage.
    intro s
    match s with
    | Sum.inl a => exact ⟨⟨0, Sum.inl a⟩, rfl⟩
    | Sum.inr ⟨j, ⟨y, hy⟩⟩ =>
      have hq : ¬ ∃ x, (opLeg K B 0).app _ x = e₁.inv.app _ y := by
        intro hx
        refine Exists.elim hx (fun x hx' => hy ⟨x, ?_⟩)
        refine Eq.trans (congrArg (fun t : (modelCat C).Hom _ _ => t.app _ x) hi).symm ?_
        exact Eq.trans (congrArg (e₁.hom.app _) hx') (Iso.hom_inv_app e₁ _ y)
      refine Exists.elim ((hspec j).right.right _ hq) (fun u hu => ?_)
      match u, hu with
      | ⟨m, ⟨w, hw₁⟩⟩, hu' =>
        refine ⟨⟨m + 1, ⟨j, ⟨w, fun h' => hw₁ ((image_step_iff K B m j w).mpr h')⟩⟩⟩, ?_⟩
        exact congrArg Sum.inr (congrArg (Sigma.mk j) (Subtype.ext
          (Eq.trans (congrArg (e₁.hom.app _) hu') (Iso.hom_inv_app e₁ _ y))))
  · -- Finally, the cells and the stage clauses.
    intro a
    match a with
    | ⟨0, Sum.inl a⟩ =>
      refine ⟨congrArg (Sigma.mk (z.dim a)) ?_, rfl⟩
      show X''.val.cellToRestrict F (c a)
        = (restrictModelHom F ε.hom).app _ (opExtraCell K B hK hsteps a)
      refine Eq.trans (congrArg (X''.val.cellToRestrict F) (hε.left.right a).symm) ?_
      refine Eq.trans (Presheaf.cellToRestrict_map F ε.hom _).symm ?_
      exact congrArg ((restrictModelHom F ε.hom).app _)
        (Presheaf.cellToRestrict_cellOfRestrict F _ (opExtraCell K B hK hsteps a))
    | ⟨0, Sum.inr ⟨_, ⟨_, hw⟩⟩⟩ => exact absurd trivial hw
    | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩ =>
      refine ⟨congrArg (Sigma.mk ((K.pair j).dim + 1)) ?_, ⟨w, rfl⟩⟩
      show (fillerOpsOf K X''.val).op j ((restrictModelHom F ε.hom).app _
          ((opIso K B hK hsteps).inv.app _ ((opLeg K B (m + 1)).app _ w)))
        = (restrictModelHom F ε.hom).app _ ((opIso K B hK hsteps).inv.app _
          ((opLeg K B (m + 2)).app _ (opNewCell K B (m + 1) ⟨j, ⟨w, hw⟩⟩)))
      refine Eq.trans (restrictModelHom_commutesWithOps K ε.hom j _).symm ?_
      refine congrArg ((restrictModelHom F ε.hom).app _) ?_
      refine Eq.trans (opIso_inv_op K B hK hsteps j ((opLeg K B (m + 1)).app _ w)).symm ?_
      refine congrArg ((opIso K B hK hsteps).inv.app _) ?_
      exact congrArg ((opLeg K B (m + 2)).app _) (opNewCell_pair_succ K B m j w hw).symm

end HomotopyHypothesis.Model
