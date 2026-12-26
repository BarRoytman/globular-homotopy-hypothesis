import HomotopyHypothesis.ComplexRestriction.OpUniversal
import HomotopyHypothesis.Models.NewElements
import HomotopyHypothesis.Restriction.FreeModel

/-!
# The unit of a free model along one filling step

This file formalizes the second part of the blueprint section "One filling step"
(`sec:filling-step`): the free base (`def:free-base`), its operation model as a free model
(`lem:operation-model-free`), the index set of a free model along one filling step
(`def:free-step-index`), and the theorem that the unit of a free model is a relative cell complex
(`thm:free-step`).

Let `F : C → C'` adjoin exactly the fillers `h_j` of filler data `K`, and let `X` be a model of `C`.
The free base `B^free_X` of `X` (`freeBase`) is the operation base with base `X`, with no given
values and no extra cell data; its operation tower attaches at step `0` a cell `c_{j,w}` for every
index `j` and every `w ∈ X(S_j)`, and at each later step a cell for each new element of the stage.
If every step of the tower is injective at every `S_j`, the unit `η_B : X → F^*Op(B)` of its
operation model exhibits `Op(B)` as a free model of `C'` on `X` along `F` (`isFreeModel_opUnit`):
with no given values and no extra cells, the universal property of the operation model
(`thm:operation-model-universal`) is that of a free model.

If moreover attaching cells to models of `C` is injective at every `S_j`, then for every morphism of
models `η : X → F^*Z` exhibiting `Z` as a free model of `C'` on `X` along `F`, `η` has a
presentation as a relative cell complex of models of `C` that attaches exactly, for each index `j`
and each `w ∈ Z(F(S_j))`, the cell `h_j^* w`, at a step `n` such that `w` lies in stage `n`
(`free_unit_step`). The index set, the cells and the stage clauses are `freeStepIdx`, `freeStepCell`
and `freeStepStage`; they are those of the generator system of `K` (`def:free-index`, in
`RestrictComplexes.lean`; `rem:filling-step-index`). The proof is that of the blueprint: there is an
isomorphism `α : Op(B) ≅ Z` under `X` (`lem:free-model-unique`), and the operation complex pushed
along `e' = F^*α ∘ e_B⁻¹` presents `η` (`def:presentation-push`). Its cells at step `0` are indexed
by the elements of `X`, carried injectively to `Z^{(∞)}` by the leg `λ_0`
(`lem:model-chain-injective`), and those at the later steps by the new elements of the stages,
carried to the elements outside the image of `λ_0` (`lem:new-elements`).

## Background

A morphism of models `η : X → F^*Z` exhibits `Z` as a free model of `C'` on `X` along `F`
(`IsFreeModel F η`, `def:free-model`, in `Restriction/FreeModel.lean`) if for every model `W` of
`C'` every morphism of models `f : X → F^*W` is `F^*u ∘ η` for exactly one morphism of models
`u : Z → W`. Two free models of `C'` on `X` along `F` are isomorphic under `X`
(`IsFreeModel.exists_iso`, `lem:free-model-unique`). The empty cell data are `CellData.empty`
(`def:cell-data-empty-sum-cells`, in `Models/Attach.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)

/-- **The free base** `B^free_X` of a model `X` of `C` (blueprint `def:free-base`): the operation
base for `K` with base `X`, with `O_j` empty for every index `j`, and with the empty cell data on
`X` as extra cell data. -/
def freeBase (X : Mod C) : OpBase K where
  base := X
  old _ _ := False
  op _ _ h := False.elim h
  bdry_op _ _ h := False.elim h
  extra := CellData.empty X.val

/-- **The operation model of the free base is a free model** (blueprint `lem:operation-model-free`).
Let `F : C → C'` adjoin exactly the fillers of filler data `K` (`def:is-filling-by`), let `X` be a
model of `C`, and suppose that every step of the operation tower of `B = B^free_X` is injective at
every `S_j`. Then the unit `η_B : X → F^*Op(B)` exhibits `Op(B)` as a free model of `C'` on `X`
along `F` (`def:free-model`). Since `B` has no given values and no extra cells, the hypotheses of
`thm:operation-model-universal` on a morphism of models `f : X → F^*W` are empty, and the theorem
gives exactly one `u : Op(B) → W` with `F^*u ∘ η_B = f`. -/
theorem isFreeModel_opUnit (hK : IsFillingBy K) (X : Mod C)
    (hs : ∀ (j : K.Index) (m : Nat),
      Function.Injective (((opChain K (freeBase K X)).step m).app (K.pair j).obj)) :
    IsFreeModel F (opUnit K (freeBase K X) hK hs) := by
  intro W f
  refine Exists.elim (opModel_universal K (freeBase K X) hK hs W (fun a => Empty.elim a) f
    (fun a => Empty.elim a) (fun _ _ h => False.elim h)) (fun u hu => ⟨u, hu.left.left, ?_⟩)
  exact fun u' hu' => hu.right u' ⟨hu', fun a => Empty.elim a⟩

/-- **The index set of a free model along one filling step** (blueprint `def:free-step-index` (1)):
for a model `Z` of `C'`, the pairs `(j, w)` of an index `j` of `K` and an element `w ∈ Z(F(S_j))`.
-/
def freeStepIdx (Z : Mod C') : Type := Σ j : K.Index, Z.val.obj (F.obj (K.pair j).obj)

/-- **The cell of an index**, with its dimension (blueprint `def:free-step-index` (2)): the
`(n_j + 1)`-cell `h_j^* w` of `F^*Z` for the pair `(j, w)`. -/
def freeStepCell (Z : Mod C') (s : freeStepIdx K Z) : Σ k : Nat, (restrictModel F Z).val.Cell k :=
  ⟨(K.pair s.1).dim + 1, (fillerOpsOf K Z.val).op s.1 s.2⟩

/-- **The stage clause** (blueprint `def:free-step-index` (3)), for a presentation `Q` of a morphism
of models `η : X → F^*Z`: the clause of `(j, w)` at `n` says that `w ∈ (F^*Z)(S_j)` lies in stage
`n` of `Q`. -/
def freeStepStage {X : Mod C} {Z : Mod C'} {η : (modelCat C).Hom X (restrictModel F Z)}
    (Q : RelCellComplex η) (s : freeStepIdx K Z) (n : Nat) : Prop :=
  Q.InStage n s.2

/-- **The unit of a free model along one filling step** (blueprint `thm:free-step`). Let
`F : C → C'` adjoin exactly the fillers `h_j` of filler data `K` (`def:is-filling-by`), and suppose
that attaching cells to models of `C` is injective at `S_j` for every index `j` of `K`
(`def:attach-injective`). Let `X` be a model of `C`, `Z` a model of `C'`, and `η : X → F^*Z` a
morphism of models that exhibits `Z` as a free model of `C'` on `X` along `F` (`def:free-model`).
Then `η` has a presentation `Q` as a relative cell complex of models of `C` that attaches exactly
the cells `h_j^* w`, one for each pair `(j, w)` with `w ∈ Z(F(S_j))`, with the stage clauses of
`freeStepStage` for `Q` (`def:attaches-exactly`).

The presentation is the operation complex of the free base pushed along the isomorphism
`e' = F^*α ∘ e_B⁻¹` (`lem:operation-model-free`, `lem:free-model-unique`, `def:presentation-push`).
The steps of the tower are injective at every `S_j` (`lem:operation-tower-injective`), so the cells
of step `0` are indexed by the elements of `X` through the injective leg `λ_0`
(`lem:model-chain-injective`), and those of the later steps by the new elements of the stages
(`lem:new-elements`). -/
theorem free_unit_step (hK : IsFillingBy K)
    (hinj : ∀ j : K.Index, AttachInjectiveAt C (K.pair j).obj) {X : Mod C} {Z : Mod C'}
    {η : (modelCat C).Hom X (restrictModel F Z)} (hη : IsFreeModel F η) :
    ∃ Q : RelCellComplex η, Q.AttachesExactly (freeStepCell K Z) (freeStepStage K Q) := by
  let B := freeBase K X
  have hsteps : ∀ (j : K.Index) (n : Nat),
      Function.Injective (((opChain K B).step n).app (K.pair j).obj) :=
    opChain_step_injective K B hinj
  refine Exists.elim (IsFreeModel.exists_iso (isFreeModel_opUnit K hK X hsteps) hη)
    (fun ε hε => ?_)
  let e₁ : Iso (C := modelCat C) (opColim K B) (restrictModel F Z) :=
    Iso.trans (opIso K B hK hsteps).symm ((restrictFunctor F).mapIso ε)
  have hi : (modelCat C).comp e₁.hom (opLeg K B 0) = η := hε.left
  let Q := ((opComplex K B).pushIso e₁).ofEq hi
  have hspec := fun j : K.Index => newEltMap_spec (modelChainCocone_isColimit (opChain K B))
    (K.pair j).obj (fun n _ => hsteps j n)
  have hleg0 : ∀ j : K.Index, Function.Injective ((opLeg K B 0).app (K.pair j).obj) :=
    fun j => leg_injective_of_step_injective (modelChainCocone_isColimit (opChain K B)) _ 0
      (fun k _ => hsteps j k)
  have he₁ : ∀ {b : C.cat.Obj} {q q' : (opColim K B).val.obj b},
      e₁.hom.app b q = e₁.hom.app b q' → q = q' := fun {b q q'} hq =>
    Eq.trans (Iso.inv_hom_app e₁ b q).symm
      (Eq.trans (congrArg (e₁.inv.app b) hq) (Iso.inv_hom_app e₁ b q'))
  let e : Q.Idx → freeStepIdx K Z := fun a =>
    match a with
    | ⟨0, Sum.inl a⟩ => Empty.elim a
    | ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩ => ⟨j, e₁.hom.app _ ((opLeg K B 0).app _ w)⟩
    | ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩ => ⟨j, e₁.hom.app _ ((opLeg K B (m + 1)).app _ w)⟩
  refine ⟨Q, e, ?_, ?_, ?_⟩
  · -- The map of indices is injective: at step `0` because the leg `λ_0` is injective at `S_j`;
    -- between step `0` and a later step, and between two later steps, by `lem:new-elements`.
    intro a a' haa'
    match a, a', haa' with
    | ⟨0, Sum.inl a⟩, _, _ => exact Empty.elim a
    | _, ⟨0, Sum.inl a⟩, _ => exact Empty.elim a
    | ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩, ⟨0, Sum.inr ⟨j', ⟨w', _⟩⟩⟩, h =>
      have h₁ := Sigma.mk.inj h
      have hj : j = j' := h₁.left
      subst hj
      have hw : w = w' := hleg0 j (he₁ (eq_of_heq h₁.right))
      subst hw
      rfl
    | ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩, ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩, h =>
      have h₁ := Sigma.mk.inj h
      have hj : j = j' := h₁.left
      subst hj
      exact absurd ⟨w, he₁ (eq_of_heq h₁.right)⟩ ((hspec j).left
        ⟨m', ⟨w', fun h' => hw' ((image_step_iff K B m' j w').mp h')⟩⟩)
    | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩, ⟨0, Sum.inr ⟨j', ⟨w', _⟩⟩⟩, h =>
      have h₁ := Sigma.mk.inj h
      have hj : j = j' := h₁.left
      subst hj
      exact absurd ⟨w', (he₁ (eq_of_heq h₁.right)).symm⟩ ((hspec j).left
        ⟨m, ⟨w, fun h' => hw ((image_step_iff K B m j w).mp h')⟩⟩)
    | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩, ⟨m' + 1, ⟨j', ⟨w', hw'⟩⟩⟩, h =>
      have h₁ := Sigma.mk.inj h
      have hj : j = j' := h₁.left
      subst hj
      have h₃ := (hspec j).right.left
        (a₁ := ⟨m, ⟨w, fun h' => hw ((image_step_iff K B m j w).mp h')⟩⟩)
        (a₂ := ⟨m', ⟨w', fun h' => hw' ((image_step_iff K B m' j w').mp h')⟩⟩)
        (he₁ (eq_of_heq h₁.right))
      cases h₃
      rfl
  · -- It is surjective: an element of the form `e'(λ_0(x))` comes from step `0`, and any other
    -- corresponds to a new element of some stage.
    intro s
    match s with
    | ⟨j, y⟩ =>
      by_cases hq : ∃ x, (opLeg K B 0).app _ x = e₁.inv.app _ y
      · refine Exists.elim hq (fun x hx => ⟨⟨0, Sum.inr ⟨j, ⟨x, fun h => h⟩⟩⟩, ?_⟩)
        exact congrArg (Sigma.mk j)
          (Eq.trans (congrArg (e₁.hom.app _) hx) (Iso.hom_inv_app e₁ _ y))
      · refine Exists.elim ((hspec j).right.right _ hq) (fun u hu => ?_)
        match u, hu with
        | ⟨m, ⟨w, hw₁⟩⟩, hu' =>
          refine ⟨⟨m + 1, ⟨j, ⟨w, fun h' => hw₁ ((image_step_iff K B m j w).mpr h')⟩⟩⟩, ?_⟩
          exact congrArg (Sigma.mk j)
            (Eq.trans (congrArg (e₁.hom.app _) hu') (Iso.hom_inv_app e₁ _ y))
  · -- Finally, the cells and the stage clauses.
    intro a
    match a with
    | ⟨0, Sum.inl a⟩ => exact Empty.elim a
    | ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩ =>
      refine ⟨congrArg (Sigma.mk ((K.pair j).dim + 1)) ?_, ⟨w, rfl⟩⟩
      show (fillerOpsOf K Z.val).op j ((restrictModelHom F ε.hom).app _
          ((opIso K B hK hsteps).inv.app _ ((opLeg K B 0).app _ w)))
        = (restrictModelHom F ε.hom).app _ ((opIso K B hK hsteps).inv.app _
          ((opLeg K B 1).app _ (opNewCell K B 0 (Sum.inr ⟨j, ⟨w, hw⟩⟩))))
      refine Eq.trans (restrictModelHom_commutesWithOps K ε.hom j _).symm ?_
      refine congrArg ((restrictModelHom F ε.hom).app _) ?_
      refine Eq.trans (opIso_inv_op K B hK hsteps j ((opLeg K B 0).app _ w)).symm ?_
      refine congrArg ((opIso K B hK hsteps).inv.app _) ?_
      exact congrArg ((opLeg K B 1).app _) (opNewCell_pair_zero K B j w hw).symm
    | ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩ =>
      refine ⟨congrArg (Sigma.mk ((K.pair j).dim + 1)) ?_, ⟨w, rfl⟩⟩
      show (fillerOpsOf K Z.val).op j ((restrictModelHom F ε.hom).app _
          ((opIso K B hK hsteps).inv.app _ ((opLeg K B (m + 1)).app _ w)))
        = (restrictModelHom F ε.hom).app _ ((opIso K B hK hsteps).inv.app _
          ((opLeg K B (m + 2)).app _ (opNewCell K B (m + 1) ⟨j, ⟨w, hw⟩⟩)))
      refine Eq.trans (restrictModelHom_commutesWithOps K ε.hom j _).symm ?_
      refine congrArg ((restrictModelHom F ε.hom).app _) ?_
      refine Eq.trans (opIso_inv_op K B hK hsteps j ((opLeg K B (m + 1)).app _ w)).symm ?_
      refine congrArg ((opIso K B hK hsteps).inv.app _) ?_
      exact congrArg ((opLeg K B (m + 2)).app _) (opNewCell_pair_succ K B m j w hw).symm

end HomotopyHypothesis.Model
