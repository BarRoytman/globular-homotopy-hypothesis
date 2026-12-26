import HomotopyHypothesis.ComplexRestriction.TowerAttachGlue

/-!
# The cells of the restricted attachment tower and their elements

This file formalizes Steps 2 and 3 and the first half of Step 4 of the proof of the blueprint
theorem `thm:restriction-tower-attachment` (subsection "The attachment tower",
`sec:restriction-towers-attach`): the dependencies, the injectivity at the arities, the elements of
the generated cells, and the fact that they do not come from `X`. The theorem is in
`TowerComplex.lean`.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with stages `C_ℓ`, steps `F_ℓ`,
composites `F_{<ℓ}`, inverses on objects `F_{<ℓ}^{-1}`, legs `λ_ℓ`, and filler data `K_ℓ` with pairs
at objects `S_{ℓ,j}`; suppose that attaching cells to models of `C` is injective at the objects
receiving a globe. Let `X'^{(ℓ)}`, `b_ℓ`, `x_ℓ` be the attachment tower of cell data `L` on a model
`X` of `D` (code variable `z`), and `v_ℓ : X'^{(ℓ)} → λ_ℓ^* Z` a compatible family whose
restrictions to the bottom form a colimit cocone, with glued base map `b_∞ : X → Z`
(`def:attachment-tower-glue`).

Restricting the presentations of the `x_ℓ` along the `F_{<ℓ}` and flattening
(`thm:restriction-lax-system`) gives, for a generator `g = (k, j)` of the tower, two kinds of cells:
the cells attached for the pair `p_{k,j}` in the operation complex of level `k`, at elements `w` of
the stages of its operation tower at `S_{k,j}`; and, for `ℓ > k`, the generated cells of the
restriction of `x_ℓ` whose generator `g'` of `Γ_{<ℓ}` has `gen_ℓ(g') = g`. This file reads their
elements in `Z` at `F(a_g)`: `attachPairElt` (through `v_{k+1}` at `F_k(S_{k,j})`, then along
`λ_{k+1}(F_k(S_{k,j})) = F(a_g)`) and `attachGenElt` (through the restricted leg at `ℓ + 1`, then
along the equation of the arities). Neither is of the form `b_∞(x)` (`attachPairElt_not_zero`,
`attachPairElt_not_succ`, `attachGenElt_not`), which makes them generated indices of the attachment
`b_∞` in the sense of `def:attachment-index`. Along the way:
* the cell of a pair `(j, w)` has the dependency `w`, moved along
  `F_{<k}(F_{<k}^{-1}(S_{k,j})) = S_{k,j}`, and the cells of `L` have none (`attachTowerDep`);
* the step `F_{<n}^* x_n` of the restriction to the bottom is injective at every object `b` of `C`
  at whose image `F_{<n}(b)` attaching cells to models of `C_n` is injective
  (`attachTower_restrictStep_injective`), hence at every `b` receiving a globe; so the restricted
  legs are injective there, and `v_{k+1}` is injective at `F_k(S_{k,j})`
  (`attachTower_v_injective`);
* if the element of a pair cell were of the form `b_∞(x)`, its element in the operation tower would
  have, in the colimit, the image of an element `b_k(x')` of the base, which carries a given value
  (`attachPairElt_from_base`), by the lift equation `F_k^* b_{k+1} = x_k ∘ b_k ∘ τ`.

Two generated indices of an attachment are equal exactly when their generators are equal and their
elements agree along the equation of the arities (`attachIdx_inr_eq`, `attachIdx_inr_inj`).

## Background

From `RestrictComplexes.lean`, for a morphism `G : C → D` with a generator system `Γ` (generators
`g` with arities `a_g` in `C` and cells `φ_g` of `D` at `G(a_g)`) and a morphism of models
`j : X → X''` with cell data `L` on `X`: the index set `R_Γ(j, L)` (`attachIdx Γ j z`,
`def:attachment-index`) of the indices of `L` and the generated indices `(g, w)` with
`w ∈ X''(G(a_g))` not of the form `j(x)`; and dependencies `Q.Deps G` (`def:cell-dependencies`).
From `GeneratorsUpTo.lean`: the generator system `Γ_{<ℓ}` (`genUpTo ℓ`) of `F_{<ℓ}` and the map
`gen_ℓ` (`genUpToEquiv`, `def:finite-tower-generators`). From `Cellular/Generators.lean`: the arity
`a_g = genArity g` of a generator of the tower (`def:presentation-generators`), with
`F(a_g) = λ_{k+1}(F_k(S_{k,j}))` (`genArity_spec`) and `a_g = F_{<k}^{-1}(S_{k,j})` (`genArity_eq`,
`lem:presentation-generator-arity`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Index

variable {C D : GlobularExtension} {G : GlobularFunctor C D} {Γ : GenSystem G}
  {X X'' : Mod D} {j : (modelCat D).Hom X X''} {z : CellData X.val}

/-- Two generated indices `(g, w)` and `(g', w')` of `R_Γ(j, L)` are equal if `g = g'` and `w'`,
moved along the induced equation `G(a_g) = G(a_{g'})`, is `w` (`def:attachment-index`,
`rem:transport`). -/
theorem attachIdx_inr_eq {g g' : Γ.Gen} (h : g = g') {w : X''.val.obj (G.obj (Γ.arity g))}
    {w' : X''.val.obj (G.obj (Γ.arity g'))} (hw : ¬ ∃ x, j.app _ x = w)
    (hw' : ¬ ∃ x, j.app _ x = w')
    (hww : X''.val.restrict (eqToHom (congrArg (fun g => G.obj (Γ.arity g)) h)) w' = w) :
    @Eq (attachIdx Γ j z) (Sum.inr ⟨g, ⟨w, hw⟩⟩) (Sum.inr ⟨g', ⟨w', hw'⟩⟩) := by
  subst h
  have hww' : w' = w := Eq.trans (Presheaf.restrict_eqToHom_self _ _ w').symm hww
  subst hww'
  rfl

/-- Conversely, if two generated indices of `R_Γ(j, L)` are equal, then their generators are equal
and their elements agree along the induced equation of the arities. -/
theorem attachIdx_inr_inj {g g' : Γ.Gen} {w : X''.val.obj (G.obj (Γ.arity g))}
    {w' : X''.val.obj (G.obj (Γ.arity g'))} {hw : ¬ ∃ x, j.app _ x = w}
    {hw' : ¬ ∃ x, j.app _ x = w'}
    (h : @Eq (attachIdx Γ j z) (Sum.inr ⟨g, ⟨w, hw⟩⟩) (Sum.inr ⟨g', ⟨w', hw'⟩⟩)) :
    ∃ hg : g = g',
      X''.val.restrict (eqToHom (congrArg (fun g => G.obj (Γ.arity g)) hg)) w' = w := by
  have h₁ := Sigma.mk.inj (Sum.inr.inj h)
  have hg : g = g' := h₁.left
  subst hg
  refine ⟨rfl, Eq.trans (Presheaf.restrict_eqToHom_self _ _ w') ?_⟩
  exact (congrArg Subtype.val (eq_of_heq h₁.right)).symm

end Index

section AttachCount

variable {C D : GlobularExtension} {F : GlobularFunctor C D}
  (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) (X : Mod D) (z : CellData X.val)

/-- **The dependencies of the cells of the attachment tower** through the composites `F_{<ℓ}`
(`def:cell-dependencies`), from Step 2 of the proof of blueprint `thm:restriction-tower-attachment`:
the cell of a pair `(j, w)`, attached at step `m` of the operation tower of level `ℓ`, has the
dependency `(F_{<ℓ}^{-1}(S_{ℓ,j}), w')`, with `w'` the element `w ∈ Z^{(m)}(S_{ℓ,j})` moved along
`F_{<ℓ}(F_{<ℓ}^{-1}(S_{ℓ,j})) = S_{ℓ,j}`; the cells of `L` have none. -/
noncomputable def attachTowerDep (ℓ : Nat) :
    (attachTowerComplex hC P X z ℓ).Deps (chainUpTo P.tower.chain ℓ) := fun a =>
  match a with
  | ⟨0, Sum.inl _⟩ => none
  | ⟨0, Sum.inr ⟨j, w⟩⟩ => some ⟨P.tower.objSect.r ℓ ((P.tower.fillers ℓ).pair j).obj,
      (attachLevel hC P X z ℓ).obj.val.restrict
        (eqToHom (P.tower.objSect.upTo_r ℓ ((P.tower.fillers ℓ).pair j).obj)) w.val⟩
  | ⟨m + 1, ⟨j, w⟩⟩ => some ⟨P.tower.objSect.r ℓ ((P.tower.fillers ℓ).pair j).obj,
      ((opChain (P.tower.fillers ℓ) (attachLevel hC P X z ℓ).opBase).obj (m + 1)).val.restrict
        (eqToHom (P.tower.objSect.upTo_r ℓ ((P.tower.fillers ℓ).pair j).obj)) w.val⟩

/-- The step `F_{<n}^* x_n` of the restriction of the attachment tower to the bottom is injective at
an object `b` of `C` if attaching cells to models of `C_n` is injective at `F_{<n}(b)`: at `b` it is
the unit `x_n` at `F_{<n}(b)`, and units are injective where attaching cells is
(`opUnit_injective`). This holds at every `b` receiving a globe, since `F_{<n}(b)` then receives one
(`lem:receives-globe-image` (2)) and `thm:restriction-finite-tower` (2) applies. Step 3 of the proof
of blueprint `thm:restriction-tower-attachment`. -/
theorem attachTower_restrictStep_injective (n : Nat) {b : C.cat.Obj}
    (hb : AttachInjectiveAt (P.tower.chain.obj n) ((chainUpTo P.tower.chain n).obj b)) :
    Function.Injective (((attachTower hC P X z).restrictStep n).app b) :=
  opUnit_injective (P.tower.fillers n) (attachLevel hC P X z n).opBase (P.tower.free n)
    ((attachLevel hC P X z n).opSteps_injective (P.tower.stepInjective hC n)) hb

variable {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((attachTower hC P X z).obj ℓ)
    (restrictModel (P.cocone.leg ℓ) Z))

/-- The element of the cell of a pair `(j, w)`, attached at step `m` of the operation tower of level
`k`, read in `Z` at the object `F(a_g)` of the generator `g = (k, j)`, from Step 4 of the proof of
blueprint `thm:restriction-tower-attachment`: the image of `w` in the target `F_k^* X'^{(k+1)}` of
the presentation of `x_k`, carried by `v_{k+1}` at `F_k(S_{k,j})` and moved along
`λ_{k+1}(F_k(S_{k,j})) = F(a_g)` (`genArity_spec`). -/
noncomputable def attachPairElt (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj) :
    Z.val.obj (F.obj (P.genArity ⟨k, j⟩)) :=
  Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩).symm)
    ((v (k + 1)).app ((P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj)
      (((attachTowerComplex hC P X z k).cocone.leg m).app _ w))

/-- Moved back to `λ_{k+1}(F_k(S_{k,j}))`, the element `attachPairElt` of a pair cell is the image
under `v_{k+1}` of the image of `w` in the target of the presentation. -/
theorem attachPairElt_spec (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj) :
    Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩)) (attachPairElt hC P X z v k m j w)
      = (v (k + 1)).app _ (((attachTowerComplex hC P X z k).cocone.leg m).app _ w) :=
  Presheaf.restrict_eqToHom_symm Z.val (P.genArity_spec ⟨k, j⟩) _

/-- The element of a generated index `(g', w)` of the restriction of `x_ℓ` along `F_{<ℓ}`, read in
`Z` at the object of the generator `gen_ℓ(g')` of the tower, from Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`: the image of `w` under the restricted leg `F_{<ℓ+1}^* v_{ℓ+1}`,
moved along the equation of the arity of `g'` in `Γ_{<ℓ}` with that of `gen_ℓ(g')` (`genArity_eq`,
`genUpToEquiv_arity`). -/
noncomputable def attachGenElt (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w : (restrictModel (P.tower.chain.step ℓ) ((attachTower hC P X z).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g'))) :
    Z.val.obj (F.obj (P.genArity (P.tower.genUpToEquiv ℓ g'))) :=
  (restrictModel F Z).val.restrict
    (eqToHom (Eq.trans (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity ℓ g').symm))
    (((attachTower hC P X z).restrictLeg P v (ℓ + 1)).app _ w)

variable (hv : (attachTower hC P X z).IsCompatible P v)
  (hZ : IsChainColimit (attachTower hC P X z).restrictObj (attachTower hC P X z).restrictStep
    ((attachTower hC P X z).restrictLeg P v))

include hZ in
/-- **The morphism `v_{k+1}` is injective at `F_k(S_{k,j})`** (Step 3 of the proof of blueprint
`thm:restriction-tower-attachment`): at `F_{<k}^{-1}(S_{k,j})`, which receives a globe
(`lem:generator-arity-receives-globe` (2)), the steps of the restriction to the bottom are
injective, so the restricted leg at `k + 1` is injective (`lem:model-chain-steps-injective`), and it
is `v_{k+1}` after moving along `F_{<k+1}(F_{<k}^{-1}(S_{k,j})) = F_k(S_{k,j})`. -/
theorem attachTower_v_injective (k : Nat) (j : (P.tower.fillers k).Index) :
    Function.Injective
      ((v (k + 1)).app ((P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj)) := by
  intro y y' hyy
  have hT : (chainUpTo P.tower.chain (k + 1)).obj
      (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj)
        = (P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj :=
    congrArg (P.tower.chain.step k).functor.obj
      (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)
  have h1 : ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
        (((attachTower hC P X z).obj (k + 1)).val.restrict (eqToHom hT) y)
      = ((attachTower hC P X z).restrictLeg P v (k + 1)).app _
        (((attachTower hC P X z).obj (k + 1)).val.restrict (eqToHom hT) y') := by
    refine Eq.trans
      (LaxSystem.restrictLeg_restrict_eqToHom P (attachTower hC P X z) v (k + 1) hT y) ?_
    refine Eq.trans (congrArg (Z.val.restrict _) hyy) ?_
    exact (LaxSystem.restrictLeg_restrict_eqToHom P (attachTower hC P X z) v (k + 1) hT y').symm
  have h2 := hZ.leg_injective _ (k + 1)
    (fun n _ => attachTower_restrictStep_injective hC P X z n
      ((P.tower.restrictsComplexes_upTo hC n).right _
        (GlobularFunctor.receivesGlobe_obj _ (P.objSect_pair_receivesGlobe k j)))) h1
  exact Eq.trans (Presheaf.restrict_eqToHom_symm _ hT.symm y).symm
    (Eq.trans (congrArg _ h2) (Presheaf.restrict_eqToHom_symm _ hT.symm y'))

include hZ in
/-- If the element of a pair cell were of the form `b_∞(x)`, then its element `w` in the operation
tower of level `k` would have, in the colimit, the image `λ_0(b_k(x'))` of an element of the base in
the image of `b_k`: `λ_{k+1}^* b_∞ = v_{k+1} ∘ b_{k+1}` (`lem:attachment-tower-glue` (1)), `v_{k+1}`
is injective at `F_k(S_{k,j})`, and `F_k^* b_{k+1} = x_k ∘ b_k ∘ τ` (`lem:attachment-tower-lift`
(1)), with `x_k = e_B⁻¹ ∘ λ_0`. Step 4 of the proof of blueprint `thm:restriction-tower-attachment`.
-/
theorem attachPairElt_from_base (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj m).val.obj
      ((P.tower.fillers k).pair j).obj)
    (h : ∃ x, (glueBase hC P X z v hv).app _ x = attachPairElt hC P X z v k m j w) :
    ∃ x' : (restrictModel (P.cocone.leg k) X).val.obj ((P.tower.fillers k).pair j).obj,
      (opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m).app _ w
        = (opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase 0).app _
            ((attachLevel hC P X z k).base.app _ x') := by
  refine Exists.elim h (fun x hx => ?_)
  let τ := eqToHom (C := modelCat (P.tower.chain.obj k))
    (congrArg (fun G => restrictModel G X) (P.cocone.leg_step k))
  let x'' := X.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩)) x
  refine ⟨τ.app _ x'', ?_⟩
  have hv' : (v (k + 1)).app _ (((attachTowerComplex hC P X z k).cocone.leg m).app _ w)
      = (v (k + 1)).app _ ((attachLevel hC P X z (k + 1)).base.app _ x'') := by
    refine Eq.trans (attachPairElt_spec hC P X z v k m j w).symm ?_
    refine Eq.trans (congrArg (Z.val.restrict _) hx.symm) ?_
    refine Eq.trans ((glueBase hC P X z v hv).naturality _ x).symm ?_
    exact PresheafHom.congr_app (glueBase_spec hC P X z v hv (k + 1)) _ x''
  have h3 := attachTower_v_injective hC P X z v hZ k j hv'
  have h4 := PresheafHom.congr_app
    ((attachLevel hC P X z k).nextBase_spec (P.tower.stepInjective hC k))
    ((P.tower.fillers k).pair j).obj x''
  have h5 := Eq.trans h3 h4
  let e := opIso (P.tower.fillers k) (attachLevel hC P X z k).opBase (P.tower.free k)
    ((attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k))
  exact Eq.trans (Iso.hom_inv_app e _
      ((opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase m).app _ w)).symm
    (Eq.trans (congrArg (e.hom.app _) h5) (Iso.hom_inv_app e _
      ((opLeg (P.tower.fillers k) (attachLevel hC P X z k).opBase 0).app _
        ((attachLevel hC P X z k).base.app _ (τ.app _ x'')))))

include hZ in
/-- The element of a pair cell attached at step `0` is not of the form `b_∞(x)`: otherwise its
element `w`, which carries no given value, would be `b_k(x')`, since the leg `λ_0` of the operation
tower is injective at `S_{k,j}` (`lem:complex-injective-invariant`, `cor:tower-step-injective`).
Step 4 of the proof of blueprint `thm:restriction-tower-attachment`. -/
theorem attachPairElt_not_zero (k : Nat) (j : (P.tower.fillers k).Index)
    (w : (attachLevel hC P X z k).opBase.base.val.obj ((P.tower.fillers k).pair j).obj)
    (hw : ¬ (attachLevel hC P X z k).opBase.old j w) :
    ¬ ∃ x, (glueBase hC P X z v hv).app _ x = attachPairElt hC P X z v k 0 j w := by
  intro h
  refine Exists.elim (attachPairElt_from_base hC P X z v hv hZ k 0 j w h)
    (fun x' hx' => hw ⟨x', ?_⟩)
  exact ((opComplex (P.tower.fillers k)
    (attachLevel hC P X z k).opBase).injective_of_attachInjectiveAt
      (P.tower.stepInjective hC k j) hx').symm

include hZ in
/-- The element of a pair cell attached at a later step is not of the form `b_∞(x)`: a new element
of a stage of the operation tower is not, in the colimit, the image of an element of stage `0`
(`lem:new-elements`, the steps being injective at `S_{k,j}`). Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`. -/
theorem attachPairElt_not_succ (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase).obj (m + 1)).val.obj
      ((P.tower.fillers k).pair j).obj)
    (hw : ¬ imageAt (P.tower.fillers k)
      (opStep (P.tower.fillers k) (attachLevel hC P X z k).opBase m).map j w) :
    ¬ ∃ x, (glueBase hC P X z v hv).app _ x = attachPairElt hC P X z v k (m + 1) j w := by
  intro h
  refine Exists.elim (attachPairElt_from_base hC P X z v hv hZ k (m + 1) j w h)
    (fun x' hx' => ?_)
  have hnew := (newEltMap_spec
    (modelChainCocone_isColimit (opChain (P.tower.fillers k) (attachLevel hC P X z k).opBase))
    ((P.tower.fillers k).pair j).obj
    (fun n _ => (attachLevel hC P X z k).opSteps_injective (P.tower.stepInjective hC k) j n)).left
    ⟨m, ⟨w, fun h' => hw ((image_step_iff (P.tower.fillers k) (attachLevel hC P X z k).opBase
      m j w).mp h')⟩⟩
  exact hnew ⟨_, hx'.symm⟩

include hZ in
/-- The element of a generated index of level `ℓ` is not of the form `b_∞(x)`. The model `F^* X` is
stage `0` of the restriction of the tower to the bottom, through `F_{<0}^* v_0 = F^* b_∞`
(`lem:attachment-tower-glue` (2)); an element of stage `ℓ + 1` with the same image as an element of
stage `0` comes from stage `ℓ`, since the restricted leg at `ℓ + 1` is injective at the arity, which
receives a globe (`exists_step_of_leg_eq`). Step 4 of the proof of blueprint
`thm:restriction-tower-attachment`. -/
theorem attachGenElt_not (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w : (restrictModel (P.tower.chain.step ℓ) ((attachTower hC P X z).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (hw : ¬ ∃ x, ((attachTower hC P X z).map ℓ).app _ x = w) :
    ¬ ∃ x, (glueBase hC P X z v hv).app _ x = attachGenElt hC P X z v ℓ g' w := by
  intro h
  refine Exists.elim h (fun x hx => ?_)
  have ha : P.genArity (P.tower.genUpToEquiv ℓ g') = (P.tower.genUpTo ℓ).arity g' :=
    Eq.trans (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity ℓ g').symm
  have hb : ReceivesGlobe C ((P.tower.genUpTo ℓ).arity g') :=
    Eq.subst (motive := fun c => ReceivesGlobe C c) ha (P.genArity_receivesGlobe _)
  have h1 : ((attachTower hC P X z).restrictLeg P v (ℓ + 1)).app _ w
      = (restrictModelHom F (glueBase hC P X z v hv)).app _
          ((restrictModel F X).val.restrict (eqToHom ha.symm) x) := by
    refine Eq.trans (Presheaf.restrict_eqToHom_symm (restrictModel F Z).val ha.symm _).symm ?_
    refine Eq.trans (congrArg ((restrictModel F Z).val.restrict (eqToHom ha.symm)) hx.symm) ?_
    exact ((restrictModelHom F (glueBase hC P X z v hv)).naturality (eqToHom ha.symm) x).symm
  have h2 : ((attachTower hC P X z).restrictLeg P v 0).app _
        ((eqToHom (C := modelCat C)
          (congrArg (fun H => restrictModel H X) (P.legUpTo 0)).symm).app _
          ((restrictModel F X).val.restrict (eqToHom ha.symm) x))
      = (restrictModelHom F (glueBase hC P X z v hv)).app _
          ((restrictModel F X).val.restrict (eqToHom ha.symm) x) := by
    refine Eq.trans (PresheafHom.congr_app (attachTower_restrictLeg_zero hC P X z v hv) _ _) ?_
    exact congrArg ((restrictModelHom F (glueBase hC P X z v hv)).app _)
      (PresheafHom.congr_app (eqToHom_comp_symm (C := modelCat C)
        (congrArg (fun H => restrictModel H X) (P.legUpTo 0))) _ _)
  refine Exists.elim (exists_step_of_leg_eq hZ.leg_step (Nat.zero_le ℓ)
    (hZ.leg_injective _ (ℓ + 1) (fun n _ => attachTower_restrictStep_injective hC P X z n
      ((P.tower.restrictsComplexes_upTo hC n).right _ (GlobularFunctor.receivesGlobe_obj _ hb))))
    _ w (Eq.trans h2 h1.symm)) (fun x'' hx'' => hw ⟨x'', hx''⟩)

end AttachCount

end HomotopyHypothesis.Model
