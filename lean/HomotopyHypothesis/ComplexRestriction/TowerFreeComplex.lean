import HomotopyHypothesis.ComplexRestriction.TowerFreeInjective
import HomotopyHypothesis.Restriction.GlueLegs

/-!
# The units of free models along a relative cellular morphism

This file completes the proof of the blueprint theorem `thm:free-unit-tower` (subsection "The free
tower", `sec:restriction-towers-free`): the surjectivity half of its Step 4, the transfer of
`def:free-index-iso-map` and `lem:free-unit-transfer`, and the theorem itself.

Let `P` present a relative cellular morphism `F : C → D`, and suppose that attaching cells to models
of `C` is injective at the objects receiving a globe. Then for every morphism of models
`η : X → F^* Z` exhibiting `Z` as a free model of `D` on a model `X` of `C`, `η` has a presentation
that attaches exactly the generated cells `φ_g^* w`, one for each generator `g` of `P` and each
`w ∈ Z(F(a_g))`, at a step whose source stage contains `w` (`RelCellular.freeUnitsComplexes`).

The proof follows the blueprint. Step 1: attaching cells to models of every stage `C_ℓ` is injective
at the objects receiving a globe, in particular at the objects of the pairs of `K_ℓ`
(`thm:restriction-finite-tower` (2), `cor:tower-step-injective`); the latter builds the free tower
`X^{⟨ℓ⟩}` of `X` (`def:free-tower`), the former is used for counting. Step 2: glue the free tower to
a model `Z_0` of `D` with legs `v_ℓ` (`thm:glue-exists`); `F_{<0}^* v_0 : X → F^* Z_0` is a free
model on `X` (`thm:free-tower`), and it has a presentation that attaches exactly the cells of the
tower index set (`thm:restriction-lax-system`, whose hypothesis on the composites is
`thm:restriction-finite-tower` (1)). Step 3: the reindexing carries the cells and the stage clauses
(`TowerFreeCells.lean`). Step 4: it is injective (`TowerFreeInjective.lean`) and surjective
(`freeTowerReindex_surjective`). For the surjectivity, let `g = (k, j)` and `w ∈ Z_0(F(a_g))`, read
at `b = F_{<k}^{-1}(S_{k,j})`. Counting from stage `k + 1` of the restriction to the bottom
(`lem:count-from-stage`; the restricted steps are injective at `b`, which receives a globe), `w` is
one of the following.
* The image of an element `x` of stage `k + 1`, the target `F_k^* X^{⟨k+1⟩}` of the presentation of
  `η_k`, read at `F_{<k+1}(b) = F_k(S_{k,j})`. By `lem:new-elements` for the operation tower of
  level `k`, `x` comes from stage `0` of that tower, giving a pair cell at step `0` (nothing is
  given in the free base), or is new at a later stage, giving a pair cell at a later step.
* A new element of a stage `k + 1 + n + 1`: the element of a generated index of level
  `ℓ = k + 1 + n` whose generator `g''` has `gen_ℓ(g'') = g` (`lem:finite-tower-generators` (3)).

Step 5: every free model on `X` is isomorphic to `Z_0` under `X` (`lem:free-model-unique`), and the
presentation moves along the restricted isomorphism with its named cells (`freeIdx_transfer`,
`lem:free-unit-transfer`, `lem:attaches-exactly-transport`).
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

/-- If an element `w₁` of the operation tower of level `k` at `S_{k,j}` has, in the colimit, the
image of an element `x` of stage `k + 1` of the restriction of the free tower to the bottom, then
the element `freePairElt` of its pair cell is `x` carried to `Z` by `F_{<k+1}^* v_{k+1}` and read at
the arity. Used in the surjectivity part of Step 4 of the proof of blueprint `thm:free-unit-tower`.
-/
theorem freePairElt_eq_of_leg (k m : Nat) (j : (P.tower.fillers k).Index)
    (w₁ : ((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj)
    (x : ((freeTower P.tower hinj X).restrictObj (k + 1)).val.obj
      (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj))
    (hq : (opLeg (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k)) m).app _ w₁
      = (opIso (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))
          (P.tower.free k) (freeTower_opSteps_injective P.tower hinj X k)).hom.app _
          ((restrictModel (P.tower.chain.step k)
            ((freeTower P.tower hinj X).obj (k + 1))).val.restrict
            (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj).symm) x)) :
    freePairElt P hinj X v k m j w₁ = (restrictModel F Z).val.restrict
      (eqToHom (P.genArity_eq k j))
      (((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _ x) := by
  refine Eq.trans (freePairElt_eq_restrictLeg P hinj X v k m j w₁) ?_
  refine congrArg (fun t => (restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j))
    (((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _ t)) ?_
  let e := opIso (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))
      (P.tower.free k) (freeTower_opSteps_injective P.tower hinj X k)
  refine Eq.trans (((freeTowerComplex P.tower hinj X k).cocone.leg m).naturality _ w₁) ?_
  refine Eq.trans (congrArg ((restrictModel (P.tower.chain.step k)
    ((freeTower P.tower hinj X).obj (k + 1))).val.restrict
      (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)))
    (Eq.trans (congrArg (e.inv.app _) hq) (Iso.inv_hom_app e _
      ((restrictModel (P.tower.chain.step k)
        ((freeTower P.tower hinj X).obj (k + 1))).val.restrict
        (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj).symm) x)))) ?_
  exact Presheaf.restrict_eqToHom_symm
    (restrictModel (P.tower.chain.step k) ((freeTower P.tower hinj X).obj (k + 1))).val
    (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj) x

end FreeCount

section FreeSurjective

variable {C D : GlobularExtension} {F : GlobularFunctor C D} (hC : AttachInjectiveAtGlobes C)
  (P : RelCellular F) (X : Mod C) {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom
    ((freeTower P.tower (P.tower.stepInjective hC) X).obj ℓ) (restrictModel (P.cocone.leg ℓ) Z))

/-- **The reindexing of the restricted free tower is surjective** (Step 4 of the proof of blueprint
`thm:free-unit-tower`), when attaching cells to models of `C` is injective at the objects receiving
a globe and the `F_{<ℓ}^* v_ℓ` form a colimit cocone. Count from stage `k + 1` at
`F_{<k}^{-1}(S_{k,j})` (`lem:count-from-stage`), then count the new elements of the operation tower
of level `k` (`lem:new-elements`). -/
theorem freeTowerReindex_surjective
    (hZ : IsChainColimit (freeTower P.tower (P.tower.stepInjective hC) X).restrictObj
      (freeTower P.tower (P.tower.stepInjective hC) X).restrictStep
      ((freeTower P.tower (P.tower.stepInjective hC) X).restrictLeg P v)) :
    Function.Surjective (freeTowerReindex P (P.tower.stepInjective hC) X v) := by
  -- The hypotheses on the stages: `cor:tower-step-injective` and `thm:restriction-finite-tower`
  -- (2).
  have hinj := P.tower.stepInjective hC
  have hD : ∀ n : Nat, AttachInjectiveAtGlobes (P.tower.chain.obj n) :=
    fun n => (P.tower.restrictsComplexes_upTo hC n).right
  intro t
  match t with
  | ⟨⟨k, j⟩, w⟩ =>
    have hb := P.objSect_pair_receivesGlobe k j
    have hcount := count_from_stage hZ (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj)
      (k + 1) (fun n _ => freeTower_restrictStep_injective P.tower hinj X n
        (hD n _ (GlobularFunctor.receivesGlobe_obj _ hb)))
    obtain ⟨s₀, hs₀⟩ := hcount.right
      ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j).symm) w)
    match s₀, hs₀ with
    | Sum.inl x, hx =>
      have hwx : w = (restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j))
          (((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _ x) :=
        Eq.trans
          (Presheaf.restrict_eqToHom_symm (restrictModel F Z).val (P.genArity_eq k j) w).symm
          (congrArg ((restrictModel F Z).val.restrict (eqToHom (P.genArity_eq k j))) hx.symm)
      have hspec := newEltMap_spec (modelChainCocone_isColimit
        (opChain (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))))
        ((P.tower.fillers k).pair j).obj
        (fun n _ => freeTower_opSteps_injective P.tower hinj X k j n)
      by_cases hq : ∃ w₁, (opLeg (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k)) 0).app _ w₁
          = (opIso (P.tower.fillers k) (freeBase (P.tower.fillers k) (freeStage P.tower hinj X k))
              (P.tower.free k) (freeTower_opSteps_injective P.tower hinj X k)).hom.app _
              ((restrictModel (P.tower.chain.step k)
                ((freeTower P.tower hinj X).obj (k + 1))).val.restrict
                (eqToHom (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj).symm) x)
      · obtain ⟨w₁, hw₁⟩ := hq
        refine ⟨⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w₁, fun h => h⟩⟩⟩⟩, ?_⟩
        refine Eq.trans (freeTowerReindex_pair_zero P hinj X v k j w₁ (fun h => h)) ?_
        refine freeIdx_eq (Γ := P.genSystem) (Z := Z) rfl ?_
        exact Eq.trans (Presheaf.restrict_eqToHom_self _ _ _)
          (Eq.trans hwx (freePairElt_eq_of_leg P hinj X v k 0 j w₁ x hw₁).symm)
      · obtain ⟨⟨m', ⟨w₁, hw₁⟩⟩, hu⟩ := hspec.right.right _ hq
        have hw₁' : ¬ imageAt (P.tower.fillers k)
            (opStep (P.tower.fillers k) (freeBase (P.tower.fillers k)
                (freeStage P.tower hinj X k)) m').map j w₁ :=
          fun h' => hw₁ ((image_step_iff (P.tower.fillers k) (freeBase (P.tower.fillers k)
              (freeStage P.tower hinj X k))
            m' j w₁).mpr h')
        refine ⟨⟨k, Sum.inl ⟨m' + 1, ⟨j, ⟨w₁, hw₁'⟩⟩⟩⟩, ?_⟩
        refine Eq.trans (freeTowerReindex_pair_succ P hinj X v k m' j w₁ hw₁') ?_
        refine freeIdx_eq (Γ := P.genSystem) (Z := Z) rfl ?_
        exact Eq.trans (Presheaf.restrict_eqToHom_self _ _ _)
          (Eq.trans hwx (freePairElt_eq_of_leg P hinj X v k (m' + 1) j w₁ x hu).symm)
    | Sum.inr ⟨n, ⟨x₂, hx₂⟩⟩, hx =>
      have hk : k < k + 1 + n :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) n)
      obtain ⟨g', hg'⟩ := P.tower.genUpToEquiv_surjective (k + 1 + n) ⟨k, j⟩ hk
      have harity : (P.tower.genUpTo (k + 1 + n)).arity g'
          = P.tower.objSect.r k ((P.tower.fillers k).pair j).obj :=
        Eq.trans (P.tower.genUpToEquiv_arity (k + 1 + n) g')
          (congrArg (fun g : P.tower.Gen => P.tower.objSect.r g.1 g.pair.obj) hg')
      have hw₂ : ¬ ∃ x, ((freeTower P.tower hinj X).map (k + 1 + n)).app _ x
          = ((freeTower P.tower hinj X).restrictObj (k + 1 + n + 1)).val.restrict
              (eqToHom harity) x₂ := fun h' =>
        hx₂ (PresheafHom.exists_app_of_restrict_eqToHom
          ((freeTower P.tower hinj X).restrictStep (k + 1 + n)) harity x₂ h')
      refine ⟨⟨k + 1 + n, Sum.inr ⟨g', ⟨_, hw₂⟩⟩⟩, ?_⟩
      refine Eq.trans (freeTowerReindex_gen P hinj X v (k + 1 + n) g' _ hw₂) ?_
      refine freeIdx_eq (Γ := P.genSystem) (Z := Z) hg' ?_
      refine Eq.trans ?_ (congrArg ((restrictModel F Z).val.restrict (eqToHom (Eq.trans
        (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity (k + 1 + n) g').symm)))
        (Eq.trans (((freeTower P.tower hinj X).restrictLeg P v (k + 1 + n + 1)).naturality
          (eqToHom harity) x₂)
          (congrArg ((restrictModel F Z).val.restrict (eqToHom harity)) hx))).symm
      refine Eq.trans ?_ (Presheaf.restrict_eqToHom_trans (restrictModel F Z).val _ _ _).symm
      refine Eq.trans ?_ (Presheaf.restrict_eqToHom_trans (restrictModel F Z).val _ _ _).symm
      exact (Presheaf.restrictAlong_restrict_eqToHom F.functor Z.val _ w).symm

end FreeSurjective

section Transfer

variable {C D : GlobularExtension} {G : GlobularFunctor C D} {Γ : GenSystem G}
  {Z₁ Z₂ : Mod D}

/-- **The generated elements along an isomorphism of models** `E_Γ(e)` (blueprint
`def:free-index-iso-map`): for an isomorphism of models `e : Z₁ ≅ Z₂` of `D`, the map
`E_Γ(Z₁) → E_Γ(Z₂)` with `(g, w) ↦ (g, e(w))`. -/
def freeIdxMap (e : Iso (C := modelCat D) Z₁ Z₂) : freeIdx Γ Z₁ → freeIdx Γ Z₂ :=
  fun s => ⟨s.1, e.hom.app _ s.2⟩

/-- **The map `E_Γ(e)` is a bijection** (blueprint `lem:free-unit-transfer` (1)), with inverse
`(g, w) ↦ (g, e⁻¹(w))`. -/
theorem freeIdxMap_bijective (e : Iso (C := modelCat D) Z₁ Z₂) :
    Function.Injective (freeIdxMap (Γ := Γ) e) ∧ Function.Surjective (freeIdxMap (Γ := Γ) e) := by
  refine ⟨fun s s' h => ?_, fun t => ⟨⟨t.1, e.inv.app _ t.2⟩, ?_⟩⟩
  · match s, s', h with
    | ⟨g, w⟩, ⟨g', w'⟩, h' =>
      have h'' : @Eq (freeIdx Γ Z₂) ⟨g, e.hom.app _ w⟩ ⟨g', e.hom.app _ w'⟩ := h'
      obtain ⟨hg, hww⟩ := freeIdx_inj (Γ := Γ) (Z := Z₂) h''
      subst hg
      have hw₁ : e.hom.app _ w' = e.hom.app _ w :=
        Eq.trans (Presheaf.restrict_eqToHom_self _ _ _).symm hww
      have hw₂ : w' = w := Eq.trans (Iso.inv_hom_app e _ w').symm
        (Eq.trans (congrArg (e.inv.app _) hw₁) (Iso.inv_hom_app e _ w))
      subst hw₂
      rfl
  · exact congrArg (Sigma.mk t.1) (Iso.hom_inv_app e _ t.2)

/-- **The free-unit presentations move between free models** (blueprint `lem:free-unit-transfer`
(2)). Let `η₁ : X → G^* Z₁` and `η₂ : X → G^* Z₂` exhibit `Z₁` and `Z₂` as free models of `D` on `X`
along `G`. If `η₁` has a presentation `Q₁` that attaches exactly the cells of `E_Γ(Z₁)` with their
stage clauses for `Q₁` (`def:free-index`), then `η₂` has a presentation `Q₂` that attaches exactly
the cells of `E_Γ(Z₂)` with their stage clauses for `Q₂`. There is an isomorphism `e : Z₁ ≅ Z₂` with
`G^*e ∘ η₁ = η₂` (`lem:free-model-unique`); the presentation is moved along `G^*e`
(`lem:attaches-exactly-transport` (2)), which carries `φ_g^* w` to `φ_g^* e(w)` by naturality, and
reindexed along `E_Γ(e)` (`lem:attaches-exactly-transport` (1)). -/
theorem freeIdx_transfer {X : Mod C} {η₁ : (modelCat C).Hom X (restrictModel G Z₁)}
    {η₂ : (modelCat C).Hom X (restrictModel G Z₂)} (h₁ : IsFreeModel G η₁)
    (h₂ : IsFreeModel G η₂) (Q₁ : RelCellComplex η₁)
    (hQ₁ : Q₁.AttachesExactly (freeIdxCell Γ Z₁) (freeIdxStage Γ Q₁)) :
    ∃ Q₂ : RelCellComplex η₂, Q₂.AttachesExactly (freeIdxCell Γ Z₂) (freeIdxStage Γ Q₂) := by
  obtain ⟨e, he, _⟩ := IsFreeModel.exists_iso h₁ h₂
  have hE : (modelCat C).comp ((restrictFunctor G).mapIso e).hom η₁ = η₂ := he
  refine ⟨(Q₁.pushIso ((restrictFunctor G).mapIso e)).ofEq hE, ?_⟩
  have hmap := freeIdxMap_bijective (Γ := Γ) e
  refine ((hQ₁.pushIso ((restrictFunctor G).mapIso e)
    (cell' := fun s => freeIdxCell Γ Z₂ (freeIdxMap e s))
    (stage' := fun s n => freeIdxStage Γ ((Q₁.pushIso ((restrictFunctor G).mapIso e)).ofEq hE)
      (freeIdxMap e s) n)
    (fun s => ?_) (fun s n hs => ?_)).ofEq hE).reindex (freeIdxMap e) hmap.left hmap.right
      (fun _ => rfl) (fun _ _ h => h)
  · exact congrArg (Sigma.mk (Γ.pairDim s.1 + 1))
      (Eq.trans (congrArg (Z₂.val.cellToRestrict G) (e.hom.naturality (Γ.fill s.1) s.2).symm)
        (Presheaf.cellToRestrict_map G e.hom _).symm)
  · exact Q₁.inStage_pushIso _ n s.2 hs

end Transfer

section Step

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The units of free models along a relative cellular morphism** (blueprint
`thm:free-unit-tower`). Let `C` be a globular extension such that attaching cells to models of `C`
is injective at the objects receiving a globe (`def:attach-injective`), and let `P` be a
presentation of a morphism `F : C → D` as a relative cellular morphism (`def:rel-cellular`). Then
the units of free models along `F` are relative cell complexes with the generator system `Γ_P` of
`P` (`def:free-units-complexes`, `def:presentation-generators`): for every morphism of models
`η : X → F^* Z` exhibiting `Z` as a free model of `D` on a model `X` of `C`, `η` has a presentation
that attaches exactly the generated cells `φ_g^* w`, one for every generator `g` and every
`w ∈ Z(F(a_g))`, each at a step whose source stage contains `w`. -/
theorem _root_.HomotopyHypothesis.Globular.RelCellular.freeUnitsComplexes
    (hC : AttachInjectiveAtGlobes C) (P : RelCellular F) : FreeUnitsComplexes P.genSystem := by
  intro X Z η hη
  -- Step 1: injectivity at the objects of the pairs of each stage builds the free tower;
  -- injectivity at the objects receiving a globe counts its cells (`thm:restriction-finite-tower`).
  -- Steps 2 to 5 follow.
  have hinj := P.tower.stepInjective hC
  obtain ⟨Z₀, v, hv, hZ⟩ := LaxSystem.exists_glue P (freeTower P.tower hinj X)
  obtain ⟨R, hR⟩ := LaxSystem.restrictLeg_relCellComplex P
    (fun ℓ => (P.tower.restrictsComplexes_upTo hC ℓ).left) (freeTower P.tower hinj X)
    (freeTowerComplex P.tower hinj X) (freeTowerDep P.tower hinj X) v hZ
  exact freeIdx_transfer (isFreeModel_glue P hinj X hv hZ) hη R
    (hR.reindex (freeTowerReindex P hinj X v) (freeTowerReindex_injective hC P X v hZ)
      (freeTowerReindex_surjective hC P X v hZ) (freeTowerReindex_cell P hinj X v)
      (freeTowerReindex_stage P hinj X v R))

end Step

end HomotopyHypothesis.Model
