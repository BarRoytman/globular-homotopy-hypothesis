import HomotopyHypothesis.ComplexRestriction.StepFree
import HomotopyHypothesis.Restriction.GlueUniversal

/-!
# The free tower of a model, and the free model its gluing gives

This file formalizes the free tower (`def:free-tower`) and the theorem that its gluing is a free
model (`thm:free-tower`), from the subsection "The free tower" (`sec:restriction-towers-free`) of
the blueprint section "Towers".

Let `t` be a cellular tower `C = C_0 → C_1 → ⋯` with steps `F_ℓ` adjoining exactly the fillers of
filler data `K_ℓ`, with pairs `p_{ℓ,j}` at objects `S_{ℓ,j}` of `C_ℓ`, and suppose that attaching
cells to models of `C_ℓ` is injective at every `S_{ℓ,j}` (which holds when attaching cells to models
of `C` is injective at the objects receiving a globe, `cor:tower-step-injective`). The free tower of
a model `X` of `C` (`freeTower`) is the lax system along `t` with `X^{⟨0⟩} = X` and
`X^{⟨ℓ+1⟩} = Op(B^free_{X^{⟨ℓ⟩}})`, the operation model of the free base of `X^{⟨ℓ⟩}` for `K_ℓ`
(`freeStage`), a free model of `C_{ℓ+1}` on `X^{⟨ℓ⟩}` along `F_ℓ` (`lem:operation-model-free`). Its
maps are the units `η_ℓ : X^{⟨ℓ⟩} → F_ℓ^* X^{⟨ℓ+1⟩}`, presented by the operation complexes pushed to
the operation models (`freeTowerComplex`).

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with legs `λ_ℓ : C_ℓ → D` and
composites `F_{<ℓ}`. Let `Z` be a model of `D` and `v_ℓ : X^{⟨ℓ⟩} → λ_ℓ^* Z` a compatible family
whose restrictions `F_{<ℓ}^* v_ℓ` form a colimit cocone of the restriction of the free tower to the
bottom (a gluing provides one, `thm:glue-exists`). Then `η = F_{<0}^* v_0 : X → F^* Z` exhibits `Z`
as a free model of `D` on `X` along `F` (`isFreeModel_glue`). The proof is that of the blueprint. A
morphism `f : X → F^* W` gives, level by level, a compatible family `f_ℓ : X^{⟨ℓ⟩} → λ_ℓ^* W`
(`freeLift`), by the freeness of each unit (`lem:free-model-lift`); the family glues to a morphism
`u : Z → W` with `F^*u ∘ η = f` (`thm:glue-universal`). Conversely, for every such `u'` the family
`λ_ℓ^* u' ∘ v_ℓ` is `(f_ℓ)_ℓ`, by induction on `ℓ`; only this step uses the compatibility of the
`v_ℓ`.

## Background

The free base `B^free_X` of a model `X` (`freeBase`, `def:free-base`) is the operation base with
base `X`, no given values and no extra cells; if `F : C → C'` adjoins exactly the fillers of `K` and
every step of the operation tower of `B^free_X` is injective at every `S_j`, the unit of its
operation model (`opUnit`, `def:operation-model-unit`) exhibits a free model on `X` along `F`
(`isFreeModel_opUnit`, `lem:operation-model-free`); both are in `StepFree.lean`. A morphism
`η : X → F^* Z` exhibits `Z` as a free model (`IsFreeModel F η`, `def:free-model`, in
`Restriction/FreeModel.lean`) if every `f : X → F^* W` is `F^*u ∘ η` for exactly one `u`, which
`IsFreeModel.lift` chooses (`def:free-model-lift`, `lem:free-model-lift`). From
`Restriction/LaxSystem.lean`: lax systems along a tower (`LaxSystem`, `def:lax-system`), the
restriction to the bottom `F_{<ℓ}^* w_ℓ` of a family `w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` (`restrictLeg`), and
compatible families (`IsCompatible`, `def:lax-compatible-family`): `w_ℓ = F_ℓ^* w_{ℓ+1} ∘ i_ℓ` for
the maps `i_ℓ` of the system, read along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section FreeTower

variable {C : GlobularExtension}

/-- **The stages of the free tower** `X^{⟨ℓ⟩}` of a model `X` of `C` (blueprint `def:free-tower`).
For a cellular tower `t` from `C` such that attaching cells to models of `C_ℓ` is injective at the
object `S_{ℓ,j}` of every pair of `K_ℓ` (`def:attach-injective`): `X^{⟨0⟩} = X`, and `X^{⟨ℓ+1⟩}` is
the operation model of the free base of `X^{⟨ℓ⟩}` for `K_ℓ` (`def:free-base`,
`def:operation-model`), which is defined because the steps of its operation tower are injective at
the `S_{ℓ,j}` (`lem:operation-tower-injective`). -/
noncomputable def freeStage (t : CellularTower C)
    (hinj : ∀ (ℓ : Nat) (j : (t.fillers ℓ).Index),
      AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj) (X : Mod C) :
    (ℓ : Nat) → Mod (t.chain.obj ℓ)
  | 0 => X
  | ℓ + 1 => opModel (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ)) (t.free ℓ)
      (opChain_step_injective (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ))
        (hinj ℓ))

/-- The steps of the operation tower of the free base of `X^{⟨ℓ⟩}` for `K_ℓ` are injective at the
objects `S_{ℓ,j}`: `lem:operation-tower-injective` for that free base, as in the proof of blueprint
`def:free-tower`. -/
theorem freeTower_opSteps_injective (t : CellularTower C)
    (hinj : ∀ (ℓ : Nat) (j : (t.fillers ℓ).Index),
      AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj) (X : Mod C) (ℓ : Nat) :
    ∀ (j : (t.fillers ℓ).Index) (m : Nat),
      Function.Injective
        (((opChain (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ))).step m).app
          ((t.fillers ℓ).pair j).obj) :=
  opChain_step_injective (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ)) (hinj ℓ)

/-- **The free tower** of a model `X` of `C` as a lax system (blueprint `def:free-tower`): the
stages `X^{⟨ℓ⟩}` and the units `η_ℓ : X^{⟨ℓ⟩} → F_ℓ^* X^{⟨ℓ+1⟩}` of the operation models
(`def:operation-model-unit`). -/
noncomputable def freeTower (t : CellularTower C)
    (hinj : ∀ (ℓ : Nat) (j : (t.fillers ℓ).Index),
      AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj) (X : Mod C) :
    LaxSystem t.chain where
  obj := freeStage t hinj X
  map ℓ := opUnit (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ)) (t.free ℓ)
    (freeTower_opSteps_injective t hinj X ℓ)

/-- **The presentation of the unit `η_ℓ` of the free tower** (blueprint `def:free-tower`): the
operation complex of the free base of `X^{⟨ℓ⟩}` (`def:operation-tower-complex`), pushed along the
inverse of the isomorphism `e : F_ℓ^* X^{⟨ℓ+1⟩} ≅ (X^{⟨ℓ⟩})^{(∞)}` of the operation model
(`def:presentation-push`). It presents `e⁻¹ ∘ λ_0 = η_ℓ`. -/
noncomputable def freeTowerComplex (t : CellularTower C)
    (hinj : ∀ (ℓ : Nat) (j : (t.fillers ℓ).Index),
      AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj) (X : Mod C) (ℓ : Nat) :
    RelCellComplex ((freeTower t hinj X).map ℓ) :=
  (opComplex (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ))).pushIso
    (opIso (t.fillers ℓ) (freeBase (t.fillers ℓ) (freeStage t hinj X ℓ)) (t.free ℓ)
      (freeTower_opSteps_injective t hinj X ℓ)).symm

variable {D : GlobularExtension} {F : GlobularFunctor C D}

/-- The family `f_ℓ : X^{⟨ℓ⟩} → λ_ℓ^* W` of a morphism `f : X → F^* W` along the free tower, from
the proof of blueprint `thm:free-tower`: `f_0` is `f` read along `λ_0 ∘ F_{<0} = F`, and `f_{ℓ+1}`
is the morphism out of the free model `X^{⟨ℓ+1⟩}` on `X^{⟨ℓ⟩}` along `F_ℓ` that factors `f_ℓ`, read
along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` (`def:free-model-lift`). -/
noncomputable def freeLift (P : RelCellular F)
    (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
      AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (X : Mod C) (W : Mod D) (f : (modelCat C).Hom X (restrictModel F W)) :
    (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((freeTower P.tower hinj X).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) W)
  | 0 => (modelCat C).comp (eqToHom (C := modelCat C)
      (congrArg (fun G => restrictModel G W) (P.legUpTo 0)).symm) f
  | ℓ + 1 => (isFreeModel_opUnit (P.tower.fillers ℓ) (P.tower.free ℓ)
      (freeStage P.tower hinj X ℓ) (freeTower_opSteps_injective P.tower hinj X ℓ)).lift
      (restrictModel (P.cocone.leg (ℓ + 1)) W)
      ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
        (freeLift P hinj X W f ℓ))

/-- The morphism `f_{ℓ+1}` factors `f_ℓ` through the unit `η_ℓ`: `F_ℓ^* f_{ℓ+1} ∘ η_ℓ = f_ℓ`, read
along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` (`lem:free-model-lift`). -/
theorem freeLift_spec (P : RelCellular F)
    (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
      AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (X : Mod C) (W : Mod D) (f : (modelCat C).Hom X (restrictModel F W)) (ℓ : Nat) :
    (modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (freeLift P hinj X W f (ℓ + 1)))
        ((freeTower P.tower hinj X).map ℓ)
      = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
          (freeLift P hinj X W f ℓ) :=
  (isFreeModel_opUnit (P.tower.fillers ℓ) (P.tower.free ℓ) (freeStage P.tower hinj X ℓ)
    (freeTower_opSteps_injective P.tower hinj X ℓ)).lift_unit
    (restrictModel (P.cocone.leg (ℓ + 1)) W)
    ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
      (freeLift P hinj X W f ℓ))

/-- The morphism `f_{ℓ+1}` is the only morphism `g` out of `X^{⟨ℓ+1⟩}` with `F_ℓ^* g ∘ η_ℓ = f_ℓ`
(`lem:free-model-lift`). -/
theorem freeLift_unique (P : RelCellular F)
    (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
      AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (X : Mod C) (W : Mod D) (f : (modelCat C).Hom X (restrictModel F W)) (ℓ : Nat)
    (g : (modelCat _).Hom ((freeTower P.tower hinj X).obj (ℓ + 1))
      (restrictModel (P.cocone.leg (ℓ + 1)) W))
    (hg : (modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) g)
        ((freeTower P.tower hinj X).map ℓ)
      = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
          (freeLift P hinj X W f ℓ)) :
    g = freeLift P hinj X W f (ℓ + 1) :=
  (isFreeModel_opUnit (P.tower.fillers ℓ) (P.tower.free ℓ) (freeStage P.tower hinj X ℓ)
    (freeTower_opSteps_injective P.tower hinj X ℓ)).lift_unique
    (restrictModel (P.cocone.leg (ℓ + 1)) W)
    ((modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm)
      (freeLift P hinj X W f ℓ)) g hg

/-- The family `(f_ℓ)_ℓ` of a morphism `f : X → F^* W` is compatible (`def:lax-compatible-family`):
this is `freeLift_spec`, with the identification along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` moved to the other
side. -/
theorem freeLift_compatible (P : RelCellular F)
    (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
      AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (X : Mod C) (W : Mod D) (f : (modelCat C).Hom X (restrictModel F W)) :
    (freeTower P.tower hinj X).IsCompatible P (freeLift P hinj X W f) := by
  intro ℓ
  refine Eq.trans ?_ (congrArg (fun t => (modelCat _).comp (eqToHom (C := modelCat _)
    (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ))) t)
      (freeLift_spec P hinj X W f ℓ)).symm
  refine Eq.trans ((modelCat _).id_comp _).symm ?_
  refine Eq.trans (congrArg (fun t => (modelCat _).comp t (freeLift P hinj X W f ℓ))
    (eqToHom_comp_symm (C := modelCat _)
      (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ))).symm) ?_
  exact (modelCat _).assoc _ _ _

/-- **The gluing of the free tower is a free model** (blueprint `thm:free-tower`). Let `P = (t, λ)`
be a presentation of a relative cellular morphism `F : C → D`, such that attaching cells to models
of `C_ℓ` is injective at the object `S_{ℓ,j}` of every pair of `K_ℓ`. Let `X` be a model of `C`, `Z`
a model of `D`, and `v_ℓ : X^{⟨ℓ⟩} → λ_ℓ^* Z` a compatible family out of the free tower of `X`
(`def:lax-compatible-family`) whose restrictions to the bottom form a colimit cocone of the
restriction of the free tower (`def:chain-colimit-unbundled`). Then `F_{<0}^* v_0 : X → F^* Z`
exhibits `Z` as a free model of `D` on `X` along `F` (`def:free-model`).

Existence: for `f : X → F^* W`, the compatible family `(f_ℓ)_ℓ` glues to a morphism `u : Z → W`
(`thm:glue-universal`), and `F^*u ∘ F_{<0}^* v_0 = f` is the equation at level `0`. Uniqueness: for
another such `u'`, the family `λ_ℓ^* u' ∘ v_ℓ` is `(f_ℓ)_ℓ`, at `0` by hypothesis and at `ℓ + 1` by
the uniqueness of the factorization through `η_ℓ`, using the compatibility of `v` at `ℓ`. -/
theorem isFreeModel_glue (P : RelCellular F)
    (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
      AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
    (X : Mod C) {Z : Mod D}
    {v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((freeTower P.tower hinj X).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)} (hv : (freeTower P.tower hinj X).IsCompatible P v)
    (hZ : IsChainColimit (freeTower P.tower hinj X).restrictObj
      (freeTower P.tower hinj X).restrictStep ((freeTower P.tower hinj X).restrictLeg P v)) :
    IsFreeModel F ((freeTower P.tower hinj X).restrictLeg P v 0) := by
  intro W f
  let e₀ : ∀ T : Mod D,
      restrictModel (GlobularFunctor.comp (P.cocone.leg 0) (chainUpTo P.tower.chain 0)) T
        = restrictModel F T := fun T => congrArg (fun G => restrictModel G T) (P.legUpTo 0)
  -- The equation at level `0`, read through `λ_0 ∘ F_{<0} = F`.
  have hzero : ∀ u : (modelCat D).Hom Z W,
      (modelCat C).comp (restrictModelHom F u) ((freeTower P.tower hinj X).restrictLeg P v 0)
        = (modelCat C).comp (eqToHom (e₀ W))
          ((modelCat C).comp (restrictModelHom (P.cocone.leg 0) u) (v 0)) := by
    intro u
    show (modelCat C).comp (restrictModelHom F u) ((modelCat C).comp (eqToHom (e₀ Z)) (v 0)) = _
    refine Eq.trans ((modelCat C).assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat C).comp t (v 0))
      (restrictModelHom_eqToHom (P.legUpTo 0) u).symm) ?_
    exact (modelCat C).assoc _ _ _
  refine Exists.elim (LaxSystem.glue_universal P (freeTower P.tower hinj X) v hZ W
    (freeLift P hinj X W f) (freeLift_compatible P hinj X W f))
    (fun u hu => ⟨u, ?_, fun u' hu' => ?_⟩)
  · refine Eq.trans (hzero u) ?_
    refine Eq.trans (congrArg (fun t => (modelCat C).comp (eqToHom (e₀ W)) t) (hu.left 0)) ?_
    refine Eq.trans ((modelCat C).assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat C).comp t f)
      (eqToHom_comp_symm (C := modelCat C) (e₀ W))) ?_
    exact (modelCat C).id_comp f
  · -- Uniqueness: the family of `u'` is `(f_ℓ)_ℓ`, by induction on the level.
    refine hu.right u' (fun ℓ => ?_)
    induction ℓ with
    | zero =>
      refine Eq.trans ((modelCat C).id_comp _).symm ?_
      refine Eq.trans (congrArg (fun t => (modelCat C).comp t _)
        (eqToHom_symm_comp (C := modelCat C) (e₀ W))).symm ?_
      refine Eq.trans ((modelCat C).assoc _ _ _) ?_
      exact congrArg (fun t => (modelCat C).comp (eqToHom (e₀ W).symm) t)
        (Eq.trans (hzero u').symm hu')
    | succ ℓ ih =>
      refine freeLift_unique P hinj X W f ℓ _ ?_
      -- `F_ℓ^*(λ_{ℓ+1}^* u' ∘ v_{ℓ+1}) ∘ η_ℓ = τ⁻¹ ∘ λ_ℓ^* u' ∘ v_ℓ` by the compatibility of `v` at
      -- `ℓ`, where `τ` is the identification along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`.
      have hvℓ : (modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (v (ℓ + 1)))
          ((freeTower P.tower hinj X).map ℓ)
          = (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
            (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)).symm) (v ℓ) := by
        refine Eq.trans ((modelCat _).id_comp _).symm ?_
        refine Eq.trans (congrArg (fun t => (modelCat _).comp t _)
          (eqToHom_symm_comp (C := modelCat (P.tower.chain.obj ℓ))
            (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)))).symm ?_
        refine Eq.trans ((modelCat _).assoc _ _ _) ?_
        exact congrArg (fun t => (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)).symm) t) (hv ℓ).symm
      show (modelCat _).comp ((modelCat _).comp
          (restrictModelHom (P.tower.chain.step ℓ) (restrictModelHom (P.cocone.leg (ℓ + 1)) u'))
          (restrictModelHom (P.tower.chain.step ℓ) (v (ℓ + 1))))
          ((freeTower P.tower hinj X).map ℓ) = _
      refine Eq.trans ((modelCat _).assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => (modelCat _).comp
        (restrictModelHom (P.tower.chain.step ℓ) (restrictModelHom (P.cocone.leg (ℓ + 1)) u')) t)
        hvℓ) ?_
      refine Eq.trans ((modelCat _).assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => (modelCat _).comp t (v ℓ))
        (restrictModelHom_eqToHom (P.cocone.leg_step ℓ).symm u').symm) ?_
      refine Eq.trans ((modelCat _).assoc _ _ _) ?_
      exact congrArg (fun t => (modelCat _).comp (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G W) (P.cocone.leg_step ℓ)).symm) t) ih

end FreeTower

end HomotopyHypothesis.Model
