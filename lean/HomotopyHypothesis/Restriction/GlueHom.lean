import HomotopyHypothesis.Restriction.GlueUniversal

/-!
# Morphisms between models of the top of a tower

This file formalizes `cor:glue-hom` of the blueprint section "Gluing models along a tower"
(`sec:models-glue`, chapter/restriction/glue.tex) of the chapter "Restriction and free models":
morphisms between models of the top of the tower of a relative cellular morphism are the
compatible families of morphisms between their restrictions to the stages.

Let `F : C → D` be a relative cellular morphism with a presentation: a cellular tower
`C = C_0 → C_1 → ⋯` with steps `F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`. A model
`A` of `D` gives a lax system along the tower: the restrictions `λ_ℓ^* A` to the stages, with
the maps `λ_ℓ^* A → F_ℓ^*(λ_{ℓ+1}^* A)` the transports along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`
(`LaxSystem.ofModel`). Its restriction to the bottom is, up to these transports, the constant
chain at `F^* A`, and the restrictions of the identities of the `λ_ℓ^* A` form a colimit cocone
of it (`LaxSystem.ofModel_isChainColimit`): every cocone `e` under it factors through these
legs, by `e_0` after the transport back, and uniquely, since the leg at `0` is a transport. So
`A` is the gluing of its own restrictions, and the universal property of a gluing
(`thm:glue-universal`) applied to the model `B` says that a family of morphisms
`β_ℓ : λ_ℓ^* A → λ_ℓ^* B` compatible with the transports is the family of restrictions of
exactly one morphism `A → B` (`RelCellular.exists_hom_of_legs`).

The theorem is declared in the namespace `HomotopyHypothesis.Globular` of `RelCellular`, so that
it applies by dot notation to a presentation (`P.exists_hom_of_legs A β hβ`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

section OfModel

variable (P : RelCellular F) (A : Mod D)

/-- The restrictions of a model `A` of the top to the stages, as a lax system along the tower:
the model `λ_ℓ^* A` of every stage, with the map `λ_ℓ^* A → F_ℓ^*(λ_{ℓ+1}^* A)` the transport
along the cocone equation `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`; here `F_ℓ^*(λ_{ℓ+1}^* A)` is
`(λ_{ℓ+1} ∘ F_ℓ)^* A` by definition. No blueprint node of its own: it is the lax system in the
proof of `cor:glue-hom`. -/
def LaxSystem.ofModel : LaxSystem P.tower.chain where
  obj ℓ := restrictModel (P.cocone.leg ℓ) A
  map ℓ := eqToHom (C := modelCat (P.tower.chain.obj ℓ))
    (congrArg (fun G => restrictModel G A) (P.cocone.leg_step ℓ)).symm

/-- A model of the top is the gluing of its restrictions. For the lax system `λ_ℓ^* A` of a
model `A` of `D`, the restrictions to the bottom of the identities of the `λ_ℓ^* A` form a
colimit cocone of its restriction to the bottom. Every step and every leg of that cocone is a
transport along an equation of models of `C`. A cocone `e` factors through these legs by `e_0`
after the transport back, and the factorization is unique because the leg at `0` is a
transport (`lem:chain-colimit-of-desc`). No blueprint node of its own: it is a step of the proof
of `cor:glue-hom`. -/
theorem LaxSystem.ofModel_isChainColimit :
    IsChainColimit (LaxSystem.ofModel P A).restrictObj (LaxSystem.ofModel P A).restrictStep
      ((LaxSystem.ofModel P A).restrictLeg P
        (fun ℓ => (modelCat _).id (restrictModel (P.cocone.leg ℓ) A))) := by
  -- every step is a transport
  have hstep : ∀ ℓ : Nat, (LaxSystem.ofModel P A).restrictStep ℓ
      = eqToHom (C := modelCat C) (congrArg (fun G => restrictModel G A)
          (congrArg (fun G => GlobularFunctor.comp G (chainUpTo P.tower.chain ℓ))
            (P.cocone.leg_step ℓ).symm)) :=
    fun ℓ => Functor.map_eqToHom (restrictFunctor (chainUpTo P.tower.chain ℓ))
      (congrArg (fun G => restrictModel G A) (P.cocone.leg_step ℓ)).symm
  refine IsChainColimit.of_desc (fun ℓ => ?_) (fun W e he => ⟨(modelCat C).comp (e 0)
      (eqToHom (C := modelCat C)
        (congrArg (fun G => restrictModel G A) (P.legUpTo 0)).symm), fun ℓ => ?_⟩)
    (fun W m m' hmm => ?_)
  · refine Eq.trans (congrArg (fun t => (modelCat C).comp _ t) (hstep ℓ)) ?_
    exact eqToHom_trans _ _
  · induction ℓ with
    | zero =>
      refine Eq.trans ((modelCat C).assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => (modelCat C).comp (e 0) t) (eqToHom_symm_comp _)) ?_
      exact (modelCat C).comp_id (e 0)
    | succ k ih =>
      refine comp_eqToHom_inj (C := modelCat C) (congrArg (fun G => restrictModel G A)
        (congrArg (fun G => GlobularFunctor.comp G (chainUpTo P.tower.chain k))
          (P.cocone.leg_step k).symm)) _ _ ?_
      refine Eq.trans ((modelCat C).assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => (modelCat C).comp _ t) (eqToHom_trans _ _)) ?_
      refine Eq.trans ih ?_
      refine Eq.trans (he k).symm ?_
      exact congrArg (fun t => (modelCat C).comp (e (k + 1)) t) (hstep k)
  · exact comp_eqToHom_inj (C := modelCat C) _ m m' (hmm 0)

end OfModel

/-- **Morphisms between models of the top of a tower** (blueprint `cor:glue-hom`). Let
`F : C → D` be a relative cellular morphism with a presentation `P`: a cellular tower with steps
`F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`. Let `A`, `B` be models of `D`, and
`β_ℓ : λ_ℓ^* A → λ_ℓ^* B` morphisms of models of the stages with `β_ℓ = F_ℓ^*(β_{ℓ+1})` for
every `ℓ`, through the transports along `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` on both sides. Then there is
exactly one morphism of models `u : A → B` with `λ_ℓ^*(u) = β_ℓ` for every `ℓ`. The hypothesis
on `β` says that it is a compatible family out of the lax system `LaxSystem.ofModel P A`, and
the proof is the universal property of a gluing (`thm:glue-universal`) for that lax system,
with the identities as legs (`LaxSystem.ofModel_isChainColimit`). -/
theorem _root_.HomotopyHypothesis.Globular.RelCellular.exists_hom_of_legs (P : RelCellular F)
    (A : Mod D) {B : Mod D}
    (β : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (restrictModel (P.cocone.leg ℓ) A)
      (restrictModel (P.cocone.leg ℓ) B))
    (hβ : ∀ ℓ : Nat, β ℓ = (modelCat _).comp
      (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G B) (P.cocone.leg_step ℓ)))
      ((modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (β (ℓ + 1)))
        (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
          (congrArg (fun G => restrictModel G A) (P.cocone.leg_step ℓ)).symm))) :
    ∃ u : (modelCat D).Hom A B, (∀ ℓ : Nat, restrictModelHom (P.cocone.leg ℓ) u = β ℓ) ∧
      ∀ u' : (modelCat D).Hom A B, (∀ ℓ : Nat, restrictModelHom (P.cocone.leg ℓ) u' = β ℓ) →
        u' = u := by
  refine Exists.elim ((LaxSystem.ofModel P A).glue_universal P
    (fun ℓ => (modelCat _).id (restrictModel (P.cocone.leg ℓ) A))
    (LaxSystem.ofModel_isChainColimit P A) B β hβ) (fun u hu => ⟨u, hu.left, fun u' hu' => ?_⟩)
  exact hu.right u' hu'

end HomotopyHypothesis.Model
