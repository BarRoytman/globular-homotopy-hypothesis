import HomotopyHypothesis.Restriction.Restrict
import HomotopyHypothesis.Cellular.Composite
import HomotopyHypothesis.Models.ChainColimitOfSteps

/-!
# Lax systems of models

This file formalizes the beginning of the blueprint section "Gluing models along a tower"
(`sec:models-glue`, chapter/restriction/glue.tex) of the chapter "Restriction and free models":
lax systems of models along a chain of globular extensions (`def:lax-system`), their
restriction to the bottom and its colimit (`def:lax-system-colimit`), and compatible families of
morphisms out of them (`def:lax-compatible-family`, `lem:lax-compatible-family-cocone`,
`rem:glue-transports`).

Let `c` be a chain `C = C_0 → C_1 → ⋯` of globular extensions with steps
`F_ℓ : C_ℓ → C_{ℓ+1}`, and let `F_{<ℓ} : C → C_ℓ` be the composite of its first `ℓ` steps
(`chainUpTo c ℓ`, `def:tower-composite`, Cellular/Composite.lean). A lax system along `c`
(`LaxSystem c`) consists of a model `X^{(ℓ)}` of every stage `C_ℓ` and a morphism of models
`i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}`. Its restriction to the bottom is the chain of models
`F_{<ℓ}^* X^{(ℓ)}` of `C` with steps `j_ℓ = F_{<ℓ}^* i_ℓ` (`restrictObj`, `restrictStep`);
these compose because `F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}` by definition and restriction along a
composite is the composite of the restrictions by definition (`restrictModel_comp`). Its
objectwise colimit `Y` is `restrictColim` (`def:lax-system-colimit`).

Over a presentation of a relative cellular morphism `F : C → D`, with stages `C_ℓ` and legs
`λ_ℓ : C_ℓ → D`, let `Z` be a model of `D`. A family of morphisms `w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` is
compatible (`IsCompatible`) if `w_ℓ = F_ℓ^*(w_{ℓ+1}) ∘ i_ℓ` for every `ℓ`, and its restriction
to the bottom is the family `F_{<ℓ}^*(w_ℓ) : F_{<ℓ}^* X^{(ℓ)} → F^* Z` (`restrictLeg`). The
restriction of a compatible family is a cocone under the restriction of the lax system
(`restrictLeg_step`), and restricting commutes with composing the family with a morphism of
models of `D` (`restrictLeg_comp`).

The identifications `F_ℓ^*(λ_{ℓ+1}^* Z) = λ_ℓ^* Z` and `F_{<ℓ}^*(λ_ℓ^* Z) = F^* Z` come from the
equations `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` (the cocone equation of the presentation) and `λ_ℓ ∘ F_{<ℓ} = F`
(`RelCellular.legUpTo`). These are equations of morphisms of globular extensions, and the
restrictions along their two sides are equal models only through them, not by definition; so the
statements carry explicit transports `eqToHom` where the blueprint writes identities
(`rem:glue-transports`).

## Background

Recall from Restriction/Restrict.lean that `restrictModel G Y` is the restriction `G^*Y` of a
model `Y` along a morphism `G` of globular extensions, with `(G^*Y)(c) = Y(G c)`, and
`restrictModelHom G u` the restriction of a morphism of models, with components
`(G^*u)_c = u_{G c}`; and from Models/ChainColimitOfSteps.lean that `chainColimModel obj step`
is the objectwise colimit of a chain of models given by its stages and steps, and that
`IsChainColimit obj step ℓ` (Prerequisites/ChainSteps.lean) says that morphisms `ℓ_i` out of
the stages form a colimit cocone: they satisfy the cocone equations, and every cocone factors
through them in exactly one way.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Chain

variable {C : GlobularExtension}

/-- **Lax system of models along a chain of globular extensions** (blueprint
`def:lax-system`). For a chain `c` of globular extensions from `C`, with stages `C_ℓ` and steps
`F_ℓ : C_ℓ → C_{ℓ+1}`, a lax system consists of a model `X^{(ℓ)}` of every stage `C_ℓ` (`obj`)
and a morphism of models `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}` into the restriction of the next model
along the step (`map`). -/
structure LaxSystem (c : ChainFrom extCat C) : Type 1 where
  obj : (ℓ : Nat) → Mod (c.obj ℓ)
  map : (ℓ : Nat) → (modelCat (c.obj ℓ)).Hom (obj ℓ) (restrictModel (c.step ℓ) (obj (ℓ + 1)))

variable {c : ChainFrom extCat C}

/-- **The restriction to the bottom of a lax system**, its stages (blueprint `def:lax-system`).
The stage `m` is the model `F_{<m}^* X^{(m)}` of `C`, where `F_{<m} : C → C_m` is the composite
of the first `m` steps. -/
def LaxSystem.restrictObj (S : LaxSystem c) (m : Nat) : Mod C :=
  restrictModel (chainUpTo c m) (S.obj m)

/-- **The restriction to the bottom of a lax system**, its steps (blueprint `def:lax-system`).
The step `m` is the morphism `j_m = F_{<m}^* i_m : F_{<m}^* X^{(m)} → F_{<m+1}^* X^{(m+1)}`. Its
target `F_{<m}^*(F_m^* X^{(m+1)})` is `F_{<m+1}^* X^{(m+1)}` by definition, since
`F_{<m+1} = F_m ∘ F_{<m}` by definition. -/
def LaxSystem.restrictStep (S : LaxSystem c) (m : Nat) :
    (modelCat C).Hom (S.restrictObj m) (S.restrictObj (m + 1)) :=
  restrictModelHom (chainUpTo c m) (S.map m)

/-- **The colimit of the restriction of a lax system** (blueprint `def:lax-system-colimit`).
The objectwise colimit `Y` in `Mod C` of the chain of models with stages `F_{<m}^* X^{(m)}` and
steps `j_m` (`def:model-chain-steps-colimit`). -/
def LaxSystem.restrictColim (S : LaxSystem c) : Mod C :=
  chainColimModel S.restrictObj S.restrictStep

end Chain

section Tower

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The restriction to the bottom of a family of morphisms out of a lax system** (blueprint
`def:lax-compatible-family`). Let `P` be a presentation of a relative cellular morphism
`F : C → D`, with stages `C_ℓ` and legs `λ_ℓ : C_ℓ → D`, let `S` be a lax system along the tower,
`Z` a model of `D` and `w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` morphisms of models. The restriction at `ℓ` is
the morphism `F_{<ℓ}^*(w_ℓ) : F_{<ℓ}^* X^{(ℓ)} → F^* Z` of models of `C`. Its target
`F_{<ℓ}^*(λ_ℓ^* Z)` is `F^* Z` through the transport along `λ_ℓ ∘ F_{<ℓ} = F`
(`RelCellular.legUpTo`, `rem:glue-transports`). -/
def LaxSystem.restrictLeg (P : RelCellular F) (S : LaxSystem P.tower.chain) {Z : Mod D}
    (w : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) (ℓ : Nat) :
    (modelCat C).Hom (S.restrictObj ℓ) (restrictModel F Z) :=
  (modelCat C).comp
    (eqToHom (C := modelCat C) (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ)))
    (restrictModelHom (chainUpTo P.tower.chain ℓ) (w ℓ))

/-- **Compatible family out of a lax system** (blueprint `def:lax-compatible-family`). Let `P`
be a presentation of a relative cellular morphism `F : C → D`, with stages `C_ℓ`, steps `F_ℓ` and
legs `λ_ℓ`, let `S` be a lax system along the tower with maps `i_ℓ`, and `Z` a model of `D`. A
family of morphisms of models `w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` is compatible if
`w_ℓ = F_ℓ^*(w_{ℓ+1}) ∘ i_ℓ` for every `ℓ`. The target `F_ℓ^*(λ_{ℓ+1}^* Z)` of the right-hand side
is `λ_ℓ^* Z` through the transport along the cocone equation `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`
(`rem:glue-transports`). -/
def LaxSystem.IsCompatible (P : RelCellular F) (S : LaxSystem P.tower.chain) {Z : Mod D}
    (w : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) : Prop :=
  ∀ ℓ : Nat, w ℓ = (modelCat _).comp
    (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
      (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)))
    ((modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (w (ℓ + 1))) (S.map ℓ))

/-- The defining equivalence of `LaxSystem.IsCompatible` (no blueprint node of its own). -/
theorem LaxSystem.isCompatible_def (P : RelCellular F) (S : LaxSystem P.tower.chain)
    {Z : Mod D}
    (w : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) :
    S.IsCompatible P w ↔ ∀ ℓ : Nat, w ℓ = (modelCat _).comp
      (eqToHom (C := modelCat (P.tower.chain.obj ℓ))
        (congrArg (fun G => restrictModel G Z) (P.cocone.leg_step ℓ)))
      ((modelCat _).comp (restrictModelHom (P.tower.chain.step ℓ) (w (ℓ + 1))) (S.map ℓ)) :=
  Iff.rfl

/-- **The restriction of a compatible family is a cocone** (blueprint
`lem:lax-compatible-family-cocone`). Let `P` be a presentation of a relative cellular morphism
`F : C → D`, `S` a lax system along its tower and `w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` a compatible family.
Then the restrictions `F_{<ℓ}^*(w_ℓ)` satisfy `F_{<ℓ+1}^*(w_{ℓ+1}) ∘ j_ℓ = F_{<ℓ}^*(w_ℓ)`, where
`j_ℓ = F_{<ℓ}^*(i_ℓ)`. The proof restricts the compatibility equation along `F_{<ℓ}`. At an
element, the transports along `λ_{ℓ+1} ∘ F_{<ℓ+1} = F`, `λ_ℓ ∘ F_{<ℓ} = F` and
`λ_{ℓ+1} ∘ F_ℓ = λ_ℓ` are restriction maps of `Z` along transport morphisms of `D`, and two of
them compose to the third (`Presheaf.restrict_eqToHom_trans`). -/
theorem LaxSystem.restrictLeg_step (P : RelCellular F) (S : LaxSystem P.tower.chain)
    {Z : Mod D}
    {w : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)} (hw : S.IsCompatible P w) (ℓ : Nat) :
    (modelCat C).comp (S.restrictLeg P w (ℓ + 1)) (S.restrictStep ℓ) = S.restrictLeg P w ℓ := by
  refine PresheafHom.ext (fun a x => ?_)
  have hwx := congrArg (fun t : (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
    (restrictModel (P.cocone.leg ℓ) Z) => t.app ((chainUpTo P.tower.chain ℓ).obj a) x) (hw ℓ)
  show (eqToHom (C := modelCat C)
      (congrArg (fun G => restrictModel G Z) (P.legUpTo (ℓ + 1)))).app a
        ((w (ℓ + 1)).app _ ((S.map ℓ).app _ x))
    = (eqToHom (C := modelCat C)
      (congrArg (fun G => restrictModel G Z) (P.legUpTo ℓ))).app a
        ((w ℓ).app _ x)
  refine Eq.trans (eqToHom_restrictModel_app (P.legUpTo (ℓ + 1)) Z a _) ?_
  refine Eq.trans ?_ (eqToHom_restrictModel_app (P.legUpTo ℓ) Z a _).symm
  refine Eq.trans ?_ (congrArg (Z.val.restrict _) hwx).symm
  refine Eq.trans ?_ (congrArg (Z.val.restrict _)
    (eqToHom_restrictModel_app (P.cocone.leg_step ℓ) Z _ _)).symm
  exact (Presheaf.restrict_eqToHom_trans Z.val _ _ _).symm

/-- Restricting to the bottom commutes with composing with a morphism of models of the top.
For a presentation `P` of `F : C → D`, a lax system `S` along its tower, morphisms
`v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` and a morphism of models `t : Z → T` of `D`,
`F^*(t) ∘ F_{<ℓ}^*(v_ℓ) = F_{<ℓ}^*(λ_ℓ^*(t) ∘ v_ℓ)` as morphisms `F_{<ℓ}^* X^{(ℓ)} → F^* T`. It
holds because the transports along `λ_ℓ ∘ F_{<ℓ} = F` are natural
(`restrictModelHom_eqToHom`). No blueprint node of its own: it is used in the proof of
`thm:glue-universal`. -/
theorem LaxSystem.restrictLeg_comp (P : RelCellular F) (S : LaxSystem P.tower.chain)
    {Z T : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (t : (modelCat D).Hom Z T) (ℓ : Nat) :
    (modelCat C).comp (restrictModelHom F t) (S.restrictLeg P v ℓ)
      = S.restrictLeg P
          (fun ℓ => (modelCat _).comp (restrictModelHom (P.cocone.leg ℓ) t) (v ℓ)) ℓ :=
  (congrArg (fun u => (modelCat C).comp u (restrictModelHom (chainUpTo P.tower.chain ℓ) (v ℓ)))
    (restrictModelHom_eqToHom (P.legUpTo ℓ) t)).symm

end Tower

end HomotopyHypothesis.Model
