import HomotopyHypothesis.Prerequisites.ReflectStepLift
import HomotopyHypothesis.Prerequisites.ChainAmalgam

/-!
# The reflection into presheaves sending cocone data to limits

This file completes the section "The reflection into presheaves sending cocone data to limits" of
the Prerequisites chapter (blueprint `sec:cocone-data-reflection`); the step of the small object
argument and the extension over it are in `Prerequisites/ReflectStep.lean` and
`Prerequisites/ReflectStepLift.lean`. It formalizes the tower (`def:refl-tower`), its objectwise
colimit and the unit (`def:refl-colim`), the theorem that this colimit sends finite cocone data to
limits (`thm:refl-sends-to-limits`), the notion of a reflection (`def:cocone-data-reflection`), the
stagewise extensions (`def:refl-lift-stage`, `lem:refl-lift-stage`), and the main result
`CoconeData.isReflection_reflUnit` (`thm:cocone-data-reflection`).

Let `Φ = (G_i, D_i, c_i)_{i ∈ I}` be cocone data in a small category `C` (`def:cocone-data`), and
`X` a presheaf on `C`. The stages are `S⁰(X) = X` and `S^{n+1}(X) = S(S^n(X))` (`reflStage`), with
the steps `j_{S^n(X)} : S^n(X) → S^{n+1}(X)` (`reflStageMap`). The presheaf `L_Φ X`
(`CoconeData.reflColim`) is the objectwise colimit of the tower (`chainColim`,
`Prerequisites/PresheafChain.lean`), and the unit `η_X : X → L_Φ X` (`CoconeData.reflUnit`) is its
leg at stage zero. The tower is given by its stages and its steps, not as a bundled chain, so that
`S^{n+1}(X)` is `S(S^n(X))` by definition for every `n` (`rem:refl-tower`).

When `Φ` is finite, `L_Φ X` sends `Φ` to limits, as an instance of
`sendsAllToLimits_chainColim_of` (`thm:chain-colimit-sends-to-limits`,
`Prerequisites/ChainAmalgam.lean`); this is the only use of the finiteness of `Φ`. The universal
property of `η_X` comes from the stagewise extensions `α_n : S^n(X) → Y` of a morphism
`α : X → Y` to a presheaf `Y` sending `Φ` to limits; the condition on `Y` enters only through the
extension over a step (`Prerequisites/ReflectStepLift.lean`). The cocones of `Φ` need not be
colimits.

The reflection into the models of a globular extension `E` (`Models/Reflect.lean`) is the case of
the cocone data `tableCoconeData E` (`lem:reflection-iff-cocone-data`). To distinguish them, the
colimit and the unit of this file are written with their cocone data, `Φ.reflColim X` and
`Φ.reflUnit X`, and those of `Models/Reflect.lean` are `reflectModel E X` and `reflectUnit E X`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **The tower**, its stages (blueprint `def:refl-tower`): `S⁰(X) = X` and
`S^{n+1}(X) = S(S^n(X))`, by recursion on `n`. -/
def reflStage {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) :
    Nat → Presheaf C
  | 0 => X
  | n + 1 => reflStep Φ (reflStage Φ X n)

/-- The bottom stage of the tower is `S⁰(X) = X`. It holds by definition and has no blueprint
node. -/
theorem reflStage_zero {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) :
    reflStage Φ X 0 = X := rfl

/-- Each stage of the tower is the step of the one below, `S^{n+1}(X) = S(S^n(X))`. It holds by
definition and has no blueprint node. -/
theorem reflStage_succ {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C)
    (n : Nat) : reflStage Φ X (n + 1) = reflStep Φ (reflStage Φ X n) := rfl

/-- **The tower**, its steps (blueprint `def:refl-tower`): the morphism
`j_{S^n(X)} : S^n(X) → S^{n+1}(X)` of `def:refl-step-in`. -/
def reflStageMap {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) (n : Nat) :
    PresheafHom (reflStage Φ X n) (reflStage Φ X (n + 1)) :=
  reflStepIn Φ (reflStage Φ X n)

/-- **The objectwise colimit of the tower** (blueprint `def:refl-colim`): the presheaf `L_Φ X`,
objectwise colimit of the tower `S⁰(X) → S¹(X) → ⋯`. -/
def CoconeData.reflColim {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) :
    Presheaf C :=
  chainColim (reflStage Φ X) (reflStageMap Φ X)

/-- `L_Φ X` is the objectwise colimit of the tower. It holds by definition and has no blueprint
node. -/
theorem CoconeData.reflColim_def {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) :
    Φ.reflColim X = chainColim (reflStage Φ X) (reflStageMap Φ X) := rfl

/-- **The unit** (blueprint `def:refl-colim`): the leg `η_X = λ_0 : X → L_Φ X` of the objectwise
colimit of the tower at stage zero. Its source is `X` because `S⁰(X)` is `X` by definition. -/
def CoconeData.reflUnit {C : SmallCategory} (Φ : CoconeData C) (X : Presheaf C) :
    PresheafHom X (Φ.reflColim X) :=
  chainColimLeg (reflStage Φ X) (reflStageMap Φ X) 0

/-- **The colimit of the tower sends finite cocone data to limits** (blueprint
`thm:refl-sends-to-limits`). For finite cocone data `Φ` in a small category `C` and a presheaf `X`
on `C`, the presheaf `L_Φ X` sends `Φ` to limits. It is `thm:chain-colimit-sends-to-limits` for the
tower: condition (fill) is given by the formal filler `g_p` of a family `p` over `Φ` in `S^n(X)`
(`reflGen_leg`, `lem:refl-step-gen` (2)), and condition (identify) by `reflStepIn_ident`
(`lem:refl-step-ident`). -/
theorem CoconeData.sendsAllToLimits_reflColim {C : SmallCategory} (Φ : CoconeData C)
    (hΦ : Φ.IsFinite) (X : Presheaf C) : (Φ.reflColim X).SendsAllToLimits Φ :=
  sendsAllToLimits_chainColim_of (reflStage Φ X) (reflStageMap Φ X) Φ hΦ
    (fun n p => ⟨reflGen Φ (reflStage Φ X n) p, reflGen_leg Φ (reflStage Φ X n) p⟩)
    (fun n i x x' h => reflStepIn_ident Φ (reflStage Φ X n) i x x' h)

/-- **Reflection into the presheaves sending cocone data to limits** (blueprint
`def:cocone-data-reflection`). A morphism of presheaves `η : X → L` exhibits `L` as a reflection of
`X` into the presheaves sending `Φ` to limits if `L` sends `Φ` to limits (`sendsAllToLimits`) and,
for every presheaf `Y` on `C` sending `Φ` to limits and every morphism `g : X → Y`, there is exactly
one morphism `g' : L → Y` with `g' ∘ η = g` (`universal`). It is a property of `η`; neither the full
subcategory of the presheaves sending `Φ` to limits nor a left adjoint to its inclusion is formed
(`rem:refl-reflection`). -/
structure CoconeData.IsReflection {C : SmallCategory} (Φ : CoconeData C)
    {X L : Presheaf C} (η : PresheafHom X L) : Prop where
  sendsAllToLimits : L.SendsAllToLimits Φ
  universal : ∀ (Y : Presheaf C), Y.SendsAllToLimits Φ → ∀ g : PresheafHom X Y,
    ∃ g' : PresheafHom L Y, PresheafHom.comp g' η = g ∧
      ∀ g'' : PresheafHom L Y, PresheafHom.comp g'' η = g → g'' = g'

variable {C : SmallCategory} {Φ : CoconeData C}

/-- **Stagewise extensions** (blueprint `def:refl-lift-stage`). For a presheaf `Y` sending `Φ` to
limits and a morphism `α : X → Y`, the morphisms `α_n : S^n(X) → Y` with `α_0 = α` and
`α_{n+1} = (α_n)^♯`, the extension of `α_n` over the step (`reflStepLift`). -/
noncomputable def reflLiftStage {X Y : Presheaf C} (hY : Y.SendsAllToLimits Φ)
    (α : PresheafHom X Y) : (n : Nat) → PresheafHom (reflStage Φ X n) Y
  | 0 => α
  | n + 1 => reflStepLift hY (reflLiftStage hY α n)

/-- **Stagewise extensions**, first clause (blueprint `def:refl-lift-stage`): `α_0 = α`. It holds
by definition. -/
theorem reflLiftStage_zero {X Y : Presheaf C} (hY : Y.SendsAllToLimits Φ)
    (α : PresheafHom X Y) : reflLiftStage hY α 0 = α := rfl

/-- **Stagewise extensions**, recursive clause (blueprint `def:refl-lift-stage`):
`α_{n+1} = (α_n)^♯`. It holds by definition. -/
theorem reflLiftStage_succ {X Y : Presheaf C} (hY : Y.SendsAllToLimits Φ)
    (α : PresheafHom X Y) (n : Nat) :
    reflLiftStage hY α (n + 1) = reflStepLift hY (reflLiftStage hY α n) := rfl

/-- **The stagewise extensions are compatible** (blueprint `lem:refl-lift-stage` (1)):
`α_{n+1} ∘ j_{S^n(X)} = α_n` for every `n`. It is the first assertion of `lem:refl-step-lift` for
`α_n` (`reflStepLift_stepIn`). -/
theorem reflLiftStage_step {X Y : Presheaf C} (hY : Y.SendsAllToLimits Φ)
    (α : PresheafHom X Y) (n : Nat) :
    PresheafHom.comp (reflLiftStage hY α (n + 1)) (reflStageMap Φ X n) = reflLiftStage hY α n :=
  reflStepLift_stepIn hY (reflLiftStage hY α n)

/-- **The stagewise extensions are unique** (blueprint `lem:refl-lift-stage` (2)). For a presheaf
`Y` sending `Φ` to limits and `α : X → Y`, every morphism `g : L_Φ X → Y` with `g ∘ η_X = α`
satisfies `g ∘ λ_n = α_n` for every `n`, where `λ_n` is the leg at stage `n`. The proof is by
induction on `n`: at `0` it is the hypothesis; at `n + 1`, `(g ∘ λ_{n+1}) ∘ j_{S^n(X)} = g ∘ λ_n`
is `α_n`, so `g ∘ λ_{n+1}` is `(α_n)^♯` by the uniqueness of the extension over a step
(`reflStepLift_unique`), which rests on the uniqueness half of the condition on `Y`. -/
theorem comp_chainColimLeg_eq_reflLiftStage {X Y : Presheaf C} (hY : Y.SendsAllToLimits Φ)
    (α : PresheafHom X Y) (g : PresheafHom (Φ.reflColim X) Y)
    (hg : PresheafHom.comp g (Φ.reflUnit X) = α) :
    ∀ n : Nat, PresheafHom.comp g (chainColimLeg (reflStage Φ X) (reflStageMap Φ X) n)
      = reflLiftStage hY α n
  | 0 => hg
  | n + 1 => by
    refine reflStepLift_unique hY (reflLiftStage hY α n) _ ?_
    refine Eq.trans (congrArg (fun t => PresheafHom.comp g t)
      (chainColimLeg_step (reflStage Φ X) (reflStageMap Φ X) n)) ?_
    exact comp_chainColimLeg_eq_reflLiftStage hY α g hg n

/-- **Reflection into the presheaves sending finite cocone data to limits** (blueprint
`thm:cocone-data-reflection`). For finite cocone data `Φ` in a small category `C` and a presheaf `X`
on `C`, the unit `η_X : X → L_Φ X` exhibits `L_Φ X` as a reflection of `X` into the presheaves
sending `Φ` to limits. The factorization of `α : X → Y` is the morphism out of the colimit given by
the stagewise extensions (`chainColimDesc`, `reflLiftStage_step`), whose composite with `η_X` is
`α_0 = α` by definition; a second factorization agrees with it after every leg
(`comp_chainColimLeg_eq_reflLiftStage`), hence equals it (`chainColim_hom_ext`). -/
theorem CoconeData.isReflection_reflUnit (Φ : CoconeData C) (hΦ : Φ.IsFinite)
    (X : Presheaf C) : Φ.IsReflection (Φ.reflUnit X) := by
  refine ⟨Φ.sendsAllToLimits_reflColim hΦ X, fun Y hY α => ?_⟩
  refine ⟨chainColimDesc (reflStage Φ X) (reflStageMap Φ X) (reflLiftStage hY α)
    (reflLiftStage_step hY α), rfl, fun g hg => ?_⟩
  refine chainColim_hom_ext (reflStage Φ X) (reflStageMap Φ X) _ _ (fun n => ?_)
  exact comp_chainColimLeg_eq_reflLiftStage hY α g hg n

/-- **Reflection into the presheaves sending finite cocone data to limits**, existence form
(blueprint `thm:cocone-data-reflection`). For finite cocone data `Φ` in a small category `C` (every
graph `G_i` has finitely many vertices and edges) and a presheaf `X` on `C`, there are a presheaf
`L` and a morphism `η : X → L` that exhibits `L` as a reflection of `X` into the presheaves sending
`Φ` to limits; the witnesses are `L_Φ X` and `η_X`. The cocones of `Φ` need not be colimits. -/
theorem CoconeData.exists_reflection (Φ : CoconeData C) (hΦ : Φ.IsFinite) (X : Presheaf C) :
    ∃ (L : Presheaf C) (η : PresheafHom X L), Φ.IsReflection η :=
  ⟨Φ.reflColim X, Φ.reflUnit X, Φ.isReflection_reflUnit hΦ X⟩

end HomotopyHypothesis.CategoryTheory
