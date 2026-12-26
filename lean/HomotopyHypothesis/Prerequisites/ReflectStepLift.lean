import HomotopyHypothesis.Prerequisites.ReflectStep

/-!
# Extension over a step of the small object argument for orthogonality

This file formalizes the extension over a step (blueprint `def:refl-step-lift`) and its uniqueness
(`lem:refl-step-lift`), in the section "The reflection into presheaves sending cocone data to
limits" of the Prerequisites chapter (`sec:cocone-data-reflection`). The step itself is in
`Prerequisites/ReflectStep.lean`; the tower and the reflection are in `Prerequisites/Reflect.lean`.

Let `Φ = (G_i, D_i, c_i)_{i ∈ I}` be cocone data in a small category `C`, `Y` a presheaf on `C`
sending `Φ` to limits, and `β : W → Y` a morphism of presheaves. The extension
`β^♯ : S(W) → Y` (`reflStepLift`) sends `[x]` to `β(x)` and `[(p, f)]` to `f^* fill_Y(β(p))`, where
`β(p)` is the image of the family `p` (`CoconeData.Family.map`) and `fill_Y(β(p))` its amalgamation
in `Y` (`CoconeData.Family.fill`, `def:cocone-data-fill`). Then `β^♯ ∘ j_W = β`, and `β^♯` is the
only morphism `S(W) → Y` with this property.

The condition on `Y` is used as follows. The existence half gives the value at a pair and the
compatibility with the generator (leg) (`CoconeData.Family.fill_leg`). The uniqueness half gives the
compatibility with the generator (identify) (`Presheaf.SendsToLimit.ext`) and the uniqueness of the
extension (`CoconeData.Family.eq_fill`). Nothing is used about the graphs of `Φ`; in particular they
need not be finite.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

variable {C : SmallCategory} {Φ : CoconeData C}

/-- The extension of `β : W → Y` on representatives (blueprint `def:refl-step-lift`), for a presheaf
`Y` sending `Φ` to limits: `x ↦ β(x)` on elements of `W(a)`, and `(p, f) ↦ f^* fill_Y(β(p))` on
pairs. -/
noncomputable def reflStepLiftFun {Y : Presheaf C} (hY : Y.SendsAllToLimits Φ) {W : Presheaf C}
    (β : PresheafHom W Y) (a : C.Obj) : ReflStepSum Φ W a → Y.obj a
  | Sum.inl x => β.app a x
  | Sum.inr ⟨p, f⟩ => Y.restrict f ((p.map β).fill (hY p.index))

/-- The extension on representatives takes equal values on the two sides of each generator of the
step. This is the well-definedness of `def:refl-step-lift` and has no node of its own. For (leg),
the amalgamation `fill_Y(β(p))` restricts along the legs to the image family
(`CoconeData.Family.fill_leg`), and `β` is natural. For (identify), `β(x)` and `β(x')` have equal
restrictions along the legs of `c_i`, so they are equal by the uniqueness half of the condition on
`Y` at `c_i` (`Presheaf.SendsToLimit.ext`). -/
theorem reflStepLiftFun_rel {Y : Presheaf C} (hY : Y.SendsAllToLimits Φ) {W : Presheaf C}
    (β : PresheafHom W Y) (a : C.Obj) {u w : ReflStepSum Φ W a} (h : ReflStepRel Φ W a u w) :
    reflStepLiftFun hY β a u = reflStepLiftFun hY β a w := by
  cases h with
  | leg p j h' =>
    show Y.restrict (C.comp ((Φ.cocone p.index).leg j) h') ((p.map β).fill (hY p.index))
      = β.app a (W.restrict h' (p.family j))
    refine Eq.trans (Y.restrict_comp ((Φ.cocone p.index).leg j) h' _) ?_
    refine Eq.trans (congrArg (Y.restrict h') ((p.map β).fill_leg (hY p.index) j)) ?_
    exact (β.naturality h' (p.family j)).symm
  | ident i x x' hxx f =>
    show β.app a (W.restrict f x) = β.app a (W.restrict f x')
    have key : β.app _ x = β.app _ x' := by
      refine (hY i).ext _ _ (fun j => ?_)
      refine Eq.trans (β.naturality ((Φ.cocone i).leg j) x).symm ?_
      exact Eq.trans (congrArg (β.app _) (hxx j)) (β.naturality ((Φ.cocone i).leg j) x')
    refine Eq.trans (β.naturality f x) ?_
    exact Eq.trans (congrArg (Y.restrict f) key) (β.naturality f x').symm

/-- **Extension over a step** (blueprint `def:refl-step-lift`). For a presheaf `Y` sending `Φ` to
limits and a morphism `β : W → Y`, the morphism `β^♯ : S(W) → Y` with `β^♯([x]) = β(x)` and
`β^♯([(p, f)]) = f^* fill_Y(β(p))`. It is natural on classes `[x]` by the naturality of `β`, and on
classes `[(p, f)]` by the composition law of `Y`. -/
noncomputable def reflStepLift {Y : Presheaf C} (hY : Y.SendsAllToLimits Φ) {W : Presheaf C}
    (β : PresheafHom W Y) : PresheafHom (reflStep Φ W) Y where
  app a := Quot.lift (reflStepLiftFun hY β a) (fun _ _ h => reflStepLiftFun_rel hY β a h)
  naturality g q := by
    induction q using Quot.ind with
    | mk u =>
      match u with
      | Sum.inl x => exact β.naturality g x
      | Sum.inr ⟨p, f⟩ => exact Y.restrict_comp f g ((p.map β).fill (hY p.index))

/-- **The extension over a step is unique**, first assertion (blueprint `lem:refl-step-lift`):
`β^♯ ∘ j_W = β`. It holds by definition. -/
theorem reflStepLift_stepIn {Y : Presheaf C} (hY : Y.SendsAllToLimits Φ) {W : Presheaf C}
    (β : PresheafHom W Y) : PresheafHom.comp (reflStepLift hY β) (reflStepIn Φ W) = β := rfl

/-- **The extension over a step is unique**, second assertion (blueprint `lem:refl-step-lift`). For
a presheaf `Y` sending `Φ` to limits and `β : W → Y`, every morphism `γ : S(W) → Y` with
`γ ∘ j_W = β` equals `β^♯`. On a class `[x]` both sides are `β(x)`. On a class `[(p, f)]`, which is
`f^* g_p` (`reflGen_restrict`), it suffices that `γ(g_p) = fill_Y(β(p))`: the element `γ(g_p)`
restricts along the leg `c_i(v)` to `β(s_v)` (`reflGen_leg` and the hypothesis on `γ`), so it is the
amalgamation by the uniqueness half of the condition on `Y` (`CoconeData.Family.eq_fill`). -/
theorem reflStepLift_unique {Y : Presheaf C} (hY : Y.SendsAllToLimits Φ) {W : Presheaf C}
    (β : PresheafHom W Y) (γ : PresheafHom (reflStep Φ W) Y)
    (hγ : PresheafHom.comp γ (reflStepIn Φ W) = β) : γ = reflStepLift hY β := by
  refine PresheafHom.ext (fun a q => ?_)
  induction q using Quot.ind with
  | mk u =>
    match u with
    | Sum.inl x => exact congrArg (fun t : PresheafHom W Y => t.app a x) hγ
    | Sum.inr ⟨p, f⟩ =>
      have hy : γ.app _ (reflGen Φ W p) = (p.map β).fill (hY p.index) := by
        refine CoconeData.Family.eq_fill (p.map β) (hY p.index) _ (fun j => ?_)
        refine Eq.trans (γ.naturality ((Φ.cocone p.index).leg j) (reflGen Φ W p)).symm ?_
        refine Eq.trans (congrArg (γ.app _) (reflGen_leg Φ W p j)) ?_
        exact congrArg (fun t : PresheafHom W Y => t.app _ (p.family j)) hγ
      show γ.app a (Quot.mk _ (Sum.inr ⟨p, f⟩)) = Y.restrict f ((p.map β).fill (hY p.index))
      refine Eq.trans (congrArg (γ.app a) (reflGen_restrict Φ W p f)).symm ?_
      exact Eq.trans (γ.naturality f (reflGen Φ W p)) (congrArg (Y.restrict f) hy)

end HomotopyHypothesis.CategoryTheory
