import HomotopyHypothesis.Models.ChainColimit

/-!
# Unions of chains of models

A cocone under a chain of models with injective and jointly surjective legs is a colimit. This
file formalizes lem:model-chain-union, in the section "Chains of models" (`sec:models-chains`) of
the blueprint chapter on models, after thm:model-chain-objectwise.

Let `X = X_0 → X_1 → ⋯` be a chain of models of a globular extension `E` and `(γ_n : X_n → Z)` a
cocone under it in the category of models. If every leg `γ_n` is injective at every object, and
every element of `Z` is `γ_n(x)` for some `n` and some element `x` of `X_n`, then the cocone is a
colimit (`isColimit_of_injective_of_surjective`): `Z` is the union of the images of the stages.
No colimit object is built; the mediating morphism to another cocone `(e_n)` sends `γ_n(x)` to
`e_n(x)`. The lemma recognizes a given model, such as a union of submodels, as the colimit of a
chain; conversely every colimit of a chain of models is computed objectwise
(thm:model-chain-objectwise, `Models/Main.lean`).

## Background

Recall from `Prerequisites/Chain.lean`: a chain `c : ChainFrom (modelCat E) X` (def:chain) has
objects `c.obj n`, with `c.obj 0 = X`, and steps `c.step n : c.obj n → c.obj (n + 1)`; a cocone
`d : c.CoconeAt Z` under it (def:chain-cocone) has legs `d.leg n : c.obj n → Z` with
`d.leg (n + 1) ∘ c.step n = d.leg n`; and `d` is a colimit (`d.IsColimit`, def:chain-colimit)
when every cocone under the chain is reached from `d` by exactly one morphism compatible with the
legs.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- Unions of chains of models (blueprint lem:model-chain-union). Let `X = X_0 → X_1 → ⋯` be a
chain of models of `E` and `(γ_n : X_n → Z)` a cocone under it in the category of models, such
that every `γ_n` is injective at every object (`hinj`) and every `z ∈ Z(b)` is `γ_n(x)` for some
`n` and some `x ∈ X_n(b)` (`hsurj`). Then the cocone is a colimit (def:chain-colimit).

For a cocone `(e_n : X_n → W)`, the mediating morphism sends `z` to `e_n(x)` for a chosen
`(n, x)` with `γ_n(x) = z`. This does not depend on the choice: two representatives `(n, x)` and
`(n', x')` of `z`, carried up to the stage `n + n'` (lem:chain-cocone-composite), have the same
image under `γ_{n+n'}` and are therefore equal there, by injectivity of `γ_{n+n'}`; so
`e_n(x) = e_{n'}(x')`. Naturality and uniqueness follow (lem:presheaf-hom-ext). -/
theorem isColimit_of_injective_of_surjective {X : Mod E} {c : ChainFrom (modelCat E) X}
    {Z : Mod E} (d : c.CoconeAt Z)
    (hinj : ∀ (n : Nat) (b : E.cat.Obj), Function.Injective ((d.leg n).app b))
    (hsurj : ∀ (b : E.cat.Obj) (z : Z.val.obj b), ∃ (n : Nat) (x : (c.obj n).val.obj b),
      (d.leg n).app b x = z) :
    d.IsColimit := by
  intro W e
  -- Two representatives of one element of `Z` have the same value under `e`.
  have hwd : ∀ (b : E.cat.Obj) (n n' : Nat) (x : (c.obj n).val.obj b)
      (x' : (c.obj n').val.obj b),
      (d.leg n).app b x = (d.leg n').app b x' → (e.leg n).app b x = (e.leg n').app b x' := by
    intro b n n' x x' h
    have h1 : n ≤ n + n' := Nat.le_add_right n n'
    have h2 : n' ≤ n + n' := Nat.le_add_left n' n
    have heq := hinj (n + n') b (Eq.trans (PresheafHom.congr_app (d.leg_chainUp h1) b x)
      (Eq.trans h (PresheafHom.congr_app (d.leg_chainUp h2) b x').symm))
    refine Eq.trans (PresheafHom.congr_app (e.leg_chainUp h1) b x).symm ?_
    exact Eq.trans (congrArg ((e.leg (n + n')).app b) heq)
      (PresheafHom.congr_app (e.leg_chainUp h2) b x')
  let m : (modelCat E).Hom Z W :=
    { app := fun b z => (e.leg (Classical.choose (hsurj b z))).app b
        (Classical.choose (Classical.choose_spec (hsurj b z)))
      naturality := fun {b' b} f z => by
        have hz := Classical.choose_spec (Classical.choose_spec (hsurj b z))
        have hz' := Classical.choose_spec (Classical.choose_spec (hsurj b' (Z.val.restrict f z)))
        refine Eq.trans (hwd b' _ _ _ _ (Eq.trans hz' (Eq.trans (congrArg (Z.val.restrict f)
          hz.symm) ((d.leg _).naturality f _).symm))) ?_
        exact (e.leg _).naturality f _ }
  refine ⟨m, fun n => PresheafHom.ext (fun b x => ?_),
    fun m' hm' => PresheafHom.ext (fun b z => ?_)⟩
  · exact hwd b _ n _ x
      (Classical.choose_spec (Classical.choose_spec (hsurj b ((d.leg n).app b x))))
  · have hz := Classical.choose_spec (Classical.choose_spec (hsurj b z))
    refine Eq.trans (congrArg (m'.app b) hz.symm) ?_
    exact PresheafHom.congr_app (hm' _) b _

end HomotopyHypothesis.Model
