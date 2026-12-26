import HomotopyHypothesis.Prerequisites.Directed

/-!
# Uniqueness of colimits of chains, and moving their vertex along an isomorphism

This file formalizes the last three lemmas of the section "Directed sets" (`sec:directed-sets`) of
the Prerequisites chapter: two colimits of one chain are related by an isomorphism compatible with
the legs (blueprint `lem:chain-colimit-unique`), and a colimit of a chain, or a colimit cocone of a
chain given by its stages and steps, stays one when it is pushed along an isomorphism out of its
vertex (`lem:chain-colimit-push`, `lem:chain-colimit-unbundled-push`).

Each is the corresponding lemma for colimits of diagrams (`IsColimit.exists_iso_leg`,
`lem:colimit-unique`; `IsColimit.push`, `lem:colimit-push`; both in `Prerequisites/Colimit.lean`)
for the diagram of the chain over the directed set ℕ. A cocone under a chain is a colimit exactly
when the cocone with the same vertex and the same legs under the diagram of the chain is one
(`ChainFrom.CoconeAt.isColimit_iff_toCocone`, `lem:chain-diagram-colimit`;
`isChainColimit_iff_isColimit_chainDiagram`, `lem:chain-steps-diagram-colimit`), and the pushed
cocones correspond to each other by definition.

## Background

Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom C X` (`def:chain`) has objects
`X_n = c.obj n` and steps `x_n = c.step n : X_n → X_{n+1}`; that a cocone `d : c.CoconeAt Z` with
vertex `Z` (`def:chain-cocone`) has legs `d_n : X_n → Z` with `d_{n+1} ∘ x_n = d_n`; that `d` is a
colimit (`d.IsColimit`, `def:chain-colimit`) when every cocone `e` with vertex `W` is `m ∘ d_n` for
exactly one `m : Z → W`; and that `d.push m`, for `m : Z → W`, is the cocone with vertex `W` and
legs `m ∘ d_n` (`def:chain-cocone-push`). Recall from `Prerequisites/ChainSteps.lean` that
`IsChainColimit obj step ℓ` (`def:chain-colimit-unbundled`) says that the morphisms
`λ_n : X_n → B` satisfy `λ_{n+1} ∘ x_n = λ_n` and that every family `e_n : X_n → W` with
`e_{n+1} ∘ x_n = e_n` is `m ∘ λ_n` for exactly one `m : B → W`. An isomorphism `e : Z ≅ W`
(`Iso`, `def:iso`) has the forward morphism `e.hom` and the inverse `e.inv`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Colimits of a chain are unique** (blueprint `lem:chain-colimit-unique`): two colimits `d`,
`d'` of one chain, with vertices `Z` and `Z'`, are related by an isomorphism `e : Z ≅ Z'` with
`e ∘ d_n = d'_n` for every `n`. Proof: the cocones with the same vertices and legs under the
diagram of the chain are colimits (`lem:chain-diagram-colimit`), and `lem:colimit-unique` relates
them. -/
theorem ChainFrom.CoconeAt.IsColimit.exists_iso_leg {C : Category.{u}} {X : C.Obj}
    {c : ChainFrom C X} {Z Z' : C.Obj} {d : c.CoconeAt Z} {d' : c.CoconeAt Z'}
    (hd : d.IsColimit) (hd' : d'.IsColimit) :
    ∃ e : Iso (C := C) Z Z', ∀ n : Nat, C.comp e.hom (d.leg n) = d'.leg n :=
  HomotopyHypothesis.CategoryTheory.IsColimit.exists_iso_leg
    ((ChainFrom.CoconeAt.isColimit_iff_toCocone d).mp hd)
    ((ChainFrom.CoconeAt.isColimit_iff_toCocone d').mp hd')

/-- **A colimit of a chain pushed along an isomorphism is a colimit** (blueprint
`lem:chain-colimit-push`): for a colimit `d` with vertex `Z` and an isomorphism `e : Z ≅ W`, the
push of `d` along `e`, with legs `e ∘ d_n`, is a colimit. Proof: under the diagram of the chain,
the pushed cocone is the push of the cocone of `d`, a colimit by `lem:colimit-push`; both
directions of `lem:chain-diagram-colimit` translate. -/
theorem ChainFrom.CoconeAt.IsColimit.push {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z W : C.Obj} {d : c.CoconeAt Z} (hd : d.IsColimit) (e : Iso (C := C) Z W) :
    (d.push e.hom).IsColimit :=
  (ChainFrom.CoconeAt.isColimit_iff_toCocone (d.push e.hom)).mpr
    (HomotopyHypothesis.CategoryTheory.IsColimit.push
      ((ChainFrom.CoconeAt.isColimit_iff_toCocone d).mp hd) e)

/-- **A colimit cocone pushed along an isomorphism** (blueprint
`lem:chain-colimit-unbundled-push`): if the legs `λ_i : X_i → B` are a colimit cocone of the chain
with stages `X_i` and steps `x_i` and `e : B ≅ B'` is an isomorphism, then the legs `e ∘ λ_i` are a
colimit cocone. Proof: the pushed legs satisfy the cocone equations, and under the diagram of the
chain their cocone is the push along `e` of the cocone of the `λ_i`, a colimit by
`lem:colimit-push`; both directions of `lem:chain-steps-diagram-colimit` translate. -/
theorem IsChainColimit.push {C : Category.{u}} {obj : Nat → C.Obj}
    {step : (i : Nat) → C.Hom (obj i) (obj (i + 1))} {B : C.Obj}
    {ℓ : (i : Nat) → C.Hom (obj i) B} {B' : C.Obj} (h : IsChainColimit obj step ℓ)
    (e : Iso (C := C) B B') : IsChainColimit obj step (fun i => C.comp e.hom (ℓ i)) := by
  have hleg : ∀ i : Nat, C.comp (C.comp e.hom (ℓ (i + 1))) (step i) = C.comp e.hom (ℓ i) :=
    fun i => Eq.trans (C.assoc _ _ _) (congrArg (fun t => C.comp e.hom t) (h.leg_step i))
  exact (isChainColimit_iff_isColimit_chainDiagram hleg).mpr
    (HomotopyHypothesis.CategoryTheory.IsColimit.push
      ((isChainColimit_iff_isColimit_chainDiagram h.leg_step).mp h) e)

end HomotopyHypothesis.CategoryTheory
