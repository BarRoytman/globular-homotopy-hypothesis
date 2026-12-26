import HomotopyHypothesis.Lifting.SmallObject

/-!
# Attachments in a cocomplete category

This file formalizes the lemma "Attachments in a cocomplete category"
(`lem:cocomplete-attachments`) of the section "The small object argument"
(`sec:lifting-small-object`) of the blueprint chapter "Lifting properties and the small object
argument" (`ch:lifting`): in a cocomplete category every family of morphisms has attachments
(`MorphismFamily.hasAttachments_of_isCocomplete`).

The formalization follows the blueprint proof. For attaching maps `g` with set `K`, the small
category `K` of the proof is `attachShape K`, with objects `∗` (`AttachShapeObj.base`), `p_k`
(`AttachShapeObj.src k`) and `q_k` (`AttachShapeObj.tgt k`) and morphisms the identities,
`p_k → ∗` (`AttachShapeHom.toBase k`) and `p_k → q_k` (`AttachShapeHom.toTgt k`); the functor `D`
is `g.diagram`. None of these four declarations has a blueprint node: they are the construction of
the proof, and no statement uses them.

## Background

Recall from `Prerequisites/Squares.lean` that a category is cocomplete (`IsCocomplete`,
`def:complete-cocomplete`) when every functor from a small category (a category at level `0`,
`SmallCategory`, `def:small-category`) into it has a colimit cocone (`Cocone`, `IsColimit`,
`def:cocone`, `def:colimit`). Recall from `Attachments.lean` that attaching maps `g` for a family
`A` on `X` (`A.AttachingMaps X`) are a set `g.Index` with members `g.label k` and morphisms
`g.map k : P_{λ_k} → X`, and from `SmallObject.lean` that `A.HasAttachments`
(`def:has-attachments` (1)) says that cells of `A` can be attached along any attaching maps, in the
sense of `A.IsCellAttachment` (`def:family-attachment`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- The objects of the small category of the proof of `lem:cocomplete-attachments`, for a set `K`:
`∗` (`base`), and `p_k` (`src k`) and `q_k` (`tgt k`) for `k ∈ K` (no blueprint node). -/
inductive AttachShapeObj (K : Type) : Type
  | base : AttachShapeObj K
  | src : K → AttachShapeObj K
  | tgt : K → AttachShapeObj K

/-- The morphisms of the small category of the proof of `lem:cocomplete-attachments`: the
identities, and for every `k ∈ K` one morphism `p_k → ∗` (`toBase k`) and one morphism `p_k → q_k`
(`toTgt k`) (no blueprint node). -/
inductive AttachShapeHom {K : Type} : AttachShapeObj K → AttachShapeObj K → Type
  | id (a : AttachShapeObj K) : AttachShapeHom a a
  | toBase (k : K) : AttachShapeHom (.src k) .base
  | toTgt (k : K) : AttachShapeHom (.src k) (.tgt k)

/-- The composite `g ∘ f` in the small category of the proof of `lem:cocomplete-attachments`: a
composite with an identity is the other morphism, and no two other morphisms are composable (no
blueprint node). -/
def AttachShapeHom.comp {K : Type} : {a b c : AttachShapeObj K} →
    AttachShapeHom b c → AttachShapeHom a b → AttachShapeHom a c
  | _, _, _, g, .id _ => g
  | _, _, _, .id _, .toBase k => .toBase k
  | _, _, _, .id _, .toTgt k => .toTgt k

/-- The small category `K` of the proof of `lem:cocomplete-attachments`, for a set `K` of attaching
maps (no blueprint node). The laws are checked by cases on the morphisms. -/
def attachShape (K : Type) : SmallCategory where
  Obj := AttachShapeObj K
  Hom := AttachShapeHom
  id := AttachShapeHom.id
  comp := AttachShapeHom.comp
  id_comp := by
    intro a b f
    cases f <;> rfl
  comp_id := by
    intro a b f
    rfl
  assoc := by
    intro w x y z h g f
    cases f <;> cases g <;> cases h <;> rfl

variable {C : Category.{u}}

/-- The functor `D` of the proof of `lem:cocomplete-attachments`, for attaching maps `g` for a
family `A` on `X`: `D(∗) = X`, `D(p_k) = P_{λ_k}`, `D(q_k) = Q_{λ_k}`, with `D(p_k → ∗) = g_k` and
`D(p_k → q_k) = A_{λ_k}` (no blueprint node). -/
def MorphismFamily.AttachingMaps.diagram {A : MorphismFamily C} {X : C.Obj}
    (g : A.AttachingMaps X) : Functor (attachShape g.Index) C where
  obj
    | .base => X
    | .src k => A.src (g.label k)
    | .tgt k => A.tgt (g.label k)
  map
    | .id _ => C.id _
    | .toBase k => g.map k
    | .toTgt k => A.map (g.label k)
  map_id _ := rfl
  map_comp := by
    intro a b c g' f
    cases f with
    | id _ => exact (C.comp_id _).symm
    | toBase k =>
      cases g' with
      | id _ => exact (C.id_comp _).symm
    | toTgt k =>
      cases g' with
      | id _ => exact (C.id_comp _).symm

/-- **Attachments in a cocomplete category** (blueprint `lem:cocomplete-attachments`): if the
category `C` is cocomplete (`hC`), every family `A` of morphisms of `C` has attachments. The
attachment along attaching maps `g` on `X` is a colimit cocone `γ` of `g.diagram`, with `i = γ_∗`
and characteristic maps `c_k = γ_{q_k}`. -/
theorem MorphismFamily.hasAttachments_of_isCocomplete (A : MorphismFamily C)
    (hC : IsCocomplete C) : A.HasAttachments := by
  intro X g
  obtain ⟨c, hc⟩ := hC (attachShape g.Index) g.diagram
  refine ⟨c.pt, c.leg .base, fun k => c.leg (.tgt k), ⟨fun k => ?_, ?_⟩⟩
  · -- Condition (1): the cocone conditions at `p_k → q_k` and `p_k → ∗`.
    exact Eq.trans (c.leg_comp (AttachShapeHom.toTgt k))
      (c.leg_comp (AttachShapeHom.toBase k)).symm
  · -- Condition (2): the cocone `δ` with legs `φ`, `φ ∘ g_k` and `ψ_k`.
    intro Z φ ψ hψ
    let d : Cocone g.diagram :=
      { pt := Z
        leg := fun a => match a with
          | .base => φ
          | .src k => C.comp φ (g.map k)
          | .tgt k => ψ k
        leg_comp := by
          intro a b f
          cases f with
          | id _ => exact C.comp_id _
          | toBase k => rfl
          | toTgt k => exact hψ k }
    obtain ⟨m, hm, huniq⟩ := hc d
    refine ⟨m, ⟨hm .base, fun k => hm (.tgt k)⟩, fun χ hχ => huniq χ ?_⟩
    -- A morphism with `χ ∘ i = φ` and `χ ∘ c_k = ψ_k` is compatible with every leg, since
    -- `χ ∘ γ_{p_k} = χ ∘ i ∘ g_k`.
    intro a
    cases a with
    | base => exact hχ.left
    | src k =>
      show C.comp χ (c.leg (.src k)) = C.comp φ (g.map k)
      refine Eq.trans (congrArg (C.comp χ) (c.leg_comp (AttachShapeHom.toBase k)).symm) ?_
      refine Eq.trans (C.assoc χ _ _).symm ?_
      exact congrArg (fun t => C.comp t (g.map k)) hχ.left
    | tgt k => exact hχ.right k

end HomotopyHypothesis.CategoryTheory
