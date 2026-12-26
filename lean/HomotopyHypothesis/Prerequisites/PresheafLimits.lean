import HomotopyHypothesis.Prerequisites.Presheaf
import HomotopyHypothesis.Prerequisites.Squares

/-!
# Limits of presheaves

This file formalizes the theorem `thm:presheaf-limits` of the section "Limits and colimits of
presheaves" (`sec:presheaf-colimits`) of the Prerequisites chapter: the category of presheaves on
a small category is complete, and every limit cone of a diagram of presheaves is computed
objectwise. At an object `b`, the vertex of the constructed limit (`presheafLimit F`) is the set of
families `(x_k)_k` with `x_k ∈ F(k)(b)` and `F(φ)_b(x_k) = x_{k'}` for every morphism
`φ : k → k'`, restriction acts entry by entry, and the legs are the projections
(`presheafLimitCone F`); a cone factors through it by the family of the images under its legs. For
an arbitrary limit cone `c` (`IsLimit.presheaf_exists_unique`), every such family at `b` is the
family of the images under the legs of exactly one element of the vertex at `b`. The construction
is used only in the proofs of this file.

## Background

Recall from `Prerequisites/Squares.lean` that a cone `c : Cone F` over `F : K → C` has a vertex
`c.pt` and legs `c.leg k : c.pt → F(k)` with `F(φ) ∘ c.leg k = c.leg k'` for `φ : k → k'`
(`comp_leg`, `def:cone`), that `IsLimit c` (`def:limit`) says that every cone factors through `c`
by exactly one morphism, with the factorization `IsLimit.lift`, and that a category is complete
(`IsComplete`, `def:complete-cocomplete`) when every functor from a small category into it has a
limit cone.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

variable {C K : SmallCategory} (F : Functor K (presheafCat C))

/-- The presheaf of compatible families of a diagram of presheaves (used in the proof of
`thm:presheaf-limits`; no blueprint node of its own): at `b`, the families `(x_k)_k` with
`x_k ∈ F(k)(b)` and `F(φ)_b(x_k) = x_{k'}` for every morphism `φ : k → k'` of `K`; restriction
acts entry by entry, and preserves the condition by the naturality of the `F(φ)`. -/
def presheafLimit : Presheaf C where
  obj b := {x : (k : K.Obj) → (F.obj k).obj b //
    ∀ {k k' : K.Obj} (φ : K.Hom k k'), (F.map φ).app b (x k) = x k'}
  restrict f x := ⟨fun k => (F.obj k).restrict f (x.val k), fun φ =>
    Eq.trans ((F.map φ).naturality f _) (congrArg ((F.obj _).restrict f) (x.property φ))⟩
  restrict_id a x := Subtype.ext (funext fun k => (F.obj k).restrict_id a (x.val k))
  restrict_comp g f x := Subtype.ext (funext fun k => (F.obj k).restrict_comp g f (x.val k))

/-- The cone of projections over a diagram of presheaves, with vertex `presheafLimit F` (used in
the proof of `thm:presheaf-limits`; no blueprint node of its own). -/
def presheafLimitCone : Cone F where
  pt := presheafLimit F
  leg k := { app := fun _ x => x.val k, naturality := fun _ _ => rfl }
  comp_leg φ := PresheafHom.ext (fun _ x => x.property φ)

/-- The cone of projections is a limit cone (used in the proof of `thm:presheaf-limits`; no
blueprint node of its own): a cone `d` factors through it by `y ↦ (d_k(y))_k`, and only so, since
the entries of the factorization are its composites with the projections. -/
theorem presheafLimitCone_isLimit : IsLimit (presheafLimitCone F) := by
  intro d
  refine ⟨{ app := fun b y => ⟨fun k => (d.leg k).app b y, fun φ =>
              congrArg (fun t : PresheafHom d.pt (F.obj _) => t.app b y) (d.comp_leg φ)⟩
            naturality := fun f y => Subtype.ext (funext fun k => (d.leg k).naturality f y) },
    fun _ => rfl, fun m hm => ?_⟩
  exact PresheafHom.ext (fun b y => Subtype.ext (funext fun k =>
    congrArg (fun t : PresheafHom d.pt (F.obj k) => t.app b y) (hm k)))

/-- **Limits of presheaves** (blueprint `thm:presheaf-limits`, part (1)): the category of
presheaves on a small category is complete. -/
theorem isComplete_presheafCat (C : SmallCategory) : IsComplete (presheafCat C) :=
  fun _ F => ⟨presheafLimitCone F, presheafLimitCone_isLimit F⟩

variable {F}

/-- **Limits of presheaves are computed objectwise** (blueprint `thm:presheaf-limits`, part (2)):
for a limit cone `c` over a diagram `F : K → Psh(C)`, an object `b` and a family `(x_k)_k` with
`x_k ∈ F(k)(b)` and `F(φ)_b(x_k) = x_{k'}` for every morphism `φ : k → k'` of `K`, there is exactly
one element `y` of the vertex at `b` with `c_k(y) = x_k` for every `k`. Proof: compare `c` with the
cone of projections through the factorizations `m` and `n` of each through the other; `m ∘ n` is
the identity, `y` is the image under `m` of the family, and an element `y'` with the images `x_k`
has `n(y') = x`, so `y' = m(n(y')) = y`. -/
theorem IsLimit.presheaf_exists_unique {c : Cone F} (hc : IsLimit c) (b : C.Obj)
    (x : (k : K.Obj) → (F.obj k).obj b)
    (hx : ∀ {k k' : K.Obj} (φ : K.Hom k k'), (F.map φ).app b (x k) = x k') :
    ∃ y : c.pt.obj b, (∀ k : K.Obj, (c.leg k).app b y = x k) ∧
      ∀ y' : c.pt.obj b, (∀ k : K.Obj, (c.leg k).app b y' = x k) → y' = y := by
  let m : PresheafHom (presheafLimit F) c.pt := hc.lift (presheafLimitCone F)
  let n : PresheafHom c.pt (presheafLimit F) := (presheafLimitCone_isLimit F).lift c
  have hm : ∀ k : K.Obj, PresheafHom.comp (c.leg k) m = (presheafLimitCone F).leg k :=
    hc.lift_leg (presheafLimitCone F)
  have hn : ∀ k : K.Obj, PresheafHom.comp ((presheafLimitCone F).leg k) n = c.leg k :=
    (presheafLimitCone_isLimit F).lift_leg c
  have hmn : PresheafHom.comp m n = PresheafHom.id c.pt := by
    refine hc.hom_ext (PresheafHom.comp m n) (PresheafHom.id c.pt) (fun k => ?_)
    exact Eq.trans (congrArg (fun t => PresheafHom.comp t n) (hm k)) (hn k)
  refine ⟨m.app b ⟨x, hx⟩, fun k => PresheafHom.congr_app (hm k) b ⟨x, hx⟩, fun y' hy' => ?_⟩
  have hny : n.app b y' = ⟨x, hx⟩ :=
    Subtype.ext (funext fun k => Eq.trans (PresheafHom.congr_app (hn k) b y') (hy' k))
  exact Eq.trans (PresheafHom.congr_app hmn b y').symm (congrArg (m.app b) hny)

end HomotopyHypothesis.CategoryTheory
