import HomotopyHypothesis.Prerequisites.PresheafLimit
import HomotopyHypothesis.Prerequisites.Iso

/-!
# Categories of restriction functions

This file formalizes the first part of the section "Categories of restriction functions"
(`sec:end-category`) of the Prerequisites chapter: the category of restriction functions of a
presheaf (blueprint `def:end-category`), the presheaf as a functor into it and evaluation
(`def:end-functor`, `rem:end-eval`), and colimits in it (`lem:end-colimit`). The categories of
commuting squares of the same section are in `Prerequisites/EndSquare.lean`.

Let `X` be a presheaf on a small category `C`. The category `End(X)` of restriction functions of
`X` has the objects of `C`; a morphism `a → b` is a function `X(b) → X(a)`, and composition is
composition of functions (`endCat`). It is written directly, not as an opposite of a category of
sets, and its laws hold by definition (`rem:end-not-op`). The presheaf is a functor
`X̂ : C → End(X)`, the identity on objects with `f ↦ X(f)` (`endFunctor`), and evaluation `ev_X`,
the presheaf on `End(X)` with `ev_X(a) = X(a)` and `ev_X(u) = u` (`endEval`), restricts along `X̂`
to `X` itself, by definition.

If `X` sends a cocone `c` to a limit of sets, the image `X̂(c)` is a colimit in `End(X)`
(`endFunctor_isColimit`): the mediating function sends an element `x` at the vertex of another
cocone `d` to the amalgamation of the family of the legs of `d` at `x`. For a model `X`, read at
the colimits of table diagrams, this makes `End(X)` a globular extension
(`Restriction/EndExtension.lean`).

Transports. A transport morphism `eqToHom h` of `End(X)`, for an equation `h : a = b` of objects,
is restriction along the transport morphism of `C` (`endCat_eqToHom`). Restrictions of a presheaf
along transport morphisms of `C` are computed in `Prerequisites/Presheaf.lean`
(`Presheaf.restrict_eqToHom_symm`, `Presheaf.restrict_eqToHom_trans`,
`Presheaf.restrict_eqToHom_self`). On paper these transport morphisms are identities
(`rem:transport`, `rem:end-not-op`), and the lemmas have no node.

## Background

Recall from `Prerequisites/PresheafLimit.lean` that `X` sends a cocone `c` to a limit of sets
(`Presheaf.SendsToLimit`, `def:sends-to-limit`) when every family of elements over the diagram
that is compatible with the restrictions along its morphisms (`Presheaf.IsCompatible`) is the
family of restrictions along the legs of exactly one element at the vertex; that element is
`SendsToLimit.amalgam`, with `SendsToLimit.amalgam_leg` its defining equations, and
`SendsToLimit.ext` is the uniqueness half. Recall from `Prerequisites/Iso.lean` that `eqToHom h`
is the transport morphism of an equation `h` of objects (`def:transport`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe v

/-- **Category of restriction functions** `End(X)` of a presheaf `X` on a small category `C`
(blueprint `def:end-category`): its objects are those of `C`, a morphism `a → b` is a function
`X(b) → X(a)`, and composition is composition of functions. It is written directly, not as an
opposite category; the laws hold by definition. -/
def endCat {C : SmallCategory} (X : Presheaf C) : SmallCategory where
  Obj := C.Obj
  Hom a b := X.obj b → X.obj a
  id _ := fun x => x
  comp g f := fun x => f (g x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The morphisms `a → b` of `End(X)` are the functions `X(b) → X(a)`, by definition
(`def:end-category`; no blueprint node of its own). -/
theorem endCat_Hom {C : SmallCategory} (X : Presheaf C) (a b : C.Obj) :
    (endCat X).Hom a b = (X.obj b → X.obj a) := rfl

/-- The composite `g ∘ f` in `End(X)` of `f : a → b` and `g : b → c` sends `x ∈ X(c)` to
`f(g(x))`, by definition (`def:end-category`; no blueprint node of its own). -/
theorem endCat_comp_apply {C : SmallCategory} (X : Presheaf C) {a b c : C.Obj}
    (g : (endCat X).Hom b c) (f : (endCat X).Hom a b) (x : X.obj c) :
    (endCat X).comp g f x = f (g x) := rfl

/-- **The presheaf as a functor** `X̂ : C → End(X)` (blueprint `def:end-functor`): the identity on
objects, and `f ↦ X(f)`. Functoriality is that of the restrictions of `X`. -/
def endFunctor {C : SmallCategory} (X : Presheaf C) : Functor C (endCat X) where
  obj a := a
  map f := X.restrict f
  map_id a := funext (X.restrict_id a)
  map_comp g f := funext (X.restrict_comp g f)

/-- `X̂(f) = X(f)`, by definition (`def:end-functor`; no blueprint node of its own). -/
theorem endFunctor_map {C : SmallCategory} (X : Presheaf C) {a b : C.Obj} (f : C.Hom a b) :
    (endFunctor X).map f = X.restrict f := rfl

/-- **Evaluation** `ev_X` (blueprint `def:end-functor`): the presheaf on `End(X)` with
`ev_X(a) = X(a)` and `ev_X(u) = u` for a function `u : X(b) → X(a)`. Its restriction along `X̂` is
`X`, by definition: both have the sets `X(a)` and the restrictions `X(f)` (`rem:end-eval`). -/
def endEval {C : SmallCategory} (X : Presheaf C) : Presheaf (endCat X) where
  obj a := X.obj a
  restrict u x := u x
  restrict_id _ _ := rfl
  restrict_comp _ _ _ := rfl

/-- **A cocone sent to a limit becomes a colimit** (blueprint `lem:end-colimit`): if a presheaf `X`
on `C` sends a cocone `c` under a diagram `D : J → C` to a limit of sets, then the image `X̂(c)` is
a colimit of `X̂ ∘ D` in `End(X)`. Proof: for a cocone `d` in `End(X)` with vertex `z` and
`x ∈ X(z)`, the legs of `d` applied to `x` form a compatible family over `D`; the mediating
function sends `x` to its amalgamation, and it is unique because amalgamations are. -/
theorem endFunctor_isColimit {C : SmallCategory} (X : Presheaf C) {J : Category.{v}}
    {D : Functor J C} {c : Cocone D} (h : X.SendsToLimit c) :
    IsColimit (Cocone.map (endFunctor X) c) := by
  intro d
  have hcompat : ∀ x : X.obj d.pt, X.IsCompatible D (fun j => d.leg j x) := by
    intro x i j f
    exact congrFun (d.leg_comp f) x
  refine ⟨fun x => h.amalgam (fun j => d.leg j x) (hcompat x), ?_, ?_⟩
  · intro j
    exact funext (fun x => h.amalgam_leg (fun j => d.leg j x) (hcompat x) j)
  · intro m' hm'
    refine funext (fun x => ?_)
    refine h.ext _ _ (fun j => ?_)
    refine Eq.trans (congrFun (hm' j) x) ?_
    exact (h.amalgam_leg (fun j => d.leg j x) (hcompat x) j).symm

/-! ### Transports -/

/-- A transport morphism of `End(X)` along an equation `h : a = b` of objects is restriction along
the transport morphism `a → b` of `C`. Proof: after `h` is eliminated both sides are the identity
function. No blueprint node of its own (`rem:end-not-op`). -/
theorem endCat_eqToHom {C : SmallCategory} (X : Presheaf C) {a b : C.Obj} (h : a = b) :
    eqToHom (C := endCat X) h = X.restrict (eqToHom (C := C) h) := by
  cases h
  exact funext (fun x => (X.restrict_id a x).symm)

end HomotopyHypothesis.CategoryTheory
