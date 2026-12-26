import HomotopyHypothesis.Prerequisites.Colimit

/-!
# Limits, completeness, pushouts and pullbacks

This file formalizes the section "Limits, pushouts and pullbacks" (`sec:squares`) of
the Prerequisites chapter. Each notion is given by its universal property in an arbitrary
category; the duals of cocones and colimits are written out by hand, since the library defines
no opposite categories.

* `Cone`, `IsLimit` (blueprint `def:cone`, `def:limit`): a cone over a functor `F : J → C` has a
  vertex and legs `π_j : P → F(j)` with `F(f) ∘ π_i = π_j` for `f : i → j`; it is a limit when
  every cone factors through it by exactly one morphism. `IsLimit.lift`, `IsLimit.lift_leg` and
  `IsLimit.hom_ext` extract the factorization and its uniqueness.
* `IsCocomplete`, `IsComplete` (blueprint `def:complete-cocomplete`): every functor from a small
  category has a colimit cocone, respectively a limit cone.
* `IsPushout`, `IsPullback` (blueprint `def:pushout`, `def:pullback`).

## Background

Recall from `Prerequisites/Colimit.lean` that a cocone `c : Cocone F` under `F : J → C` has a
vertex `c.pt` and legs `c.leg j : F(j) → c.pt` with `c.leg j ∘ F(f) = c.leg i` for `f : i → j`
(`def:cocone`), and that `IsColimit c` (`def:colimit`) says that every cocone `d` receives exactly
one morphism `m : c.pt → d.pt` with `m ∘ c.leg j = d.leg j`. A small category is a category at the
lowest level (`SmallCategory`, `def:small-category`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v

/-- **Cone** over a functor `F : J → C` (blueprint `def:cone`): a vertex `pt` and a leg
`π_j : pt → F(j)` for every object `j` of `J`, with `F(f) ∘ π_i = π_j` for every morphism
`f : i → j` of `J`. It is the dual of a cocone, written by hand. -/
structure Cone {J : Category.{v}} {C : Category.{u}} (F : Functor J C) where
  pt : C.Obj
  leg : (X : J.Obj) → C.Hom pt (F.obj X)
  comp_leg : ∀ {X Y : J.Obj} (f : J.Hom X Y), C.comp (F.map f) (leg X) = leg Y

/-- **Limit** (blueprint `def:limit`): the cone `c` over `F` is a limit if for every cone `d`
over `F` there is exactly one morphism `m` from the vertex of `d` to that of `c` with
`c_X ∘ m = d_X` for every object `X`. -/
def IsLimit {J : Category.{v}} {C : Category.{u}} {F : Functor J C} (c : Cone F) : Prop :=
  ∀ d : Cone F, ∃ m : C.Hom d.pt c.pt,
    (∀ X : J.Obj, C.comp (c.leg X) m = d.leg X) ∧
      ∀ m' : C.Hom d.pt c.pt, (∀ X : J.Obj, C.comp (c.leg X) m' = d.leg X) → m' = m

/-- The factorization of a cone `d` through a limit cone `c`, chosen from the existence part of
the universal property (`def:limit`; no blueprint node of its own). -/
noncomputable def IsLimit.lift {J : Category.{v}} {C : Category.{u}} {F : Functor J C}
    {c : Cone F} (hc : IsLimit c) (d : Cone F) : C.Hom d.pt c.pt :=
  (hc d).choose

/-- The factorization through a limit cone is compatible with the legs: `c_X ∘ lift(d) = d_X`
(`def:limit`; no blueprint node of its own). -/
theorem IsLimit.lift_leg {J : Category.{v}} {C : Category.{u}} {F : Functor J C}
    {c : Cone F} (hc : IsLimit c) (d : Cone F) (X : J.Obj) :
    C.comp (c.leg X) (hc.lift d) = d.leg X :=
  (hc d).choose_spec.left X

/-- Morphisms into the vertex of a limit cone are determined by their composites with the legs:
if `c_X ∘ m = c_X ∘ m'` for every object `X`, then `m = m'`. Both are the factorization of the
cone with legs `c_X ∘ m` (`def:limit`; no blueprint node of its own). -/
theorem IsLimit.hom_ext {J : Category.{v}} {C : Category.{u}} {F : Functor J C} {c : Cone F}
    (hc : IsLimit c) {Z : C.Obj} (m m' : C.Hom Z c.pt)
    (h : ∀ X : J.Obj, C.comp (c.leg X) m = C.comp (c.leg X) m') : m = m' :=
  Exists.elim
    (hc { pt := Z
          leg := fun X => C.comp (c.leg X) m
          comp_leg := fun f => Eq.trans (C.assoc (F.map f) (c.leg _) m).symm
            (congrArg (fun t => C.comp t m) (c.comp_leg f)) })
    fun _ hu => Eq.trans (hu.right m (fun _ => rfl)) (hu.right m' (fun X => (h X).symm)).symm

/-- **Cocomplete category** (blueprint `def:complete-cocomplete`, first half): every functor from
a small category to `C` has a colimit cocone. -/
def IsCocomplete (C : Category.{u}) : Prop :=
  ∀ (K : SmallCategory) (F : Functor K C), ∃ c : Cocone F, IsColimit c

/-- **Complete category** (blueprint `def:complete-cocomplete`, second half): every functor from a
small category to `C` has a limit cone. -/
def IsComplete (C : Category.{u}) : Prop :=
  ∀ (K : SmallCategory) (F : Functor K C), ∃ c : Cone F, IsLimit c

/-- **Pushout** (blueprint `def:pushout`): for morphisms `f : A → B` and `g : A → D`, an object `P`
with morphisms `i : B → P` and `j : D → P` is a pushout of `f` and `g` if `i ∘ f = j ∘ g` and for
every object `Z` and all morphisms `u : B → Z`, `w : D → Z` with `u ∘ f = w ∘ g` there is exactly
one morphism `m : P → Z` with `m ∘ i = u` and `m ∘ j = w`. -/
def IsPushout {C : Category.{u}} {A B D P : C.Obj} (f : C.Hom A B) (g : C.Hom A D)
    (i : C.Hom B P) (j : C.Hom D P) : Prop :=
  C.comp i f = C.comp j g ∧
    ∀ (Z : C.Obj) (u : C.Hom B Z) (w : C.Hom D Z), C.comp u f = C.comp w g →
      ∃ m : C.Hom P Z, (C.comp m i = u ∧ C.comp m j = w) ∧
        ∀ m' : C.Hom P Z, C.comp m' i = u → C.comp m' j = w → m' = m

/-- **Pullback** (blueprint `def:pullback`): for morphisms `p : B → Y` and `f : D → Y`, an object
`P` with morphisms `f' : P → B` and `p' : P → D` is a pullback of `p` and `f` if `p ∘ f' = f ∘ p'`
and for every object `Z` and all morphisms `a : Z → B`, `b : Z → D` with `p ∘ a = f ∘ b` there is
exactly one morphism `m : Z → P` with `f' ∘ m = a` and `p' ∘ m = b`. -/
def IsPullback {C : Category.{u}} {B D Y P : C.Obj} (p : C.Hom B Y) (f : C.Hom D Y)
    (f' : C.Hom P B) (p' : C.Hom P D) : Prop :=
  C.comp p f' = C.comp f p' ∧
    ∀ (Z : C.Obj) (a : C.Hom Z B) (b : C.Hom Z D), C.comp p a = C.comp f b →
      ∃ m : C.Hom Z P, (C.comp f' m = a ∧ C.comp p' m = b) ∧
        ∀ m' : C.Hom Z P, C.comp f' m' = a → C.comp p' m' = b → m' = m

end HomotopyHypothesis.CategoryTheory
