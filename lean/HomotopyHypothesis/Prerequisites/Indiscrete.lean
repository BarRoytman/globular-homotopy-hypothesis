import HomotopyHypothesis.Prerequisites.Colimit

/-!
# Indiscrete categories

This file formalizes the section "Indiscrete categories" (`sec:indiscrete`) of the Prerequisites
chapter: the indiscrete category on a set (blueprint `def:indiscrete-category`), colimits in it
(`lem:indiscrete-colimit`), and functors into it (`lem:indiscrete-functor-ext`).

The indiscrete category on a set `A` has the elements of `A` as objects and exactly one morphism
between any two of them. Every hom-set is the one-point type `Unit`, so the identities, the
composites and all the category laws are forced and hold by definition. Two consequences are
used: every cocone in an indiscrete category is a colimit (`indiscreteCat_isColimit`), and a
functor into an indiscrete category is determined by its function on objects
(`indiscreteCat_functor_ext`).

They make the indiscrete globular extensions of `Globular/Indiscrete.lean` globular extensions,
and morphisms into them the same as functions on objects; the universal properties of the
Cellular chapter are tested against those extensions to show that relative cellular morphisms
are bijective on objects (`Cellular/Objects.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Indiscrete category** on a set `A` (blueprint `def:indiscrete-category`): its objects are
the elements of `A`, and between any two objects there is exactly one morphism. Every hom-set is
the one-point type `Unit`, so the identities and composites are the point and the category laws
hold by definition. -/
def indiscreteCat (A : Type) : SmallCategory where
  Obj := A
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **In an indiscrete category every cocone is a colimit** (blueprint `lem:indiscrete-colimit`):
for every set `A`, every small category `J`, every diagram `F : J → indiscreteCat A` and every
cocone `c` under `F`, each cocone `d` under `F` receives exactly one morphism from `c` compatible
with the legs. Proof: the morphism is the only morphism from the vertex of `c` to that of `d`; it
is compatible with the legs, and unique, because between any two objects there is only one
morphism. -/
theorem indiscreteCat_isColimit {A : Type} {J : SmallCategory}
    {F : Functor J (indiscreteCat A)} (c : Cocone F) : IsColimit c :=
  fun _ => ⟨(), fun _ => rfl, fun _ _ => rfl⟩

/-- **Functors into an indiscrete category** (blueprint `lem:indiscrete-functor-ext`): for every
set `A`, every small category `J` and functors `F, G : J → indiscreteCat A` with the same function
on objects, `F = G`. Proof: on morphisms they agree because every hom-set of the indiscrete
category has one element, so the equality of functors follows from `Functor.ext`
(`lem:functor-ext`). -/
theorem indiscreteCat_functor_ext {A : Type} {J : SmallCategory}
    (F G : Functor J (indiscreteCat A)) (h : F.obj = G.obj) : F = G :=
  Functor.ext F G h (fun _ => HEq.rfl)

end HomotopyHypothesis.CategoryTheory
