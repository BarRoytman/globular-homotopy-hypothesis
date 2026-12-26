import HomotopyHypothesis.Prerequisites.Indiscrete
import HomotopyHypothesis.Globular.Cell

/-!
# Indiscrete globular extensions

This file formalizes the section "Indiscrete extensions" (`sec:indiscrete-ext`) of the blueprint
chapter on globular sets: the indiscrete extension `Ind(A, g)` (`def:indiscrete-extension`), the
morphism into it given by a function on objects (`def:indiscrete-ext-hom`), the description of all
morphisms into it (`lem:indiscrete-ext-hom`), and its fillers (`lem:indiscrete-has-fillers`).

For a set `A` and a function `g : ℕ → A`, the indiscrete extension `Ind(A, g)` is the indiscrete
category on `A` (`def:indiscrete-category`), with the functor from the globes sending the `n`-globe
to `g(n)`. Every table diagram has a colimit there, the cocone with vertex `g(0)`, because every
cocone in an indiscrete category is a colimit (`lem:indiscrete-colimit`).

A morphism of globular extensions `E → Ind(A, g)` is the same as a function `f` from the objects of
`E` to `A` with `f(ι(D_n)) = g(n)` for every `n`. Such an `f` is the object function of exactly one
morphism (`toIndiscrete`, `indiscreteExt_hom_ext`), and every morphism arises so
(`eq_toIndiscrete`). Every parallel pair of `Ind(A, g)` has a filler (`indiscreteExt_hasFillers`).
Testing the universal property of a morphism of globular extensions against these extensions turns
it into a statement about functions on objects; the chapter on cellular morphisms uses this to show
that relative cellular morphisms are bijective on objects (`Cellular/Objects.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The functor from the globes of the indiscrete extension `Ind(A, g)` (blueprint
`def:indiscrete-extension`): for a set `A` and a function `g : ℕ → A`, the functor
`ι : 𝔾 → Ind(A)` into the indiscrete category on `A` that sends the `n`-globe to `g(n)` and every
morphism of globes to the unique morphism between the images of its source and its target. -/
def indiscreteIncl (A : Type) (g : Nat → A) : Functor Globe.category (indiscreteCat A) where
  obj := g
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- **Indiscrete extension** (blueprint `def:indiscrete-extension`): the globular extension
`Ind(A, g)` on a set `A`, with globes named by a function `g : ℕ → A`. Its category is the
indiscrete category on `A`, and its functor from the globes is `indiscreteIncl A g`. The diagram of
every table has a colimit, the cocone with vertex `g(0)` (`lem:indiscrete-colimit`). -/
def indiscreteExt (A : Type) (g : Nat → A) : GlobularExtension where
  cat := indiscreteCat A
  incl := indiscreteIncl A g
  table_colimit _ :=
    ⟨{ pt := g 0, leg := fun _ => (), leg_comp := fun _ => rfl }, indiscreteCat_isColimit _⟩

/-- **The morphism into an indiscrete extension given by a function** (blueprint
`def:indiscrete-ext-hom`): for a globular extension `E`, a set `A`, a function `g : ℕ → A` and a
function `f` from the objects of `E` to `A` with `f(ι(D_n)) = g(n)` for every `n` (the hypothesis
`hf`), the morphism of globular extensions `E → Ind(A, g)` that sends an object `Z` to `f(Z)` and
every morphism of `E` to the unique morphism of `Ind(A, g)` between the images of its source and
target. It commutes with the functors from the globes because both composites have the object
function `g` (`lem:indiscrete-functor-ext`), and it carries colimits of table diagrams to colimits
because every cocone in `Ind(A, g)` is a colimit (`lem:indiscrete-colimit`). -/
def toIndiscrete (E : GlobularExtension) {A : Type} {g : Nat → A} (f : E.cat.Obj → A)
    (hf : ∀ n : Nat, f (E.incl.obj n) = g n) : GlobularFunctor E (indiscreteExt A g) where
  functor :=
    { obj := f
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  globes := indiscreteCat_functor_ext _ _ (funext hf)
  preserves _ _ _ := indiscreteCat_isColimit _

/-- The object function of `toIndiscrete E f hf` is `f`. The equation holds by definition and has
no blueprint node of its own. -/
theorem toIndiscrete_obj (E : GlobularExtension) {A : Type} {g : Nat → A} (f : E.cat.Obj → A)
    (hf : ∀ n : Nat, f (E.incl.obj n) = g n) (a : E.cat.Obj) :
    (toIndiscrete E f hf).obj a = f a := rfl

/-- **Morphisms into an indiscrete extension are determined by their object functions** (blueprint
`lem:indiscrete-ext-hom` (1)): for a globular extension `E`, a set `A`, a function `g : ℕ → A` and
morphisms of globular extensions `U, V : E → Ind(A, g)` with `U(Z) = V(Z)` for every object `Z` of
`E`, `U = V`. The underlying functors are equal by `lem:indiscrete-functor-ext`. -/
theorem indiscreteExt_hom_ext {E : GlobularExtension} {A : Type} {g : Nat → A}
    (U V : GlobularFunctor E (indiscreteExt A g)) (h : ∀ a : E.cat.Obj, U.obj a = V.obj a) :
    U = V :=
  GlobularFunctor.ext (indiscreteCat_functor_ext _ _ (funext h))

/-- **Every morphism into an indiscrete extension is given by its object function** (blueprint
`lem:indiscrete-ext-hom` (2)): for a globular extension `E`, a set `A`, a function `g : ℕ → A` and a
morphism of globular extensions `U : E → Ind(A, g)`, `U = toIndiscrete E f hf` for the object
function `f` of `U`. The hypothesis `f(ι(D_n)) = g(n)` holds because `U` commutes with the functors
from the globes (`GlobularFunctor.obj_incl`). Together with `indiscreteExt_hom_ext`, the morphisms
`E → Ind(A, g)` correspond exactly to the functions `f` on objects with `f(ι(D_n)) = g(n)` for every
`n`. -/
theorem eq_toIndiscrete {E : GlobularExtension} {A : Type} {g : Nat → A}
    (U : GlobularFunctor E (indiscreteExt A g)) :
    U = toIndiscrete E U.functor.obj (fun n => U.obj_incl n) :=
  indiscreteExt_hom_ext _ _ (fun _ => rfl)

/-- **Indiscrete extensions have fillers** (blueprint `lem:indiscrete-has-fillers`): for every set
`A` and every function `g : ℕ → A`, `Ind(A, g)` has fillers (`def:has-fillers`). A filler of a
parallel pair of dimension `n` at an object `Z` is the unique morphism `ι(D_{n+1}) → Z`. Its source
and its target are morphisms `ι(D_n) → Z`, so they are the two cells of the pair. -/
theorem indiscreteExt_hasFillers (A : Type) (g : Nat → A) : HasFillers (indiscreteExt A g) :=
  fun _ => ⟨⟨(), ⟨rfl, rfl⟩⟩⟩

end HomotopyHypothesis.Globular
