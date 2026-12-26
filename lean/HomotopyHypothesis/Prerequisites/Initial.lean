import HomotopyHypothesis.Prerequisites.Iso

/-!
# Initial and terminal objects

This file formalizes the section "Initial and terminal objects" (`sec:initial`) of the Prerequisites chapter:
initial objects (blueprint `def:initial-object`), their uniqueness up to isomorphism
(`lem:initial-unique`), and their invariance under isomorphism (`lem:initial-of-iso`).

An object `X` of a category `C` is initial (`IsInitial C X`) when every object `Y` of `C`
receives exactly one morphism `X → Y`. Two initial objects are isomorphic
(`IsInitial.nonempty_iso`), and an object isomorphic to an initial object is initial
(`IsInitial.of_iso`). The dual notion is written out by hand: `X` is terminal (`IsTerminal C X`,
`def:terminal-object`) when every object `Y` has exactly one morphism `Y → X`. In the
chapter "Globular extensions" the globular completions are characterized as the initial objects
of the category of globular extensions up to two-cells (`prop:completion-initial`,
`Globular/ClassIso.lean`).

## Background

Recall from `Prerequisites/Iso.lean` that an isomorphism `e : X ≅ Y` (`Iso (C := C) X Y`,
`def:iso`) is a pair of morphisms `e.hom : X → Y` and `e.inv : Y → X` with
`e.inv ∘ e.hom = id_X` (`inv_hom`) and `e.hom ∘ e.inv = id_Y` (`hom_inv`); `e⁻¹` stands for
`e.inv`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Initial object** (blueprint `def:initial-object`): an object `X` of a category `C` such that
every object `Y` of `C` receives exactly one morphism `X → Y`, written as: for every `Y` there is a
morphism `f : X → Y` to which every morphism `g : X → Y` is equal. -/
def IsInitial (C : Category.{u}) (X : C.Obj) : Prop :=
  ∀ Y : C.Obj, ∃ f : C.Hom X Y, ∀ g : C.Hom X Y, g = f

/-- **Terminal object** (blueprint `def:terminal-object`): an object `X` of a category `C` such
that every object `Y` of `C` has exactly one morphism `Y → X`, written as: for every `Y` there is a
morphism `f : Y → X` to which every morphism `g : Y → X` is equal. It is the dual of
`IsInitial`, written by hand. -/
def IsTerminal (C : Category.{u}) (X : C.Obj) : Prop :=
  ∀ Y : C.Obj, ∃ f : C.Hom Y X, ∀ g : C.Hom Y X, g = f

/-- **Initial objects are unique up to isomorphism** (blueprint `lem:initial-unique`): if `X` and
`Y` are initial objects of a category `C`, then `X ≅ Y`. Proof: the morphisms `f : X → Y` and
`g : Y → X` are inverse to each other, since `g ∘ f` and `id_X` are both the only morphism
`X → X`, and `f ∘ g` and `id_Y` both the only morphism `Y → Y`. -/
theorem IsInitial.nonempty_iso {C : Category.{u}} {X Y : C.Obj} (hX : IsInitial C X)
    (hY : IsInitial C Y) : Nonempty (Iso (C := C) X Y) :=
  Exists.elim (hX Y) (fun f _ => Exists.elim (hY X) (fun g _ =>
    ⟨{ hom := f
       inv := g
       inv_hom := Exists.elim (hX X) (fun _ he => Eq.trans (he _) (he _).symm)
       hom_inv := Exists.elim (hY Y) (fun _ he => Eq.trans (he _) (he _).symm) }⟩))

/-- **An object isomorphic to an initial object is initial** (blueprint `lem:initial-of-iso`): if
`X` is an initial object of a category `C` and `e : X ≅ Y` is an isomorphism, then `Y` is initial.
Proof: for an object `Z`, with `f : X → Z` the only morphism, `f ∘ e⁻¹ : Y → Z` is the only
morphism, since every `g : Y → Z` has `g ∘ e = f`, so `g = g ∘ e ∘ e⁻¹ = f ∘ e⁻¹`. -/
theorem IsInitial.of_iso {C : Category.{u}} {X Y : C.Obj} (hX : IsInitial C X)
    (e : Iso (C := C) X Y) : IsInitial C Y := by
  intro Z
  refine Exists.elim (hX Z) (fun f hf => ⟨C.comp f e.inv, fun g => ?_⟩)
  have h1 : C.comp g e.hom = f := hf _
  refine Eq.trans (C.comp_id g).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp g t) e.hom_inv.symm) ?_
  refine Eq.trans (C.assoc g e.hom e.inv).symm ?_
  exact congrArg (fun t => C.comp t e.inv) h1

end HomotopyHypothesis.CategoryTheory
