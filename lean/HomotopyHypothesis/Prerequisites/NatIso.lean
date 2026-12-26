import HomotopyHypothesis.Prerequisites.Iso

/-!
# Natural isomorphisms and whiskering

This file formalizes the natural isomorphisms of the section "Isomorphisms" of the Prerequisites
chapter: the notion itself (blueprint `def:nat-iso`, `NatIso`), the identity, inverse and composite
(`def:nat-iso-ops`, `NatIso.refl`, `NatIso.symm`, `NatIso.trans`), the fact that a natural
isomorphism is determined by the forward morphisms of its components (`lem:nat-iso-ext`,
`NatIso.ext`), and whiskering by a functor (`def:whiskering`).

Whiskering follows the conventions of the blueprint: for `α : F ≅ G`, the natural isomorphism
`α.whiskerRight K : F ∘ K ≅ G ∘ K` precomposes with a functor `K`, and
`NatIso.whiskerLeft K α : K ∘ F ≅ K ∘ G` postcomposes with `K`. The composite functor `F ∘ K` is
`Functor.comp F K`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v w

/-- **Natural isomorphism** (blueprint `def:nat-iso`). A natural isomorphism `α : F ≅ G` between
functors `F G : C → D` is an isomorphism `α_X : F(X) ≅ G(X)` of `D` for every object `X` of `C`
(`app X`), such that the forward morphisms are natural: `α_Y ∘ F(f) = G(f) ∘ α_X` for every morphism
`f : X → Y` of `C`. Naturality of the inverse morphisms is not part of the data; it follows, as the
naturality of `NatIso.symm`. -/
structure NatIso {C : Category.{u}} {D : Category.{v}} (F G : Functor C D) where
  app : (X : C.Obj) → Iso (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- **Natural isomorphisms are determined by their forward morphisms** (blueprint
`lem:nat-iso-ext`). Two natural isomorphisms `α β : F ≅ G` such that `α_X` and `β_X` have the same
forward morphism for every object `X` are equal. -/
theorem NatIso.ext {C : Category.{u}} {D : Category.{v}} {F G : Functor C D}
    {α β : NatIso F G} (h : ∀ X : C.Obj, (α.app X).hom = (β.app X).hom) : α = β := by
  cases α with
  | mk app nat =>
    cases β with
    | mk app' nat' =>
      have happ : app = app' := funext (fun X => Iso.ext (h X))
      cases happ
      rfl

/-- The **identity natural isomorphism** `id_F : F ≅ F` (blueprint `def:nat-iso-ops`), with the
identity isomorphisms `id_{F(X)}` as components. -/
def NatIso.refl {C : Category.{u}} {D : Category.{v}} (F : Functor C D) :
    NatIso F F where
  app X := Iso.refl (F.obj X)
  naturality _ := Eq.trans (D.id_comp _) (D.comp_id _).symm

/-- The **inverse** `α⁻¹ : G ≅ F` of a natural isomorphism `α : F ≅ G` (blueprint
`def:nat-iso-ops`), with the inverse isomorphisms `(α_X)⁻¹` as components. Its naturality is
`F(f) ∘ α_X⁻¹ = α_Y⁻¹ ∘ G(f)`, obtained from that of `α` by composing with `α_Y⁻¹` on the left and
`α_X⁻¹` on the right. -/
def NatIso.symm {C : Category.{u}} {D : Category.{v}} {F G : Functor C D} (α : NatIso F G) :
    NatIso G F where
  app X := (α.app X).symm
  naturality {X Y} f := by
    refine Eq.trans (congrArg (fun t => D.comp (α.app Y).inv t)
      (Eq.trans (D.comp_id (G.map f)).symm
        (congrArg (fun t => D.comp (G.map f) t) (α.app X).hom_inv.symm))) ?_
    refine Eq.trans (congrArg (fun t => D.comp (α.app Y).inv t)
      (D.assoc (G.map f) (α.app X).hom (α.app X).inv).symm) ?_
    refine Eq.trans (congrArg (fun t => D.comp (α.app Y).inv (D.comp t (α.app X).inv))
      (α.naturality f).symm) ?_
    refine Eq.trans (congrArg (fun t => D.comp (α.app Y).inv t)
      (D.assoc (α.app Y).hom (F.map f) (α.app X).inv)) ?_
    refine Eq.trans (D.assoc (α.app Y).inv (α.app Y).hom
      (D.comp (F.map f) (α.app X).inv)).symm ?_
    refine Eq.trans (congrArg (fun t => D.comp t (D.comp (F.map f) (α.app X).inv))
      (α.app Y).inv_hom) ?_
    exact D.id_comp (D.comp (F.map f) (α.app X).inv)

/-- The **composite** `β ∘ α : F ≅ H` of natural isomorphisms `α : F ≅ G` and `β : G ≅ H`
(blueprint `def:nat-iso-ops`), with the composite isomorphisms `β_X ∘ α_X` as components. -/
def NatIso.trans {C : Category.{u}} {D : Category.{v}} {F G H : Functor C D} (α : NatIso F G)
    (β : NatIso G H) : NatIso F H where
  app X := (α.app X).trans (β.app X)
  naturality {X Y} f :=
    Eq.trans (D.assoc (β.app Y).hom (α.app Y).hom (F.map f))
      (Eq.trans (congrArg (fun t => D.comp (β.app Y).hom t) (α.naturality f))
        (Eq.trans (D.assoc (β.app Y).hom (G.map f) (α.app X).hom).symm
          (Eq.trans (congrArg (fun t => D.comp t (α.app X).hom) (β.naturality f))
            (D.assoc (H.map f) (β.app X).hom (α.app X).hom))))

/-- **Whiskering on the right** (blueprint `def:whiskering`): for `α : F ≅ G` with
`F G : C → D` and a functor `K : C' → C`, the natural isomorphism `F ∘ K ≅ G ∘ K` with components
`α_{K(X)}`. -/
def NatIso.whiskerRight {C : Category.{u}} {C' : Category.{w}} {D : Category.{v}}
    {F G : Functor C D} (α : NatIso F G) (K : Functor C' C) :
    NatIso (Functor.comp F K) (Functor.comp G K) where
  app X := α.app (K.obj X)
  naturality f := α.naturality (K.map f)

/-- **Whiskering on the left** (blueprint `def:whiskering`): for a functor `K : D → E` and
`α : F ≅ G` with `F G : C → D`, the natural isomorphism `K ∘ F ≅ K ∘ G` with components the images
`K(α_X)` of the components of `α` (`Functor.mapIso`, `def:map-iso`). -/
def NatIso.whiskerLeft {C : Category.{u}} {D : Category.{v}} {E : Category.{w}}
    (K : Functor D E) {F G : Functor C D} (α : NatIso F G) :
    NatIso (Functor.comp K F) (Functor.comp K G) where
  app X := K.mapIso (α.app X)
  naturality f :=
    Eq.trans (K.map_comp (α.app _).hom (F.map f)).symm
      (Eq.trans (congrArg K.map (α.naturality f)) (K.map_comp (G.map f) (α.app _).hom))

end HomotopyHypothesis.CategoryTheory
