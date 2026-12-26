/-!
# Categories, functors and natural transformations

This file formalizes the section "Categories, functors and natural transformations"
(`sec:categories`) of the Prerequisites chapter: categories (blueprint `def:category`,
`Category`), small and large categories (`def:small-category`), functors with the identity functor
and composites (`def:functor`), equality of functors (`lem:functor-ext`, first version,
`Functor.ext`), natural transformations with identities and vertical composites
(`def:nat-trans`), and the fact that a natural transformation is determined by its components
(`lem:nat-trans-ext`, `NatTrans.ext`).

The library defines no opposite category and no opposite functor: a dual notion is written out by
hand, and presheaves are defined directly as contravariant functors (`Prerequisites/Presheaf.lean`,
`rem:presheaf`). Graphs, paths and free categories are in `Prerequisites/Free.lean`.

Sizes (`rem:universes`): the objects of a category `Category.{u}` form a type in the universe
`Type u`, and every hom-set is a type in `Type`, that is, a set. A small category is a
`Category.{0}`, a large one a `Category.{1}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v w

/-- **Category** (blueprint `def:category`): a category at level `u`, with objects in `Type u` and
hom-sets in `Type`. `comp g f` is the composite `g ∘ f`, `g` after `f`. -/
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- **Small category** (blueprint `def:small-category`): a category whose objects form a set, that
is, a category at level `0`. -/
abbrev SmallCategory := Category.{0}

/-- **Large category** (blueprint `def:small-category`): a category whose objects form a
collection of level `1`. -/
abbrev LargeCategory := Category.{1}

/-- **Functor** (blueprint `def:functor`): a map `X ↦ F(X)` on objects and maps
`Hom_C(X, Y) → Hom_D(F(X), F(Y))` on morphisms, preserving identities and composites. -/
structure Functor (C : Category.{u}) (D : Category.{v}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ (X : C.Obj), map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- **The identity functor** `id_C` (blueprint `def:functor`). -/
def Functor.id (C : Category.{u}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity functor of `C` sends an object `X` to `X`, by definition (`def:functor`; no
blueprint node of its own). -/
theorem Functor.id_obj (C : Category.{u}) (X : C.Obj) : (Functor.id C).obj X = X := rfl

/-- The identity functor of `C` sends a morphism `f` to `f`, by definition (`def:functor`; no
blueprint node of its own). -/
theorem Functor.id_map (C : Category.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    (Functor.id C).map f = f := rfl

/-- **The composite functor** `G ∘ F`, `G` after `F` (blueprint `def:functor`). -/
def Functor.comp {C : Category.{u}} {D : Category.{v}} {E : Category.{w}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := Eq.trans (congrArg (fun t => G.map t) (F.map_id X)) (G.map_id (F.obj X))
  map_comp g f :=
    Eq.trans (congrArg (fun t => G.map t) (F.map_comp g f)) (G.map_comp (F.map g) (F.map f))

/-- The composite functor `G ∘ F` sends an object `X` to `G(F(X))`, by definition (`def:functor`;
no blueprint node of its own). -/
theorem Functor.comp_obj {C : Category.{u}} {D : Category.{v}} {E : Category.{w}}
    (G : Functor D E) (F : Functor C D) (X : C.Obj) : (G.comp F).obj X = G.obj (F.obj X) := rfl

/-- The composite functor `G ∘ F` sends a morphism `f` to `G(F(f))`, by definition
(`def:functor`; no blueprint node of its own). -/
theorem Functor.comp_map {C : Category.{u}} {D : Category.{v}} {E : Category.{w}}
    (G : Functor D E) (F : Functor C D) {X Y : C.Obj} (f : C.Hom X Y) :
    (G.comp F).map f = G.map (F.map f) := rfl

/-- **Equality of functors**, first version (blueprint `lem:functor-ext`, `rem:functor-ext`): two
functors `F, G : C → D` whose maps on objects are equal, and whose maps on morphisms agree up to
heterogeneous equality, that is, `F(f)` and `G(f)` are equal as members of the sets
`Hom_D(F(X), F(Y))` and `Hom_D(G(X), G(Y))`, which are equal only through the first hypothesis,
are equal. The second version, with transport morphisms, is `Functor.ext_eqToHom`
(`Prerequisites/Iso.lean`). -/
theorem Functor.ext {C : Category.{u}} {D : Category.{v}} :
    ∀ (F G : Functor C D), F.obj = G.obj →
      (∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (F.map f) (G.map f)) → F = G := by
  intro F G ho hm
  cases F with
  | mk o m hi hc =>
    cases G with
    | mk o2 m2 hi2 hc2 =>
      have h : o = o2 := ho
      subst h
      have hmm : @m = @m2 :=
        funext fun _ => funext fun _ => funext fun f => eq_of_heq (hm f)
      subst hmm
      rfl

/-- Equal functors agree on objects: if `G = H`, then `G(X) = H(X)` for every object `X`. No
blueprint node of its own. -/
theorem Functor.obj_eq_of_eq {C : Category.{u}} {D : Category.{v}} {G H : Functor C D}
    (h : G = H) (X : C.Obj) : G.obj X = H.obj X :=
  congrFun (congrArg Functor.obj h) X

/-- **Natural transformation** (blueprint `def:nat-trans`): a component `α_X : F(X) → G(X)` for
every object `X`, with `α_Y ∘ F(f) = G(f) ∘ α_X` for every morphism `f : X → Y`. -/
structure NatTrans {C : Category.{u}} {D : Category.{v}} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

/-- **Natural transformations are determined by their components** (blueprint
`lem:nat-trans-ext`): if `α_X = β_X` for every object `X`, then `α = β`. -/
theorem NatTrans.ext {C : Category.{u}} {D : Category.{v}} {F G : Functor C D}
    (α β : NatTrans F G) (h : α.app = β.app) : α = β := by
  revert h
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      intro h
      have h' : a = b := h
      subst h'
      rfl

/-- **The identity natural transformation** `id_F`, with components `id_{F(X)}` (blueprint
`def:nat-trans`). -/
def NatTrans.id {C : Category.{u}} {D : Category.{v}} (F : Functor C D) : NatTrans F F where
  app X := D.id (F.obj X)
  naturality f := Eq.trans (D.id_comp (F.map f)) (Eq.symm (D.comp_id (F.map f)))

/-- The component at `X` of the identity natural transformation of a functor `F` is the identity
of `F(X)`, by definition (`def:nat-trans`; no blueprint node of its own). -/
theorem NatTrans.id_app {C : Category.{u}} {D : Category.{v}} (F : Functor C D) (X : C.Obj) :
    (NatTrans.id F).app X = D.id (F.obj X) := rfl

/-- **The vertical composite** `β ∘ α` of natural transformations `α : F ⇒ G` and
`β : G ⇒ H`, `β` after `α`, with components `β_X ∘ α_X` (blueprint `def:nat-trans`). -/
def NatTrans.comp {C : Category.{u}} {D : Category.{v}} {F G H : Functor C D}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app X := D.comp (β.app X) (α.app X)
  naturality {X Y} f :=
    calc D.comp (D.comp (β.app Y) (α.app Y)) (F.map f)
        = D.comp (β.app Y) (D.comp (α.app Y) (F.map f)) := D.assoc _ _ _
      _ = D.comp (β.app Y) (D.comp (G.map f) (α.app X)) :=
            congrArg (fun t => D.comp (β.app Y) t) (α.naturality f)
      _ = D.comp (D.comp (β.app Y) (G.map f)) (α.app X) := (D.assoc _ _ _).symm
      _ = D.comp (D.comp (H.map f) (β.app X)) (α.app X) :=
            congrArg (fun t => D.comp t (α.app X)) (β.naturality f)
      _ = D.comp (H.map f) (D.comp (β.app X) (α.app X)) := D.assoc _ _ _

/-- The component at `X` of the vertical composite `β ∘ α` of natural transformations is
`β_X ∘ α_X`, by definition (`def:nat-trans`; no blueprint node of its own). -/
theorem NatTrans.comp_app {C : Category.{u}} {D : Category.{v}} {F G H : Functor C D}
    (β : NatTrans G H) (α : NatTrans F G) (X : C.Obj) :
    (NatTrans.comp β α).app X = D.comp (β.app X) (α.app X) := rfl

end HomotopyHypothesis.CategoryTheory
