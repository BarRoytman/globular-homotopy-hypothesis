import HomotopyHypothesis.Prerequisites.Category
import HomotopyHypothesis.Prerequisites.Iso

/-!
# Presheaves and the category of presheaves

This file formalizes the first part of the section "Presheaves and the Yoneda bijection" of the
Prerequisites chapter: presheaves on a small category (blueprint `def:presheaf`, `Presheaf`; on the
globe category, globular sets, `def:globular-set`), their morphisms with identities and composites
(`def:presheaf-hom`), the fact that a morphism is determined by its components
(`lem:presheaf-hom-ext`), the category of presheaves (`def:presheaf-category`, `presheafCat`), and
the empty presheaf, which is initial (`def:empty-presheaf`, `lem:empty-presheaf-initial`).

As in the blueprint (`rem:presheaf`), the library constructs neither opposite categories nor the
category of sets, so a presheaf is not a functor `Cᵒᵖ → Set`: the contravariance is written into
the definition. A presheaf `X` has a set `X.obj a` at every object `a` and a restriction map
`X.restrict f : X(b) → X(a)` for every morphism `f : a → b`, with
`X(g ∘ f) = X(f) ∘ X(g)`.

The section "Transports" collects the rules for restriction along the transport morphism
`eqToHom h : a → b` of an equation `h : a = b` between objects (`def:transport`). In the blueprint
these transports are identities (`rem:transport`), and the rules have no node.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Presheaf** (blueprint `def:presheaf`; on the globe category, a globular set,
`def:globular-set`). A presheaf `X` on a small category `C` is a set `X(a)` (`obj a`) for every
object `a`, and a restriction map `X(f) : X(b) → X(a)` (`restrict f`) for every morphism
`f : a → b`, with `X(id_a)(x) = x` and `X(g ∘ f)(x) = X(f)(X(g)(x))`. -/
structure Presheaf (C : SmallCategory) : Type 1 where
  obj : C.Obj → Type
  restrict : {a b : C.Obj} → C.Hom a b → obj b → obj a
  restrict_id : ∀ (a : C.Obj) (x : obj a), restrict (C.id a) x = x
  restrict_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (x : obj c),
    restrict (C.comp g f) x = restrict f (restrict g x)

/-- **Morphism of presheaves** (blueprint `def:presheaf-hom`). A morphism `φ : X → Y` of
presheaves on `C` is a map `φ_a : X(a) → Y(a)` (`app a`) for every object `a`, such that
`φ_a(X(f)(x)) = Y(f)(φ_b(x))` for every morphism `f : a → b` and every `x ∈ X(b)`. -/
structure PresheafHom {C : SmallCategory} (X Y : Presheaf C) : Type where
  app : (a : C.Obj) → X.obj a → Y.obj a
  naturality : ∀ {a b : C.Obj} (f : C.Hom a b) (x : X.obj b),
    app a (X.restrict f x) = Y.restrict f (app b x)

/-- **Morphisms of presheaves are determined by their components** (blueprint
`lem:presheaf-hom-ext`). If `φ_a(x) = ψ_a(x)` for every object `a` and every `x ∈ X(a)`, then
`φ = ψ`. -/
theorem PresheafHom.ext {C : SmallCategory} {X Y : Presheaf C} {α β : PresheafHom X Y}
    (h : ∀ (a : C.Obj) (x : X.obj a), α.app a x = β.app a x) : α = β := by
  cases α with
  | mk a na =>
    cases β with
    | mk b nb =>
      have hab : a = b := funext fun c => funext fun x => h c x
      subst hab
      rfl

/-- Equal morphisms of presheaves agree at every element; the converse of `PresheafHom.ext`. It
has no blueprint node. -/
theorem PresheafHom.congr_app {C : SmallCategory} {X Y : Presheaf C} {f g : PresheafHom X Y}
    (h : f = g) (b : C.Obj) (x : X.obj b) : f.app b x = g.app b x :=
  congrArg (fun t : PresheafHom X Y => t.app b x) h

/-- The identity morphism `id_X : X → X` of a presheaf (blueprint `def:presheaf-hom`), whose
components are identity maps. -/
def PresheafHom.id {C : SmallCategory} (X : Presheaf C) : PresheafHom X X where
  app _ x := x
  naturality _ _ := rfl

/-- The identity morphism of a presheaf is the identity at every element. It holds by
definition and has no blueprint node. -/
theorem PresheafHom.id_app {C : SmallCategory} (X : Presheaf C) (a : C.Obj) (x : X.obj a) :
    (PresheafHom.id X).app a x = x := rfl

/-- The composite `ψ ∘ φ : X → Z` of morphisms of presheaves `φ : X → Y` and `ψ : Y → Z`
(blueprint `def:presheaf-hom`), with components `(ψ ∘ φ)_a = ψ_a ∘ φ_a`. -/
def PresheafHom.comp {C : SmallCategory} {X Y Z : Presheaf C} (β : PresheafHom Y Z)
    (α : PresheafHom X Y) : PresheafHom X Z where
  app a x := β.app a (α.app a x)
  naturality f x :=
    Eq.trans (congrArg (β.app _) (α.naturality f x)) (β.naturality f (α.app _ x))

/-- The composite of morphisms of presheaves, at an element. It holds by definition and has no
blueprint node. -/
theorem PresheafHom.comp_app {C : SmallCategory} {X Y Z : Presheaf C} (β : PresheafHom Y Z)
    (α : PresheafHom X Y) (a : C.Obj) (x : X.obj a) :
    (PresheafHom.comp β α).app a x = β.app a (α.app a x) := rfl

/-- **Category of presheaves** (blueprint `def:presheaf-category`). The category `Psh(C)` whose
objects are the presheaves on `C` and whose morphisms are the morphisms of presheaves. The
presheaves form a collection of level 1, so `Psh(C)` is a large category (`rem:presheaf-category`).
Its unit and associativity laws hold by definition, since components compose as maps. -/
def presheafCat (C : SmallCategory) : LargeCategory where
  Obj := Presheaf C
  Hom := PresheafHom
  id := PresheafHom.id
  comp := PresheafHom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The objects of `Psh(C)` are the presheaves on `C`. It holds by definition and has no
blueprint node. -/
theorem presheafCat_Obj (C : SmallCategory) : (presheafCat C).Obj = Presheaf C := rfl

/-- The morphisms of `Psh(C)` are the morphisms of presheaves. It holds by definition and has
no blueprint node. -/
theorem presheafCat_Hom (C : SmallCategory) (X Y : Presheaf C) :
    (presheafCat C).Hom X Y = PresheafHom X Y := rfl

/-- The composite in `Psh(C)`, read at an element, is the composite of the components. It holds
by definition and has no blueprint node. -/
theorem presheafCat_comp_app (C : SmallCategory) {X Y Z : Presheaf C} (β : PresheafHom Y Z)
    (α : PresheafHom X Y) (a : C.Obj) (x : X.obj a) :
    ((presheafCat C).comp β α).app a x = β.app a (α.app a x) := rfl

/-- **Empty presheaf** (blueprint `def:empty-presheaf`). The presheaf on a small category `C`
with the empty set at every object and the empty restriction maps. -/
def emptyPresheaf (C : SmallCategory) : Presheaf C where
  obj _ := Empty
  restrict _ x := x
  restrict_id _ _ := rfl
  restrict_comp _ _ _ := rfl

/-- **The empty presheaf is initial** (blueprint `lem:empty-presheaf-initial`). For every presheaf
`X` on a small category `C` there is exactly one morphism of presheaves from the empty presheaf to
`X`: the family of empty maps. -/
theorem emptyPresheaf_initial (C : SmallCategory) (X : Presheaf C) :
    ∃ g : PresheafHom (emptyPresheaf C) X, ∀ g' : PresheafHom (emptyPresheaf C) X, g' = g :=
  ⟨{ app := fun _ x => Empty.elim x, naturality := fun _ x => Empty.elim x },
    fun _ => PresheafHom.ext (fun _ x => Empty.elim x)⟩

/-! ### Transports -/

/-- Restricting along a transport and back is the identity: for an equation `h : a = b` between
objects and `x ∈ X(a)`, restricting `x` along the transport `b → a` and then along the transport
`a → b` gives `x`. A rule of the transport calculus (`rem:transport`), with no blueprint node. -/
theorem Presheaf.restrict_eqToHom_symm {C : SmallCategory} (X : Presheaf C) {a b : C.Obj}
    (h : a = b) (x : X.obj a) :
    X.restrict (eqToHom (C := C) h) (X.restrict (eqToHom (C := C) h.symm) x) = x := by
  cases h
  exact Eq.trans (X.restrict_id a _) (X.restrict_id a x)

/-- Restrictions along transports compose: for equations `h₁ : a = b` and `h₂ : b = c` between
objects and `x ∈ X(c)`, restricting `x` along the transport `b → c` and then along the transport
`a → b` is restricting it along the transport `a → c`. A rule of the transport calculus
(`rem:transport`), with no blueprint node. -/
theorem Presheaf.restrict_eqToHom_trans {C : SmallCategory} (X : Presheaf C) {a b c : C.Obj}
    (h1 : a = b) (h2 : b = c) (x : X.obj c) :
    X.restrict (eqToHom h1) (X.restrict (eqToHom h2) x)
      = X.restrict (eqToHom (h1.trans h2)) x := by
  cases h1
  cases h2
  exact X.restrict_id _ _

/-- Restriction along the transport of an equation `h : a = a` between an object and itself is
the identity, whatever the proof `h`. A rule of the transport calculus (`rem:transport`), with no
blueprint node. -/
theorem Presheaf.restrict_eqToHom_self {C : SmallCategory} (X : Presheaf C) {a : C.Obj}
    (h : a = a) (x : X.obj a) : X.restrict (eqToHom h) x = x :=
  Eq.trans (congrArg (fun t => X.restrict t x) (eqToHom_of_refl h)) (X.restrict_id a x)

/-- Moving an element back along an equation between objects: for `h : a = b`, if `x ∈ X(b)`
restricts along the transport `a → b` to `y`, then `y` restricts along the transport `b → a` to
`x`. A rule of the transport calculus (`rem:transport`), with no blueprint node. -/
theorem Presheaf.restrict_eqToHom_back {C : SmallCategory} (X : Presheaf C) {a b : C.Obj}
    (h : a = b) {x : X.obj b} {y : X.obj a} (hx : X.restrict (eqToHom h) x = y) :
    X.restrict (eqToHom h.symm) y = x :=
  Eq.trans (congrArg (X.restrict (eqToHom h.symm)) hx.symm)
    (Presheaf.restrict_eqToHom_symm X h.symm x)

/-- For a morphism of presheaves `α : A → B`, an equation `h : a = a'` between objects and
`w ∈ B(a')`: if the restriction of `w` along the transport `a → a'` is in the image of `α_a`, then
`w` is in the image of `α_{a'}`. A rule of the transport calculus (`rem:transport`), with no
blueprint node. -/
theorem PresheafHom.exists_app_of_restrict_eqToHom {C : SmallCategory} {A B : Presheaf C}
    (α : PresheafHom A B) {a a' : C.Obj} (h : a = a') (w : B.obj a')
    (hx : ∃ x, α.app a x = B.restrict (eqToHom h) w) : ∃ x', α.app a' x' = w :=
  Exists.elim hx (fun x hx' => ⟨A.restrict (eqToHom h.symm) x,
    Eq.trans (α.naturality _ x) (Eq.trans (congrArg (B.restrict (eqToHom h.symm)) hx')
      (Presheaf.restrict_eqToHom_symm B h.symm w))⟩)

end HomotopyHypothesis.CategoryTheory
