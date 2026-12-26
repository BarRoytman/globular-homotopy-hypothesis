import HomotopyHypothesis.Prerequisites.Presheaf

/-!
# Representable presheaves and the Yoneda bijection

This file formalizes the second part of the section "Presheaves and the Yoneda bijection" of the
Prerequisites chapter (blueprint `sec:presheaves`): representable presheaves `y(a)` and the
morphisms `y(f)` (`def:representable`), the Yoneda maps (`def:yoneda-maps`), the Yoneda bijection
(`lem:yoneda`), the fact that a morphism out of a representable is determined by its value at the
identity (`cor:yoneda-ext`), and the naturality of the bijection in the presheaf
(`lem:yoneda-natural`).

An element `x ∈ X(a)` names the morphism of presheaves `x̃ : y(a) → X` (`yonedaElt x`), which
restricts `x`; a morphism `φ : y(a) → X` gives the element `ev(φ) = φ_a(id_a)` (`yonedaEval φ`).
The two maps are mutually inverse.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Representable presheaf** (blueprint `def:representable`): the presheaf `y(a)` with
`y(a)(b) = Hom(b, a)` and restriction by precomposition, `y(a)(f)(g) = g ∘ f`. -/
def yoneda {C : SmallCategory} (a : C.Obj) : Presheaf C where
  obj b := C.Hom b a
  restrict f g := C.comp g f
  restrict_id _ g := C.comp_id g
  restrict_comp g f h := (C.assoc h g f).symm

/-- The value of `y(a)` at `b` is the set of morphisms `b → a`. It holds by definition and has no
blueprint node of its own. -/
theorem yoneda_obj {C : SmallCategory} (a b : C.Obj) : (yoneda a).obj b = C.Hom b a := rfl

/-- The restriction of `y(a)` along `f : b → c` sends `g : c → a` to `g ∘ f`. It holds by
definition and has no blueprint node of its own. -/
theorem yoneda_restrict {C : SmallCategory} (a : C.Obj) {b c : C.Obj} (f : C.Hom b c)
    (g : C.Hom c a) : (yoneda a).restrict f g = C.comp g f := rfl

/-- **The morphism named by an element** (blueprint `def:yoneda-maps`): for `x ∈ X(a)`, the
morphism of presheaves `x̃ : y(a) → X` with `x̃_b(f) = X(f)(x)` for `f : b → a`. -/
def yonedaElt {C : SmallCategory} {X : Presheaf C} {a : C.Obj} (x : X.obj a) :
    PresheafHom (yoneda a) X where
  app _ f := X.restrict f x
  naturality f g := X.restrict_comp g f x

/-- The morphism `x̃` named by `x ∈ X(a)` sends `f : b → a` to `X(f)(x)`. It holds by definition
and has no blueprint node of its own. -/
theorem yonedaElt_app {C : SmallCategory} {X : Presheaf C} {a b : C.Obj} (x : X.obj a)
    (f : C.Hom b a) : (yonedaElt x).app b f = X.restrict f x := rfl

/-- **The value at the identity** (blueprint `def:yoneda-maps`): for a morphism of presheaves
`φ : y(a) → X`, the element `ev(φ) = φ_a(id_a)` of `X(a)`. -/
def yonedaEval {C : SmallCategory} {X : Presheaf C} {a : C.Obj}
    (α : PresheafHom (yoneda a) X) : X.obj a :=
  α.app a (C.id a)

/-- **Yoneda bijection**, first equation (blueprint `lem:yoneda`): `ev(x̃) = x` for every
`x ∈ X(a)`. -/
theorem yonedaEval_elt {C : SmallCategory} {X : Presheaf C} {a : C.Obj} (x : X.obj a) :
    yonedaEval (yonedaElt x) = x :=
  X.restrict_id a x

/-- **Yoneda bijection**, second equation (blueprint `lem:yoneda`): the morphism named by `ev(φ)`
is `φ`, for every morphism of presheaves `φ : y(a) → X`. -/
theorem yonedaElt_eval {C : SmallCategory} {X : Presheaf C} {a : C.Obj}
    (α : PresheafHom (yoneda a) X) : yonedaElt (yonedaEval α) = α := by
  refine PresheafHom.ext (fun b f => ?_)
  show X.restrict f (α.app a (C.id a)) = α.app b f
  refine Eq.trans (α.naturality f (C.id a)).symm ?_
  exact congrArg (α.app b) (C.id_comp f)

/-- **Morphisms out of a representable are determined by their value at the identity** (blueprint
`cor:yoneda-ext`): if `φ, ψ : y(a) → X` satisfy `φ_a(id_a) = ψ_a(id_a)`, then `φ = ψ`. -/
theorem yoneda_ext {C : SmallCategory} {X : Presheaf C} {a : C.Obj}
    {α β : PresheafHom (yoneda a) X} (h : yonedaEval α = yonedaEval β) : α = β :=
  Eq.trans (yonedaElt_eval α).symm (Eq.trans (congrArg yonedaElt h) (yonedaElt_eval β))

/-- **Naturality of the Yoneda bijection in the presheaf** (blueprint `lem:yoneda-natural`): for a
morphism of presheaves `β : X → Y` and `x ∈ X(a)`, `β ∘ x̃` is the morphism named by `β_a(x)`. -/
theorem yonedaElt_post {C : SmallCategory} {X Y : Presheaf C} {a : C.Obj}
    (β : PresheafHom X Y) (x : X.obj a) :
    PresheafHom.comp β (yonedaElt x) = yonedaElt (β.app a x) :=
  PresheafHom.ext (fun _ f => (β.naturality f x))

/-- **Representable presheaf**, the morphism `y(f) : y(a) → y(a')` of a morphism `f : a → a'`
(blueprint `def:representable`), with components `g ↦ f ∘ g`; its naturality is associativity in
`C`. It is the morphism named by `f` as an element of `y(a')(a)`, but it is defined directly by its
components, so that `def:representable` does not depend on `def:yoneda-maps` (`rem:yoneda-map`). -/
def yonedaMap {C : SmallCategory} {a a' : C.Obj} (f : C.Hom a a') :
    PresheafHom (yoneda a) (yoneda a') where
  app _ g := C.comp f g
  naturality h g := (C.assoc f g h).symm

/-- The morphism `y(f)` sends `g : b → a` to `f ∘ g`. It holds by definition and has no blueprint
node of its own. -/
theorem yonedaMap_app {C : SmallCategory} {a a' b : C.Obj} (f : C.Hom a a') (g : C.Hom b a) :
    (yonedaMap f).app b g = C.comp f g := rfl

end HomotopyHypothesis.CategoryTheory
