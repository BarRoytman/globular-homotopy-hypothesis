import HomotopyHypothesis.Prerequisites.Presheaf

/-!
# Restriction of presheaves along a functor

This file formalizes the section "Restriction of presheaves along a functor" of the Prerequisites
chapter (blueprint `sec:presheaf-restrict`): the restriction `F^*X` of a presheaf and `F^*φ` of a
morphism of presheaves along a functor `F : C → D` of small categories
(`def:presheaf-restrict-along`), and the fact that restriction preserves identities and composites
(`lem:presheaf-restrict-functorial`).

The restriction has `F^*X(c) = X(F(c))`, restriction maps `F^*X(h) = X(F(h))`, and components
`(F^*φ)_c = φ_{F(c)}`. These hold by definition, not by an equation that must be invoked, and later
chapters compute with them in this form (`rem:presheaf-restrict`); the unfolding equations below
record them. Since the library has no opposite categories (`rem:presheaf`), `F^*X` is written out
rather than defined as the composite of `X` with the opposite of `F`.

`Presheaf.restrictAlong_restrict_eqToHom` computes restriction of `F^*X` along the transport of an
equation between objects, a rule of the transport calculus (`rem:transport`) with no blueprint node.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Restriction of a presheaf along a functor** (blueprint `def:presheaf-restrict-along`). For a
functor `F : C → D` and a presheaf `X` on `D`, the presheaf `F^*X` on `C` with `F^*X(c) = X(F(c))`
and restriction map `X(F(h))` along `h : c → c'`. The presheaf laws hold because `F` preserves
identities and composites. -/
def Presheaf.restrictAlong {C D : SmallCategory} (F : Functor C D) (X : Presheaf D) :
    Presheaf C where
  obj c := X.obj (F.obj c)
  restrict h x := X.restrict (F.map h) x
  restrict_id c x :=
    Eq.trans (congrArg (fun t => X.restrict t x) (F.map_id c)) (X.restrict_id _ x)
  restrict_comp g h x :=
    Eq.trans (congrArg (fun t => X.restrict t x) (F.map_comp g h)) (X.restrict_comp _ _ x)

/-- The sets of `F^*X` are `F^*X(c) = X(F(c))`. It holds by definition and has no blueprint
node. -/
theorem Presheaf.restrictAlong_obj {C D : SmallCategory} (F : Functor C D) (X : Presheaf D)
    (c : C.Obj) : (X.restrictAlong F).obj c = X.obj (F.obj c) := rfl

/-- The restriction maps of `F^*X` are those of `X` along the images under `F`. It holds by
definition and has no blueprint node. -/
theorem Presheaf.restrictAlong_restrict {C D : SmallCategory} (F : Functor C D)
    (X : Presheaf D) {c c' : C.Obj} (h : C.Hom c c') (x : X.obj (F.obj c')) :
    (X.restrictAlong F).restrict h x = X.restrict (F.map h) x := rfl

/-- Restricting an element of `F^*Y` along the transport of an equation `h : a = b` between
objects is restricting it in `Y` along the transport of the image equation `F(a) = F(b)`. A rule
of the transport calculus (`rem:transport`), with no blueprint node. -/
theorem Presheaf.restrictAlong_restrict_eqToHom {C D : SmallCategory} (F : Functor C D)
    (Y : Presheaf D) {a b : C.Obj} (h : a = b) (y : Y.obj (F.obj b)) :
    (Y.restrictAlong F).restrict (eqToHom h) y = Y.restrict (eqToHom (congrArg F.obj h)) y :=
  congrArg (fun t => Y.restrict t y) (Functor.map_eqToHom F h)

/-- **Restriction of a morphism of presheaves along a functor** (blueprint
`def:presheaf-restrict-along`). For `F : C → D` and a morphism `φ : X → Y` of presheaves on `D`,
the morphism `F^*φ : F^*X → F^*Y` with components `(F^*φ)_c = φ_{F(c)}`; its naturality at `h` is
that of `φ` at `F(h)`. -/
def PresheafHom.restrictAlong {C D : SmallCategory} (F : Functor C D) {X Y : Presheaf D}
    (α : PresheafHom X Y) : PresheafHom (X.restrictAlong F) (Y.restrictAlong F) where
  app c := α.app (F.obj c)
  naturality h x := α.naturality (F.map h) x

/-- The components of `F^*φ` are `(F^*φ)_c = φ_{F(c)}`. It holds by definition and has no
blueprint node. -/
theorem PresheafHom.restrictAlong_app {C D : SmallCategory} (F : Functor C D)
    {X Y : Presheaf D} (α : PresheafHom X Y) (c : C.Obj) (x : X.obj (F.obj c)) :
    (PresheafHom.restrictAlong F α).app c x = α.app (F.obj c) x := rfl

/-- **Restriction preserves identities** (blueprint `lem:presheaf-restrict-functorial`):
`F^*(id_X) = id_{F^*X}`. Both sides have the components `id_{X(F(c))}`, so the equation holds by
definition. -/
theorem PresheafHom.restrictAlong_id {C D : SmallCategory} (F : Functor C D) (X : Presheaf D) :
    PresheafHom.restrictAlong F (PresheafHom.id X) = PresheafHom.id (X.restrictAlong F) := rfl

/-- **Restriction preserves composites** (blueprint `lem:presheaf-restrict-functorial`):
`F^*(ψ ∘ φ) = F^*ψ ∘ F^*φ`. Both sides have the components `ψ_{F(c)} ∘ φ_{F(c)}`, so the equation
holds by definition. -/
theorem PresheafHom.restrictAlong_comp {C D : SmallCategory} (F : Functor C D)
    {X Y Z : Presheaf D} (β : PresheafHom Y Z) (α : PresheafHom X Y) :
    PresheafHom.restrictAlong F (PresheafHom.comp β α)
      = PresheafHom.comp (PresheafHom.restrictAlong F β) (PresheafHom.restrictAlong F α) := rfl

end HomotopyHypothesis.CategoryTheory
