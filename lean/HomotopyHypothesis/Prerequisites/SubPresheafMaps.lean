import HomotopyHypothesis.Prerequisites.SubPresheaf
import HomotopyHypothesis.Prerequisites.Iso

/-!
# Preimages, images, corestrictions, and bijective morphisms of presheaves

This file formalizes the end of the section "Sub-presheaves and the element subfunctor" of the
Prerequisites chapter (blueprint `sec:sub-presheaves`): preimages of sub-presheaves and images of
morphisms of presheaves (`def:sub-presheaf-preimage`), corestrictions and inclusions
(`def:sub-presheaf-corestrict`), and the isomorphism of a morphism of presheaves that is bijective
at every object (`def:presheaf-iso-of-bijective`).

Let `f : X → Y` be a morphism of presheaves on a small category `C`. For a sub-presheaf `T` of `Y`,
the preimage `f⁻¹T` (`SubPresheaf.preimage f T`) consists of the elements `x ∈ X(a)` with
`f_a(x) ∈ T(a)`, and the image `im f` (`SubPresheaf.range f`) of the values `f_a(x)`. When every
value of `f` lies in `T`, the corestriction `f|^T : X → T` (`PresheafHom.corestrict`) is `f` with
its values read in `T`. The inclusions `T → Y` (`SubPresheaf.incl`) and `T → T'` for `T ⊆ T'`
(`SubPresheaf.inclOfLe`) are `t ↦ t`. When every `f_a` is injective and surjective, the inverse
maps form a morphism `f⁻¹ : Y → X` (`PresheafHom.invOfBijective`), and `f` is the forward morphism
of an isomorphism of presheaves with inverse `f⁻¹` (`PresheafHom.isoOfBijective`).

## Background

Recall from `Prerequisites/SubPresheaf.lean` that a sub-presheaf `T` of a presheaf `Y`
(`SubPresheaf Y`, `def:sub-presheaf`) is a family of subsets `T(a) ⊆ Y(a)`, given by the predicates
`T.mem a`, closed under restriction; that `T.Le T'` is the inclusion `T ⊆ T'`
(`def:sub-presheaf-le`); and that `T.toPresheaf` is `T` regarded as a presheaf
(`def:sub-presheaf-presheaf`), whose elements at `a` are the elements `t.val` of `Y(a)` paired with
a proof `t.property` that they lie in `T(a)`. An isomorphism `Iso (C := presheafCat C) X Y`
(`def:iso`, `Prerequisites/Iso.lean`) consists of morphisms of presheaves `hom : X → Y` and
`inv : Y → X` with `inv ∘ hom = id` and `hom ∘ inv = id` in the category of presheaves
(`def:presheaf-category`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

variable {C : SmallCategory}

/-- **Preimage of a sub-presheaf** (blueprint `def:sub-presheaf-preimage` (1)). For a morphism of
presheaves `f : X → Y` and a sub-presheaf `T` of `Y`, the sub-presheaf `f⁻¹T` of `X` with
`(f⁻¹T)(a) = {x ∈ X(a) : f_a(x) ∈ T(a)}`. It is closed under restriction by the naturality of
`f`. -/
def SubPresheaf.preimage {X Y : Presheaf C} (f : PresheafHom X Y) (T : SubPresheaf Y) :
    SubPresheaf X where
  mem a x := T.mem a (f.app a x)
  restrict_mem := fun {_ _} g {_} hx => Eq.subst (motive := fun t => T.mem _ t)
    (f.naturality g _).symm (T.restrict_mem g hx)

/-- **Image of a morphism of presheaves** (blueprint `def:sub-presheaf-preimage` (2)). For a
morphism of presheaves `f : X → Y`, the sub-presheaf `im f` of `Y` with
`(im f)(a) = {f_a(x) : x ∈ X(a)}`. It is closed under restriction by the naturality of `f`. -/
def SubPresheaf.range {X Y : Presheaf C} (f : PresheafHom X Y) : SubPresheaf Y where
  mem a y := ∃ x : X.obj a, f.app a x = y
  restrict_mem := fun {_ _} g {_} hy => Exists.elim hy (fun x hx =>
    ⟨X.restrict g x, Eq.trans (f.naturality g x) (congrArg (Y.restrict g) hx)⟩)

/-- **Corestriction** (blueprint `def:sub-presheaf-corestrict` (1)). For a morphism of presheaves
`f : X → Y` and a sub-presheaf `T` of `Y` with `f_a(x) ∈ T(a)` for every object `a` and every
`x ∈ X(a)` (the hypothesis `h`), the morphism `f|^T : X → T`, `x ↦ f_a(x)`, into `T` regarded as a
presheaf. -/
def PresheafHom.corestrict {X Y : Presheaf C} (f : PresheafHom X Y) (T : SubPresheaf Y)
    (h : ∀ (a : C.Obj) (x : X.obj a), T.mem a (f.app a x)) : PresheafHom X T.toPresheaf where
  app a x := ⟨f.app a x, h a x⟩
  naturality g x := Subtype.ext (f.naturality g x)

/-- **Inclusion of a sub-presheaf** (blueprint `def:sub-presheaf-corestrict` (2)). For a
sub-presheaf `T` of `X`, the morphism of presheaves `T → X`, `t ↦ t`. -/
def SubPresheaf.incl {X : Presheaf C} (T : SubPresheaf X) : PresheafHom T.toPresheaf X where
  app _ x := x.val
  naturality _ _ := rfl

/-- **Inclusion of nested sub-presheaves** (blueprint `def:sub-presheaf-corestrict` (3)). For
sub-presheaves `T ⊆ T'` of `X` (the hypothesis `h`), the morphism of presheaves `T → T'`,
`t ↦ t`. -/
def SubPresheaf.inclOfLe {X : Presheaf C} {T T' : SubPresheaf X} (h : T.Le T') :
    PresheafHom T.toPresheaf T'.toPresheaf where
  app a x := ⟨x.val, h a x.val x.property⟩
  naturality _ _ := rfl

/-- **The inverse of a bijective morphism of presheaves** (blueprint
`def:presheaf-iso-of-bijective`). For a morphism of presheaves `f : X → Y` such that
`f_a : X(a) → Y(a)` is injective and surjective for every object `a` (the hypothesis `hf`), the
morphism `f⁻¹ : Y → X` whose component at `a` is the inverse map of `f_a`. The preimage of
`y ∈ Y(a)` is chosen by the axiom of choice, and it is the only one since `f_a` is injective;
naturality follows from that of `f`, by injectivity. -/
noncomputable def PresheafHom.invOfBijective {X Y : Presheaf C} (f : PresheafHom X Y)
    (hf : ∀ a : C.Obj, Function.Injective (f.app a) ∧ Function.Surjective (f.app a)) :
    PresheafHom Y X where
  app a y := Classical.choose ((hf a).right y)
  naturality g y := (hf _).left (Eq.trans (Classical.choose_spec ((hf _).right _))
    (Eq.trans (congrArg (Y.restrict g) (Classical.choose_spec ((hf _).right y))).symm
      (f.naturality g _).symm))

/-- **The isomorphism of a bijective morphism of presheaves** (blueprint
`def:presheaf-iso-of-bijective`). For a morphism of presheaves `f : X → Y` such that `f_a` is
injective and surjective for every object `a`, the isomorphism of presheaves with forward morphism
`f` and inverse `f⁻¹ = f.invOfBijective hf`. -/
noncomputable def PresheafHom.isoOfBijective {X Y : Presheaf C} (f : PresheafHom X Y)
    (hf : ∀ a : C.Obj, Function.Injective (f.app a) ∧ Function.Surjective (f.app a)) :
    Iso (C := presheafCat C) X Y where
  hom := f
  inv := f.invOfBijective hf
  inv_hom := PresheafHom.ext (fun a x => (hf a).left
    (Classical.choose_spec ((hf a).right (f.app a x))))
  hom_inv := PresheafHom.ext (fun a y => Classical.choose_spec ((hf a).right y))

/-- The forward morphism of `f.isoOfBijective hf` is `f`. It holds by definition and has no
blueprint node. -/
theorem PresheafHom.isoOfBijective_hom {X Y : Presheaf C} (f : PresheafHom X Y)
    (hf : ∀ a : C.Obj, Function.Injective (f.app a) ∧ Function.Surjective (f.app a)) :
    (f.isoOfBijective hf).hom = f := rfl

end HomotopyHypothesis.CategoryTheory
