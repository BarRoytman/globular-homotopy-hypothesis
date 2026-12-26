import HomotopyHypothesis.Prerequisites.Yoneda

/-!
# Sub-presheaves and the element subfunctor

This file formalizes the first part of the section "Sub-presheaves and the element subfunctor" of
the Prerequisites chapter (blueprint `sec:sub-presheaves`): sub-presheaves (`def:sub-presheaf`),
their inclusion (`def:sub-presheaf-le`), a sub-presheaf regarded as a presheaf
(`def:sub-presheaf-presheaf`), and the element subfunctor `⟨⟨x⟩⟩` of an element `x ∈ X(a)`
(`def:element-sub`), the sub-presheaf of all restrictions of `x`. It is the image of the morphism
`yonedaElt x : y(a) → X` named by `x` (`lem:element-sub-yoneda`), and the least sub-presheaf
containing `x` (`lem:element-sub-least`). Preimages, images, corestrictions and inclusions are in
`Prerequisites/SubPresheafMaps.lean`.

A sub-presheaf `P` of `X` is recorded as a predicate `P.mem a` on each set `X(a)`, closed under
restriction; there is no general theory of subobjects (`rem:sub-presheaf-encoding`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

variable {C : SmallCategory}

/-- **Sub-presheaf** (blueprint `def:sub-presheaf`). A sub-presheaf `P` of a presheaf `X` is a
family of subsets `P(a) ⊆ X(a)`, given by the predicates `mem a`, closed under restriction: for
every morphism `f : a → b` and every `x ∈ P(b)`, the element `X(f)(x)` lies in `P(a)`. -/
structure SubPresheaf (X : Presheaf C) : Type where
  mem : (a : C.Obj) → X.obj a → Prop
  restrict_mem : ∀ {a b : C.Obj} (f : C.Hom a b) {x : X.obj b}, mem b x → mem a (X.restrict f x)

/-- **Inclusion of sub-presheaves** (blueprint `def:sub-presheaf-le`): `P ⊆ Q` if
`P(a) ⊆ Q(a)` for every object `a`. -/
def SubPresheaf.Le {X : Presheaf C} (P Q : SubPresheaf X) : Prop :=
  ∀ (a : C.Obj) (x : X.obj a), P.mem a x → Q.mem a x

/-- **A sub-presheaf as a presheaf** (blueprint `def:sub-presheaf-presheaf`). The presheaf whose set
at `a` is `P(a)` and whose restriction maps are those of `X`. An element is an element of `X(a)`
paired with a proof that it lies in `P(a)`; two elements are equal as soon as their underlying
elements of `X(a)` are (`rem:sub-presheaf-encoding`). -/
def SubPresheaf.toPresheaf {X : Presheaf C} (P : SubPresheaf X) : Presheaf C where
  obj a := {x : X.obj a // P.mem a x}
  restrict f x := ⟨X.restrict f x.val, P.restrict_mem f x.property⟩
  restrict_id a x := Subtype.ext (X.restrict_id a x.val)
  restrict_comp g f x := Subtype.ext (X.restrict_comp g f x.val)

/-- **Element subfunctor** (blueprint `def:element-sub`). For `x ∈ X(a)`, the sub-presheaf
`⟨⟨x⟩⟩` of `X` with `⟨⟨x⟩⟩(b) = {X(f)(x) : f : b → a}`. -/
def SubPresheaf.ofElement {X : Presheaf C} {a : C.Obj} (x : X.obj a) : SubPresheaf X where
  mem b y := ∃ f : C.Hom b a, X.restrict f x = y
  restrict_mem := fun {_ _} f {_} hy => Exists.elim hy (fun g hg =>
    ⟨C.comp g f, Eq.trans (X.restrict_comp g f x) (congrArg (X.restrict f) hg)⟩)

/-- **The element subfunctor as an image** (blueprint `lem:element-sub-yoneda`). For `x ∈ X(a)` and
`y ∈ X(b)`, `y ∈ ⟨⟨x⟩⟩(b)` if and only if `(yonedaElt x)_b(f) = y` for some `f : b → a`: the set
`⟨⟨x⟩⟩(b)` is the image of the component at `b` of the morphism named by `x`. It holds by
definition. -/
theorem SubPresheaf.mem_ofElement_iff {X : Presheaf C} {a b : C.Obj} (x : X.obj a)
    (y : X.obj b) :
    (SubPresheaf.ofElement x).mem b y ↔ ∃ f : C.Hom b a, (yonedaElt x).app b f = y :=
  Iff.rfl

/-- **The element subfunctor is the least sub-presheaf containing its element**, part (1)
(blueprint `lem:element-sub-least`): `x ∈ ⟨⟨x⟩⟩(a)`. -/
theorem SubPresheaf.mem_ofElement_self {X : Presheaf C} {a : C.Obj} (x : X.obj a) :
    (SubPresheaf.ofElement x).mem a x :=
  ⟨C.id a, X.restrict_id a x⟩

/-- **The element subfunctor is the least sub-presheaf containing its element**, part (2)
(blueprint `lem:element-sub-least`): every sub-presheaf `P` of `X` with `x ∈ P(a)` contains
`⟨⟨x⟩⟩`. -/
theorem SubPresheaf.ofElement_le {X : Presheaf C} {a : C.Obj} {x : X.obj a}
    {P : SubPresheaf X} (hx : P.mem a x) : (SubPresheaf.ofElement x).Le P := by
  intro b y hy
  refine Exists.elim hy (fun f hf => ?_)
  exact Eq.subst (motive := fun z => P.mem b z) hf (P.restrict_mem f hx)

end HomotopyHypothesis.CategoryTheory
