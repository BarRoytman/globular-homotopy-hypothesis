import HomotopyHypothesis.Prerequisites.EndCat

/-!
# Categories of commuting squares

This file formalizes the second part of the section "Categories of restriction functions"
(`sec:end-category`) of the Prerequisites chapter: the category of commuting squares over a
morphism of presheaves (blueprint `def:end-square-category`), the functor into it and the two
projections (`def:end-square-functors`), and colimits in it (`lem:end-square-colimit`).

Let `β : X₁ → X₂` be a morphism of presheaves on a small category `C`. A commuting square over
`β` from `a` to `b` is a pair of functions `u₁ : X₁(b) → X₁(a)` and `u₂ : X₂(b) → X₂(a)` with
`β_a ∘ u₁ = u₂ ∘ β_b` (`EndSquare`). With the objects of `C`, and composed componentwise, the
squares form the category `End(β)` (`endSquareCat`), whose laws hold by definition. The two
presheaves side by side are a functor `β̂ : C → End(β)`, `f ↦ (X₁(f), X₂(f))`, a square by the
naturality of `β` (`endSquareFunctor`), and `End(β)` projects to `End(X₁)` and to `End(X₂)`
(`endSquareFst`, `endSquareSnd`); the composite of `β̂` with the `i`-th projection is `X̂_i`, by
definition (`rem:end-not-op`).

If `X₁` and `X₂` both send a cocone `c` to a limit of sets, then `β̂(c)` is a colimit in `End(β)`
(`endSquareFunctor_isColimit`): the mediating square is the pair of the mediating functions of
`lem:end-colimit`, and it commutes with `β` because both of its composites with `β` are
amalgamations in `X₂` of the same family. A transport morphism of `End(β)` is the pair of
restrictions along the transport morphism of `C` (`endSquareCat_eqToHom`; on paper an identity,
`rem:end-not-op`, with no node).

For a morphism of models, the Restriction chapter makes `End(β)` a globular extension and uses it
to describe the models of an extension that adjoins fillers (`Restriction/EndExtension.lean`,
`Restriction/GlueUniversal.lean`).

## Background

The category `End(X)` of restriction functions of a presheaf `X`, the functor `X̂ : C → End(X)`
and `lem:end-colimit` are in `Prerequisites/EndCat.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe v

variable {C : SmallCategory}

/-- **Commuting square** over a morphism of presheaves `β : X₁ → X₂`, from `a` to `b` (blueprint
`def:end-square-category`): functions `u₁ : X₁(b) → X₁(a)` and `u₂ : X₂(b) → X₂(a)` with
`β_a(u₁(x)) = u₂(β_b(x))` for every `x ∈ X₁(b)`. -/
structure EndSquare {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂) (a b : C.Obj) : Type where
  fst : X₁.obj b → X₁.obj a
  snd : X₂.obj b → X₂.obj a
  comm : ∀ x : X₁.obj b, β.app a (fst x) = snd (β.app b x)

/-- Squares with the same two functions are equal. No blueprint node of its own: on paper a
square is the pair of its functions. -/
theorem EndSquare.ext {X₁ X₂ : Presheaf C} {β : PresheafHom X₁ X₂} {a b : C.Obj}
    {u u' : EndSquare β a b} (h₁ : u.fst = u'.fst) (h₂ : u.snd = u'.snd) : u = u' := by
  cases u with
  | mk f s c =>
    cases u' with
    | mk f' s' c' =>
      have hf : f = f' := h₁
      have hs : s = s' := h₂
      subst hf
      subst hs
      rfl

/-- **Category of commuting squares** `End(β)` over a morphism of presheaves `β : X₁ → X₂`
(blueprint `def:end-square-category`): the objects of `C`, the squares as morphisms, composed
componentwise. The laws hold by definition. -/
def endSquareCat {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂) : SmallCategory where
  Obj := C.Obj
  Hom a b := EndSquare β a b
  id _ := ⟨fun x => x, fun x => x, fun _ => rfl⟩
  comp g f := ⟨fun x => f.fst (g.fst x), fun x => f.snd (g.snd x),
    fun x => Eq.trans (f.comm (g.fst x)) (congrArg f.snd (g.comm x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **The functor to the squares** `β̂ : C → End(β)` (blueprint `def:end-square-functors`): the
identity on objects, with `β̂(f) = (X₁(f), X₂(f))`, a square by the naturality of `β`. -/
def endSquareFunctor {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂) :
    Functor C (endSquareCat β) where
  obj a := a
  map f := ⟨X₁.restrict f, X₂.restrict f, fun x => β.naturality f x⟩
  map_id a := EndSquare.ext (funext (X₁.restrict_id a)) (funext (X₂.restrict_id a))
  map_comp g f := EndSquare.ext (funext (X₁.restrict_comp g f)) (funext (X₂.restrict_comp g f))

/-- **The first projection** `π₁ : End(β) → End(X₁)`, `(u₁, u₂) ↦ u₁` (blueprint
`def:end-square-functors`). -/
def endSquareFst {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂) :
    Functor (endSquareCat β) (endCat X₁) where
  obj a := a
  map u := u.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The second projection** `π₂ : End(β) → End(X₂)`, `(u₁, u₂) ↦ u₂` (blueprint
`def:end-square-functors`). -/
def endSquareSnd {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂) :
    Functor (endSquareCat β) (endCat X₂) where
  obj a := a
  map u := u.snd
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **A cocone sent to limits becomes a colimit of squares** (blueprint `lem:end-square-colimit`):
if presheaves `X₁` and `X₂` on `C` both send a cocone `c` under a diagram `D : J → C` to limits of
sets, then for every morphism `β : X₁ → X₂` the image `β̂(c)` is a colimit of `β̂ ∘ D` in
`End(β)`. Proof: the mediating square is the pair of the mediating functions of
`lem:end-colimit`, sending `x` to the amalgamation of the legs at `x`; it commutes with `β`
because `β` of the first amalgamation and the second amalgamation of `β(x)` restrict along the
legs of `c` to the same family, and amalgamations in `X₂` are unique. -/
theorem endSquareFunctor_isColimit {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂)
    {J : Category.{v}} {D : Functor J C} {c : Cocone D} (h₁ : X₁.SendsToLimit c)
    (h₂ : X₂.SendsToLimit c) : IsColimit (Cocone.map (endSquareFunctor β) c) := by
  intro d
  have hc₁ : ∀ x : X₁.obj d.pt, X₁.IsCompatible D (fun j => (d.leg j).fst x) :=
    fun x _ _ f => congrFun (congrArg EndSquare.fst (d.leg_comp f)) x
  have hc₂ : ∀ x : X₂.obj d.pt, X₂.IsCompatible D (fun j => (d.leg j).snd x) :=
    fun x _ _ f => congrFun (congrArg EndSquare.snd (d.leg_comp f)) x
  -- The pair of mediating functions commutes with `β`, by uniqueness of amalgamations in `X₂`.
  have hcomm : ∀ x : X₁.obj d.pt, β.app c.pt (h₁.amalgam (fun j => (d.leg j).fst x) (hc₁ x))
      = h₂.amalgam (fun j => (d.leg j).snd (β.app d.pt x)) (hc₂ (β.app d.pt x)) := by
    intro x
    refine h₂.ext _ _ (fun j => ?_)
    refine Eq.trans (β.naturality (c.leg j) _).symm ?_
    refine Eq.trans (congrArg (β.app (D.obj j)) (h₁.amalgam_leg _ (hc₁ x) j)) ?_
    refine Eq.trans ((d.leg j).comm x) ?_
    exact (h₂.amalgam_leg _ (hc₂ (β.app d.pt x)) j).symm
  refine ⟨⟨fun x => h₁.amalgam (fun j => (d.leg j).fst x) (hc₁ x),
    fun x => h₂.amalgam (fun j => (d.leg j).snd x) (hc₂ x), hcomm⟩, ?_, ?_⟩
  · intro j
    exact EndSquare.ext (funext (fun x => h₁.amalgam_leg _ (hc₁ x) j))
      (funext (fun x => h₂.amalgam_leg _ (hc₂ x) j))
  · intro m' hm'
    refine EndSquare.ext (funext (fun x => ?_)) (funext (fun x => ?_))
    · refine h₁.ext _ _ (fun j => ?_)
      exact Eq.trans (congrFun (congrArg EndSquare.fst (hm' j)) x)
        (h₁.amalgam_leg _ (hc₁ x) j).symm
    · refine h₂.ext _ _ (fun j => ?_)
      exact Eq.trans (congrFun (congrArg EndSquare.snd (hm' j)) x)
        (h₂.amalgam_leg _ (hc₂ x) j).symm

/-- A transport morphism of `End(β)` along an equation `h : a = b` of objects is the pair of
restrictions along the transport morphism `a → b` of `C`. Proof: after `h` is eliminated both
sides are the identity square. No blueprint node of its own (`rem:end-not-op`). -/
theorem endSquareCat_eqToHom {X₁ X₂ : Presheaf C} (β : PresheafHom X₁ X₂) {a b : C.Obj}
    (h : a = b) :
    eqToHom (C := endSquareCat β) h
      = ⟨X₁.restrict (eqToHom h), X₂.restrict (eqToHom h), fun x => β.naturality _ x⟩ := by
  cases h
  exact EndSquare.ext (funext (fun x => (X₁.restrict_id _ x).symm))
    (funext (fun x => (X₂.restrict_id _ x).symm))

end HomotopyHypothesis.CategoryTheory
