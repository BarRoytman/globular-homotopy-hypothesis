import HomotopyHypothesis.Prerequisites.Category
import HomotopyHypothesis.Prerequisites.Squares
import HomotopyHypothesis.Prerequisites.ChainSteps

/-!
# Full subcategories

This file formalizes the section "Full subcategories" (`sec:fullsub`) of the Prerequisites
chapter: full subcategories (blueprint `def:full-subcategory`, `rem:full-subcategory`), their
inclusion functors (`def:full-subcategory-inclusion`), colimits and limits in a full subcategory
(`lem:fullsub-colimit`, `lem:fullsub-limit`, and for chains given by their stages and steps
`lem:fullsub-chain-colimit`). The category of models of a globular extension is the full
subcategory of presheaves on the models.

A colimit cocone in the ambient category of a diagram of objects of the full subcategory, whose
vertex lies in the full subcategory, is a colimit cocone there (`fullSub_isColimit`), and dually
for limits (`fullSub_isLimit`): the cocones and cones in the full subcategory are those of the
ambient category whose vertex lies in it, with the same legs. The same holds for colimit cocones
of chains given by their stages and steps (`fullSub_isChainColimit`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Full subcategory** (blueprint `def:full-subcategory`): the category whose objects are the
objects `X` of `C` with `P(X)`, with the morphisms, identities and composition of `C`. An object
is a pair of an object of `C` and a proof of `P` (`rem:full-subcategory`). -/
def fullSub (C : Category.{u}) (P : C.Obj → Prop) : Category.{u} where
  Obj := {X : C.Obj // P X}
  Hom X Y := C.Hom X.val Y.val
  id X := C.id X.val
  comp g f := C.comp g f
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc h g f := C.assoc h g f

/-- **The inclusion functor of a full subcategory** (blueprint `def:full-subcategory-inclusion`):
the functor from the full subcategory of `C` on the objects satisfying `P` to `C` that sends an
object to its underlying object of `C` and a morphism to itself. -/
def fullSubIncl (C : Category.{u}) (P : C.Obj → Prop) : Functor (fullSub C P) C where
  obj X := X.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

universe v

/-- **Colimits in a full subcategory** (blueprint `lem:fullsub-colimit`): for a functor
`F : J → Full(C, P)` and a colimit cocone `c` of `incl ∘ F` in `C` whose vertex satisfies `P`, the
cocone under `F` with the same vertex and the same legs is a colimit cocone in `Full(C, P)`. A
cocone under `F` in `Full(C, P)` is a cocone under `incl ∘ F` in `C`, with the same legs, and the
mediating morphism of `c` is a morphism of `Full(C, P)`. -/
theorem fullSub_isColimit {C : Category.{u}} {P : C.Obj → Prop} {J : Category.{v}}
    {F : Functor J (fullSub C P)} {c : Cocone (Functor.comp (fullSubIncl C P) F)}
    (hc : IsColimit c) (hP : P c.pt) :
    IsColimit (F := F) { pt := ⟨c.pt, hP⟩, leg := c.leg, leg_comp := c.leg_comp } :=
  fun d => hc { pt := d.pt.val, leg := d.leg, leg_comp := d.leg_comp }

/-- **Limits in a full subcategory** (blueprint `lem:fullsub-limit`): for a functor
`F : J → Full(C, P)` and a limit cone `c` over `incl ∘ F` in `C` whose vertex satisfies `P`, the
cone over `F` with the same vertex and the same legs is a limit cone in `Full(C, P)`. It is the
dual of `fullSub_isColimit`, written by hand. -/
theorem fullSub_isLimit {C : Category.{u}} {P : C.Obj → Prop} {J : Category.{v}}
    {F : Functor J (fullSub C P)} {c : Cone (Functor.comp (fullSubIncl C P) F)}
    (hc : IsLimit c) (hP : P c.pt) :
    IsLimit (F := F) { pt := ⟨c.pt, hP⟩, leg := c.leg, comp_leg := c.comp_leg } :=
  fun d => hc { pt := d.pt.val, leg := d.leg, comp_leg := d.comp_leg }

/-- **Colimits of chains in a full subcategory** (blueprint `lem:fullsub-chain-colimit`): for
objects `X_n` of `Full(C, P)`, morphisms `x_n : X_n → X_{n+1}` of `Full(C, P)` and morphisms
`λ_n : X_n → B` of `C` that are a colimit cocone of the chain in `C`
(`def:chain-colimit-unbundled`), with `B` satisfying `P`, the `λ_n` are a colimit cocone of the
chain in `Full(C, P)`. The cocone equations and the families of morphisms compatible with the steps
are the same in both categories, and so are the mediating morphisms. -/
theorem fullSub_isChainColimit {C : Category.{u}} {P : C.Obj → Prop}
    {obj : Nat → (fullSub C P).Obj} {step : (n : Nat) → (fullSub C P).Hom (obj n) (obj (n + 1))}
    {B : C.Obj} {ℓ : (n : Nat) → C.Hom (obj n).val B}
    (h : IsChainColimit (C := C) (fun n => (obj n).val) step ℓ) (hB : P B) :
    IsChainColimit (C := fullSub C P) obj step (B := ⟨B, hB⟩) ℓ :=
  ⟨h.leg_step, fun W e he => h.universal W.val e he⟩

/-- The objects of the full subcategory of `C` on the objects satisfying `P` are the objects `X`
of `C` with `P(X)`, as elements of the subtype `{X : C.Obj // P X}`, by definition
(`def:full-subcategory`; no blueprint node of its own). -/
theorem fullSub_Obj (C : Category.{u}) (P : C.Obj → Prop) :
    (fullSub C P).Obj = {X : C.Obj // P X} := rfl

/-- The morphisms `X → Y` of the full subcategory of `C` on the objects satisfying `P` are the
morphisms of `C` between the underlying objects of `X` and `Y`, by definition
(`def:full-subcategory`; no blueprint node of its own). -/
theorem fullSub_Hom (C : Category.{u}) (P : C.Obj → Prop) (X Y : (fullSub C P).Obj) :
    (fullSub C P).Hom X Y = C.Hom X.val Y.val := rfl

/-- Composition in the full subcategory of `C` on the objects satisfying `P` is composition in
`C`, by definition (`def:full-subcategory`; no blueprint node of its own). -/
theorem fullSub_comp (C : Category.{u}) (P : C.Obj → Prop) {X Y Z : (fullSub C P).Obj}
    (g : (fullSub C P).Hom Y Z) (f : (fullSub C P).Hom X Y) :
    (fullSub C P).comp g f = C.comp g f := rfl

end HomotopyHypothesis.CategoryTheory
