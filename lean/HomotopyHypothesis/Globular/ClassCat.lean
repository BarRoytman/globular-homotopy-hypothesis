import HomotopyHypothesis.Globular.Whisker
import HomotopyHypothesis.Globular.Extension
import HomotopyHypothesis.Prerequisites.Chain

/-!
# Globular extensions up to two-cells

This file formalizes the category `GExt` with an overline of globular extensions up to two-cells and
the quotient functor to it (blueprint `def:ext-class`, `def:ext-up-to`, `def:class-functor`, in
section `sec:ext-up-to`). Its objects are the globular extensions. Its morphisms `E → E'`
(`ExtClass E E'`) are the classes `[F]` (`F.cls`) of the morphisms `F : E → E'` of globular
extensions under the relation "joined". The composite of classes is `[G] ∘ [F] = [G ∘ F]`, well
defined because joined morphisms compose to joined morphisms (blueprint `lem:joined-comp`), and the
identity of `E` is `[id_E]`. The quotient functor `clsFunctor` is the identity on objects and sends
`F` to `[F]`. It carries a chain of globular extensions to the chain of the classes of its steps
(`ChainFrom.cls`) and a cocone under the chain to the cocone of the classes of its legs
(`ChainFrom.CoconeAt.cls`). Colimits of chains and isomorphisms in this category are the general
notions of the Prerequisites chapter, applied to it.

As blueprint `rem:ext-up-to-quotient` says, the hom-sets are the quotients
`Quotient (joinedSetoid E E')` of Lean core by the equivalence relation "joined". Two morphisms have
the same class exactly when they are joined (`GlobularFunctor.cls_eq_iff`); the direction from equal
classes to joined morphisms is `Quotient.exact`, which needs that "joined" is an equivalence
relation. Every class is the class of a morphism (`ExtClass.exists_rep`). The laws of `extClassCat`
hold on representatives by definition, since those of the category of globular extensions do.

## Background

Recall from `Globular/Extension.lean` that `extCat` is the category of globular extensions and their
morphisms (blueprint `def:ext-cat`), with composite `G ∘ F` written `GlobularFunctor.comp G F` and
identity `GlobularFunctor.id E`. Recall from `Globular/Whisker.lean` that two morphisms
`F, G : E → E'` are joined (`Joined F G`, blueprint `def:joined`) when there is a two-cell `F ⇒ G`,
and that `joinedSetoid E E'` is this equivalence relation. A `LargeCategory` is a category whose
objects form a type of the universe `Type 1`, as the globular extensions do, with hom-sets in
`Type`. Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom C X` (blueprint
`def:chain`) has objects `c.obj n`, with `c.obj 0 = X`, and steps
`c.step n : c.obj n → c.obj (n + 1)`, and that a cocone `d : c.CoconeAt L` with vertex `L`
(blueprint `def:chain-cocone`) is a family of legs `d.leg n : c.obj n → L` with
`d.leg (n + 1) ∘ c.step n = d.leg n`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The morphisms of globular extensions up to two-cells (blueprint `def:ext-class`): for globular
extensions `E` and `E'`, the classes of the morphisms `E → E'` under the relation "joined". -/
def ExtClass (E E' : GlobularExtension) : Type :=
  Quotient (joinedSetoid E E')

/-- The class `[F]` of a morphism `F : E → E'` of globular extensions (blueprint
`def:ext-class`). -/
def GlobularFunctor.cls {E E' : GlobularExtension} (F : GlobularFunctor E E') : ExtClass E E' :=
  Quotient.mk (joinedSetoid E E') F

/-- Equal classes are joined morphisms (blueprint `def:ext-class`, `rem:ext-up-to-quotient`): for
morphisms `F, G : E → E'` of globular extensions, `[F] = [G]` if and only if `F` and `G` are
joined. -/
theorem GlobularFunctor.cls_eq_iff {E E' : GlobularExtension} (F G : GlobularFunctor E E') :
    F.cls = G.cls ↔ Joined F G :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The composite of classes (blueprint `def:ext-class`): for classes `g` of morphisms `E' → E''`
and `f` of morphisms `E → E'`, the class `g ∘ f` of morphisms `E → E''`, with `[G] ∘ [F] = [G ∘ F]`.
It is well defined because joined morphisms compose to joined morphisms (blueprint
`lem:joined-comp`). -/
def ExtClass.comp {E E' E'' : GlobularExtension} (g : ExtClass E' E'') (f : ExtClass E E') :
    ExtClass E E'' :=
  Quotient.lift₂ (fun (G : GlobularFunctor E' E'') (F : GlobularFunctor E E') =>
      (GlobularFunctor.comp G F).cls)
    (fun _ _ _ _ hG hF => Quotient.sound (Joined.comp hG hF)) g f

/-- For morphisms `G : E' → E''` and `F : E → E'` of globular extensions, `[G] ∘ [F] = [G ∘ F]`
(blueprint `def:ext-class`; unfolding equation). -/
theorem ExtClass.comp_cls {E E' E'' : GlobularExtension} (G : GlobularFunctor E' E'')
    (F : GlobularFunctor E E') : ExtClass.comp G.cls F.cls = (GlobularFunctor.comp G F).cls := rfl

/-- The category of globular extensions up to two-cells, `GExt` with an overline (blueprint
`def:ext-up-to`): its objects are the globular extensions, its morphisms `E → E'` the classes of
morphisms `E → E'` under "joined", its composite `[G] ∘ [F] = [G ∘ F]` and its identities the
classes `[id_E]`. The laws hold on representatives by definition. -/
def extClassCat : LargeCategory where
  Obj := GlobularExtension
  Hom := ExtClass
  id E := (GlobularFunctor.id E).cls
  comp g f := ExtClass.comp g f
  id_comp f := Quotient.inductionOn f (fun _ => rfl)
  comp_id f := Quotient.inductionOn f (fun _ => rfl)
  assoc h g f := Quotient.inductionOn₃ h g f (fun _ _ _ => rfl)

/-- Composition in the category of globular extensions up to two-cells, on classes (blueprint
`def:ext-up-to`): for morphisms `G : E' → E''` and `F : E → E'` of globular extensions, the
composite of `[G]` and `[F]` in the category is `[G ∘ F]` (unfolding equation). -/
theorem extClassCat_comp_cls {E E' E'' : GlobularExtension} (G : GlobularFunctor E' E'')
    (F : GlobularFunctor E E') :
    extClassCat.comp (X := E) (Y := E') (Z := E'') G.cls F.cls
      = (GlobularFunctor.comp G F).cls := rfl

/-- The quotient functor (blueprint `def:class-functor`): the functor from the category of globular
extensions to the category of globular extensions up to two-cells that is the identity on objects
and sends a morphism `F` to its class `[F]`. -/
def clsFunctor : Functor extCat extClassCat where
  obj E := E
  map F := GlobularFunctor.cls F
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every class is the class of a morphism (blueprint `def:ext-class`, `rem:ext-up-to-quotient`):
for globular extensions `E`, `E'` and a class `f` of morphisms `E → E'`, there is a morphism
`F : E → E'` with `[F] = f`. -/
theorem ExtClass.exists_rep {E E' : GlobularExtension} (f : ExtClass E E') :
    ∃ F : GlobularFunctor E E', F.cls = f :=
  Quotient.exists_rep f

/-- The chain of classes of a chain of globular extensions (blueprint `def:class-functor`): for a
chain `c` of globular extensions starting at `E`, the chain in the category of globular
extensions up to two-cells with the same objects and with steps the classes `[x_n]` of the steps
`x_n` of `c`. -/
def _root_.HomotopyHypothesis.CategoryTheory.ChainFrom.cls {E : GlobularExtension}
    (c : ChainFrom extCat E) : ChainFrom extClassCat E where
  next := c.next
  step n := (c.step n).cls

/-- The cocone of classes (blueprint `def:class-functor`): for a chain `c` of globular extensions
starting at `E` and a cocone `d` under `c` with vertex `L`, the cocone under the chain of classes
`c.cls` with vertex `L` and legs the classes `[d_n]` of the legs of `d`. -/
def _root_.HomotopyHypothesis.CategoryTheory.ChainFrom.CoconeAt.cls {E L : GlobularExtension}
    {c : ChainFrom extCat E} (d : c.CoconeAt L) : c.cls.CoconeAt L where
  leg n := (d.leg n).cls
  leg_step n := congrArg GlobularFunctor.cls (d.leg_step n)

end HomotopyHypothesis.Globular
