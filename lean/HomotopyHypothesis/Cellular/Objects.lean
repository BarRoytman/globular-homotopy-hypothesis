import HomotopyHypothesis.Cellular.Lift
import HomotopyHypothesis.Globular.TableCocone

/-!
# Relative cellular morphisms are bijective on objects

This file formalizes the section "Objects of relative cellular morphisms"
(`sec:rel-cellular-objects`, chapter/cellular/objects.tex) of the blueprint chapter "Cellular
globular extensions", up to cor:tabular-of-rel-cellular: lem:filling-object-functions,
lem:bijective-of-object-functions, lem:filling-bijective, lem:rel-cellular-object-functions,
thm:rel-cellular-bijective (with rem:rel-cellular-bijective) and cor:tabular-of-rel-cellular.

Every test is against an indiscrete globular extension `Ind(A, g)` (Globular/Indiscrete.lean):
the indiscrete category on a set `A`, with the `n`-globe sent to `g(n)`. A morphism of
globular extensions into it is the same as a function on objects compatible with the globes,
and every parallel pair of it has exactly one filler. So the universal property of a morphism
adjoining fillers, and that of the colimit of a tower, become statements about functions on
objects: along `F : E → E'`, every function `f` on the objects of `E` with `f(ι(Dₙ)) = g(n)` is
`f' ∘ F` for exactly one function `f'` on the objects of `E'` with `f'(ι(Dₙ)) = g(n)`
(`IsFilling.exists_unique_objFun` for one step, `IsRelativeCellular.exists_unique_objFun` for a
relative cellular morphism, through the lifting lemma of Cellular/Lift.lean). That unique
extension of functions on objects alone implies bijectivity on objects
(`obj_bijective_of_exists_unique_objFun`): testing with the objects of the source and the
identity gives a retraction `r`, and testing with the objects of the target and `F` itself
shows `F ∘ r = id`, since both extend `F`.

Surjectivity could also be proved by testing the universal property against the full
subextension of the target on the objects in the image of `F`; that test needs the table
colimits of the subextension, the corestriction of `F` to it and the transport of the fillers
into it, and the second indiscrete test avoids all three (rem:rel-cellular-bijective).

Consequence: the target of a relative cellular morphism out of a tabular extension is
tabular (`IsTabular.of_isRelativeCellular`), because a morphism surjective on objects carries
tabularity (Globular/TableCocone.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Functions on objects extend along a morphism adjoining fillers (blueprint
lem:filling-object-functions). Let `F : E → E'` be a morphism of globular extensions adjoining
fillers (def:is-filling), `A` a set, `g : ℕ → A` a function, and `f` a function from the
objects of `E` to `A` with `f(ι(Dₙ)) = g(n)` for every `n`. Then there is exactly one function
`f'` from the objects of `E'` to `A` with `f'(ι(Dₙ)) = g(n)` for every `n` and `f'(F(a)) = f(a)`
for every object `a` of `E`. Test the universal property of `F` (def:is-filling-by) against
`Ind(A, g)`, where a morphism is its function on objects (lem:indiscrete-ext-hom) and the
fillers of all pairs are the unique morphisms from the globes (`indiscreteFillers`): the
object function of an extension of `toIndiscrete E f` along `F` is `f'`; for any other such
`f''`, the morphism `toIndiscrete E' f''` extends `toIndiscrete E f` along `F` as well, with the
same fillers, so it is that extension, by the uniqueness clause. -/
theorem IsFilling.exists_unique_objFun {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : IsFilling F) {A : Type} (g : Nat → A) (f : E.cat.Obj → A)
    (hf : ∀ n : Nat, f (E.incl.obj n) = g n) :
    ∃ f' : E'.cat.Obj → A,
      ((∀ n : Nat, f' (E'.incl.obj n) = g n) ∧ ∀ a : E.cat.Obj, f' (F.obj a) = f a) ∧
        ∀ f'' : E'.cat.Obj → A,
          ((∀ n : Nat, f'' (E'.incl.obj n) = g n) ∧ ∀ a : E.cat.Obj, f'' (F.obj a) = f a) →
            f'' = f' := by
  refine Exists.elim hF (fun K hK => ?_)
  have hu := hK (indiscreteExt A g) (toIndiscrete E f hf) (indiscreteFillers K _)
  refine Exists.elim hu.left (fun U hU => ?_)
  refine Exists.elim hU (fun hUF _ => ?_)
  refine ⟨U.functor.obj, ⟨fun n => U.obj_incl n, fun a => Functor.obj_eq_of_eq hUF a⟩, ?_⟩
  intro f'' hf''
  have hext : Extends K (indiscreteFillers K (toIndiscrete E f hf))
      (toIndiscrete E' f'' hf''.left) :=
    ⟨indiscreteCat_functor_ext _ _ (funext hf''.right), fun _ => rfl⟩
  have hfu : toIndiscrete E' f'' hf''.left = U := hu.right _ _ hext hU
  exact congrArg (fun V : GlobularFunctor E' (indiscreteExt A g) => V.functor.obj) hfu

/-- Unique extension of functions on objects gives bijectivity (blueprint
lem:bijective-of-object-functions). Let `F : E → E'` be a morphism of globular extensions
such that, for every set `A`, every function `g : ℕ → A` and every function `f` from the
objects of `E` to `A` with `f(ι(Dₙ)) = g(n)` for every `n`, there is exactly one function `f'`
from the objects of `E'` to `A` with `f'(ι(Dₙ)) = g(n)` for every `n` and `f'(F(a)) = f(a)` for
every object `a` of `E`. Then there is a function `r` from the objects of `E'` to those of `E`
with `r(F(a)) = a` and `F(r(b)) = b` for all objects `a` of `E` and `b` of `E'`. With `A` the
objects of `E`, `g` the globes of `E` and `f` the identity, the extension is a retraction `r`
of `F`. With `A` the objects of `E'`, `g` the globes of `E'` and `f = F`, both the identity and
`F ∘ r` are extensions, so they are equal. -/
theorem obj_bijective_of_exists_unique_objFun {E E' : GlobularExtension}
    (F : GlobularFunctor E E')
    (hu : ∀ (A : Type) (g : Nat → A) (f : E.cat.Obj → A), (∀ n : Nat, f (E.incl.obj n) = g n) →
      ∃ f' : E'.cat.Obj → A,
        ((∀ n : Nat, f' (E'.incl.obj n) = g n) ∧ ∀ a : E.cat.Obj, f' (F.obj a) = f a) ∧
          ∀ f'' : E'.cat.Obj → A,
            ((∀ n : Nat, f'' (E'.incl.obj n) = g n) ∧ ∀ a : E.cat.Obj, f'' (F.obj a) = f a) →
              f'' = f') :
    ∃ r : E'.cat.Obj → E.cat.Obj,
      (∀ a : E.cat.Obj, r (F.obj a) = a) ∧ ∀ b : E'.cat.Obj, F.obj (r b) = b := by
  refine Exists.elim (hu E.cat.Obj E.incl.obj (fun a => a) (fun _ => rfl)) (fun r hr => ?_)
  refine ⟨r, hr.left.right, ?_⟩
  refine Exists.elim (hu E'.cat.Obj E'.incl.obj F.functor.obj (fun n => F.obj_incl n))
    (fun s hs => ?_)
  have h1 : (fun b => b) = s := hs.right _ ⟨fun _ => rfl, fun _ => rfl⟩
  have h2 : (fun b => F.obj (r b)) = s :=
    hs.right _ ⟨fun n => Eq.trans (congrArg F.functor.obj (hr.left.left n)) (F.obj_incl n),
      fun a => congrArg F.functor.obj (hr.left.right a)⟩
  intro b
  exact congrFun (Eq.trans h2 h1.symm) b

/-- A morphism adjoining fillers is bijective on objects (blueprint lem:filling-bijective, first
sentence). For a morphism `F : E → E'` of globular extensions that adjoins fillers
(def:is-filling) there is a function `r` from the objects of `E'` to those of `E` with
`r(F(a)) = a` and `F(r(b)) = b` for all objects `a` of `E` and `b` of `E'`. It follows from
lem:filling-object-functions and lem:bijective-of-object-functions. -/
theorem IsFilling.exists_objInv {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : IsFilling F) :
    ∃ r : E'.cat.Obj → E.cat.Obj,
      (∀ a : E.cat.Obj, r (F.obj a) = a) ∧ ∀ b : E'.cat.Obj, F.obj (r b) = b :=
  obj_bijective_of_exists_unique_objFun F (fun _ g f hf => hF.exists_unique_objFun g f hf)

/-- A morphism adjoining fillers is injective on objects (blueprint lem:filling-bijective, last
sentence). For a morphism `F : E → E'` of globular extensions that adjoins fillers, `F(a) = F(b)`
implies `a = b`, by the retraction of `IsFilling.exists_objInv`. -/
theorem IsFilling.obj_injective {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : IsFilling F) : Function.Injective F.functor.obj := by
  intro a b hab
  refine Exists.elim hF.exists_objInv (fun r hr => ?_)
  exact Eq.trans (hr.left a).symm (Eq.trans (congrArg r hab) (hr.left b))

/-- A morphism adjoining fillers is surjective on objects (blueprint lem:filling-bijective, last
sentence). For a morphism `F : E → E'` of globular extensions that adjoins fillers, every object
`b` of `E'` is `F(r(b))` for the function `r` of `IsFilling.exists_objInv`. -/
theorem IsFilling.obj_surjective {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : IsFilling F) : Function.Surjective F.functor.obj := by
  intro b
  refine Exists.elim hF.exists_objInv (fun r hr => ?_)
  exact ⟨r b, hr.right b⟩

section Tower

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- Functions on objects extend along a relative cellular morphism (blueprint
lem:rel-cellular-object-functions). Let `F : C → D` be a relative cellular morphism
(def:is-rel-cellular), `A` a set, `g : ℕ → A` a function, and `f` a function from the objects
of `C` to `A` with `f(ι(Dₙ)) = g(n)` for every `n`. Then there is exactly one function `f'` from
the objects of `D` to `A` with `f'(ι(Dₙ)) = g(n)` for every `n` and `f'(F(a)) = f(a)` for every
object `a` of `C`. Existence: by the lifting lemma (thm:lift-rel-cellular), `toIndiscrete C f`
extends along `F` into `Ind(A, g)`, which has fillers (lem:indiscrete-has-fillers). Uniqueness:
fix a presentation of `F`, with legs `λ_n : C_n → D`. Another extension `f''` agrees with `f'`
after every leg, by induction on the stage with the uniqueness of
lem:filling-object-functions for each step; so the morphisms `toIndiscrete D f''` and
`toIndiscrete D f'` agree after every leg, and are equal because `D` is a colimit of the tower
(lem:chain-colimit-hom-ext). -/
theorem IsRelativeCellular.exists_unique_objFun (hF : IsRelativeCellular F) {A : Type}
    (g : Nat → A) (f : C.cat.Obj → A) (hf : ∀ n : Nat, f (C.incl.obj n) = g n) :
    ∃ f' : D.cat.Obj → A,
      ((∀ n : Nat, f' (D.incl.obj n) = g n) ∧ ∀ a : C.cat.Obj, f' (F.obj a) = f a) ∧
        ∀ f'' : D.cat.Obj → A,
          ((∀ n : Nat, f'' (D.incl.obj n) = g n) ∧ ∀ a : C.cat.Obj, f'' (F.obj a) = f a) →
            f'' = f' := by
  refine Nonempty.elim hF (fun P => ?_)
  refine Exists.elim (IsRelativeCellular.exists_extension ⟨P⟩ (indiscreteExt_hasFillers A g)
    (toIndiscrete C f hf)) (fun U hU => ?_)
  refine ⟨U.functor.obj, ⟨fun n => U.obj_incl n,
    fun a => Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor hU) a⟩, ?_⟩
  intro f'' hf''
  have hU' : ∀ a : C.cat.Obj, U.obj (F.obj a) = f a :=
    fun a => Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor hU) a
  -- The uniqueness half: `f''` and the function of `U` agree on the image of every leg
  -- `λ_n`, by induction on `n`, with the uniqueness of lem:filling-object-functions at step `n`.
  have hstage : ∀ n : Nat, ∀ a : (P.tower.chain.obj n).cat.Obj,
      f'' ((P.cocone.leg n).obj a) = U.obj ((P.cocone.leg n).obj a) := by
    intro n
    induction n with
    | zero =>
      intro a
      have hF0 : (P.cocone.leg 0).obj a = F.obj a :=
        Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor P.leg_zero) a
      rw [hF0]
      exact Eq.trans (hf''.right a) (hU' a).symm
    | succ n ih =>
      have hstep : ∀ b : (P.tower.chain.obj n).cat.Obj,
          (P.cocone.leg (n + 1)).obj ((P.tower.chain.step n).obj b) = (P.cocone.leg n).obj b :=
        fun b => Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (P.cocone.leg_step n)) b
      refine Exists.elim (IsFilling.exists_unique_objFun ⟨_, P.tower.free n⟩ g
        (fun b => U.obj ((P.cocone.leg n).obj b))
        (fun k => Eq.trans (congrArg U.functor.obj ((P.cocone.leg n).obj_incl k)) (U.obj_incl k)))
        (fun f₀ hf₀ => ?_)
      have h1 : (fun a => f'' ((P.cocone.leg (n + 1)).obj a)) = f₀ :=
        hf₀.right _ ⟨fun k => Eq.trans (congrArg f'' ((P.cocone.leg (n + 1)).obj_incl k))
            (hf''.left k),
          fun b => Eq.trans (congrArg f'' (hstep b)) (ih b)⟩
      have h2 : (fun a => U.obj ((P.cocone.leg (n + 1)).obj a)) = f₀ :=
        hf₀.right _ ⟨fun k => Eq.trans (congrArg U.functor.obj ((P.cocone.leg (n + 1)).obj_incl k))
            (U.obj_incl k),
          fun b => congrArg U.functor.obj (hstep b)⟩
      intro a
      exact congrFun (Eq.trans h1 h2.symm) a
  have hext : toIndiscrete D f'' hf''.left = U :=
    ChainFrom.CoconeAt.IsColimit.hom_ext P.isColimit _ _
      (fun n => indiscreteExt_hom_ext _ _ (fun a => hstage n a))
  exact congrArg (fun V : GlobularFunctor D (indiscreteExt A g) => V.functor.obj) hext

/-- Relative cellular morphisms are bijective on objects (blueprint thm:rel-cellular-bijective,
first sentence). For a relative cellular morphism `F : C → D` (def:is-rel-cellular) there is a
function `r` from the objects of `D` to those of `C` with `r(F(a)) = a` and `F(r(b)) = b` for
all objects `a` of `C` and `b` of `D`. It follows from lem:rel-cellular-object-functions and
lem:bijective-of-object-functions. -/
theorem IsRelativeCellular.exists_objInv (hF : IsRelativeCellular F) :
    ∃ r : D.cat.Obj → C.cat.Obj,
      (∀ a : C.cat.Obj, r (F.obj a) = a) ∧ ∀ b : D.cat.Obj, F.obj (r b) = b :=
  obj_bijective_of_exists_unique_objFun F (fun _ g f hf => hF.exists_unique_objFun g f hf)

/-- A relative cellular morphism is injective on objects (part of blueprint
thm:rel-cellular-bijective). For a relative cellular morphism `F : C → D`, `F(a) = F(b)` implies
`a = b`, by the retraction of `IsRelativeCellular.exists_objInv`. -/
theorem IsRelativeCellular.obj_injective (hF : IsRelativeCellular F) :
    Function.Injective F.functor.obj := by
  intro a b hab
  refine Exists.elim hF.exists_objInv (fun r hr => ?_)
  exact Eq.trans (hr.left a).symm (Eq.trans (congrArg r hab) (hr.left b))

/-- A relative cellular morphism is surjective on objects (part of blueprint
thm:rel-cellular-bijective). For a relative cellular morphism `F : C → D`, every object `b` of
`D` is `F(r(b))` for the function `r` of `IsRelativeCellular.exists_objInv`. -/
theorem IsRelativeCellular.obj_surjective (hF : IsRelativeCellular F) :
    Function.Surjective F.functor.obj := by
  intro b
  refine Exists.elim hF.exists_objInv (fun r hr => ?_)
  exact ⟨r b, hr.right b⟩

/-- Tabularity along a relative cellular morphism (blueprint cor:tabular-of-rel-cellular). For a
relative cellular morphism `F : C → D` with `C` tabular (def:tabular), `D` is tabular: `F` is
surjective on objects (thm:rel-cellular-bijective), and tabularity passes along every morphism
surjective on objects (lem:tabular-of-obj-surjective). The form that the blueprint's tag names is
`isTabular_of_isRelativeCellular` (Cellular/Main.lean). -/
theorem IsTabular.of_isRelativeCellular (hF : IsRelativeCellular F) (hC : IsTabular C) :
    IsTabular D :=
  IsTabular.of_obj_surjective hF.obj_surjective hC

end Tower

end HomotopyHypothesis.Globular
