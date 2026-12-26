import HomotopyHypothesis.Restriction.EndExtension

/-!
# The model of a morphism into restriction functions

This file formalizes the second part of the blueprint section "Restriction functions of a
model" (`sec:end-extension`, chapter/restriction/endo.tex) of the chapter "Restriction and free
models": `def:presheaf-of-end`, `lem:model-of-end`, `def:model-of-end` and
`rem:model-of-end-encoding`.

Let `F : E → D` be a morphism of globular extensions, `X` a model of `E` and
`V : D → End(X)` a morphism of globular extensions with `V ∘ F = X̂` as functors. Evaluation
restricted along `V` is the presheaf `ev_X ∘ V` on `D`, with `(ev_X ∘ V)(d) = X(V d)` and
restriction along `f` the function `V(f)` (`presheafOfEnd`). Its restriction along `F` is `X`
itself, as presheaves (`restrictAlong_presheafOfEnd`): `F^*(ev_X ∘ V) = ev_X ∘ (V ∘ F)`
and `ev_X ∘ X̂ = X`, both by definition. So `ev_X ∘ V` is a model of `D` by
`lem:model-restrict-iff` (`modelOfEnd`). The equation `V ∘ F = X̂` gives `V(F a) = a` for every
object `a` of `E`, and restriction `X(t_a)` along the transport `t_a : V(F a) → a` is the
component at `a` of an isomorphism of models `X ≅ F^*(ev_X ∘ V)` (`modelOfEndIso`). Its
naturality is the equation `V ∘ F = X̂` read at a morphism `f` of `E` and an element: `V(F f)`
is `X(f)` through the transports (`map_apply_of_comp_eq`). The equation
`F^*(ev_X ∘ V) = X` holds only through the equation of functors `V ∘ F = X̂`, not by
definition; the isomorphism makes its components explicit.

Later files compute with the two definitions as they stand: the underlying presheaf of
`modelOfEnd F V hV` is `(endEval X.val).restrictAlong V.functor` (`modelOfEnd_val`), and the
component at `a` of `modelOfEndIso F V hV` is restriction along the transport of `V(F a) = a`
(`modelOfEndIso_hom_app`). Both hold by definition and have no blueprint node of their own
(`rem:model-of-end-encoding`).

## Background

Recall from Prerequisites/EndCat.lean that `endEval X` is evaluation `ev_X`, the presheaf on
`End(X)` with `ev_X(a) = X(a)` and `ev_X(u) = u`, and from Restriction/EndExtension.lean that
`endExt X` is `End(X)` as a globular extension and `endFunctor X.val` the functor `X̂`. For an
equation `h : G = H` of functors, `Functor.obj_eq_of_eq h a : G(a) = H(a)`
(Prerequisites/Category.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E D : GlobularExtension} (F : GlobularFunctor E D) {X : Mod E}

/-- **The presheaf of a morphism into restriction functions** (blueprint
`def:presheaf-of-end`). For a morphism of globular extensions `V : D → End(X)`, the presheaf
`ev_X ∘ V` on `D`: evaluation restricted along `V`, with the set `X(V d)` at `d` and the function
`V(f)` as restriction map along `f`. -/
def presheafOfEnd (V : GlobularFunctor D (endExt X)) : Presheaf D.cat :=
  (endEval X.val).restrictAlong V.functor

/-- **The restriction of evaluation along a morphism into restriction functions** (blueprint
`lem:model-of-end` (1)). If `V ∘ F = X̂`, the restriction of `ev_X ∘ V` along `F` is `X`, as
presheaves: it is `ev_X ∘ (V ∘ F) = ev_X ∘ X̂ = X`. -/
theorem restrictAlong_presheafOfEnd (V : GlobularFunctor D (endExt X))
    (hV : Functor.comp V.functor F.functor = endFunctor X.val) :
    (presheafOfEnd V).restrictAlong F.functor = X.val :=
  congrArg (fun G => (endEval X.val).restrictAlong G) hV

/-- **The model of a morphism into restriction functions** (blueprint `def:model-of-end`).
For a morphism `F : E → D` of globular extensions, a model `X` of `E` and a morphism
`V : D → End(X)` with `V ∘ F = X̂`, the presheaf `ev_X ∘ V` is a model of `D`: its restriction
along `F` is the model `X` (`restrictAlong_presheafOfEnd`), and a presheaf whose restriction is a
model is a model (`lem:model-restrict-iff`). -/
def modelOfEnd (V : GlobularFunctor D (endExt X))
    (hV : Functor.comp V.functor F.functor = endFunctor X.val) : Mod D :=
  ⟨presheafOfEnd V, (isModel_restrictAlong_iff F (presheafOfEnd V)).mp
    (Eq.mpr (congrArg (IsModel E) (restrictAlong_presheafOfEnd F V hV)) X.property)⟩

/-- The underlying presheaf of the model of `V` is `ev_X ∘ V`. It holds by definition and has
no blueprint node of its own (`rem:model-of-end-encoding`). -/
theorem modelOfEnd_val (V : GlobularFunctor D (endExt X))
    (hV : Functor.comp V.functor F.functor = endFunctor X.val) :
    (modelOfEnd F V hV).val = (endEval X.val).restrictAlong V.functor := rfl

/-- **The equation `V ∘ F = X̂` at a morphism and an element** (blueprint
`lem:model-of-end` (2)). For a morphism `f : a → b` of `E` and `x ∈ X(b)`, the function
`V(F f) : X(V(F b)) → X(V(F a))` satisfies `V(F f)(X(t_b)(x)) = X(t_a)(X(f)(x))`, where
`t_a : V(F a) → a` is the transport morphism of the equation `V(F a) = a`. It is the equation of
functors at `f`, with the transport morphisms of `End(X)` written as restriction maps along
transport morphisms of `E` (`endExt_eqToHom`). -/
theorem map_apply_of_comp_eq (V : GlobularFunctor D (endExt X))
    (hV : Functor.comp V.functor F.functor = endFunctor X.val) {a b : E.cat.Obj}
    (f : E.cat.Hom a b) (x : X.val.obj b) :
    V.functor.map (F.functor.map f)
        (X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV b)) x)
      = X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV a)) (X.val.restrict f x) := by
  have hm := congrFun (Functor.map_eq_of_eq hV f) x
  rw [endExt_eqToHom X, endExt_eqToHom X] at hm
  exact hm

/-- **The isomorphism of the model of a morphism into restriction functions** (blueprint
`def:model-of-end`). For `V ∘ F = X̂`, the isomorphism of models `e_V : X ≅ F^*(ev_X ∘ V)` whose
component at `a` is the restriction map `X(t_a)` along the transport morphism `t_a : V(F a) → a`
of `V(F a) = a`; its inverse is the restriction map along the transport morphism of the reverse
equation. Naturality of both is `map_apply_of_comp_eq`. They are inverse to each other because a
transport morphism followed by the transport morphism of the reverse equation is an
identity. -/
def modelOfEndIso (V : GlobularFunctor D (endExt X))
    (hV : Functor.comp V.functor F.functor = endFunctor X.val) :
    Iso (C := modelCat E) X (restrictModel F (modelOfEnd F V hV)) where
  hom :=
    { app := fun a x => X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV a)) x
      naturality := fun f x => (map_apply_of_comp_eq F V hV f x).symm }
  inv :=
    { app := fun a x => X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV a).symm) x
      naturality := fun {a b} f x => by
        have hx := map_apply_of_comp_eq F V hV f
          (X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV b).symm) x)
        have hb : X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV b))
            (X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV b).symm) x) = x :=
          Presheaf.restrict_eqToHom_symm X.val (Functor.obj_eq_of_eq hV b) x
        have hx' : V.functor.map (F.functor.map f) x
            = X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV a))
                (X.val.restrict f
                  (X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV b).symm) x)) :=
          Eq.trans (congrArg (V.functor.map (F.functor.map f)) hb).symm hx
        show X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV a).symm)
            (V.functor.map (F.functor.map f) x)
          = X.val.restrict f
              (X.val.restrict (eqToHom (C := E.cat) (Functor.obj_eq_of_eq hV b).symm) x)
        refine Eq.trans (congrArg (X.val.restrict (eqToHom (C := E.cat)
          (Functor.obj_eq_of_eq hV a).symm)) hx') ?_
        exact Presheaf.restrict_eqToHom_symm X.val (Functor.obj_eq_of_eq hV a).symm _ }
  inv_hom := PresheafHom.ext (fun a x =>
    Eq.trans (X.val.restrict_comp _ _ x).symm
      (Eq.trans (congrArg (fun t => X.val.restrict t x) (eqToHom_comp_symm _))
        (X.val.restrict_id _ x)))
  hom_inv := PresheafHom.ext (fun a x =>
    Eq.trans (X.val.restrict_comp _ _ x).symm
      (Eq.trans (congrArg (fun t => X.val.restrict t x) (eqToHom_symm_comp _))
        (X.val.restrict_id _ x)))

/-- The component at `a` of the isomorphism `e_V : X ≅ F^*(ev_X ∘ V)` is the restriction map
along the transport morphism of `V(F a) = a`. It holds by definition and has no blueprint node
of its own (`rem:model-of-end-encoding`). -/
theorem modelOfEndIso_hom_app (V : GlobularFunctor D (endExt X))
    (hV : Functor.comp V.functor F.functor = endFunctor X.val) (a : E.cat.Obj)
    (x : X.val.obj a) :
    (modelOfEndIso F V hV).hom.app a x = X.val.restrict (eqToHom (Functor.obj_eq_of_eq hV a)) x :=
  rfl

end HomotopyHypothesis.Model
