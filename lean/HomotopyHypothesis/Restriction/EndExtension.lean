import HomotopyHypothesis.Prerequisites.EndSquare
import HomotopyHypothesis.Restriction.Restrict

/-!
# The globular extensions of restriction functions

This file formalizes the first part of the blueprint section "Restriction functions of a
model" (`sec:end-extension`, chapter/restriction/endo.tex) of the chapter "Restriction and
free models": `def:end-extension`, `lem:end-has-fillers`, `def:end-square-extension`,
`def:end-square-extension-projections`, `def:end-comparison` and `def:end-functor-globular`.
The model given by a morphism into `End(X)` is in Restriction/ModelOfEnd.lean.

Let `X` be a model of a globular extension `E`. The category `End(X)` of restriction
functions of `X`, with the functor `X̂ ∘ ι` from the globes, is a globular extension
(`endExt`): the diagram of a table has a colimit cocone `c` in `E`, `X` sends `c` to a limit
of sets because `X` is a model, and so `X̂(c)` is a colimit (`lem:end-colimit`). By that same
result `X̂` carries every colimit cocone of a table diagram to a colimit, so it is a morphism of
globular extensions `E → End(X)` (`endGlobular`). If `X` has no cells, then every parallel
pair of `End(X)` has a filler (`endExt_hasFillers`): the object of a pair has no elements,
since its source cell is a function from it into the empty set of cells.

For a morphism of models `β : X₁ → X₂`, the category `End(β)` of commuting squares over `β`
is likewise a globular extension and `β̂ : E → End(β)` a morphism of globular extensions
(`endSquareExt`, `endSquareGlobular`); the projections `End(β) → End(X_i)` are morphisms of
globular extensions (`endSquareFstGlobular`, `endSquareSndGlobular`): each carries the image
of one colimit cocone of every table diagram to a colimit, hence every colimit cocone of it
(`lem:colimit-map-of-map`).

For a morphism `F : E → E'` and a model `Y` of `E'`, the comparison `End(F^*Y) → End(Y)`,
`a ↦ F(a)` and the identity on morphisms (both are functions `Y(F b) → Y(F a)`), is a
morphism of globular extensions (`restrictEndFunctor`, `restrictEndGlobular`): it commutes with
the globes because `F` does, and it carries the image in `End(F^*Y)` of a colimit cocone `c`
of a table diagram of `E` to the image in `End(Y)` of `F(c)`, a colimit because `Y` sends
`F(c)` to a limit (`F^*Y` is a model). Only these two facts are used: no inverse of `F` on
objects is formed.

For a model `Y` of `E`, a morphism `G : E → D` of globular extensions and a functor
`U : D → End(Y)` with `U ∘ G = Ŷ`, `U` is a morphism of globular extensions `D → End(Y)`
(`globularOfEnd`), and the same holds for `End(β)` and `β̂` (`globularOfEndSquare`): `G`
carries a colimit cocone of each table diagram of `E` to a colimit, `U ∘ G = Ŷ` carries it to a
colimit, and so `U` carries every colimit cocone of that table diagram of `D` to a colimit.

A transport morphism of `End(X)` is the restriction map of `X` along the transport morphism of
`E` (`endExt_eqToHom`). On paper this is an identity (`rem:end-not-op`), and it has no
blueprint node of its own.

## Background

Recall from Restriction/Restrict.lean that `restrictModel F Y` is the restriction `F^*Y` of a
model `Y` of `E'` along `F : E → E'`, a model of `E` whose underlying presheaf is
`Y.val.restrictAlong F.functor`, with `F^*Y(a) = Y(F a)`; from Globular/Cell.lean that
`HasFillers W` says that every parallel pair of `W` has a filler; and from
Prerequisites/Colimit.lean that `IsColimit.map_of_map` (`lem:colimit-map-of-map`) says that a
functor carrying one colimit cocone of a diagram to a colimit carries every colimit cocone of
that diagram to a colimit.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The globular extension of restriction functions of a model** (blueprint
`def:end-extension`). For a model `X` of `E`, this is the category `End(X)` of restriction
functions of `X` with the functor `X̂ ∘ ι` from the globes, which sends `Dₙ` to the object
`ι(Dₙ)`. It is a globular extension because the diagram of each table has a colimit cocone in
`E`, which `X` sends to a limit, so that its image in `End(X)` is a colimit
(`lem:end-colimit`). -/
def endExt (X : Mod E) : GlobularExtension where
  cat := endCat X.val
  incl := Functor.comp (endFunctor X.val) E.incl
  table_colimit T := Exists.elim (E.table_colimit T) (fun c hc =>
    ⟨Cocone.map (endFunctor X.val) c, endFunctor_isColimit X.val (X.property T c hc)⟩)

/-- The transport morphism of `End(X)` of an equation of objects `a = b` is the restriction map
of `X` along the transport morphism of `E` of the same equation (no blueprint node; on paper an
identity, `rem:end-not-op`). This is `endCat_eqToHom`, restated with the objects typed as
objects of the globular extension `End(X)` so that it applies to rewriting there. -/
theorem endExt_eqToHom (X : Mod E) {a b : (endExt X).cat.Obj} (h : a = b) :
    eqToHom (C := (endExt X).cat) h = X.val.restrict (eqToHom (C := E.cat) h) :=
  endCat_eqToHom X.val h

/-- **A model as a morphism of globular extensions** (blueprint `def:end-extension`). The
model `X` is the morphism of globular extensions `X̂ : E → End(X)`. It commutes with the globes
by the choice of the functor from the globes of `End(X)`, and it carries every colimit cocone
of a table diagram to a colimit by `lem:end-colimit`, since the model `X` sends that cocone to a
limit. -/
def endGlobular (X : Mod E) : GlobularFunctor E (endExt X) where
  functor := endFunctor X.val
  globes := rfl
  preserves T c hc := endFunctor_isColimit X.val (X.property T c hc)

/-- **Restriction functions of a model without cells have fillers** (blueprint
`lem:end-has-fillers`). Let `X` be a model of `E` with no cells: the set `X(ι(Dₙ))` of
`n`-cells is empty for every `n ≥ 0`. Then every parallel pair of `End(X)` has a filler. The
set `X(S)` at the object `S` of a pair is empty, since the source of the pair is a function
from `X(S)` into the empty set of `n`-cells; so the empty function out of `X(S)` is a filler. -/
theorem endExt_hasFillers (X : Mod E) (hX : ∀ n : Nat, X.val.Cell n → False) :
    HasFillers (endExt X) :=
  fun p => ⟨⟨fun w => False.elim (hX _ (p.src w)),
    ⟨funext (fun w => False.elim (hX _ (p.src w))),
      funext (fun w => False.elim (hX _ (p.src w)))⟩⟩⟩

/-- **The globular extension of commuting squares over a morphism of models** (blueprint
`def:end-square-extension`). For a morphism of models `β : X₁ → X₂` of `E`, this is the
category `End(β)` of commuting squares over `β` with the functor `β̂ ∘ ι` from the globes. It
is a globular extension because both models send a colimit cocone of a table diagram of `E` to
a limit, so that its image in `End(β)` is a colimit (`lem:end-square-colimit`). -/
def endSquareExt {X₁ X₂ : Mod E} (β : (modelCat E).Hom X₁ X₂) : GlobularExtension where
  cat := endSquareCat β
  incl := Functor.comp (endSquareFunctor β) E.incl
  table_colimit T := Exists.elim (E.table_colimit T) (fun c hc =>
    ⟨Cocone.map (endSquareFunctor β) c,
      endSquareFunctor_isColimit β (X₁.property T c hc) (X₂.property T c hc)⟩)

/-- **Two models side by side** (blueprint `def:end-square-extension`). For a morphism of
models `β : X₁ → X₂` of `E`, the morphism of globular extensions `β̂ : E → End(β)`,
`f ↦ (X₁(f), X₂(f))`. -/
def endSquareGlobular {X₁ X₂ : Mod E} (β : (modelCat E).Hom X₁ X₂) :
    GlobularFunctor E (endSquareExt β) where
  functor := endSquareFunctor β
  globes := rfl
  preserves T c hc := endSquareFunctor_isColimit β (X₁.property T c hc) (X₂.property T c hc)

/-- **The first projection as a morphism of globular extensions** (blueprint
`def:end-square-extension-projections`). The projection `π₁ : End(β) → End(X₁)`,
`(u₁, u₂) ↦ u₁`. It carries the image of one colimit cocone `c₀` of each table diagram to the
colimit `X̂₁(c₀)`, hence every colimit cocone of that diagram to a colimit
(`lem:colimit-map-of-map`). -/
def endSquareFstGlobular {X₁ X₂ : Mod E} (β : (modelCat E).Hom X₁ X₂) :
    GlobularFunctor (endSquareExt β) (endExt X₁) where
  functor := endSquareFst β
  globes := rfl
  preserves T c hc := Exists.elim (E.table_colimit T) (fun c₀ hc₀ =>
    IsColimit.map_of_map (endSquareFst β) (Cocone.map (endSquareFunctor β) c₀) c
      (endSquareFunctor_isColimit β (X₁.property T c₀ hc₀) (X₂.property T c₀ hc₀)) hc
      (endFunctor_isColimit X₁.val (X₁.property T c₀ hc₀)))

/-- **The second projection as a morphism of globular extensions** (blueprint
`def:end-square-extension-projections`). The projection `π₂ : End(β) → End(X₂)`,
`(u₁, u₂) ↦ u₂`; the proof is that of the first projection. -/
def endSquareSndGlobular {X₁ X₂ : Mod E} (β : (modelCat E).Hom X₁ X₂) :
    GlobularFunctor (endSquareExt β) (endExt X₂) where
  functor := endSquareSnd β
  globes := rfl
  preserves T c hc := Exists.elim (E.table_colimit T) (fun c₀ hc₀ =>
    IsColimit.map_of_map (endSquareSnd β) (Cocone.map (endSquareFunctor β) c₀) c
      (endSquareFunctor_isColimit β (X₁.property T c₀ hc₀) (X₂.property T c₀ hc₀)) hc
      (endFunctor_isColimit X₂.val (X₂.property T c₀ hc₀)))

/-- **The comparison of restriction functions** (blueprint `def:end-comparison`). For a
morphism `F : E → E'` of globular extensions and a presheaf `Y` on `E'`, the functor
`End(F^*Y) → End(Y)` sends an object `a` to `F(a)` and a morphism to itself: a morphism
`a → b` of `End(F^*Y)` and a morphism `F(a) → F(b)` of `End(Y)` are both functions
`Y(F b) → Y(F a)`. -/
def restrictEndFunctor {E' : GlobularExtension} (F : GlobularFunctor E E') (Y : Presheaf E'.cat) :
    Functor (endCat (Y.restrictAlong F.functor)) (endCat Y) where
  obj a := F.obj a
  map u := u
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The comparison of restriction functions as a morphism of globular extensions**
(blueprint `def:end-comparison`). For a morphism `F : E → E'` of globular extensions and a
model `Y` of `E'`, the comparison `End(F^*Y) → End(Y)` commutes with the globes because `F`
does. It carries the image in `End(F^*Y)` of a colimit cocone `c₀` of a table diagram of `E`
to the image in `End(Y)` of `F(c₀)`. That `Y` sends `F(c₀)` to a limit is the same condition,
on the same sets and maps, as that the model `F^*Y` sends `c₀` to a limit; so this image is a
colimit (`lem:end-colimit`), and the comparison carries every colimit cocone of that diagram to
a colimit (`lem:colimit-map-of-map`). -/
def restrictEndGlobular {E' : GlobularExtension} (F : GlobularFunctor E E') (Y : Mod E') :
    GlobularFunctor (endExt (restrictModel F Y)) (endExt Y) where
  functor := restrictEndFunctor F Y.val
  globes := congrArg (fun G => Functor.comp (endFunctor Y.val) G) F.globes
  preserves T c hc := Exists.elim (E.table_colimit T) (fun c₀ hc₀ =>
    IsColimit.map_of_map (restrictEndFunctor F Y.val)
      (Cocone.map (endFunctor (restrictModel F Y).val) c₀) c
      (endFunctor_isColimit _ ((restrictModel F Y).property T c₀ hc₀)) hc
      (endFunctor_isColimit Y.val (c := Cocone.map F.functor c₀)
        ((restrictModel F Y).property T c₀ hc₀)))

/-- **Functors into restriction functions as morphisms of globular extensions** (blueprint
`def:end-functor-globular` (1)). Let `Y` be a model of `E`, `G : E → D` a morphism of globular
extensions and `U : D → End(Y)` a functor with `U ∘ G = Ŷ`. Then `U` is a morphism of
globular extensions `D → End(Y)`. It commutes with the globes because `G` and `Ŷ` do. A table
diagram of `D` is the image under `G` of the same table diagram of `E`, which has a colimit
cocone `c₀`. The morphism `G` carries `c₀` to a colimit, and `U ∘ G = Ŷ` carries `c₀` to a
colimit (`lem:end-colimit`); so `U` carries every colimit cocone of the diagram to a colimit
(`lem:colimit-map-of-map`). The two table diagrams agree only through the equation of functors
`G ∘ ι = ι`, which the proof eliminates by substitution. -/
def globularOfEnd {D : GlobularExtension} {Y : Mod E} (U : Functor D.cat (endCat Y.val))
    (G : GlobularFunctor E D) (hU : Functor.comp U G.functor = endFunctor Y.val) :
    GlobularFunctor D (endExt Y) where
  functor := U
  globes := Eq.trans (congrArg (Functor.comp U) G.globes.symm)
    (congrArg (fun V => Functor.comp V E.incl) hU)
  preserves T c' hc' := by
    -- the functor from the globes of `D` is replaced by a variable equal to `G ∘ ι`
    have key : ∀ (I : Functor Globe.category D.cat), Functor.comp G.functor E.incl = I →
        ∀ d : Cocone (Functor.comp I T.functor), IsColimit d → IsColimit (Cocone.map U d) := by
      intro I hI d hd
      subst hI
      refine Exists.elim (E.table_colimit T) (fun c₀ hc₀ => ?_)
      have key2 : ∀ V : Functor E.cat (endCat Y.val), V = endFunctor Y.val →
          IsColimit (Cocone.map V c₀) := by
        intro V hV
        subst hV
        exact endFunctor_isColimit Y.val (Y.property T c₀ hc₀)
      exact IsColimit.map_of_map U (Cocone.map G.functor c₀) d (G.preserves T c₀ hc₀) hd
        (key2 (Functor.comp U G.functor) hU)
    exact key D.incl G.globes c' hc'

/-- **Functors into commuting squares as morphisms of globular extensions** (blueprint
`def:end-functor-globular` (2)). Let `β : X₁ → X₂` be a morphism of models of `E`,
`G : E → D` a morphism of globular extensions and `U : D → End(β)` a functor with
`U ∘ G = β̂`. Then `U` is a morphism of globular extensions `D → End(β)`. The proof is that of
`globularOfEnd`, with `lem:end-square-colimit` in place of `lem:end-colimit`. -/
def globularOfEndSquare {D : GlobularExtension} {X₁ X₂ : Mod E} (β : (modelCat E).Hom X₁ X₂)
    (U : Functor D.cat (endSquareCat β)) (G : GlobularFunctor E D)
    (hU : Functor.comp U G.functor = endSquareFunctor β) :
    GlobularFunctor D (endSquareExt β) where
  functor := U
  globes := Eq.trans (congrArg (Functor.comp U) G.globes.symm)
    (congrArg (fun V => Functor.comp V E.incl) hU)
  preserves T c' hc' := by
    -- the functor from the globes of `D` is replaced by a variable equal to `G ∘ ι`
    have key : ∀ (I : Functor Globe.category D.cat), Functor.comp G.functor E.incl = I →
        ∀ d : Cocone (Functor.comp I T.functor), IsColimit d → IsColimit (Cocone.map U d) := by
      intro I hI d hd
      subst hI
      refine Exists.elim (E.table_colimit T) (fun c₀ hc₀ => ?_)
      have key2 : ∀ V : Functor E.cat (endSquareCat β), V = endSquareFunctor β →
          IsColimit (Cocone.map V c₀) := by
        intro V hV
        subst hV
        exact endSquareFunctor_isColimit β (X₁.property T c₀ hc₀) (X₂.property T c₀ hc₀)
      exact IsColimit.map_of_map U (Cocone.map G.functor c₀) d (G.preserves T c₀ hc₀) hd
        (key2 (Functor.comp U G.functor) hU)
    exact key D.incl G.globes c' hc'

end HomotopyHypothesis.Model
