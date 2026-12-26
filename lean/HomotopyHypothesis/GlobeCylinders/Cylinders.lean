import HomotopyHypothesis.GlobeCylinders.Complexes

/-!
# Maps of cylinders of complexes, and the cylinders of globes and boundaries

This file formalizes `lem:complex-cylinder-maps`, `lem:complex-cylinder-functor` and
`def:globe-cylinders` of the section "The cylinders of the globe and boundary complexes"
(`sec:globecylinders-cylinders`). Let `Θ` be a globular completion, `E` a presented extension over
`Θ` with composition operations `O` on its globular extension, and `Φ` a consistent filler set on
`E` defined at every marked generator. For complexes `Z`, `Z'` over `E` and a morphism of models
`f : Z → Z'`, the map `f_♯ : Cyl(Z, ∅) → Cyl(Z', ∅)` of `complexCylMap` commutes with the bottoms and
the tops and carries canonical cells to canonical cells (`lem:complex-cylinder-maps`), and `f ↦ f_♯`
is functorial
(`lem:complex-cylinder-functor`). Both are instances of `lem:pair-cylinder-map` and
`lem:pair-cylinder-map-functor`. The cylinders of the globes and of the boundaries are those of the
representable complex of the point table `⟨n⟩`, whose model is `D^n`, and of the boundary complex
`∂D^n` (`globeCyl`, `bdryCyl`, `def:globe-cylinders`); the maps along the boundary inclusions, the
hemispheres and the morphisms naming cells are instances of `complexCylMap`.

## Background

`complexCyl hΘ Φ hΦ htot Z` is `Cyl(Z, ∅)` and `complexCylMap hΘ Φ hΦ htot f` is `f_♯`
(Complexes.lean, `def:complex-cylinders`). A cylinder `C : PairCylinder hΘ Φ P` has the datum
`C.datum = (β, θ, ν)`, with `C.datum.bot = β` and `C.datum.top = θ`, and `value hΘ Φ C.datum z` is
its canonical cell at `z` (`def:pair-values`). `tableRepComplex E.ext T` is the representable complex
of a table `T` (`def:representable-complex`); for the point table `⟨n⟩` its model is `D^n` by
definition (`lem:table-representable-point`). `bdryComplex E.ext n` is the boundary complex
(`def:boundary-complex`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Maps of cylinders of complexes**, the bottoms (blueprint `lem:complex-cylinder-maps` (a)). Let
`Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O` on
its globular extension, `Φ` a consistent filler set on `E` defined at every marked generator, `Z`,
`Z'` complexes over `E` and `f : Z → Z'` a morphism of models. Then `f_♯ ∘ β = β' ∘ f`, for the
bottoms `β`, `β'` of `Cyl(Z, ∅)` and `Cyl(Z', ∅)`. -/
theorem complexCylMap_comp_bot (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {Z Z' : CellComplex E.ext} (f : (modelCat E.ext).Hom Z.model Z'.model) :
    (modelCat E.ext).comp (complexCylMap hΘ Φ hΦ htot f) (complexCyl hΘ Φ hΦ htot Z).datum.bot
      = (modelCat E.ext).comp (complexCyl hΘ Φ hΦ htot Z').datum.bot f :=
  ((complexCyl hΘ Φ hΦ htot Z).mapAlong_carries (complexCyl hΘ Φ hΦ htot Z') f
    (RelComplex.isMorphismUnder_emptyPair f) (complexCyl_compatible hΘ Φ hΦ htot f)).1

/-- **Maps of cylinders of complexes**, the tops (blueprint `lem:complex-cylinder-maps` (a)). Under
the hypotheses of `complexCylMap_comp_bot`, `f_♯ ∘ θ = θ' ∘ f` for the tops `θ`, `θ'`. -/
theorem complexCylMap_comp_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {Z Z' : CellComplex E.ext} (f : (modelCat E.ext).Hom Z.model Z'.model) :
    (modelCat E.ext).comp (complexCylMap hΘ Φ hΦ htot f) (complexCyl hΘ Φ hΦ htot Z).datum.top
      = (modelCat E.ext).comp (complexCyl hΘ Φ hΦ htot Z').datum.top f :=
  ((complexCyl hΘ Φ hΦ htot Z).mapAlong_carries (complexCyl hΘ Φ hΦ htot Z') f
    (RelComplex.isMorphismUnder_emptyPair f) (complexCyl_compatible hΘ Φ hΦ htot f)).2.1

/-- **Maps of cylinders of complexes**, canonical cells (blueprint `lem:complex-cylinder-maps` (b)).
Under the hypotheses of `complexCylMap_comp_bot`, let `z` be a cell of `Z` at which the canonical
cell of `Cyl(Z, ∅)` is defined and equals `y` (`c` in Lean). Then the canonical cell of `Cyl(Z', ∅)`
at `f(z)` is defined and equals `f_♯(y)`. -/
theorem value_complexCylMap (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {Z Z' : CellComplex E.ext} (f : (modelCat E.ext).Hom Z.model Z'.model)
    {k : Nat} {z : Z.model.val.Cell k} {c : (complexCyl hΘ Φ hΦ htot Z).cx.model.val.Cell (k + 1)}
    (hc : value hΘ Φ (complexCyl hΘ Φ hΦ htot Z).datum z = some c) :
    value hΘ Φ (complexCyl hΘ Φ hΦ htot Z').datum (f.app _ z)
      = some ((complexCylMap hΘ Φ hΦ htot f).app _ c) :=
  (complexCyl hΘ Φ hΦ htot Z).value_mapAlong (complexCyl hΘ Φ hΦ htot Z') f
    (RelComplex.isMorphismUnder_emptyPair f) (complexCyl_compatible hΘ Φ hΦ htot f) hc

/-- **Functoriality of the maps of cylinders of complexes**, part (1) (blueprint
`lem:complex-cylinder-functor` (1)). Under the hypotheses of `complexCylMap_comp_bot`, for every
complex `Z`, `(id_Z)_♯` is the identity of `Cyl(Z, ∅)`. -/
theorem complexCylMap_id (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (Z : CellComplex E.ext) :
    complexCylMap hΘ Φ hΦ htot ((modelCat E.ext).id Z.model)
      = (modelCat E.ext).id (complexCyl hΘ Φ hΦ htot Z).cx.model :=
  (complexCyl hΘ Φ hΦ htot Z).mapAlong_id

/-- **Functoriality of the maps of cylinders of complexes**, part (2) (blueprint
`lem:complex-cylinder-functor` (2)). Under the hypotheses of `complexCylMap_comp_bot`, for complexes
`Z`, `Z'`, `Z''` and morphisms of models `f : Z → Z'` and `g : Z' → Z''`,
`(g ∘ f)_♯ = g_♯ ∘ f_♯`. -/
theorem complexCylMap_comp (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {Z Z' Z'' : CellComplex E.ext} (f : (modelCat E.ext).Hom Z.model Z'.model)
    (g : (modelCat E.ext).Hom Z'.model Z''.model) :
    complexCylMap hΘ Φ hΦ htot ((modelCat E.ext).comp g f)
      = (modelCat E.ext).comp (complexCylMap hΘ Φ hΦ htot g) (complexCylMap hΘ Φ hΦ htot f) :=
  (complexCyl hΘ Φ hΦ htot Z).mapAlong_comp (complexCyl hΘ Φ hΦ htot Z')
    (complexCyl hΘ Φ hΦ htot Z'') f g (RelComplex.isMorphismUnder_emptyPair f)
    (RelComplex.isMorphismUnder_emptyPair g) (complexCyl_compatible hΘ Φ hΦ htot f)
    (complexCyl_compatible hΘ Φ hΦ htot g)

/-- **The cylinders of globes and boundaries** (blueprint `def:globe-cylinders`), the globes. Under
the hypotheses of `complexCyl`, for `n ≥ 0`, `Cyl(D^n, ∅)` is the cylinder of the representable
complex of the point table `⟨n⟩`, whose model is the globe model `D^n`. -/
noncomputable def globeCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    PairCylinder hΘ Φ (tableRepComplex E.ext (Table.point n)).emptyPair :=
  complexCyl hΘ Φ hΦ htot (tableRepComplex E.ext (Table.point n))

/-- **The cylinders of globes and boundaries** (blueprint `def:globe-cylinders`), the boundaries.
Under the hypotheses of `complexCyl`, for `n ≥ 0`, `Cyl(∂D^n, ∅)` is the cylinder of the boundary
complex `∂D^n` (`def:boundary-complex`). -/
noncomputable def bdryCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) : PairCylinder hΘ Φ (bdryComplex E.ext n).emptyPair :=
  complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)

end HomotopyHypothesis.GlobeCylinders
