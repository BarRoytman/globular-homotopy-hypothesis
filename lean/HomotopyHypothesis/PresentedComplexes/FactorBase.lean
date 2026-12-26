import HomotopyHypothesis.PresentedComplexes.Representables
import HomotopyHypothesis.Prerequisites.SubPresheafMaps

/-!
# Morphisms out of a representable that factor through the base

This file formalizes the subsection "Factoring through the base" of the blueprint section
"Generated cells and the normal form" (`sec:presentedcomplexes-normalform`) of the chapter
"Complexes over a presented extension". It defines morphisms of models that factor through a
morphism of models (`FactorsThrough`, `def:factors-through`): `u : W → Y` factors through
`i : X → Y` if `u = i ∘ v` for some morphism of models `v : W → X`. It proves
`lem:factor-through-base` (`factors_iff_members_mem_range`): for a morphism of models `i : X → Y`
injective on the cells of every dimension and a morphism of models `u : D^T → Y`, the morphism `u`
factors through `i` if and only if `u(e) ∈ im i` for every cell `e` of `[T]`. The lemma is stated
over an arbitrary globular extension.

The formalization follows the blueprint proof.

## Background

For a globular extension `E` and a table `T`, `tableRep E T` is the representable model `D^T` of `T`
and `tableGen E T : [T] → ι^*D^T` its generating cells (`PresentedComplexes/Representables.lean`,
`def:table-representable`); for a morphism of models `u` out of `D^T` and a cell `e` of the globular
set `[T]` (`T.Cells k`, `def:table-globular-set`), `u(e)` stands for
`u.app _ ((tableGen E T).app k e)`. The image `im i` of a morphism of presheaves is
`SubPresheaf.range i` (`Prerequisites/SubPresheafMaps.lean`, `def:sub-presheaf-preimage` (2)),
whose elements are the `i(x)`. For a model `X`, `i.app (E.incl.obj m)` is the map `x ↦ i(x)` on the
`m`-cells (`def:presheaf-cell`).
-/
set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Morphisms that factor through a morphism** (blueprint `def:factors-through`). Let `E` be a
globular extension and `i : X → Y`, `u : W → Y` morphisms of models of `E`. The morphism `u`
factors through `i` if `u = i ∘ v` for some morphism of models `v : W → X`. -/
def FactorsThrough {X Y W : Mod E} (i : (modelCat E).Hom X Y) (u : (modelCat E).Hom W Y) : Prop :=
  ∃ v : (modelCat E).Hom W X, (modelCat E).comp i v = u

/-- **Morphisms that factor through the base** (blueprint `lem:factor-through-base`). Let `E` be
a globular extension and `i : X → Y` a morphism of models of `E` such that, for every `m ≥ 0`, the
map `x ↦ i(x)` from the `m`-cells of `X` to the `m`-cells of `Y` is injective (`hi`). Let `T` be a
table and `u : D^T → Y` a morphism of models. Then `u` factors through `i` if and only if
`u(e) ∈ im i` for every `k ≥ 0` and every `k`-cell `e` of `[T]`. The injectivity is used only in
the "if" half. -/
theorem factors_iff_members_mem_range {X Y : Mod E} (i : (modelCat E).Hom X Y)
    (hi : ∀ m : Nat, Function.Injective (α := X.val.Cell m) (β := Y.val.Cell m)
      (i.app (E.incl.obj m)))
    {T : Table} (u : (modelCat E).Hom (tableRep E T) Y) :
    FactorsThrough i u ↔
      ∀ (k : Nat) (e : T.Cells k),
        (SubPresheaf.range i).mem _ (u.app _ ((tableGen E T).app k e)) := by
  refine ⟨fun h k e => ?_, fun h => ?_⟩
  · -- "Only if": `u(e) = i(v(e))`.
    refine Exists.elim h (fun v hv => ?_)
    subst hv
    exact ⟨v.app _ ((tableGen E T).app k e), rfl⟩
  · -- "If", Step 1 of the blueprint proof: the cells `x_e` of `X` with `i(x_e) = u(e)` form a
    -- morphism of globular sets `φ : [T] → ι^*X`; it commutes with restriction because `i` is
    -- injective on cells.
    let φ : PresheafHom T.cellSet (globCells X.val) :=
      { app := fun k e => Classical.choose (h k e)
        naturality := fun {m n} f e => by
          apply hi m
          have h1 : i.app _ (Classical.choose (h m (T.cellSet.restrict f e)))
              = u.app _ ((tableGen E T).app m (T.cellSet.restrict f e)) :=
            Classical.choose_spec (h m (T.cellSet.restrict f e))
          have h2 : i.app _ (Classical.choose (h n e)) = u.app _ ((tableGen E T).app n e) :=
            Classical.choose_spec (h n e)
          refine Eq.trans h1 ?_
          refine Eq.trans (congrArg (u.app _) ((tableGen E T).naturality f e)) ?_
          refine Eq.trans (u.naturality (E.incl.map f) _) ?_
          refine Eq.trans (congrArg (Y.val.restrict (E.incl.map f)) h2.symm) ?_
          exact (i.naturality (E.incl.map f) _).symm }
    -- Step 2: the lift `v : D^T → X` of `φ` (`lem:table-representable-free`); the morphisms
    -- `i ∘ v` and `u` agree on the generating cells, so they are equal (`lem:free-on-lift` (3)).
    refine Exists.intro ((isFreeOn_tableRep E T).lift X φ) ?_
    refine (isFreeOn_tableRep E T).hom_ext _ _ (PresheafHom.ext (fun k e => ?_))
    have h3 := PresheafHom.congr_app ((isFreeOn_tableRep E T).lift_spec X φ) k e
    refine Eq.trans (congrArg (i.app _) h3) ?_
    exact Classical.choose_spec (h k e)

end HomotopyHypothesis.Model
