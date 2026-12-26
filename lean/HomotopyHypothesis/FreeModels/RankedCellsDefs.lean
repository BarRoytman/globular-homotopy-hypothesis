import HomotopyHypothesis.Models.Main

/-!
# Systems of ranked generators

Systems of ranked generators over a model, their solutions (below a rank, and at all generators),
natural systems, and universal solutions. Blueprint chapter "Free models on globular sets"
(`ch:free-models`), section "Attaching ranked generators" (`sec:ranked-cells`):
`def:ranked-cells`, `def:ranked-cells-solution`, `def:ranked-cells-natural` and
`def:ranked-cells-universal`. The definitions have a file of their own so that the construction of
a universal solution (FreeModels/RankedCellsStages.lean to FreeModels/RankedCellsPresentation.lean)
can import them; the module docstring of FreeModels/RankedCells.lean describes the mathematics.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- A system of ranked generators over a model `X` (`def:ranked-cells`): a set of generators
(`Gen`); for every generator `g` a dimension `|g|` and a rank `r(g)`; and for every generator
`g` a boundary formula `∂_g`, which assigns to every model `Y`, every morphism of models
`f : X → Y` and every family of cells `y_h` of `Y` of dimension `|h|`, indexed by the generators
`h` with `r(h) < r(g)`, a boundary datum of `Y` of dimension `|g|`. The formula is an
arbitrary function of its arguments (`rem:ranked-cells`). -/
structure RankedCells (X : Mod E) : Type 1 where
  Gen : Type
  dim : Gen → Nat
  rank : Gen → Nat
  bdry : (g : Gen) → (Y : Mod E) → (modelCat E).Hom X Y →
    ((h : Gen) → rank h < rank g → Y.val.Cell (dim h)) → Y.val.Bdry (dim g)

variable {X : Mod E}

/-- Solutions below a rank (`def:ranked-cells-solution`, part (1)). For a system `S` of ranked
generators over `X`, a morphism of models `f : X → Y` and `N ≥ 0`, a family `y` of cells `y_h` of
`Y` of dimension `|h|`, indexed by the generators `h` with `r(h) < N`, is a solution below `N`
at `f` if `∂y_h = ∂_h(f, y)` for every such `h`, the formula being read at the restriction of
`y` to the generators of rank less than `r(h)`. -/
def RankedCells.IsSolBelow (S : RankedCells X) {Y : Mod E} (f : (modelCat E).Hom X Y) (N : Nat)
    (y : (h : S.Gen) → S.rank h < N → Y.val.Cell (S.dim h)) : Prop :=
  ∀ (h : S.Gen) (hh : S.rank h < N),
    Y.val.bdryOf (S.dim h) (y h hh) = S.bdry h Y f (fun h' hh' => y h' (Nat.lt_trans hh' hh))

/-- Solutions (`def:ranked-cells-solution`, part (2)). For a system `S` of ranked generators over
`X` and a morphism of models `f : X → Y`, a family `y` of cells `y_h` of `Y` of dimension `|h|`,
one for every generator `h`, is a solution at `f` if `∂y_h = ∂_h(f, y)` for every `h`, the
formula being read at the restriction of `y` to the generators of rank less than `r(h)`. -/
def RankedCells.IsSol (S : RankedCells X) {Y : Mod E} (f : (modelCat E).Hom X Y)
    (y : (h : S.Gen) → Y.val.Cell (S.dim h)) : Prop :=
  ∀ h : S.Gen, Y.val.bdryOf (S.dim h) (y h) = S.bdry h Y f (fun h' _ => y h')

/-- Natural systems (`def:ranked-cells-natural`). A system `S` of ranked generators over `X` is
natural if for every generator `g`, every morphism of models `k : Y → Y'`, every morphism of
models `f : X → Y` and every solution `y` of `S` below `r(g)` at `f`,
`∂_g(k ∘ f, (k(y_h))_h) = k(∂_g(f, y))`, the right side being the image of a boundary
datum under `k` (`def:presheaf-bdry-map`). -/
def RankedCells.IsNatural (S : RankedCells X) : Prop :=
  ∀ (g : S.Gen) {Y Y' : Mod E} (k : (modelCat E).Hom Y Y') (f : (modelCat E).Hom X Y)
    (y : (h : S.Gen) → S.rank h < S.rank g → Y.val.Cell (S.dim h)),
    S.IsSolBelow f (S.rank g) y →
      S.bdry g Y' ((modelCat E).comp k f) (fun h hh => k.app _ (y h hh))
        = Presheaf.Bdry.map k (S.dim g) (S.bdry g Y f y)

/-- Universal solutions (`def:ranked-cells-universal`). For a system `S` of ranked generators over
`X`, a model `Z`, a morphism of models `f₀ : X → Z` (the base) and a family `y₀` of cells of `Z`,
one for every generator, `(Z, f₀, y₀)` is a universal solution if `y₀` is a solution at `f₀`, and
for every solution `y` at a morphism of models `f : X → Y` there is exactly one morphism of models
`g : Z → Y` with `g ∘ f₀ = f` and `g(y₀ h) = y h` for every generator `h`. -/
def RankedCells.IsUniversal (S : RankedCells X) (Z : Mod E) (f₀ : (modelCat E).Hom X Z)
    (y₀ : (h : S.Gen) → Z.val.Cell (S.dim h)) : Prop :=
  S.IsSol f₀ y₀ ∧
    ∀ (Y : Mod E) (f : (modelCat E).Hom X Y) (y : (h : S.Gen) → Y.val.Cell (S.dim h)),
      S.IsSol f y →
        ∃ g : (modelCat E).Hom Z Y, ((modelCat E).comp g f₀ = f ∧ ∀ h, g.app _ (y₀ h) = y h) ∧
          ∀ g' : (modelCat E).Hom Z Y,
            ((modelCat E).comp g' f₀ = f ∧ ∀ h, g'.app _ (y₀ h) = y h) → g' = g

end HomotopyHypothesis.Model
