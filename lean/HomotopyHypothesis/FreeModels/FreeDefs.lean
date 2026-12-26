import HomotopyHypothesis.Models.Main

/-!
# Models free on a globular set

The underlying globular set of a presheaf on a globular extension, and models free on a globular
set. Blueprint chapter "Free models on globular sets" (`ch:free-models`), section "Free models on
globular sets" (`sec:free-on`): `def:underlying-globular-set` and `def:free-on`. The two
definitions have a file of their own so that FreeModels/FreeSystem.lean and
FreeModels/FreeRelative.lean, which FreeModels/Free.lean imports, can use them.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The underlying globular set `ι^* X` of a presheaf `X` on `E` (`def:underlying-globular-set`):
its restriction along `ι : 𝔾 → E` (`def:presheaf-restrict-along`). Its `n`-cells are, by
definition, the `n`-cells of `X` (`rem:underlying-globular-set-cells`). -/
abbrev globCells (X : Presheaf E.cat) : Presheaf Globe.category :=
  X.restrictAlong E.incl

/-- Free models on a globular set (`def:free-on`). A model `F` of `E` is free on the globular set
`W` through a morphism of globular sets `η : W → ι^* F` if for every model `Y` and every morphism
of globular sets `φ : W → ι^* Y` there is exactly one morphism of models `g : F → Y` with
`ι^* g ∘ η = φ`, that is, with `g(η(w)) = φ(w)` for every cell `w` of `W`. The cells `η(w)` are the
generating cells of `F`. -/
def IsFreeOn (W : Presheaf Globe.category) (F : Mod E) (η : PresheafHom W (globCells F.val)) :
    Prop :=
  ∀ (Y : Mod E) (φ : PresheafHom W (globCells Y.val)),
    ∃ g : (modelCat E).Hom F Y, PresheafHom.comp (PresheafHom.restrictAlong E.incl g) η = φ ∧
      ∀ g' : (modelCat E).Hom F Y,
        PresheafHom.comp (PresheafHom.restrictAlong E.incl g') η = φ → g' = g

end HomotopyHypothesis.Model
