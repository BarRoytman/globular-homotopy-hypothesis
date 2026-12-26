import HomotopyHypothesis.WeakEquivalences.Definition
import HomotopyHypothesis.BallLifting.Class
import HomotopyHypothesis.PresentedComplexes.FreeStages

/-!
# Retracts and restrictions of weak equivalences

This file formalizes the section "Retracts and restriction" (`sec:weakequiv-retracts`) of the
blueprint chapter "Weak equivalences" (`ch:weakequiv`): a retract of a weak equivalence is a weak
equivalence (`isWeakEquivalence_of_retract`, `lem:weq-retract`), and restriction along a morphism
of globular extensions carries weak equivalences to weak equivalences
(`isWeakEquivalence_restrictModelHom`, `lem:weq-restrict`). Neither result needs composition
operations. Both are restated in `Main.lean`, whose declarations the blueprint tags name. Retracts
of morphisms in a category (`CategoryTheory.IsRetract`, `def:morphism-retract`) are defined in
`Lifting/Lifting.lean`: `f : X → Y` is a retract of `g : X' → Y'` if there are morphisms
`i : X → X'`, `r : X' → X`, `i' : Y → Y'` and `r' : Y' → Y` with `r ∘ i = id_X`, `r' ∘ i' = id_Y`,
`g ∘ i = i' ∘ f` and `r' ∘ g = f ∘ r`.

The formalization follows the blueprint. The first result is `lem:ball-lifting-retract` of the
chapter "Homotopy lifting for balls" for the ball shapes of models, read through
`lem:weq-is-ball-lifting` (`isWeakEquivalence_iff_hasBallLifting`, `Definition.lean`). The proof of
`lem:weq-restrict` reads cells and boundary data of a restriction `σ^*Y` in `Y` and back with
`Presheaf.cellToRestrict` and `Presheaf.cellOfRestrict` (`def:cell-to-restrict`),
`Presheaf.bdryToRestrict` (`def:bdry-to-restrict`) and `bdryOfRestrict` (`def:bdry-of-restrict`,
in `PresentedComplexes/FreeStages.lean`, which is imported for it and for
`bdryToRestrict_bdryOfRestrict`).

## Background

For a morphism of globular extensions `σ : E → E'` (`GlobularFunctor E E'`,
`Globular/Extension.lean`, `def:globular-functor`) and a morphism of models `f : X → Y` of `E'`,
`restrictModelHom σ f : σ^*X → σ^*Y` is the restriction of `f` along `σ`, whose component at an
object `c` of `E` is the component of `f` at `σ(c)` (`Restriction/Restrict.lean`,
`def:restrict-model`). In Lean, `(modelCat E).comp g f` is the composite `g ∘ f` of morphisms of
models and `(modelCat E).id X` is `id_X`. Weak equivalences are recalled in `Definition.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- **Retracts of weak equivalences** (blueprint `lem:weq-retract`). Let `f : X → Y` and
`g : X' → Y'` be morphisms of models of a globular extension `E` such that `f` is a retract of `g`
in the category of models (`h`). If `g` is a weak equivalence, then `f` is a weak equivalence. It
is `lem:ball-lifting-retract` for the ball shapes of models, through `lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_of_retract {E : GlobularExtension} {X Y X' Y' : Mod E}
    {f : (modelCat E).Hom X Y} {g : (modelCat E).Hom X' Y'} (h : IsRetract (modelCat E) f g)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence f :=
  (isWeakEquivalence_iff_hasBallLifting f).mpr
    (BallShapes.HasBallLifting.of_retract h ((isWeakEquivalence_iff_hasBallLifting g).mp hg))

/-- **Restriction preserves weak equivalences** (blueprint `lem:weq-restrict`). Let
`σ : E → E'` be a morphism of globular extensions and `f : X → Y` a morphism of models of `E'`. If
`f` is a weak equivalence, then its restriction `σ^*f : σ^*X → σ^*Y` is a weak equivalence of
models of `E`. -/
theorem isWeakEquivalence_restrictModelHom {E E' : GlobularExtension} (σ : GlobularFunctor E E')
    {X Y : Mod E'} {f : (modelCat E').Hom X Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (restrictModelHom σ f) := by
  intro n β b hb
  -- Step 1: `β` and `b` read in `X` and in `Y`; the boundary of `b` read in `Y` is `f` of `β`
  -- read in `X`. Both sides are compared after reading them back in `σ^*Y`, where it is `hb`.
  have hb' : Y.val.bdryOf n (Y.val.cellOfRestrict σ b)
      = Presheaf.Bdry.map f n (bdryOfRestrict σ X.val n β) := by
    refine Y.val.bdryToRestrict_injective σ n _ _ ?_
    have k₁ : Y.val.bdryToRestrict σ n (Y.val.bdryOf n (Y.val.cellOfRestrict σ b))
        = (Y.val.restrictAlong σ.functor).bdryOf n b :=
      Eq.trans (Y.val.bdryOf_cellToRestrict σ n _).symm
        (congrArg ((Y.val.restrictAlong σ.functor).bdryOf n)
          (Y.val.cellToRestrict_cellOfRestrict σ b))
    have k₂ : (Y.val.restrictAlong σ.functor).bdryOf n b
        = Presheaf.Bdry.map (PresheafHom.restrictAlong σ.functor f) n
            (X.val.bdryToRestrict σ n (bdryOfRestrict σ X.val n β)) :=
      Eq.trans hb (congrArg (Presheaf.Bdry.map (restrictModelHom σ f) n)
        (bdryToRestrict_bdryOfRestrict σ X.val n β).symm)
    exact Eq.trans k₁ (Eq.trans k₂ (Presheaf.bdryToRestrict_map σ f n _))
  -- Step 2: the lifting criterion for `f`.
  refine Exists.elim (hf n _ _ hb') (fun a' ha' => ?_)
  refine Exists.elim ha'.right.left (fun u hu => ?_)
  refine Exists.elim ha'.right.right (fun v hv => ?_)
  -- Step 3: the cell `a'` and the two cells, read in `σ^*X` and `σ^*Y`.
  have ha : (X.val.restrictAlong σ.functor).bdryOf n (X.val.cellToRestrict σ a') = β :=
    Eq.trans (X.val.bdryOf_cellToRestrict σ n a')
      (Eq.trans (congrArg (X.val.bdryToRestrict σ n) ha'.left)
        (bdryToRestrict_bdryOfRestrict σ X.val n β))
  have h₁ : Y.val.cellToRestrict σ (Y.val.cellOfRestrict σ b) = b :=
    Y.val.cellToRestrict_cellOfRestrict σ b
  have h₂ : Y.val.cellToRestrict σ (f.app _ a')
      = (restrictModelHom σ f).app _ (X.val.cellToRestrict σ a') :=
    (Presheaf.cellToRestrict_map σ f a').symm
  have e₁ : (Y.val.restrictAlong σ.functor).src (Y.val.cellToRestrict σ u) = b :=
    Eq.trans (Y.val.cellToRestrict_src σ u)
      (Eq.trans (congrArg (Y.val.cellToRestrict σ) hu.left) h₁)
  have e₂ : (Y.val.restrictAlong σ.functor).tgt (Y.val.cellToRestrict σ u)
      = (restrictModelHom σ f).app _ (X.val.cellToRestrict σ a') :=
    Eq.trans (Y.val.cellToRestrict_tgt σ u)
      (Eq.trans (congrArg (Y.val.cellToRestrict σ) hu.right) h₂)
  have e₃ : (Y.val.restrictAlong σ.functor).src (Y.val.cellToRestrict σ v)
      = (restrictModelHom σ f).app _ (X.val.cellToRestrict σ a') :=
    Eq.trans (Y.val.cellToRestrict_src σ v)
      (Eq.trans (congrArg (Y.val.cellToRestrict σ) hv.left) h₂)
  have e₄ : (Y.val.restrictAlong σ.functor).tgt (Y.val.cellToRestrict σ v) = b :=
    Eq.trans (Y.val.cellToRestrict_tgt σ v)
      (Eq.trans (congrArg (Y.val.cellToRestrict σ) hv.right) h₁)
  exact ⟨X.val.cellToRestrict σ a', ha, ⟨_, e₁, e₂⟩, ⟨_, e₃, e₄⟩⟩

end HomotopyHypothesis.Model
