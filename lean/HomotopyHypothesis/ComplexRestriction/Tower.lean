import HomotopyHypothesis.ComplexRestriction.Compose
import HomotopyHypothesis.ComplexRestriction.TowerComplex

/-!
# Injectivity of attaching cells along a relative cellular morphism

This file proves `thm:tower-restriction`, the last theorem of the blueprint section "Towers"
(`sec:restriction-towers`).

Suppose that attaching cells to models of `C` is injective at the objects receiving a globe, and let
`F : C → D` be a relative cellular morphism. Then attaching cells to models of `D` is injective at
the objects receiving a globe (`IsRelativeCellular.attachInjectiveAtGlobes`). The proof applies
`lem:invariant-propagates` to `F` and a presentation `P` of `F`, whose two hypotheses on `F` hold:
* every object `d` of `D` receiving a globe is `F(b)` for an object `b` of `C` receiving a globe,
  since `F` is surjective on objects (`thm:rel-cellular-bijective`) and an object of `C` whose image
  under `F` receives a globe receives one (`thm:receives-globe` (2));
* the restriction along `F` of every attachment of models of `D` is a relative cell complex
  (`thm:restriction-tower-attachment`, for `P`).

Restriction of relative cell complexes along `F` (`RelCellular.restrictsComplexes`,
`thm:restriction-tower`) and the presentations of the units of free models along `F`
(`RelCellular.freeUnitsComplexes`, `thm:free-unit-tower`) hold under the same hypothesis on `C`. The
theorem of this file carries the hypothesis from `C` to `D`; for a cellular extension it carries it
from a globular completion (`lem:cellular-invariant`). Its statement needs no chosen presentation of
`F`, only that one exists.

## Background

An object `e` receives a globe (`ReceivesGlobe`, `def:receives-globe`, in `Globular/Cell.lean`) if
there is a morphism `ι(Dₙ) → e` for some `n`. Attaching cells to models of `E` is injective at the
objects receiving a globe (`AttachInjectiveAtGlobes E`, `def:attach-injective`, in
`Models/Attach.lean`) if for every attachment `i : X → X'` of cells to a model `X` of `E` the
component `i_b : X(b) → X'(b)` is injective at every object `b` of `E` that receives a globe. A
morphism `F` is relative cellular (`IsRelativeCellular F`, `def:is-rel-cellular`, in
`Cellular/Tower.lean`) if it has a presentation (`RelCellular F`, `def:rel-cellular`): a cellular
tower from `C` with a colimit cocone at `D` whose leg at the bottom is `F`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension}

/-- **Injectivity of attaching cells along a relative cellular morphism** (blueprint
`thm:tower-restriction`). Let `C` be a globular extension such that attaching cells to models of `C`
is injective at the objects receiving a globe (`def:attach-injective`), and let `F : C → D` be a
relative cellular morphism (`def:is-rel-cellular`). Then attaching cells to models of `D` is
injective at the objects receiving a globe. The proof is `lem:invariant-propagates` for `F`: an
object of `D` receiving a globe is `F(b)` (`thm:rel-cellular-bijective`) with `b` receiving a globe
(`thm:receives-globe` (2)), and the restriction along `F` of every attachment of models of `D` is a
relative cell complex (`thm:restriction-tower-attachment`, for a presentation of `F`). -/
theorem _root_.HomotopyHypothesis.Globular.IsRelativeCellular.attachInjectiveAtGlobes
    {F : GlobularFunctor C D} (hC : AttachInjectiveAtGlobes C) (hF : IsRelativeCellular F) :
    AttachInjectiveAtGlobes D :=
  Nonempty.elim hF (fun P => attachInjectiveAtGlobes_of_restrictsComplexes hC
    -- Hypothesis (b) of `lem:invariant-propagates`: an object `d` of `D` receiving a globe is
    -- `F(b)` with `b` receiving a globe.
    (fun d hd => Exists.elim (IsRelativeCellular.obj_surjective hF d) (fun b hb => ⟨b, hb,
      (IsRelativeCellular.receivesGlobe_iff hF b).mpr
        (Eq.subst (motive := fun d => ReceivesGlobe D d) hb.symm hd)⟩))
    -- Hypothesis (c): the restriction along `F` of an attachment is a relative cell complex.
    (fun X X' i L c hi => Exists.elim (P.restrictsAttachments hC X X' i L c hi)
      (fun Q _ => ⟨Q⟩)))

end HomotopyHypothesis.Model
