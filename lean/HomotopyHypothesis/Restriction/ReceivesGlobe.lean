import HomotopyHypothesis.Restriction.EndExtension
import HomotopyHypothesis.Cellular.Lift

/-!
# Objects receiving a globe along a relative cellular morphism

This file formalizes `thm:receives-globe`, the blueprint section "Objects receiving a globe"
(`sec:receives-globe`, chapter/restriction/receivesglobe.tex) of the chapter "Restriction and
free models". The restatement `receivesGlobe_iff` is in Restriction/Main.lean.

Let `F : C → D` be a morphism of globular extensions that adjoins fillers, or more generally a
relative cellular morphism, and let `e` be an object of `C`. Then `e` receives a globe if and
only if `F(e)` does. "Only if" holds for every morphism (`GlobularFunctor.receivesGlobe_obj`,
`lem:receives-globe-image`). "If", by contradiction: if `e` receives no globe, the representable
model `y(e)` has no cells, so every parallel pair of `End(y(e))` has a filler
(`lem:end-has-fillers`), and `ŷ(e) : C → End(y(e))` extends along `F` to a morphism
`U : D → End(y(e))` with `U ∘ F = ŷ(e)`: for a morphism adjoining fillers by its universal
property, with fillers chosen in `End(y(e))` (`IsFilling.receivesGlobe_iff`), and for a
relative cellular morphism by the lifting lemma (`thm:lift-rel-cellular`;
`IsRelativeCellular.receivesGlobe_iff`). A morphism `f : ι(Dₙ) → F(e)` then gives the function
`U(f) : Hom(U(F e), e) → Hom(U(ι(Dₙ)), e)`; its value at the transport of `U(F e) = e`, read
through `U(ι(Dₙ)) = ι(Dₙ)`, is a morphism `ι(Dₙ) → e`, a contradiction.

The argument uses neither the description of the models of an extension that adjoins fillers
nor gluing along a tower, and the same argument covers one step and towers.

## Background

Recall from Globular/Cell.lean that an object `e` of `C` receives a globe
(`ReceivesGlobe C e`) when there is a morphism `ι(Dₙ) → e` for some `n`; from
Models/Model.lean that `yonedaModel C e` is the representable model `y(e)`, whose `n`-cells
are the morphisms `ι(Dₙ) → e`; from Cellular/Filling.lean that `IsFilling F` says that `F`
adjoins exactly the fillers of some filler data; and from Cellular/Tower.lean that
`IsRelativeCellular F` says that `F` has a presentation as the bottom leg of a cellular tower.
`End(y(e))` and `ŷ(e)` are `endExt` and `endGlobular` (Restriction/EndExtension.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

/-- **Objects receiving a globe**, along a morphism adjoining fillers (blueprint
`thm:receives-globe`). For a morphism `F : E → E'` of globular extensions adjoining fillers
(`def:is-filling`) and an object `e` of `E`, `e` receives a globe if and only if `F(e)` does. If
`e` receives none, the universal property of `F` extends `ŷ(e)` to `U : E' → End(y(e))`, with
fillers chosen in `End(y(e))` (`lem:end-has-fillers`), and `U` turns a morphism `ι(Dₙ) → F(e)`
into a morphism `ι(Dₙ) → e`. -/
theorem IsFilling.receivesGlobe_iff {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : IsFilling F) (e : E.cat.Obj) : ReceivesGlobe E e ↔ ReceivesGlobe E' (F.obj e) := by
  refine Iff.intro F.receivesGlobe_obj (fun h => ?_)
  refine Classical.byContradiction (fun hne => ?_)
  -- `y(e)` has no cells, so `End(y(e))` has fillers
  have hX : ∀ n : Nat, (yonedaModel E e).val.Cell n → False :=
    fun n f => hne ⟨n, ⟨f⟩⟩
  refine Exists.elim hF (fun K hK => ?_)
  have hfill := endExt_hasFillers (yonedaModel E e) hX
  -- extend `ŷ(e)` along `F`, with fillers chosen in `End(y(e))`
  refine Exists.elim ((hK _ (endGlobular (yonedaModel E e))
    (fun j => Classical.choice (hfill _))).left) (fun U hU => ?_)
  refine Exists.elim hU (fun hcomp _ => ?_)
  have he : U.obj (F.obj e) = e := Functor.obj_eq_of_eq hcomp e
  -- a morphism from a globe to `F(e)` gives one from a globe to `e`
  refine Exists.elim h (fun n hn => Nonempty.elim hn (fun f => ?_))
  have y : E.cat.Hom (U.obj (E'.incl.obj n)) e := U.functor.map f (eqToHom (C := E.cat) he)
  exact hne ⟨n, ⟨E.cat.comp y (eqToHom (C := E.cat) (U.obj_incl n).symm)⟩⟩

/-- **Objects receiving a globe**, along a relative cellular morphism (blueprint
`thm:receives-globe`). For a relative cellular morphism `F : C → D` (`def:is-rel-cellular`) and
an object `e` of `C`, `e` receives a globe if and only if `F(e)` does. If `e` receives none, the
lifting lemma (`thm:lift-rel-cellular`) extends `ŷ(e)` to `U : D → End(y(e))`, since `End(y(e))`
has fillers (`lem:end-has-fillers`), and `U` turns a morphism `ι(Dₙ) → F(e)` into a morphism
`ι(Dₙ) → e`. -/
theorem IsRelativeCellular.receivesGlobe_iff {C D : GlobularExtension} {F : GlobularFunctor C D}
    (hF : IsRelativeCellular F) (e : C.cat.Obj) :
    ReceivesGlobe C e ↔ ReceivesGlobe D (F.obj e) := by
  refine Iff.intro F.receivesGlobe_obj (fun h => ?_)
  refine Classical.byContradiction (fun hne => ?_)
  -- `y(e)` has no cells, so `End(y(e))` has fillers, and `ŷ(e)` extends along `F`
  have hX : ∀ n : Nat, (yonedaModel C e).val.Cell n → False :=
    fun n f => hne ⟨n, ⟨f⟩⟩
  refine Exists.elim (hF.exists_extension (endExt_hasFillers (yonedaModel C e) hX)
    (endGlobular (yonedaModel C e))) (fun U hU => ?_)
  have he : U.obj (F.obj e) = e := Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor hU) e
  -- a morphism from a globe to `F(e)` gives one from a globe to `e`
  refine Exists.elim h (fun n hn => Nonempty.elim hn (fun f => ?_))
  have y : C.cat.Hom (U.obj (D.incl.obj n)) e := U.functor.map f (eqToHom (C := C.cat) he)
  exact hne ⟨n, ⟨C.cat.comp y (eqToHom (C := C.cat) (U.obj_incl n).symm)⟩⟩

end HomotopyHypothesis.Globular
