import HomotopyHypothesis.PresentedComplexes.Generated
import HomotopyHypothesis.PresentedComplexes.Pairs

/-!
# The bridge between generated cells and the generators of a presentation of the base

Let `Θ` be a globular completion and `E` a presented extension over `Θ` with base `λ`. This file
formalizes the lemma `lem:generated-bridge` of the blueprint section "Generated cells and the
normal form" (`sec:presentedcomplexes-normalform`), through which the normal form of
`thm:normal-form` and `thm:normal-form-rank`, stated for a presentation `R` of `λ`, is read in
terms of generated cells (`PresentedExt.exists_generated_eq_restrict`). For a generator `g` of
`R` whose image under the bijection onto the generators of `E` is `X ∈ Gen_{T,n}`, and a model `Y`,
the map `f ↦ W(f)` sending a morphism of models `f : D^T → Y` to the element of `Y(λ(a_g))` that
names `f ∘ ζ_{λ_* s, 𝖼^E_T}` is a bijection, with `X[f] = φ_g^* W(f)` and every member of `X[f]`
of the form `λ(c)^* W(f)`. The two lemmas before it are its steps: the value of `f` at a cell
`ζ_{c,𝖼^E_T}(u)` (`app_sumCompare_eq_restrict`) and the bijectivity of `f ↦ W(f)`
(`sumCompare_eval_bijective`). The normal form relative to the base (`RelNormalForm.lean`) and the
membership criterion of `thm:membership` (`Membership.lean`) use the bridge.

The blueprint sends a pair `(r, w)`, with `w ∈ Y(λ(a_r))`, to `(ε(r), f_w)`; the formal proof goes
the other way, sending `f` to `W(f)`.

## Background

A presented extension `E` over `Θ` (`PresentedExt`, `PresentedComplexes/Presented.lean`,
`def:presented-extension`) has a base `λ : Θ → E` (`E.base`), sets `Gen_{T,n}` of generators
(`E.Gen T n`), and for each `X ∈ Gen_{T,n}` an output `φ_X` (`E.output X`), an `(n+1)`-cell of
`D^T = D^T_E` (`tableRep E.ext T`). The outputs present `λ` (`E.presents`, `def:outputs-present`):
some presentation `R` of `λ`, whose generators `r` have an arity `a_r`, a dimension `d_r` and a
filler `φ_r` at `λ(a_r)`, has a bijection `ε` from its generators onto those of `E` such that each
`r` has a globular sum structure `(T, s)` on `a_r` with `ε(r) ∈ Gen_{T,d_r}` and
`ζ_{λ_* s, 𝖼^E_T}(φ_r) = φ_{ε(r)}`. The generated cell `X[f] = f(φ_X)` (`E.generated X f`,
`PresentedComplexes/Generated.lean`, `def:generated-cell`) has the members `f(e)`, written
`f.app _ ((tableGen E.ext T).app k e)` for the `k`-cells `e` of `[T]`. The comparison `ζ_{c,c'}` of
a globular sum `c` and a cocone `c'` is `sumCompare hc c'` (`def:globular-sum-comparison`), the
chosen cocone `𝖼^E_T` is `chosenCocone E T`, and the element naming a morphism `α` out of a
representable is `yonedaEval α` (`def:yoneda-maps`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- A step of the proof of `lem:generated-bridge`. For a globular sum `c` of `T` with vertex `V`
and `f : D^T → Y`, the value of `f` at
`ζ_{c,𝖼^E_T}(u)` is `u^* w`, for `w ∈ Y(V)` the element naming `f ∘ ζ_{c,𝖼^E_T}` (`lem:yoneda`). -/
theorem app_sumCompare_eq_restrict {E : GlobularExtension} {T : Table}
    {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c) {Y : Mod E}
    (f : (modelCat E).Hom (tableRep E T) Y) {b : E.cat.Obj} (u : E.cat.Hom b c.pt) :
    f.app _ ((sumCompare hc (chosenCocone E T)).app _ u)
      = Y.val.restrict u (yonedaEval (C := E.cat) (X := Y.val)
          ((modelCat E).comp f (sumCompare hc (chosenCocone E T)))) :=
  (PresheafHom.congr_app (yonedaElt_eval (C := E.cat) (X := Y.val)
    ((modelCat E).comp f (sumCompare hc (chosenCocone E T)))) b u).symm

/-- A step of the proof of `lem:generated-bridge`. The map `f ↦ w` of
`app_sumCompare_eq_restrict`, from the morphisms `D^T → Y` to `Y(V)`, is a bijection, by
`lem:yoneda` and `lem:globular-sum-comparison` (b). -/
theorem sumCompare_eval_bijective {E : GlobularExtension} {T : Table}
    {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c) (Y : Mod E) :
    Function.Injective (fun f : (modelCat E).Hom (tableRep E T) Y =>
        yonedaEval (C := E.cat) (X := Y.val)
          ((modelCat E).comp f (sumCompare hc (chosenCocone E T)))) ∧
      Function.Surjective (fun f : (modelCat E).Hom (tableRep E T) Y =>
        yonedaEval (C := E.cat) (X := Y.val)
          ((modelCat E).comp f (sumCompare hc (chosenCocone E T)))) := by
  have hc' : IsColimit (chosenCocone E T) := chosenCocone_isColimit E T
  -- Step 1: `ζ_{c,𝖼^E_T}` and `ζ_{𝖼^E_T,c}` are inverse to each other.
  have h1 : (modelCat E).comp (sumCompare hc (chosenCocone E T)) (sumCompare hc' c)
      = (modelCat E).id (tableRep E T) :=
    Eq.trans (sumCompare_comp hc' hc (chosenCocone E T)) (sumCompare_self hc')
  have h2 : (modelCat E).comp (sumCompare hc' c) (sumCompare hc (chosenCocone E T))
      = (modelCat E).id (yonedaModel E c.pt) :=
    Eq.trans (sumCompare_comp hc hc' c) (sumCompare_self hc)
  refine ⟨fun f f' hff => ?_, fun w => ?_⟩
  · -- Step 2: injectivity, by the Yoneda lemma and cancelling `ζ_{c,𝖼^E_T}` on the right.
    have h3 : (modelCat E).comp f (sumCompare hc (chosenCocone E T))
        = (modelCat E).comp f' (sumCompare hc (chosenCocone E T)) := yoneda_ext hff
    have e1 : ∀ f'' : (modelCat E).Hom (tableRep E T) Y,
        (modelCat E).comp ((modelCat E).comp f'' (sumCompare hc (chosenCocone E T)))
          (sumCompare hc' c) = f'' := fun f'' =>
      Eq.trans ((modelCat E).assoc f'' _ _)
        (Eq.trans (congrArg ((modelCat E).comp f'') h1) ((modelCat E).comp_id f''))
    exact Eq.trans (e1 f).symm
      (Eq.trans (congrArg (fun t => (modelCat E).comp t (sumCompare hc' c)) h3) (e1 f'))
  · -- Step 3: surjectivity: `w` names `w̃ ∘ ζ_{𝖼^E_T,c}`, where `w̃ : y(V) → Y` is named by `w`.
    refine ⟨(modelCat E).comp (Y := yonedaModel E c.pt) (yonedaElt (C := E.cat) (X := Y.val) w)
      (sumCompare hc' c), ?_⟩
    have e2 : (modelCat E).comp ((modelCat E).comp (Y := yonedaModel E c.pt)
        (yonedaElt (C := E.cat) (X := Y.val) w) (sumCompare hc' c))
        (sumCompare hc (chosenCocone E T)) = yonedaElt (C := E.cat) (X := Y.val) w :=
      Eq.trans ((modelCat E).assoc _ _ _)
        (Eq.trans (congrArg ((modelCat E).comp (Y := yonedaModel E c.pt)
          (yonedaElt (C := E.cat) (X := Y.val) w)) h2) ((modelCat E).comp_id _))
    exact Eq.trans (congrArg (fun t : (modelCat E).Hom (yonedaModel E c.pt) Y =>
      yonedaEval (C := E.cat) (X := Y.val) t) e2) (yonedaEval_elt w)

end HomotopyHypothesis.Model

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **Generated cells and the generators of a presentation of the base** (blueprint
`lem:generated-bridge`). Let `Θ` be a globular extension, `E` a presented extension over `Θ` with
base `λ`, `Y` a model of `E`, `R` a presentation of `λ` as a relative cellular morphism, `g` a
generator of `R` with arity `a_g`, dimension `d_g` and filler `φ_g`, `(T', s)` a globular sum
structure on `a_g` (given as an object `a` with `a = a_g`), and `X ∈ Gen_{T,n}` with `T' = T`,
`d_g = n` and `ζ_{λ_* s, 𝖼^E_T}(φ_g) = φ_X` (one equation of triples, `hs`, as in `Presents`).
Then some bijection `W` from the morphisms of models `D^T → Y` onto `Y(λ(a_g))` has
`X[f] = φ_g^* W(f)` for every `f`, and every member `f(e)` of `X[f]` is `λ(c)^* W(f)` for a cell
`c` of `Θ` at `a_g` of the dimension of `e`. -/
theorem PresentedExt.exists_generated_eq_restrict (E : PresentedExt Θ) (Y : Mod E.ext)
    (R : RelCellular E.base) (g : R.tower.Gen) (a : Θ.cat.Obj)
    (h : (GlobularFunctor.id Θ).obj a = R.genArity g) (s : GlobularSumOn Θ a)
    {T : Table} {n : Nat} (X : E.Gen T n)
    (hs : (⟨s.table, R.genSystem.pairDim g,
        (sumCompare ((GlobularFunctor.comp E.base (GlobularFunctor.id Θ)).mapCocone_isColimit
            s.isColimit) (chosenCocone E.ext s.table)).app _
          (E.ext.cat.comp (eqToHom (congrArg E.base.obj h).symm) (R.genSystem.fill g))⟩ :
        Σ T : Table, Σ n : Nat, (tableRep E.ext T).val.Cell (n + 1)) = ⟨T, n, E.output X⟩) :
    ∃ W : (modelCat E.ext).Hom (tableRep E.ext T) Y → Y.val.obj (E.base.obj (R.genArity g)),
      (∀ f, (⟨n + 1, E.generated X f⟩ : Σ k : Nat, Y.val.Cell k)
          = ⟨R.genSystem.pairDim g + 1, Y.val.restrict (R.genSystem.fill g) (W f)⟩) ∧
      (∀ f (k : Nat) (e : T.Cells k), ∃ c : Θ.Cell k (R.genArity g),
          f.app _ ((tableGen E.ext T).app k e) = Y.val.restrict (E.base.cell c) (W f)) ∧
      Function.Injective W ∧ Function.Surjective W := by
  -- Steps 1 and 2: `a = a_g`, `T' = T`, `d_g = n`, and `φ_X = ζ_{λ_* s, 𝖼^E_T}(φ_g)`.
  have ha : a = R.genArity g := h
  subst ha
  have h1 := Sigma.mk.inj hs
  have hT : s.table = T := h1.1
  subst hT
  have h2 := Sigma.mk.inj (eq_of_heq h1.2)
  have hn : R.genSystem.pairDim g = n := h2.1
  subst hn
  have hout := eq_of_heq h2.2
  have hu : E.ext.cat.comp (eqToHom (congrArg E.base.obj h).symm) (R.genSystem.fill g)
      = R.genSystem.fill g :=
    Eq.trans (congrArg (fun t => E.ext.cat.comp t (R.genSystem.fill g)) (eqToHom_of_refl _))
      (E.ext.cat.id_comp _)
  have hc := (GlobularFunctor.comp E.base (GlobularFunctor.id Θ)).mapCocone_isColimit s.isColimit
  -- Step 3: `W(f)` is the element of `Y(λ(a_g))` named by `f ∘ ζ_{λ_* s, 𝖼^E_T}`.
  refine ⟨fun f => yonedaEval (C := E.ext.cat) (X := Y.val)
    ((modelCat E.ext).comp f (sumCompare hc (chosenCocone E.ext s.table))), fun f => ?_,
    fun f k e => ?_, (sumCompare_eval_bijective hc Y).1, (sumCompare_eval_bijective hc Y).2⟩
  · -- Step 4: `X[f] = f(ζ(φ_g)) = φ_g^* W(f)`.
    have h3 : E.generated X f = f.app _ ((sumCompare hc (chosenCocone E.ext s.table)).app _
        (R.genSystem.fill g)) :=
      Eq.trans (congrArg (f.app _) hout.symm) (congrArg (fun t => f.app _
        ((sumCompare hc (chosenCocone E.ext s.table)).app _ t)) hu)
    exact congrArg (fun t => (⟨R.genSystem.pairDim g + 1, t⟩ : Σ k : Nat, Y.val.Cell k))
      (Eq.trans h3 (app_sumCompare_eq_restrict hc f (R.genSystem.fill g)))
  · -- Step 5: the member `f(e)` is `f(ζ(λ(s_♯(e)))) = λ(s_♯(e))^* W(f)` (lem:table-cell-map-image).
    refine ⟨tableCell s.cocone e, ?_⟩
    have h5 : tableCell ((GlobularFunctor.comp E.base (GlobularFunctor.id Θ)).mapCocone s.cocone) e
        = E.base.cell (tableCell s.cocone e) :=
      Eq.trans (GlobularFunctor.cell_tableCell _ s.cocone e).symm
        (Eq.trans (GlobularFunctor.comp_cell E.base (GlobularFunctor.id Θ) _)
          (congrArg E.base.cell (GlobularFunctor.id_cell Θ _)))
    have h4 : (tableGen E.ext s.table).app k e
        = (sumCompare hc (chosenCocone E.ext s.table)).app _ (E.base.cell (tableCell s.cocone e)) :=
      Eq.trans (sumCompare_tableCell hc (chosenCocone E.ext s.table) e).symm
        (congrArg ((sumCompare hc (chosenCocone E.ext s.table)).app _) h5)
    exact Eq.trans (congrArg (f.app _) h4)
      (app_sumCompare_eq_restrict hc f (E.base.cell (tableCell s.cocone e)))

end HomotopyHypothesis.Globular
