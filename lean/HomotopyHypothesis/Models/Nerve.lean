import HomotopyHypothesis.Prerequisites.PresheafRestrict
import HomotopyHypothesis.Globular.CompletionCells
import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Models.Model

/-!
# The nerve of a globular set

This file defines the nerve of a globular set over a globular extension and its unit, and proves
that the nerve over a globular completion is a model. It formalizes def:nerve, def:nerve-unit,
lem:nerve-unit-injective and thm:nerve-model of the section "Models of a completion"
(`sec:models-completion`, chapter/models/completion.tex) of the blueprint chapter on models.

Let `E` be a globular extension. An object `b` of `E` has a globular set of cells
`ι^*y(b)`: its `n`-cells are the cells `E_n(b)`, and it restricts along `f : D_m → D_n` by
`h ↦ h ∘ ι(f)`; it is the restriction along `ι` of the representable presheaf `y(b)`. For a
globular set `W`, the nerve `N_E(W)` (`nerve`) is the presheaf on `E` whose value at `b` is
the set of morphisms of globular sets `ι^*y(b) → W`, restricted along `g : a → b` by
precomposition with `h ↦ g ∘ h`. For a presheaf `P` on `E`, the unit `u_P : P → N_E(ι^*P)`
(`nerveUnit`) sends `p ∈ P(b)` to the family of its cells, `h ↦ h^* p`; it is injective at
every globe, since `p` is the value of `u_P(p)` at the identity cell
(`nerveUnit_injective_globe`).

Over a globular completion `Θ` the nerve of every globular set is a model
(`isModel_nerve_of_isCompletion`). Let `c` be a colimit cocone under the diagram of a table
`T` in `Θ` and `s` a compatible family over it in `N_Θ(W)`. Read on the cells of `T`, the
family is a map `σ : [X, y] ↦ s_X(ι(y))`, well defined by compatibility and natural in the
dimension (`nerveFamilyCell`, `nerveFamilyCell_restrict`). Every cell of the globular sum
`|c|` is `c_♯ x` for exactly one cell `x` of `T` (thm:completion-table-cells), so
`h ↦ σ(c_♯^{-1} h)` is an element of `N_Θ(W)(|c|)` (`nerveAmalgam`). It restricts along
each leg to the family, because every cell of a globe of `Θ` is the image of a globe map
(cor:completion-globes-full, `nerveAmalgam_leg`), and it is the only such element, because
the family fixes the value of an amalgamation at every named cell.

The nerve serves as a test model for attachments over a completion
(`Models/CompletionAttach.lean`). No statement here is about globular sets as a category. The
equivalence between models of a completion and globular sets is formalized later, in
FreeModels/Completion.lean: the natural bijection between morphisms of models and maps of
their underlying globular sets (`isFreeOn_id_of_isCompletion`, thm:completion-model-free), and
the equivalence of categories (`restrictGlobes_isEquivalence`,
thm:completion-models-globular-sets), whose essential surjectivity uses the nerve. The results
about models of a completion here are proved without it.

## Background

Recall from Globular/ThetaZero.lean that a globular set is a presheaf on the category of
globes (`Presheaf Globe.category`, def:globular-set). Recall from
Prerequisites/PresheafRestrict.lean that the restriction `F^*X` of a presheaf `X` along a
functor `F` (`Presheaf.restrictAlong`, def:presheaf-restrict-along) has `F^*X(c) = X(F c)`
and the restriction maps of `X` along the images under `F`, and that a morphism of
presheaves restricts componentwise (`PresheafHom.restrictAlong`); both by `rfl`. Recall from
Prerequisites/Yoneda.lean the representable presheaf `y(b)` (`yoneda b`) and the morphism
`y(g) : y(a) → y(b)` of postcomposition with `g` (`yonedaMap g`). Recall from
Models/Model.lean that a presheaf `X` on `E` is a model (`IsModel`, def:model) when for
every table `T` and colimit cocone `c` under `ι ∘ Δ_T`, every compatible family over the
legs (`Presheaf.IsCompatible`) is the family of restrictions of exactly one element of
`X(|c|)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- The nerve `N_E(W)` of a globular set `W` over a globular extension `E`
(blueprint def:nerve). The presheaf on `E` whose value at an object `b` is the set of morphisms of
globular sets `ι^*y(b) → W` from the globular set of cells of `b` (the restriction of the
representable `y(b)` along `ι`, with `n`-cells `E_n(b)`), and whose restriction along
`g : a → b` is precomposition with `ι^*y(g) : h ↦ g ∘ h`. The presheaf laws are the unit and
associativity laws of `E`, read inside the morphisms of globular sets. -/
def nerve (E : GlobularExtension) (W : Presheaf Globe.category) : Presheaf E.cat where
  obj b := PresheafHom ((yoneda b).restrictAlong E.incl) W
  restrict f φ := PresheafHom.comp φ (PresheafHom.restrictAlong E.incl (yonedaMap f))
  restrict_id _ φ := PresheafHom.ext (fun n h => congrArg (φ.app n) (E.cat.id_comp h))
  restrict_comp g f φ := PresheafHom.ext (fun n h => congrArg (φ.app n) (E.cat.assoc g f h))

/-- The restriction in the nerve: `(g^* φ)(h) = φ(g ∘ h)` for `g : a → b`, `φ ∈ N_E(W)(b)` and an
`n`-cell `h` of `E` at `a`; an unfolding equation, by `rfl`. No blueprint node. -/
theorem nerve_restrict_app (E : GlobularExtension) (W : Presheaf Globe.category)
    {a b : E.cat.Obj} (f : E.cat.Hom a b) (φ : (nerve E W).obj b) (n : Nat)
    (h : E.cat.Hom (E.incl.obj n) a) :
    ((nerve E W).restrict f φ).app n h = φ.app n (E.cat.comp f h) := rfl

/-- The unit `u_P : P → N_E(ι^*P)` of the nerve at a presheaf `P` on `E`
(blueprint def:nerve-unit). An element `p ∈ P(b)` goes to the morphism of globular sets
`ι^*y(b) → ι^*P`, `h ↦ h^* p`, the family of its cells. Its naturality in the dimension and
in `b` are the composition law of the restrictions of `P`. -/
def nerveUnit (E : GlobularExtension) (P : Presheaf E.cat) :
    PresheafHom P (nerve E (P.restrictAlong E.incl)) where
  app _ p :=
    { app := fun _ h => P.restrict h p
      naturality := fun f h => P.restrict_comp h (E.incl.map f) p }
  naturality f p := PresheafHom.ext (fun _ h => (P.restrict_comp f h p).symm)

/-- The unit of the nerve on an element: `u_P(p)(h) = h^* p`; an unfolding equation, by `rfl`. No
blueprint node. -/
theorem nerveUnit_app_app (E : GlobularExtension) (P : Presheaf E.cat) (b : E.cat.Obj)
    (p : P.obj b) (n : Nat) (h : E.cat.Hom (E.incl.obj n) b) :
    ((nerveUnit E P).app b p).app n h = P.restrict h p := rfl

/-- The unit of the nerve is injective on cells (blueprint lem:nerve-unit-injective). For a
presheaf `P` on `E` and every `n`, `u_P : P_n → N_E(ι^*P)_n` is injective, since the value of
`u_P(p)` at the identity cell of `ι(D_n)` is `id^* p = p`. -/
theorem nerveUnit_injective_globe (E : GlobularExtension) (P : Presheaf E.cat) (n : Nat) :
    Function.Injective (α := P.Cell n) (β := (nerve E (P.restrictAlong E.incl)).Cell n)
      ((nerveUnit E P).app (E.incl.obj n)) := by
  intro p p' h
  have h' := congrArg (fun φ : (nerve E (P.restrictAlong E.incl)).obj (E.incl.obj n) =>
    φ.app n (E.cat.id (E.incl.obj n))) h
  exact Eq.trans (P.restrict_id _ p).symm (Eq.trans h' (P.restrict_id _ p'))

/-! ### The nerve over a completion is a model -/

section NerveModel

variable {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (W : Presheaf Globe.category)
  {T : Table} {c : Cocone (Functor.comp Θ.incl T.functor)} (hc : IsColimit c)

/-- A compatible family in the nerve over the diagram of a table, read on the cells of
the table: for a globular extension `Θ`, a globular set `W`, a table `T` and a compatible
family `s` of elements `s_X ∈ N_Θ(W)(ι(D_{T(X)}))` over `ι ∘ Δ_T`, the map `[T]_n → W_n`,
`[X, y] ↦ s_X(ι(y))`. It respects the gluing along an edge `e : X → Y`: compatibility gives
`s_X = ι(Δ_T(e))^* s_Y`, so `s_X(ι(y)) = s_Y(ι(Δ_T(e) ∘ y))`. A step of the proof of
thm:nerve-model; no blueprint node of its own. -/
def nerveFamilyCell (s : (X : Zigzag.Vert T.width) → (nerve Θ W).obj (Θ.incl.obj (T.label X)))
    (hs : (nerve Θ W).IsCompatible (Functor.comp Θ.incl T.functor) s) {n : Nat} :
    T.Cells n → W.obj n :=
  Quot.lift (fun r => (s r.1).app n (Θ.incl.map r.2)) (by
    intro r r' hr
    cases hr with
    | edge e y =>
      have hp := congrArg (fun φ : (nerve Θ W).obj (Θ.incl.obj (T.label _)) =>
        φ.app n (Θ.incl.map y)) (hs (Path.cons e (Path.nil (G := Zigzag.graph T.width) _)))
      refine Eq.trans hp.symm ?_
      show (s _).app n (Θ.cat.comp (Θ.incl.map (T.mapPath (Path.cons e (Path.nil _))))
          (Θ.incl.map y)) = (s _).app n (Θ.incl.map (Globe.comp (T.edgeHom e) y))
      refine congrArg ((s _).app n) ?_
      refine Eq.trans (Θ.incl.map_comp _ y).symm ?_
      exact congrArg (fun g => Θ.incl.map (Globe.comp g y)) (T.mapPath_edge e))

/-- The family read on the cells of the table is natural in the dimension:
`σ([T](f)(x)) = W(f)(σ(x))` for a morphism of globes `f : D_m → D_n` and `x ∈ [T]_n`. On a
representative `[X, y]` this is the naturality of the morphism of globular sets `s_X` at
`ι(y)`. A step of the proof of thm:nerve-model; no blueprint node of its own. -/
theorem nerveFamilyCell_restrict
    (s : (X : Zigzag.Vert T.width) → (nerve Θ W).obj (Θ.incl.obj (T.label X)))
    (hs : (nerve Θ W).IsCompatible (Functor.comp Θ.incl T.functor) s) {m n : Nat}
    (f : Globe.Hom m n) (x : T.Cells n) :
    nerveFamilyCell W s hs (T.restrictCell f x) = W.restrict f (nerveFamilyCell W s hs x) := by
  induction x using Quot.ind with
  | mk r =>
    show (s r.1).app m (Θ.incl.map (Globe.comp r.2 f))
      = W.restrict f ((s r.1).app n (Θ.incl.map r.2))
    refine Eq.trans (congrArg ((s r.1).app m) (Θ.incl.map_comp r.2 f)) ?_
    exact (s r.1).naturality f (Θ.incl.map r.2)

/-- The cell of a table naming a given cell of the globular sum, chosen once: for a
globular completion `Θ`, a colimit cocone `c` under `ι ∘ Δ_T` in `Θ` and an `n`-cell `h` of
`Θ` at `|c|`, a cell `c_♯^{-1}(h)` of `T` with `c_♯(c_♯^{-1} h) = h`, which exists by
thm:completion-table-cells (`tableCell_tableCellInv`); by the injectivity half of that
result it is the only one (`tableCellInv_tableCell`). A step of the proof of
thm:nerve-model; no blueprint node of its own. -/
noncomputable def tableCellInv {n : Nat} (h : Θ.Cell n c.pt) : T.Cells n :=
  (tableCell_surjective_of_isCompletion hΘ hc h).choose

/-- `c_♯(c_♯^{-1} h) = h`. A step of the proof of thm:nerve-model; no blueprint node of its
own. -/
theorem tableCell_tableCellInv {n : Nat} (h : Θ.Cell n c.pt) :
    tableCell c (tableCellInv hΘ hc h) = h :=
  (tableCell_surjective_of_isCompletion hΘ hc h).choose_spec

/-- `c_♯^{-1}(c_♯ x) = x`, by injectivity of `c_♯` (thm:completion-table-cells). A step of the
proof of thm:nerve-model; no blueprint node of its own. -/
theorem tableCellInv_tableCell {n : Nat} (x : T.Cells n) :
    tableCellInv hΘ hc (tableCell c x) = x :=
  tableCell_injective_of_isCompletion hΘ hc (tableCell_tableCellInv hΘ hc (tableCell c x))

/-- The amalgamation of a compatible family in the nerve: for a globular completion
`Θ`, a globular set `W`, a colimit cocone `c` under `ι ∘ Δ_T` in `Θ` and a compatible family
`s` over it in `N_Θ(W)`, the morphism of globular sets `ι^*y(|c|) → W`, `h ↦ σ(c_♯^{-1} h)`,
where `σ` is the family read on the cells of `T` (`nerveFamilyCell`). It is natural in the
dimension because `c_♯^{-1}(h ∘ ι(f)) = [T](f)(c_♯^{-1} h)`, by lem:table-cell-map-restrict
and the injectivity of `c_♯`. A step of the proof of thm:nerve-model; no blueprint node of
its own. -/
noncomputable def nerveAmalgam
    (s : (X : Zigzag.Vert T.width) → (nerve Θ W).obj (Θ.incl.obj (T.label X)))
    (hs : (nerve Θ W).IsCompatible (Functor.comp Θ.incl T.functor) s) : (nerve Θ W).obj c.pt where
  app n h := nerveFamilyCell W s hs (tableCellInv hΘ hc h)
  naturality {m n} f h := by
    show nerveFamilyCell W s hs (tableCellInv hΘ hc (Θ.cat.comp h (Θ.incl.map f)))
      = W.restrict f (nerveFamilyCell W s hs (tableCellInv hΘ hc h))
    have hinv : tableCellInv hΘ hc (Θ.cat.comp h (Θ.incl.map f))
        = T.restrictCell f (tableCellInv hΘ hc h) := by
      refine tableCell_injective_of_isCompletion hΘ hc ?_
      refine Eq.trans (tableCell_tableCellInv hΘ hc _) ?_
      refine Eq.trans ?_ (tableCell_restrict c f _).symm
      exact congrArg (fun t => Θ.cat.comp t (Θ.incl.map f)) (tableCell_tableCellInv hΘ hc h).symm
    rw [hinv]
    exact nerveFamilyCell_restrict W s hs f _

/-- The amalgamation restricts along each leg to the family:
`c(X)^*(nerveAmalgam s) = s_X` for every vertex `X` of the zigzag of `T`. Every cell of the
globe `ι(D_{T(X)})` is `ι(y)` for a morphism of globes `y` (cor:completion-globes-full),
and `c(X) ∘ ι(y) = c_♯[X, y]`, so the value there is `σ[X, y] = s_X(ι(y))`. A step of the proof
of thm:nerve-model; no blueprint node of its own. -/
theorem nerveAmalgam_leg
    (s : (X : Zigzag.Vert T.width) → (nerve Θ W).obj (Θ.incl.obj (T.label X)))
    (hs : (nerve Θ W).IsCompatible (Functor.comp Θ.incl T.functor) s) (X : Zigzag.Vert T.width) :
    (nerve Θ W).restrict (c.leg X) (nerveAmalgam hΘ W hc s hs) = s X := by
  refine PresheafHom.ext (fun n g => ?_)
  refine Exists.elim (incl_map_surjective_of_isCompletion hΘ g) (fun y hy => ?_)
  have hy' : Θ.incl.map y = g := hy
  subst hy'
  show nerveFamilyCell W s hs (tableCellInv hΘ hc (Θ.cat.comp (c.leg X) (Θ.incl.map y)))
    = (s X).app n (Θ.incl.map y)
  have hx : Θ.cat.comp (c.leg X) (Θ.incl.map y) = tableCell c (T.cell X y) := rfl
  refine Eq.trans (congrArg (fun t => nerveFamilyCell W s hs (tableCellInv hΘ hc t)) hx) ?_
  exact congrArg (nerveFamilyCell W s hs) (tableCellInv_tableCell hΘ hc (T.cell X y))

end NerveModel

/-- Over a globular completion the nerve of every globular set is a model
(blueprint thm:nerve-model). For a globular completion `Θ` and a globular set `W`, the nerve
`N_Θ(W)` sends every colimit cocone `c` under a table diagram to a limit. A compatible family `s`
over `c` has the amalgamation `nerveAmalgam` (`nerveAmalgam_leg`). Another element `u` with the
same restrictions agrees with it at every cell `h` of `|c|`: `h = c_♯[X, y]` for a cell
`[X, y]` of the table (thm:completion-table-cells), and both values at `c(X) ∘ ι(y)` are
`s_X(ι(y))`, by restriction along `c(X)`. -/
theorem isModel_nerve_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (W : Presheaf Globe.category) : IsModel Θ (nerve Θ W) := by
  intro T c hc s hs
  refine ⟨nerveAmalgam hΘ W hc s hs, nerveAmalgam_leg hΘ W hc s hs, fun u hu => ?_⟩
  refine PresheafHom.ext (fun n h => ?_)
  refine Eq.trans (congrArg (u.app n) (tableCell_tableCellInv hΘ hc h)).symm ?_
  refine Eq.trans ?_ (congrArg ((nerveAmalgam hΘ W hc s hs).app n) (tableCell_tableCellInv hΘ hc h))
  generalize tableCellInv hΘ hc h = x
  induction x using Quot.ind with
  | mk r =>
    have h1 := congrArg (fun φ : (nerve Θ W).obj (Θ.incl.obj (T.label r.1)) =>
      φ.app n (Θ.incl.map r.2)) (hu r.1)
    have h2 := congrArg (fun φ : (nerve Θ W).obj (Θ.incl.obj (T.label r.1)) =>
      φ.app n (Θ.incl.map r.2)) (nerveAmalgam_leg hΘ W hc s hs r.1)
    exact Eq.trans h1 h2.symm

end HomotopyHypothesis.Model
