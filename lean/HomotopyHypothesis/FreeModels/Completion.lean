import HomotopyHypothesis.Prerequisites.Equivalence
import HomotopyHypothesis.Globular.Main
import HomotopyHypothesis.Models.Main
import HomotopyHypothesis.FreeModels.FreeDefs

/-!
# Models of a completion are globular sets

For models `X` and `Y` of a globular completion, every morphism of globular sets `ι^*X → ι^*Y` is
`ι^*g` for exactly one morphism of models `g : X → Y`; this natural bijection is the main
statement. With essential surjectivity it follows that restriction to the globes is an
equivalence of categories from the models of a completion to globular sets. Blueprint chapter
"Free models on globular sets" (`ch:free-models`), section "Models of a completion are globular
sets" (`sec:completion-globular`): `def:restrict-globes`, `thm:completion-model-free`,
`lem:restrict-globes-ess-surj` and `thm:completion-models-globular-sets`, with the remarks
`rem:completion-model-free` and `rem:completion-model-free-cells`.

Restriction to the globes is the functor `ι^*` from the models of a globular extension `E` to
globular sets (`restrictGlobes`): a model `X` goes to its underlying globular set `ι^*X`
(`globCells`), and a morphism of models `g` to `ι^*g`, its components at the globes. Its laws
hold by definition. Let `Θ` be a globular completion.

* Every model `X` of `Θ` is free on its underlying globular set through the identity
  (`isFreeOn_id_of_isCompletion`, `thm:completion-model-free`): every morphism of globular sets
  `φ : ι^*X → ι^*Y` into a model `Y` is `ι^*g` for exactly one morphism of models `g : X → Y`.
  This is the natural bijection between morphisms of models `X → Y` and morphisms of globular sets
  `ι^*X → ι^*Y`, given by the functor `ι^*` itself.
* `ι^*` is essentially surjective (`restrictGlobes_essSurj`, `lem:restrict-globes-ess-surj`): for a
  globular set `W`, the nerve `N_Θ(W)` (`nerve`, `def:nerve`) is a model (`thm:nerve-model`), and
  evaluation at the identity cell, `φ ↦ φ(id_{ι(D_n)})`, is an isomorphism of globular sets
  `ι^*N_Θ(W) ≅ W` (`nerveEvalIso`). Its inverse sends `w ∈ W_n` to the morphism of globular sets
  `h ↦ W(ι^{-1} h)(w)`, where `ι^{-1} h` is the morphism of globes with `ι(ι^{-1} h) = h`, unique
  by `cor:completion-globes-full` (`inclPreimage`).
* `ι^*` is an equivalence of categories (`restrictGlobes_isEquivalence`,
  `thm:completion-models-globular-sets`): it is full and faithful by the first item and essentially
  surjective by the second (`thm:equivalence-iff`).

The morphism is defined by its cells (`rem:completion-model-free-cells`). The value `g_b(x)` is
not defined as the amalgamation in `Y` of the family `φ(c_v^* x)` over the legs `c_v` of a chosen
colimit cocone `c` with vertex `b`; it is the element of `Y(b)` whose restriction along every cell
`h` of `b` is `φ(h^* x)`, obtained by a choice from its existence (`extendElt`). It exists by that
amalgamation, and the completion is used there: every cell of the globular sum `|c|` is
`c_v ∘ ι(y)` for a vertex `v` and a morphism of globes `y` (`thm:completion-table-cells`), and `φ`
commutes with `ι(y)` (`exists_elt_restrict_eq`). Such an element is unique because an element of a
model of a tabular extension is determined by its cells (`eq_of_forall_cell_restrict_eq`), and that
uniqueness gives the naturality of `g` and the uniqueness of `g` at once. No cocone is chosen in a
definition, so nothing is transported along an equation `c.pt = b`. Only the target `Y` has to be a
model: the extension is stated for a presheaf `X` on `Θ`.

## Background

Recall from FreeModels/FreeDefs.lean that the underlying globular set of a presheaf `X` on a
globular extension `E` is its restriction `ι^*X = X ∘ ι` along `ι : 𝔾 → E` (`globCells`,
`def:underlying-globular-set`), so that its `n`-cells are the elements of `X(ι(D_n))`, and that a
model `F` is free on a globular set
`W` through `η : W → ι^*F` (`IsFreeOn`, `def:free-on`) when every morphism of globular sets
`W → ι^*Y` into a model `Y` is `ι^*g ∘ η` for exactly one morphism of models `g : F → Y`. Recall
from Models/Nerve.lean the nerve `N_E(W)` of a globular set `W` (`nerve`, `def:nerve`): its value
at an object `b` is the set of morphisms of globular sets `ι^*y(b) → W`, where the `k`-cells of
`ι^*y(b)` are the `k`-cells `E_k(b)` of `E` at `b`; it restricts along `g : a → b` by
precomposition with `h ↦ g ∘ h`. Recall from Globular/TableCell.lean and
Globular/CompletionCells.lean that, for a colimit cocone `c` under the diagram of a table `T` in a
completion `Θ`, every cell of `|c|` is `c_♯[v, y] = c_v ∘ ι(y)` for a cell `[v, y]` of `T`
(`tableCell`, `tableCell_surjective_of_isCompletion`), and that `ι` is bijective on the morphisms
between globes (`incl_map_injective_of_isCompletion`, `incl_map_surjective_of_isCompletion`).
Recall from Prerequisites/Equivalence.lean that a full, faithful and essentially surjective functor
is an equivalence (`Functor.isEquivalence_of_full_faithful_essSurj`, `thm:equivalence-iff`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-! ### Restriction to the globes -/

/-- Restriction to the globes (`def:restrict-globes`). For a globular extension `E`, the
functor `ι^*` from the models of `E` to globular sets that sends a model `X` to its underlying
globular set `ι^*X = X ∘ ι` (`globCells`, `def:underlying-globular-set`) and a morphism of models
`g : X → Y` to its restriction `ι^*g : ι^*X → ι^*Y` along `ι`, with components `g_{ι(D_n)}`. The
functor laws hold by definition, since restriction along `ι` preserves identities and composites
by definition (`lem:presheaf-restrict-functorial`). -/
def restrictGlobes (E : GlobularExtension) : Functor (modelCat E) globularSetCat where
  obj X := globCells X.val
  map g := PresheafHom.restrictAlong E.incl g
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ι^*X` is the underlying globular set of `X`; this holds by definition. No blueprint node of its
own. -/
theorem restrictGlobes_obj (E : GlobularExtension) (X : Mod E) :
    (restrictGlobes E).obj X = globCells X.val := rfl

/-- `ι^*g` is the restriction of `g` along `ι`; this holds by definition. No blueprint node of its
own. -/
theorem restrictGlobes_map (E : GlobularExtension) {X Y : Mod E} (g : (modelCat E).Hom X Y) :
    (restrictGlobes E).map g = PresheafHom.restrictAlong E.incl g := rfl

/-! ### Extending a morphism of globular sets to a morphism into a model -/

/-- Over a tabular globular extension, an element of a model is determined by its cells:
for a tabular `E`, a model `Y` of `E`, an object `b` and elements `y, y' ∈ Y(b)` with
`h^* y = h^* y'` for every `n` and every `n`-cell `h` of `E` at `b`, `y = y'`. The object `b` is
the vertex of a colimit cocone of a table, which `Y` sends to a limit, and the legs of the cocone
are cells (`lem:sends-to-limit-ext`). This is part (2) of `lem:image-object-cells`
(`IsTabular.eq_of_forall_cell_eq`) at the identity morphism of `E`, stated for the cells `u`
themselves: that lemma reads them through their images `id(u) = u ∘ id`, equal to `u` only
propositionally (`GlobularFunctor.id_cell`). A step of the proofs of `thm:completion-model-free`;
no blueprint node of its own. -/
theorem eq_of_forall_cell_restrict_eq {E : GlobularExtension} (hE : IsTabular E) (Y : Mod E)
    {b : E.cat.Obj} (y y' : Y.val.obj b)
    (h : ∀ (n : Nat) (u : E.Cell n b), Y.val.restrict u y = Y.val.restrict u y') : y = y' := by
  refine Exists.elim (hE b) (fun T hT => Exists.elim hT (fun c hc => ?_))
  have hpt := hc.right
  subst hpt
  exact (Y.property T c hc.left).ext y y' (fun v => h (T.label v) (c.leg v))

/-- A morphism of globular sets into a model prescribes an element at every object: for a
globular completion `Θ`, a presheaf `X` on `Θ`, a model `Y` of `Θ`, a morphism of globular sets
`φ : ι^*X → ι^*Y`, an object `b` and `x ∈ X(b)`, there is `y ∈ Y(b)` with `h^* y = φ(h^* x)` for
every `n` and every `n`-cell `h` of `Θ` at `b`. Name `b` by a colimit cocone `c` of a table `T`
(`thm:completion-tabular`). The family `φ(c_v^* x)` over the legs is compatible, by the naturality
of `φ` and because `c` is a cocone; let `y` be its amalgamation in `Y`. A cell `h` of `|c|` is
`c_v ∘ ι(y')` for a cell `[v, y']` of `T` (`thm:completion-table-cells`), and
`h^* y = ι(y')^* φ(c_v^* x) = φ(ι(y')^* c_v^* x) = φ(h^* x)`. A step of the proof of
`thm:completion-model-free`; no blueprint node of its own. -/
theorem exists_elt_restrict_eq {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {X : Presheaf Θ.cat} {Y : Mod Θ} (φ : PresheafHom (globCells X) (globCells Y.val))
    (b : Θ.cat.Obj) (x : X.obj b) :
    ∃ y : Y.val.obj b, ∀ (n : Nat) (h : Θ.Cell n b),
      Y.val.restrict h y = φ.app n (X.restrict h x) := by
  refine Exists.elim (hΘ.isTabular b) (fun T hT => Exists.elim hT (fun c hc => ?_))
  have hpt := hc.right
  subst hpt
  have hs : Y.val.IsCompatible (Functor.comp Θ.incl T.functor)
      (fun v => φ.app (T.label v) (X.restrict (c.leg v) x)) := by
    intro v w p
    show Y.val.restrict (Θ.incl.map (T.mapPath p)) (φ.app (T.label w) (X.restrict (c.leg w) x))
      = φ.app (T.label v) (X.restrict (c.leg v) x)
    refine Eq.trans (φ.naturality (T.mapPath p) (X.restrict (c.leg w) x)).symm ?_
    refine congrArg (φ.app (T.label v)) ?_
    refine Eq.trans (X.restrict_comp (c.leg w) (Θ.incl.map (T.mapPath p)) x).symm ?_
    exact congrArg (fun t => X.restrict t x) (c.leg_comp p)
  have hY : Y.val.SendsToLimit c := Y.property T c hc.left
  refine ⟨hY.amalgam _ hs, fun n h => ?_⟩
  refine Exists.elim (tableCell_surjective_of_isCompletion hΘ hc.left h) (fun r hr => ?_)
  subst hr
  induction r using Quot.ind with
  | mk r =>
    show Y.val.restrict (Θ.cat.comp (c.leg r.1) (Θ.incl.map r.2)) (hY.amalgam _ hs)
      = φ.app n (X.restrict (Θ.cat.comp (c.leg r.1) (Θ.incl.map r.2)) x)
    refine Eq.trans (Y.val.restrict_comp (c.leg r.1) (Θ.incl.map r.2) _) ?_
    refine Eq.trans (congrArg (Y.val.restrict (Θ.incl.map r.2)) (hY.amalgam_leg _ hs r.1)) ?_
    refine Eq.trans (φ.naturality r.2 (X.restrict (c.leg r.1) x)).symm ?_
    exact congrArg (φ.app n) (X.restrict_comp (c.leg r.1) (Θ.incl.map r.2) x).symm

/-- The element prescribed by a morphism of globular sets, obtained by a choice from
`exists_elt_restrict_eq`. For a globular completion `Θ`, a presheaf `X` on `Θ`, a model `Y`, a
morphism of globular sets `φ : ι^*X → ι^*Y`, an object `b` and `x ∈ X(b)`, the element
`y ∈ Y(b)` with `h^* y = φ(h^* x)` for every cell `h` of `b` (`exists_elt_restrict_eq`). It is
the only such element (`eq_of_forall_cell_restrict_eq`). A step of the proof of
`thm:completion-model-free`; no blueprint node of its own. -/
noncomputable def extendElt {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {X : Presheaf Θ.cat}
    {Y : Mod Θ} (φ : PresheafHom (globCells X) (globCells Y.val)) (b : Θ.cat.Obj)
    (x : X.obj b) : Y.val.obj b :=
  (exists_elt_restrict_eq hΘ φ b x).choose

/-- The chosen element has the prescribed cells: `h^*(extendElt φ b x) = φ(h^* x)` for
every cell `h` of `b` (a step of the proof of `thm:completion-model-free`; no blueprint node of its
own). -/
theorem extendElt_restrict {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {X : Presheaf Θ.cat}
    {Y : Mod Θ} (φ : PresheafHom (globCells X) (globCells Y.val)) (b : Θ.cat.Obj)
    (x : X.obj b) (n : Nat) (h : Θ.Cell n b) :
    Y.val.restrict h (extendElt hΘ φ b x) = φ.app n (X.restrict h x) :=
  (exists_elt_restrict_eq hΘ φ b x).choose_spec n h

/-- The morphism extending a morphism of globular sets: for a globular completion `Θ`, a
presheaf `X` on `Θ`, a model `Y` and a morphism of globular sets `φ : ι^*X → ι^*Y`, the morphism of
presheaves `X → Y` with component `x ↦ extendElt φ b x` at `b`. It is natural: for `f : a → b`
and `x ∈ X(b)`, both `extendElt φ a (f^* x)` and `f^*(extendElt φ b x)` restrict along a cell `h`
of `a` to `φ((f ∘ h)^* x)`, and an element of `Y(a)` is determined by its cells. A step of the
proof of `thm:completion-model-free`; no blueprint node of its own. -/
noncomputable def extendHom {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {X : Presheaf Θ.cat}
    {Y : Mod Θ} (φ : PresheafHom (globCells X) (globCells Y.val)) : PresheafHom X Y.val where
  app b x := extendElt hΘ φ b x
  naturality {a b} f x := by
    refine eq_of_forall_cell_restrict_eq hΘ.isTabular Y _ _ (fun n h => ?_)
    refine Eq.trans (extendElt_restrict hΘ φ a (X.restrict f x) n h) ?_
    refine Eq.trans (congrArg (φ.app n) (X.restrict_comp f h x)).symm ?_
    refine Eq.trans (extendElt_restrict hΘ φ b x n (Θ.cat.comp f h)).symm ?_
    exact Y.val.restrict_comp f h (extendElt hΘ φ b x)

/-- The component of `extendHom φ` at `b` is `extendElt φ b`; this holds by definition. No
blueprint node of its own. -/
theorem extendHom_app {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {X : Presheaf Θ.cat}
    {Y : Mod Θ} (φ : PresheafHom (globCells X) (globCells Y.val)) (b : Θ.cat.Obj)
    (x : X.obj b) : (extendHom hΘ φ).app b x = extendElt hΘ φ b x := rfl

/-- The morphism `extendHom φ` extends `φ`: `ι^*(extendHom φ) = φ`. At the globe `n`,
the element `extendElt φ (ι(D_n)) x` restricts along the identity cell to `φ(id^* x) = φ(x)`.
A step of the proof of `thm:completion-model-free`; no blueprint node of its own. -/
theorem restrictAlong_extendHom {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {X : Presheaf Θ.cat} {Y : Mod Θ} (φ : PresheafHom (globCells X) (globCells Y.val)) :
    PresheafHom.restrictAlong Θ.incl (extendHom hΘ φ) = φ := by
  refine PresheafHom.ext (fun n x => ?_)
  show extendElt hΘ φ (Θ.incl.obj n) x = φ.app n x
  refine Eq.trans (Y.val.restrict_id (Θ.incl.obj n) (extendElt hΘ φ (Θ.incl.obj n) x)).symm ?_
  refine Eq.trans (extendElt_restrict hΘ φ (Θ.incl.obj n) x n (Θ.cat.id (Θ.incl.obj n))) ?_
  exact congrArg (φ.app n) (X.restrict_id (Θ.incl.obj n) x)

/-- Every model of a completion is free on its underlying globular set through the
identity (`thm:completion-model-free`). For a globular completion `Θ` and a model `X` of `Θ`, every
morphism of globular sets `φ : ι^*X → ι^*Y` into a model `Y` of `Θ` is `ι^*g` for exactly one
morphism of models `g : X → Y`. So, for every model `Y`, `g ↦ ι^*g` is a bijection from the
morphisms of models `X → Y` to the morphisms of globular sets `ι^*X → ι^*Y`; as this holds for
every model `X`, the functor `ι^*` (`def:restrict-globes`) is full and faithful. The morphism is
`extendHom φ` (`restrictAlong_extendHom`). Another `g'` with `ι^*g' = φ` agrees with it at every
`x ∈ X(b)`: along a cell `h` of `b`, `h^*(g'(x)) = g'(h^* x) = φ(h^* x)`, and an element of `Y(b)`
is determined by its cells. -/
theorem isFreeOn_id_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (X : Mod Θ) :
    IsFreeOn (globCells X.val) X (PresheafHom.id (globCells X.val)) := by
  intro Y φ
  refine ⟨extendHom hΘ φ, restrictAlong_extendHom hΘ φ, fun g' hg' => ?_⟩
  refine PresheafHom.ext (fun b x => ?_)
  refine eq_of_forall_cell_restrict_eq hΘ.isTabular Y _ _ (fun n h => ?_)
  refine Eq.trans (g'.naturality h x).symm ?_
  refine Eq.trans (PresheafHom.congr_app hg' n (X.val.restrict h x)) ?_
  exact (extendElt_restrict hΘ φ b x n h).symm

/-! ### The nerve of a globular set restricts to the globular set -/

/-- The morphism of globes named by a morphism between globes of a completion, obtained by a
choice. For a globular completion `Θ` and `h : ι(D_k) → ι(D_n)`, the morphism of
globes `ι^{-1} h : D_k → D_n` with `ι(ι^{-1} h) = h` (`cor:completion-globes-full`,
`incl_map_inclPreimage`); it is the only one (`inclPreimage_eq`). A step of the proof of
`lem:restrict-globes-ess-surj`; no blueprint node of its own. -/
noncomputable def inclPreimage {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {k n : Nat}
    (h : Θ.cat.Hom (Θ.incl.obj k) (Θ.incl.obj n)) : Globe.Hom k n :=
  (incl_map_surjective_of_isCompletion hΘ h).choose

/-- `ι(ι^{-1} h) = h` (a step of the proof of `lem:restrict-globes-ess-surj`; no blueprint
node of its own). -/
theorem incl_map_inclPreimage {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {k n : Nat}
    (h : Θ.cat.Hom (Θ.incl.obj k) (Θ.incl.obj n)) : Θ.incl.map (inclPreimage hΘ h) = h :=
  (incl_map_surjective_of_isCompletion hΘ h).choose_spec

/-- `ι^{-1} h = y` whenever `ι(y) = h`, by the injectivity of `ι` on morphisms
(`cor:completion-globes-full`; a step of the proof of `lem:restrict-globes-ess-surj`; no blueprint
node of its own). -/
theorem inclPreimage_eq {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {k n : Nat}
    {h : Θ.cat.Hom (Θ.incl.obj k) (Θ.incl.obj n)} {y : Globe.Hom k n}
    (hy : Θ.incl.map y = h) : inclPreimage hΘ h = y :=
  incl_map_injective_of_isCompletion hΘ (Eq.trans (incl_map_inclPreimage hΘ h) hy.symm)

/-- Evaluation at the identity cell: for a globular extension `E` and a globular set `W`,
the morphism of globular sets `ι^*N_E(W) → W` sending `φ ∈ N_E(W)(ι(D_n))`, a morphism of globular
sets `ι^*y(ι(D_n)) → W`, to its value `φ(id_{ι(D_n)})` at the identity cell. It is natural: for
`f : D_m → D_n`, `(ι(f)^* φ)(id) = φ(ι(f)) = φ(id ∘ ι(f)) = W(f)(φ(id))`, by the naturality of
`φ`. A step of the proof of `lem:restrict-globes-ess-surj`; no blueprint node of its own. -/
def nerveEval (E : GlobularExtension) (W : Presheaf Globe.category) :
    PresheafHom (globCells (nerve E W)) W where
  app n φ := φ.app n (E.cat.id (E.incl.obj n))
  naturality {m n} f φ := by
    show φ.app m (E.cat.comp (E.incl.map f) (E.cat.id (E.incl.obj m)))
      = W.restrict f (φ.app n (E.cat.id (E.incl.obj n)))
    refine Eq.trans (congrArg (φ.app m) (E.cat.comp_id (E.incl.map f))) ?_
    refine Eq.trans (congrArg (φ.app m) (E.cat.id_comp (E.incl.map f))).symm ?_
    exact φ.naturality f (E.cat.id (E.incl.obj n))

/-- The element of the nerve at a globe named by a cell of the globular set: for a
globular completion `Θ`, a globular set `W` and `w ∈ W_n`, the morphism of globular sets
`ι^*y(ι(D_n)) → W`, `h ↦ W(ι^{-1} h)(w)`. It is natural in the dimension `k` of `h` because
`ι^{-1}(h ∘ ι(f)) = ι^{-1}(h) ∘ f`, both having the image `h ∘ ι(f)` under `ι`. A step of the
proof of `lem:restrict-globes-ess-surj`; no blueprint node of its own. -/
noncomputable def nerveGlobeElt {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (W : Presheaf Globe.category) {n : Nat} (w : W.obj n) : (nerve Θ W).obj (Θ.incl.obj n) where
  app _ h := W.restrict (inclPreimage hΘ h) w
  naturality {k' k} f h := by
    show W.restrict (inclPreimage hΘ (Θ.cat.comp h (Θ.incl.map f))) w
      = W.restrict f (W.restrict (inclPreimage hΘ h) w)
    have hpre : inclPreimage hΘ (Θ.cat.comp h (Θ.incl.map f))
        = Globe.comp (inclPreimage hΘ h) f := by
      refine inclPreimage_eq hΘ ?_
      refine Eq.trans (Θ.incl.map_comp (inclPreimage hΘ h) f) ?_
      exact congrArg (fun t => Θ.cat.comp t (Θ.incl.map f)) (incl_map_inclPreimage hΘ h)
    refine Eq.trans (congrArg (fun t => W.restrict t w) hpre) ?_
    exact W.restrict_comp (inclPreimage hΘ h) f w

/-- The inverse of evaluation at the identity cell: for a globular completion `Θ` and a
globular set `W`, the morphism of globular sets `W → ι^*N_Θ(W)`, `w ↦ nerveGlobeElt w`. It is
natural because `ι^{-1}(ι(f) ∘ h) = f ∘ ι^{-1}(h)` for `f : D_m → D_n`. A step of the proof of
`lem:restrict-globes-ess-surj`; no blueprint node of its own. -/
noncomputable def nerveEvalInv {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (W : Presheaf Globe.category) : PresheafHom W (globCells (nerve Θ W)) where
  app _ w := nerveGlobeElt hΘ W w
  naturality {m n} f w := by
    refine PresheafHom.ext (fun k h => ?_)
    show W.restrict (inclPreimage hΘ h) (W.restrict f w)
      = W.restrict (inclPreimage hΘ (Θ.cat.comp (Θ.incl.map f) h)) w
    have hpre : inclPreimage hΘ (Θ.cat.comp (Θ.incl.map f) h)
        = Globe.comp f (inclPreimage hΘ h) := by
      refine inclPreimage_eq hΘ ?_
      refine Eq.trans (Θ.incl.map_comp f (inclPreimage hΘ h)) ?_
      exact congrArg (fun t => Θ.cat.comp (Θ.incl.map f) t) (incl_map_inclPreimage hΘ h)
    refine Eq.trans (W.restrict_comp f (inclPreimage hΘ h) w).symm ?_
    exact congrArg (fun t => W.restrict t w) hpre.symm

/-- The underlying globular set of the nerve of a globular set over a completion is the
globular set: for a globular completion `Θ` and a globular set `W`, evaluation at the identity
cell (`nerveEval`) is an isomorphism of globular sets `ι^*N_Θ(W) ≅ W`, with inverse
`nerveEvalInv`. One round trip: `W(ι^{-1} h)(φ(id)) = φ(id ∘ ι(ι^{-1} h)) = φ(h)` by the
naturality of `φ`; the other: `W(ι^{-1} id)(w) = W(id)(w) = w`, since `ι^{-1}(id) = id`. A step
of the proof of `lem:restrict-globes-ess-surj`; no blueprint node of its own. -/
noncomputable def nerveEvalIso {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (W : Presheaf Globe.category) :
    Iso (C := presheafCat Globe.category) (globCells (nerve Θ W)) W where
  hom := nerveEval Θ W
  inv := nerveEvalInv hΘ W
  inv_hom := by
    refine PresheafHom.ext (fun n φ => ?_)
    refine PresheafHom.ext (fun k h => ?_)
    show W.restrict (inclPreimage hΘ h) (φ.app n (Θ.cat.id (Θ.incl.obj n))) = φ.app k h
    refine Eq.trans (φ.naturality (inclPreimage hΘ h) (Θ.cat.id (Θ.incl.obj n))).symm ?_
    refine congrArg (φ.app k) ?_
    exact Eq.trans (Θ.cat.id_comp _) (incl_map_inclPreimage hΘ h)
  hom_inv := by
    refine PresheafHom.ext (fun n w => ?_)
    show W.restrict (inclPreimage hΘ (Θ.cat.id (Θ.incl.obj n))) w = w
    refine Eq.trans (congrArg (fun t => W.restrict t w) (inclPreimage_eq hΘ (Θ.incl.map_id n))) ?_
    exact W.restrict_id n w

/-- Restriction to the globes is essentially surjective over a completion
(`lem:restrict-globes-ess-surj`). For a globular completion `Θ`, every globular set `W` is
isomorphic to the underlying globular set `ι^*X` of a model `X` of `Θ`. Take for `X` the nerve
`N_Θ(W)`, a model by `thm:nerve-model`; evaluation at the identity cell is an isomorphism
`ι^*N_Θ(W) ≅ W` (`nerveEvalIso`), since every cell of a globe of `Θ` is `ι(y)` for exactly one
morphism of globes `y` (`cor:completion-globes-full`). -/
theorem restrictGlobes_essSurj {Θ : GlobularExtension} (hΘ : IsCompletion Θ) :
    (restrictGlobes Θ).EssSurj :=
  fun W => ⟨⟨nerve Θ W, isModel_nerve_of_isCompletion hΘ W⟩, ⟨nerveEvalIso hΘ W⟩⟩

/-- The models of a completion are the globular sets (`thm:completion-models-globular-sets`). For a
globular completion `Θ`, restriction to the globes `ι^*` (`def:restrict-globes`) is an equivalence
of categories (`def:equivalence`) from the models of `Θ` to globular sets. It is full and faithful
because every model is free on its underlying globular set through the identity
(`thm:completion-model-free`), and essentially surjective (`lem:restrict-globes-ess-surj`); then
`thm:equivalence-iff` applies. -/
theorem restrictGlobes_isEquivalence {Θ : GlobularExtension} (hΘ : IsCompletion Θ) :
    (restrictGlobes Θ).IsEquivalence := by
  refine Functor.isEquivalence_of_full_faithful_essSurj _ ?_ ?_ (restrictGlobes_essSurj hΘ)
  · -- Full: the existence half of `thm:completion-model-free`.
    intro X Y φ
    refine Exists.elim (isFreeOn_id_of_isCompletion hΘ X Y φ) (fun g hg => ?_)
    exact ⟨g, hg.left⟩
  · -- Faithful: the uniqueness half of `thm:completion-model-free`, at `φ = ι^*g`.
    intro X Y f g hfg
    refine Exists.elim (isFreeOn_id_of_isCompletion hΘ X Y ((restrictGlobes Θ).map g))
      (fun g₀ hg₀ => ?_)
    exact Eq.trans (hg₀.right f hfg) (hg₀.right g rfl).symm

end HomotopyHypothesis.Model
