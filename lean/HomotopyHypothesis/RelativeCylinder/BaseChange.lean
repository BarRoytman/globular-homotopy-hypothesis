import HomotopyHypothesis.RelativeCylinder.MarkingCylinderExists
import HomotopyHypothesis.PresentedComplexes.BaseChange
import HomotopyHypothesis.PresentedComplexes.RepImage
import HomotopyHypothesis.PresentedComplexes.Injective

/-!
# Cylinder data and relative cylinders along a morphism of globular extensions

This file formalizes the first part of the blueprint section "Relative cylinders along a morphism
of globular extensions" (`sec:relcylinders-basechange`). Throughout, `σ : E → E'` is a morphism of
globular extensions, `O` are composition operations on `E` and `O'` composition operations on `E'`
with `σ_♯O = O'`; this equation is the hypothesis `hO : O.image σ = O'` of every declaration that
uses `O'`. Let `S` be a marking of a table `T` and `Y` a model of `E'`.

The restriction `σ^*d = (σ^*f₀ ∘ ζ^σ_T, σ^*f₁ ∘ ζ^σ_T, h)` of a cylinder datum `d = (f₀, f₁, h)`
for `S` in `Y`, formed with `O'`, is a cylinder datum for `S` in `σ^*Y`, formed with `O`
(`MarkingCylDatum.restrict`, blueprint `def:marking-datum-restriction`). Restriction is a bijection
from the cylinder data for `S` in `Y` to those in `σ^*Y` (blueprint `lem:marking-datum-restrict`):
its inverse `MarkingCylDatum.extend` replaces the bottom and the top by their factorizations
through the free model `ζ^σ_T`, and the two composites are the identity by
`MarkingCylDatum.restrict_extend` and `MarkingCylDatum.extend_restrict`. The comparison
`ζ̄^σ_S : J^E_S → σ^* J^{E'}_S` of the chosen relative cylinders of `S` over `(E, O)` and over
`(E', O')` is the lift of the restriction of the datum of `J^{E'}_S` (`relCylCompare`, blueprint
`def:relative-cylinder-comparison`). The section continues in `BaseChangeFree.lean`, which proves
that `ζ̄^σ_S` exhibits `J^{E'}_S` as a free model of `E'` on `J^E_S` along `σ`.

The proofs are those of the blueprint. The two compatibility proofs,
`MarkingCylDatum.restrict_compatible` and `MarkingCylDatum.extend_compatible`, apply
`isCompatibleAt_image_iff` (blueprint `lem:conjugate-image` (b)); the second needs compatibility at
the proper faces of a mark in `Y` as a hypothesis of that lemma, and so runs a strong induction on
the dimension of the mark, as the blueprint proof says. Two lemmas are stated separately for the
formalization: `restrictModelHom_repCompare_tableGen` is the equation
`(σ^*f ∘ ζ^σ_T)(e) = f(e)`, with `f(e)` read in `σ^*Y`, of Step 1 of the proof of
`def:marking-datum-restriction` (`eq:relcyl-restrict-generating`), and `isCompatibleAt_congr_fun` lets
compatibility be transported along maps that agree pointwise without being equal by definition. Step 1
of the proof of `lem:marking-datum-restrict` (a), `lift^σ(g)(e) = g(e)` read in `Y`, is
`Model.lift_repCompare_tableGen` of `PresentedComplexes/Injective.lean`.

## Background

The restriction `σ^*Y` of a model `Y` of `E'` and the restriction `σ^*u` of a morphism of models
`u` are `restrictModel σ Y` and `restrictModelHom σ u` (in `Restriction/Restrict.lean`, blueprint
`def:restrict-model`). An `n`-cell `y` of `Y` read as an `n`-cell of `σ^*Y` is
`Presheaf.cellToRestrict σ Y.val y`, and the reverse reading is `Presheaf.cellOfRestrict`
(in `Globular/RestrictCell.lean`, blueprint `def:cell-to-restrict`); on paper both are the
identity. The image `σ_♯O` of composition operations (`CompositionOps.image`, in
`AraCoherator/Images.lean`, blueprint `def:ops-image`) has as operations the images under `σ`
of the operations of `O`.

The comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}` (`repCompare σ T`, in
`PresentedComplexes/BaseChange.lean`, blueprint `def:representable-comparison`) sends the
generating cell of each cell `e` of `[T]` to the generating cell of `e`, read in the restriction
(`repCompare_tableGen`), and it exhibits `D^T_{E'}` as a free model of `E'` on `D^T_E` along `σ`
(`isFreeModel_repCompare`, blueprint `thm:representable-comparison-free`). A morphism of models
`η : X → σ^*Z` exhibits `Z` as a free model along `σ` (`IsFreeModel`, in
`Restriction/FreeModel.lean`, blueprint `def:free-model`) when every morphism of models
`g : X → σ^*W` is `σ^*u ∘ η` for exactly one morphism of models `u : Z → W`; this `u` is the
factorization `lift^σ(g)`, written `h.lift W g` for the proof `h` of freeness (blueprint
`def:free-model-lift`, `lem:free-model-lift`).

A cylinder datum `d = (f₀, f₁, h)` for `S` in a model `Y`, formed with `O`
(`MarkingCylDatum O S Y`, in `MarkingDatum.lean`, blueprint `def:marking-cylinder-datum`), has a
bottom `f₀ = d.bot` and a top
`f₁ = d.top`, morphisms of models `D^T → Y` that agree on the generating cells of the cells of
`S`, and a middle `(k+1)`-cell `h(v) = d.mid v hv` at every mark `v` of dimension `k`, such that
`h` is compatible at every mark with `f̲₀` and `f̲₁`. Here `f̲ = tableCellMap f` is the morphism of
globular sets `[T] → Y` sending a cell `e` to `f(e)`, the image of its generating cell
`(tableGen E T).app k e`. Compatibility at a mark `v` (`IsCompatibleAt`, in `ConjugateDefs.lean`,
blueprint `def:compatible-at`) says that `h(v)` has source the conjugate of `f₀(v)` along `v` by
`h` and target `f₁(v)`. A morphism of models `g` carries one datum to another (`Carries`) when it
sends bottom, top and middle cells of the first to those of the second, and `d.map g` is the image
`g_* d` (blueprint `def:marking-cylinder-datum-image`). A relative cylinder `R` of `S`
(`RelCylinder`, in `MarkingCylinder.lean`, blueprint `def:marking-relative-cylinder`) is a complex
`R.cx` with a datum `R.datum` such that every cylinder datum `d` for `S` in a model is carried to
by exactly one morphism out of `R.cx.model`, the lift `R.lift d` (blueprint
`def:relative-cylinder-lift`). The chosen relative cylinder `J_S` of `S` over `(E, O)` is
`relCyl O S` (in `MarkingCylinderExists.lean`, blueprint `def:chosen-relative-cylinder`), with datum
`(β, θ, μ)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- Compatibility at a cell is unchanged when the two graded maps and the family of middle cells are
replaced by pointwise equal ones. It moves compatibility between maps that are equal cell by cell
but not by definition, such as `g̲` and `e ↦ f(e)` read in `σ^*Y` in the proofs below. -/
theorem isCompatibleAt_congr_fun {O : CompositionOps E} {W : Presheaf Globe.category}
    {A : SubPresheaf W} {Y : Mod E} {f₀ f₁ f₀' f₁' : GradedMap W Y}
    {h h' : MiddleCells W A Y}
    (h₀ : ∀ (k : Nat) (v : W.obj k), f₀ k v = f₀' k v) (h₁ : ∀ (k : Nat) (v : W.obj k), f₁ k v = f₁' k v)
    (hh : ∀ (k : Nat) (v : W.obj k) (hv : ¬ A.mem k v), h k v hv = h' k v hv) {k : Nat}
    (v : W.obj k) (hv : ¬ A.mem k v) :
    IsCompatibleAt O W A f₀ f₁ h v hv ↔ IsCompatibleAt O W A f₀' f₁' h' v hv := by
  have e₀ : f₀ = f₀' := funext fun k => funext fun v => h₀ k v
  have e₁ : f₁ = f₁' := funext fun k => funext fun v => h₁ k v
  have e₂ : h = h' := funext fun k => funext fun v => funext fun hv => hh k v hv
  subst e₀
  subst e₁
  subst e₂
  exact Iff.rfl

variable {O : CompositionOps E} {T : Table} {S : T.Marking}

/-- For a morphism of models `f : D^T_{E'} → Y` and a cell `e` of `[T]`, the morphism
`σ^*f ∘ ζ^σ_T` sends `e` to `f(e)` read as a cell of `σ^*Y`. This is the equation
`eq:relcyl-restrict-generating` of Step 1 of the proof of `def:marking-datum-restriction`, obtained
from `repCompare_tableGen` and `lem:cell-to-restrict-map` (1). -/
theorem restrictModelHom_repCompare_tableGen (σ : GlobularFunctor E E') {Y : Mod E'}
    (f : (modelCat E').Hom (tableRep E' T) Y) {k : Nat} (e : T.Cells k) :
    ((modelCat E).comp (restrictModelHom σ f) (repCompare σ T)).app _ ((tableGen E T).app k e)
      = Presheaf.cellToRestrict σ Y.val (f.app _ ((tableGen E' T).app k e)) :=
  Eq.trans (congrArg ((restrictModelHom σ f).app _) (repCompare_tableGen σ T e))
    (Presheaf.cellToRestrict_map σ f _)

/-- **The restriction of a cylinder datum is compatible** (blueprint
`def:marking-datum-restriction`, Step 2 of the proof). Let `σ : E → E'` be a morphism of globular
extensions, `O` composition operations on `E` and `O'` composition operations on `E'` with
`σ_♯O = O'`. Let `S` be a marking of a table `T`, `Y` a model of `E'` and `d = (f₀, f₁, h)` a
cylinder datum for `S` in `Y` formed with `O'`, and write `g_i = σ^*f_i ∘ ζ^σ_T` for `i = 0, 1`.
Then for every mark `v` of `S`, the family of the cells `h(u)` read in `σ^*Y` is compatible at `v`,
for `O` in `σ^*Y`, with `g̲₀` and `g̲₁`. -/
theorem MarkingCylDatum.restrict_compatible (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O' S Y) {k : Nat} (v : T.Cells k)
    (hv : S.IsMark v) :
    IsCompatibleAt O T.cellSet S.cells (Y := restrictModel σ Y)
      (tableCellMap ((modelCat E).comp (restrictModelHom σ d.bot) (repCompare σ T))).app
      (tableCellMap ((modelCat E).comp (restrictModelHom σ d.top) (repCompare σ T))).app
      (fun _ v hv => Presheaf.cellToRestrict σ Y.val (d.mid v hv)) v hv := by
  subst hO
  -- `lem:conjugate-image` (b) for the globular set `[T]`, its sub-presheaf `S`, the model `Y`, the
  -- maps `f̲₀`, `f̲₁`, the family `h` and the mark `v`; the compatibility at the proper faces of `v`
  -- is that of `d`.
  have hiff := isCompatibleAt_image_iff O σ Y (f₀ := (tableCellMap d.bot).app)
    (f₁ := (tableCellMap d.top).app) (fun _ e he => d.agree e he) (fun _ v hv => d.mid v hv) v hv
    (fun _ _ _ hu => d.compatible _ hu)
    (fun i hi ε => ((tableCellMap d.bot).naturality (Globe.face i k hi ε) v).symm)
  -- The maps `e ↦ f_i(e)` read in `σ^*Y` are `g̲_i`, by `eq:relcyl-restrict-generating`.
  refine (isCompatibleAt_congr_fun (A := S.cells) ?_ ?_ (fun _ _ _ => rfl) v hv).mp (hiff.mp (d.compatible v hv))
  · intro k' e
    exact (restrictModelHom_repCompare_tableGen σ d.bot e).symm
  · intro k' e
    exact (restrictModelHom_repCompare_tableGen σ d.top e).symm

/-- **The restriction of a cylinder datum** (blueprint `def:marking-datum-restriction`). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E` and `O'`
composition operations on `E'` with `σ_♯O = O'`. Let `S` be a marking of a table `T`, `Y` a model of
`E'` and `d = (f₀, f₁, h)` a cylinder datum for `S` in `Y` formed with `O'`. The restriction of `d`
along `σ` is the cylinder datum for `S` in `σ^*Y`, formed with `O`,
`σ^*d = (σ^*f₀ ∘ ζ^σ_T, σ^*f₁ ∘ ζ^σ_T, h)`, with each middle cell `h(v)` read in `σ^*Y`. -/
noncomputable def MarkingCylDatum.restrict (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O' S Y) :
    MarkingCylDatum O S (restrictModel σ Y) where
  bot := (modelCat E).comp (restrictModelHom σ d.bot) (repCompare σ T)
  top := (modelCat E).comp (restrictModelHom σ d.top) (repCompare σ T)
  mid v hv := Presheaf.cellToRestrict σ Y.val (d.mid v hv)
  agree e he := Eq.trans (restrictModelHom_repCompare_tableGen σ d.bot e)
    (Eq.trans (congrArg (Presheaf.cellToRestrict σ Y.val) (d.agree e he))
      (restrictModelHom_repCompare_tableGen σ d.top e).symm)
  compatible v hv := MarkingCylDatum.restrict_compatible σ hO d v hv

/-- The bottom of `σ^*d` is `σ^*f₀ ∘ ζ^σ_T`, for rewriting. -/
theorem MarkingCylDatum.restrict_bot (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O' S Y) :
    (d.restrict σ hO).bot = (modelCat E).comp (restrictModelHom σ d.bot) (repCompare σ T) := rfl

/-- The top of `σ^*d` is `σ^*f₁ ∘ ζ^σ_T`, for rewriting. -/
theorem MarkingCylDatum.restrict_top (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O' S Y) :
    (d.restrict σ hO).top = (modelCat E).comp (restrictModelHom σ d.top) (repCompare σ T) := rfl

/-- The middle cell of `σ^*d` at a mark `v` is `h(v)` read in `σ^*Y`, for rewriting. -/
theorem MarkingCylDatum.restrict_mid (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O' S Y) {k : Nat} (v : T.Cells k)
    (hv : S.IsMark v) : (d.restrict σ hO).mid v hv = Presheaf.cellToRestrict σ Y.val (d.mid v hv) :=
  rfl

/-- **The extension of a cylinder datum is compatible** (blueprint `lem:marking-datum-restrict`
(a), Step 2 of the proof). Let `σ : E → E'` be a morphism of globular extensions, `O` composition
operations on `E` and `O'` composition operations on `E'` with `σ_♯O = O'`. Let `S` be a marking of
a table `T`, `Y` a model of `E'` and `(g₀, g₁, k)` a cylinder datum for `S` in `σ^*Y` formed with
`O`, and write `g'_i = lift^σ(g_i)` for `i = 0, 1`. Then for every mark `v` of `S`, the family of
the cells `k(u)` read in `Y` is compatible at `v`, for `O'` in `Y`, with `g̲'₀` and `g̲'₁`. The
family `k` of the blueprint is `d.mid`; the natural number `k` of the Lean statement is the
dimension of `v`. -/
theorem MarkingCylDatum.extend_compatible (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O S (restrictModel σ Y)) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) :
    IsCompatibleAt O' T.cellSet S.cells (Y := Y)
      (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.bot)).app
      (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.top)).app
      (fun _ v hv => Presheaf.cellOfRestrict σ Y.val (d.mid v hv)) v hv := by
  subst hO
  -- Step 1 of the blueprint proof: `g'₀` and `g'₁` agree on the cells of `S`.
  have hagree : ∀ (k : Nat) (e : T.Cells k), S.cells.mem k e →
      (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.bot)).app k e
        = (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.top)).app k e := fun _ e he =>
    Eq.trans (lift_repCompare_tableGen σ T Y d.bot e)
      (Eq.trans (congrArg (Presheaf.cellOfRestrict σ Y.val) (d.agree e he))
        (lift_repCompare_tableGen σ T Y d.top e).symm)
  -- Step 2: strong induction on the dimension of the mark, as an induction on a bound `m`; the
  -- compatibility at the proper faces of `v` is a hypothesis of `lem:conjugate-image` (b).
  have hall : ∀ (m k : Nat), k < m → ∀ (v : T.Cells k) (hv : S.IsMark v),
      IsCompatibleAt (O.image σ) T.cellSet S.cells (Y := Y)
        (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.bot)).app
        (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.top)).app
        (fun _ v hv => Presheaf.cellOfRestrict σ Y.val (d.mid v hv)) v hv := by
    intro m
    induction m with
    | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
    | succ m ih =>
      intro k hk v hv
      have hiff := isCompatibleAt_image_iff O σ Y
        (f₀ := (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.bot)).app)
        (f₁ := (tableCellMap ((isFreeModel_repCompare σ T).lift Y d.top)).app) hagree
        (fun _ v hv => Presheaf.cellOfRestrict σ Y.val (d.mid v hv)) v hv
        (fun i hi _ hu => ih i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hk)) _ hu)
        (fun i hi ε => ((tableCellMap ((isFreeModel_repCompare σ T).lift Y d.bot)).naturality
          (Globe.face i k hi ε) v).symm)
      -- Read in `σ^*Y`, the maps `e ↦ g'_i(e)` are `g̲_i`, and the middle cells of `d` read in `Y`
      -- and back are the middle cells of `d` (Step 1 and `lem:cell-to-restrict-inv`); so the
      -- compatibility of `d` at `v` is the right-hand side of the equivalence.
      refine hiff.mpr ((isCompatibleAt_congr_fun (A := S.cells) ?_ ?_ ?_ v hv).mp (d.compatible v hv))
      · intro k' e
        refine Eq.trans ?_ (congrArg (Presheaf.cellToRestrict σ Y.val)
          (lift_repCompare_tableGen σ T Y d.bot e)).symm
        exact (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _).symm
      · intro k' e
        refine Eq.trans ?_ (congrArg (Presheaf.cellToRestrict σ Y.val)
          (lift_repCompare_tableGen σ T Y d.top e)).symm
        exact (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _).symm
      · intro k' e he
        exact (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _).symm
  exact hall (k + 1) k (Nat.lt_succ_self k) v hv

/-- **The extension of a cylinder datum** (blueprint `lem:marking-datum-restrict` (a)). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E` and `O'`
composition operations on `E'` with `σ_♯O = O'`. Let `S` be a marking of a table `T`, `Y` a model of
`E'` and `(g₀, g₁, k)` a cylinder datum for `S` in `σ^*Y` formed with `O`. Its extension is the
cylinder datum `(lift^σ(g₀), lift^σ(g₁), k)` for `S` in `Y`, formed with `O'`, with each middle
cell `k(v)` read in `Y`; the bottom and the top are the factorizations through `ζ^σ_T`, which
exhibits `D^T_{E'}` as a free model on `D^T_E` along `σ` (`thm:representable-comparison-free`
(b)). -/
noncomputable def MarkingCylDatum.extend (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O S (restrictModel σ Y)) :
    MarkingCylDatum O' S Y where
  bot := (isFreeModel_repCompare σ T).lift Y d.bot
  top := (isFreeModel_repCompare σ T).lift Y d.top
  mid v hv := Presheaf.cellOfRestrict σ Y.val (d.mid v hv)
  agree e he := Eq.trans (lift_repCompare_tableGen σ T Y d.bot e)
    (Eq.trans (congrArg (Presheaf.cellOfRestrict σ Y.val) (d.agree e he))
      (lift_repCompare_tableGen σ T Y d.top e).symm)
  compatible v hv := MarkingCylDatum.extend_compatible σ hO d v hv

/-- **Cylinder data in a model and in its restriction**, part (b) of blueprint
`lem:marking-datum-restrict`, first half. Let `σ : E → E'` be a morphism of globular extensions,
`O` composition operations on `E` and `O'` composition operations on `E'` with `σ_♯O = O'`. Let `S`
be a marking of a table `T` and `Y` a model of `E'`. For every cylinder datum `d` for `S` in `σ^*Y`
formed with `O`, the restriction of its extension is `d`. -/
theorem MarkingCylDatum.restrict_extend (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O S (restrictModel σ Y)) :
    (d.extend σ hO).restrict σ hO = d :=
  MarkingCylDatum.ext ((isFreeModel_repCompare σ T).lift_unit Y d.bot)
    ((isFreeModel_repCompare σ T).lift_unit Y d.top)
    (fun _ _ => Presheaf.cellToRestrict_cellOfRestrict σ Y.val _)

/-- **Cylinder data in a model and in its restriction**, part (b) of blueprint
`lem:marking-datum-restrict`, second half. Let `σ : E → E'` be a morphism of globular extensions,
`O` composition operations on `E` and `O'` composition operations on `E'` with `σ_♯O = O'`. Let `S`
be a marking of a table `T` and `Y` a model of `E'`. For every cylinder datum `d` for `S` in `Y`
formed with `O'`, the extension of its restriction `σ^*d` is `d`. With
`MarkingCylDatum.restrict_extend`, restriction and extension are mutually inverse bijections. -/
theorem MarkingCylDatum.extend_restrict (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y : Mod E'} (d : MarkingCylDatum O' S Y) :
    (d.restrict σ hO).extend σ hO = d :=
  MarkingCylDatum.ext ((isFreeModel_repCompare σ T).lift_unique Y _ d.bot rfl).symm
    ((isFreeModel_repCompare σ T).lift_unique Y _ d.top rfl).symm
    (fun _ _ => Presheaf.cellOfRestrict_cellToRestrict σ Y.val _)

/-- Restriction commutes with images: for a cylinder datum `d` for `S` in a model `Y` of `E'` and a
morphism of models `g : Y → Y'`, the restriction `σ^*(g_* d)` is the image `(σ^*g)_*(σ^*d)`. -/
theorem MarkingCylDatum.restrict_map (σ : GlobularFunctor E E') {O' : CompositionOps E'}
    (hO : O.image σ = O') {Y Y' : Mod E'} (d : MarkingCylDatum O' S Y)
    (g : (modelCat E').Hom Y Y') :
    (d.map g).restrict σ hO = (d.restrict σ hO).map (restrictModelHom σ g) :=
  MarkingCylDatum.ext rfl rfl (fun _ _ => (Presheaf.cellToRestrict_map σ g _).symm)

/-! ### The comparison -/

/-- **The comparison of relative cylinders** (blueprint `def:relative-cylinder-comparison`). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E` and `O'`
composition operations on `E'` with `σ_♯O = O'`, and `S` a marking of a table `T`. Let
`(β', θ', μ')` be the datum of the chosen relative cylinder `J^{E'}_S` of `S` over `(E', O')`. The
comparison `ζ̄^σ_S : J^E_S → σ^* J^{E'}_S` is the morphism of models of `E` out of the chosen
relative cylinder of `S` over `(E, O)` that is the lift of the restriction `σ^*(β', θ', μ')`. Here
`(relCyl O S).cx.model` is the model underlying `J^E_S`. -/
noncomputable def relCylCompare (O : CompositionOps E) (σ : GlobularFunctor E E')
    {O' : CompositionOps E'} (hO : O.image σ = O') (S : T.Marking) :
    (modelCat E).Hom (relCyl O S).cx.model (restrictModel σ (relCyl O' S).cx.model) :=
  (relCyl O S).lift ((relCyl O' S).datum.restrict σ hO)

/-- The defining equation of `ζ̄^σ_S`, for rewriting. -/
theorem relCylCompare_def (O : CompositionOps E) (σ : GlobularFunctor E E')
    {O' : CompositionOps E'} (hO : O.image σ = O') (S : T.Marking) :
    relCylCompare O σ hO S = (relCyl O S).lift ((relCyl O' S).datum.restrict σ hO) := rfl

/-- **The comparison carries the datum** (blueprint `def:relative-cylinder-comparison`). Let
`σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E` and `O'`
composition operations on `E'` with `σ_♯O = O'`, and `S` a marking of a table `T`. Let `(β, θ, μ)`
and `(β', θ', μ')` be the data of the chosen relative cylinders `J^E_S` over `(E, O)` and
`J^{E'}_S` over `(E', O')`. Then `ζ̄^σ_S` carries `(β, θ, μ)` to `σ^*(β', θ', μ')`:
`ζ̄^σ_S ∘ β = σ^*β' ∘ ζ^σ_T`, `ζ̄^σ_S ∘ θ = σ^*θ' ∘ ζ^σ_T`, and `ζ̄^σ_S(μ_v) = μ'_v` read in
`σ^* J^{E'}_S` for every mark `v` of `S`. -/
theorem relCylCompare_carries (O : CompositionOps E) (σ : GlobularFunctor E E')
    {O' : CompositionOps E'} (hO : O.image σ = O') (S : T.Marking) :
    (relCyl O S).datum.Carries ((relCyl O' S).datum.restrict σ hO) (relCylCompare O σ hO S) :=
  (relCyl O S).lift_carries _

end HomotopyHypothesis.Model
