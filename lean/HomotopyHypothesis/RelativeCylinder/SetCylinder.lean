import HomotopyHypothesis.RelativeCylinder.ConjugateImage
import HomotopyHypothesis.FreeModels.FreeDefs
import HomotopyHypothesis.FreeModels.Depth

/-!
# Cylinder data and relative cylinders of a sub-presheaf

Let `E` be a globular extension with composition operations `O`, `W` a globular set and `A` a
sub-presheaf of `W`. This file defines cylinder data for `A ⊆ W` in a model of `E` (blueprint
`def:set-cylinder-datum`), the morphisms of models that carry one cylinder datum to another and
the image of a cylinder datum under a morphism of models (`def:set-cylinder-datum-image`), and
relative cylinders of `A ⊆ W` (`def:set-relative-cylinder`). It proves that two relative cylinders
are isomorphic (`lem:set-relative-cylinder-unique`), and it ends with the cylinder generators of
`A ⊆ W`, their dimensions and ranks, and the cell of a cylinder datum at a cylinder generator
(`def:set-cylinder-generators`). All of these are in the section "Relative cylinders of
sub-presheaves" (`sec:relcylinders-setcylinders`); the existence of relative cylinders
(`thm:set-relative-cylinder-exists`) is proved in `SetCylinderExists.lean`.

A cylinder datum `d = (β, θ, μ)` for `A ⊆ W` in a model `Y` consists of two morphisms of globular
sets `β, θ : W → ι^*Y`, the bottom and the top, with `β(w) = θ(w)` for every cell `w` of `A`, and
of a middle cell `μ_w ∈ Y_{n+1}` for every `n`-cell `w` of `W` outside `A`, whose source is the
conjugate of `β(w)` along `w` by `μ` and whose target is `θ(w)`. A relative cylinder is a model
`Z` with a cylinder datum `d` in `Z` such that for every model `Y` and every cylinder datum `d'` in
`Y` exactly one morphism of models `Z → Y` carries `d` to `d'`.

The formalization follows the blueprint with two differences of encoding. The middle cells form a
function of the dimension `n`, the cell `w` and a proof that `w` lies outside `A`. The composites
of `O` are total functions of two cells (blueprint `rem:ops-composites-encoding`), so the source
condition on a middle cell is an equation between cells whether or not the composites forming the
conjugate are composable (blueprint `rem:set-cylinder-datum`).

The main declarations are `CylDatum`, `CylDatum.Carries`, `CylDatum.map`, `IsRelCylinder`,
`IsRelCylinder.exists_iso`, `SetCylCell`, `SetCylCell.rank` and `CylDatum.cellOf`. The
declarations `CylDatum.isCompatibleAt`, `CylDatum.carries_id`, `CylDatum.Carries.comp`,
`SetCylCell.dim`, the unfolding equations `CylDatum.carries_def` and `isRelCylinder_def`, and the
defining equations `CylDatum.map_bot`, `CylDatum.map_top` and `CylDatum.map_mid` have no blueprint
node of their own.

## Background

The *underlying globular set* `ι^*Y` of a model `Y` (`globCells Y.val`, in
`FreeModels/FreeDefs.lean`, blueprint `def:underlying-globular-set`) is its restriction along the
inclusion `ι` of the globe category into `E`; its `n`-cells are the `n`-cells of `Y`. A morphism of
models `g : Y → Y'` restricts to the morphism of globular sets
`ι^*g = PresheafHom.restrictAlong E.incl g` (`Prerequisites/PresheafRestrict.lean`, blueprint
`def:presheaf-restrict-along`), which sends a cell `x` to `g(x)`. For a morphism of globular sets
`β`, the term `β.app n w` is the cell `β(w)`, and for a morphism of models `g` the term `g.app _ x`
is `g(x)`. For a sub-presheaf `A` of `W`, `A.mem n w` says that the `n`-cell `w` lies in `A`.

*Composition operations* on `E` (`CompositionOps E`, in `Coherator/CompositionOps.lean`,
blueprint `def:composition-operations`) define, in every model of `E`, composites `m ∗_j x` and
`x ∗_j m` of a `(j+1)`-cell `m` with a cell `x` of higher dimension, and reversals `m⁻¹`.

The *conjugate* of an `n`-cell `x` of `Y` along an `n`-cell `w` of `W` by a family `h` of middle
cells below `n` (`conjugate O W A Y w x h`, in `RelativeCylinder/ConjugateDefs.lean`, blueprint
`def:conjugate-along`) is the last of the partial conjugates `x_0 = x, x_1, …, x_n`, where
`x_{j+1} = (h(t_j w) ∗_j x_j) ∗_j h(s_j w)⁻¹`, a factor over a face of `w` that lies in `A` being
left out. Here a family of middle cells below `n` assigns a `(k+1)`-cell `h(v)` of `Y` to every
`k`-cell `v` of `W` outside `A` with `k < n`. For graded maps `f₀, f₁ : W → Y`, which send each
`k`-cell of `W` to a `k`-cell of `Y` and need not commute with faces, a family `h` of middle cells
without bound (defined at the cells of every dimension) is *compatible at* a `k`-cell `v` outside
`A` (`IsCompatibleAt`, same file, blueprint `def:compatible-at`) if `h(v)` has source the conjugate
of `f₀(v)` along `v` by `h` and target `f₁(v)`.

The *depth* `dp_A(w)` of a cell `w` of `W` relative to `A` (`depth W A n w`, in
`FreeModels/Depth.lean`, blueprint `def:depth`) is `0` for a `0`-cell, and for an `(m+1)`-cell the
larger of the contributions of its source and its target, the contribution of an `m`-cell being `0`
if it lies in `A` and its depth plus one otherwise.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (O : CompositionOps E)
variable (W : Presheaf Globe.category) (A : SubPresheaf W)

/-- A *cylinder datum* `d = (β, θ, μ)` for a sub-presheaf `A` of a globular set `W` in a model `Y`
of `E`, for the composition operations `O` (blueprint `def:set-cylinder-datum`). It consists of
morphisms of globular sets `β, θ : W → ι^*Y`, the bottom `bot` and the top `top`, with
`β(w) = θ(w)` for every `n`-cell `w` of `A`, and of a middle cell `μ_w ∈ Y_{n+1}` (`mid n w hw`)
for every `n`-cell `w` of `W` outside `A`, such that for every such `w`

  `s(μ_w) = (β(w))^μ`  and  `t(μ_w) = θ(w)`,

where `(β(w))^μ` is the conjugate of `β(w)` along `w` by the family `μ`, formed with the composites
and reversals of `O`. The two conditions say that the family `μ` is compatible at `w` with the
graded maps underlying `β` and `θ` (`IsCompatibleAt`, blueprint `def:compatible-at`); this is the
field `compatible`. The middle cell takes as argument the proof `hw` that `w` lies outside `A`. -/
structure CylDatum (Y : Mod E) : Type where
  bot : PresheafHom W (globCells Y.val)
  top : PresheafHom W (globCells Y.val)
  agree : ∀ (n : Nat) (w : W.obj n), A.mem n w → bot.app n w = top.app n w
  mid : MiddleCells W A Y
  compatible : ∀ (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w),
    IsCompatibleAt O W A bot.app top.app mid w hw

variable {O W A}

/-- The source condition of a cylinder datum: `s(μ_w) = (β(w))^μ` for every cell `w` of `W` outside
`A`, the first half of the field `compatible`. -/
theorem CylDatum.mid_src {Y : Mod E} (d : CylDatum O W A Y) (n : Nat) (w : W.obj n)
    (hw : ¬ A.mem n w) :
    Y.val.src (d.mid n w hw) = conjugate O W A Y w (d.bot.app n w) (fun k _ => d.mid k) :=
  (d.compatible n w hw).1

/-- The target condition of a cylinder datum: `t(μ_w) = θ(w)` for every cell `w` of `W` outside
`A`, the second half of the field `compatible`. -/
theorem CylDatum.mid_tgt {Y : Mod E} (d : CylDatum O W A Y) (n : Nat) (w : W.obj n)
    (hw : ¬ A.mem n w) : Y.val.tgt (d.mid n w hw) = d.top.app n w :=
  (d.compatible n w hw).2

/-- The middle cells of a cylinder datum are compatible with its bottom and its top at every cell
of `W` outside `A` (blueprint `def:compatible-at`); this is the field `compatible`, with the
dimension implicit. -/
theorem CylDatum.isCompatibleAt {Y : Mod E} (d : CylDatum O W A Y) {n : Nat} (w : W.obj n)
    (hw : ¬ A.mem n w) : IsCompatibleAt O W A d.bot.app d.top.app d.mid w hw :=
  d.compatible n w hw

/-- A morphism of models `g : Y → Y'` *carries* a cylinder datum `d = (β, θ, μ)` for `A ⊆ W` in `Y`
to a cylinder datum `d' = (β', θ', μ')` in `Y'` (blueprint `def:set-cylinder-datum-image` (1)) if
`ι^*g ∘ β = β'`, `ι^*g ∘ θ = θ'` and `g(μ_w) = μ'_w` for every cell `w` of `W` outside `A`. -/
def CylDatum.Carries {Y Y' : Mod E} (d : CylDatum O W A Y) (d' : CylDatum O W A Y')
    (g : (modelCat E).Hom Y Y') : Prop :=
  PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.bot = d'.bot ∧
    PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.top = d'.top ∧
      ∀ (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w), g.app _ (d.mid n w hw) = d'.mid n w hw

/-- The definition of `CylDatum.Carries` as an equivalence, for rewriting. -/
theorem CylDatum.carries_def {Y Y' : Mod E} (d : CylDatum O W A Y) (d' : CylDatum O W A Y')
    (g : (modelCat E).Hom Y Y') :
    d.Carries d' g ↔
      (PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.bot = d'.bot ∧
        PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.top = d'.top ∧
          ∀ (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w), g.app _ (d.mid n w hw) = d'.mid n w hw) :=
  Iff.rfl

/-- The *image* `g_* d = (ι^*g ∘ β, ι^*g ∘ θ, (g(μ_w))_w)` of a cylinder datum `d = (β, θ, μ)` for
`A ⊆ W` in `Y` under a morphism of models `g : Y → Y'`, a cylinder datum for `A ⊆ W` in `Y'`
(blueprint `def:set-cylinder-datum-image` (2)). -/
noncomputable def CylDatum.map {Y Y' : Mod E} (d : CylDatum O W A Y) (g : (modelCat E).Hom Y Y') :
    CylDatum O W A Y' where
  bot := PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.bot
  top := PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.top
  agree n w hw := congrArg (g.app _) (d.agree n w hw)
  mid n w hw := g.app _ (d.mid n w hw)
  compatible n w hw := And.intro
    (by
      -- `g` commutes with sources, and by lem:conjugate-natural, applied to all `n` steps with the
      -- family `h' = g ∘ μ`, `g` of the conjugate of `β(w)` by `μ` is the conjugate of `g(β(w))` by
      -- `g ∘ μ`. Its hypotheses: `μ` is compatible at the proper faces of `w` outside `A`, and the
      -- faces of `β(w)` are the cells `β` of the faces of `w`, since `β` is a morphism of globular sets.
      have h₁ : Y'.val.src (g.app _ (d.mid n w hw)) = g.app _ (Y.val.src (d.mid n w hw)) :=
        (g.naturality _ (d.mid n w hw)).symm
      have h₂ := map_conjugateUpTo g (f₀ := d.bot.app) (f₁ := d.top.app) d.agree (Nat.le_refl n)
        (Nat.le_refl n) w (fun k hk ε hv => d.isCompatibleAt _ hv) (d.bot.app n w)
        (fun i hi ε => (d.bot.naturality (Globe.face i n hi ε) w).symm)
        (h' := fun k _ v hv => g.app _ (d.mid k v hv)) (fun _ _ _ _ => rfl) n (Nat.le_refl n)
      exact Eq.trans h₁ (Eq.trans (congrArg (g.app _) (d.mid_src n w hw)) h₂))
    (Eq.trans (g.naturality _ (d.mid n w hw)).symm (congrArg (g.app _) (d.mid_tgt n w hw)))

/-- The bottom of the image `g_* d` is `ι^*g ∘ β`; a defining equation of `CylDatum.map`. -/
theorem CylDatum.map_bot {Y Y' : Mod E} (d : CylDatum O W A Y) (g : (modelCat E).Hom Y Y') :
    (d.map g).bot = PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.bot := rfl

/-- The top of the image `g_* d` is `ι^*g ∘ θ`; a defining equation of `CylDatum.map`. -/
theorem CylDatum.map_top {Y Y' : Mod E} (d : CylDatum O W A Y) (g : (modelCat E).Hom Y Y') :
    (d.map g).top = PresheafHom.comp (PresheafHom.restrictAlong E.incl g) d.top := rfl

/-- The middle cell of the image `g_* d` over `w` is `g(μ_w)`; a defining equation of
`CylDatum.map`. -/
theorem CylDatum.map_mid {Y Y' : Mod E} (d : CylDatum O W A Y) (g : (modelCat E).Hom Y Y')
    (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w) : (d.map g).mid n w hw = g.app _ (d.mid n w hw) :=
  rfl

/-- A morphism of models `g : Y → Y'` carries every cylinder datum `d` for `A ⊆ W` in `Y` to its
image `g_* d` (blueprint `def:set-cylinder-datum-image` (2)). -/
theorem CylDatum.carries_map {Y Y' : Mod E} (d : CylDatum O W A Y) (g : (modelCat E).Hom Y Y') :
    d.Carries (d.map g) g :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- The identity of a model carries every cylinder datum in it to itself; used in the proof of
`lem:set-relative-cylinder-unique`. -/
theorem CylDatum.carries_id {Y : Mod E} (d : CylDatum O W A Y) :
    d.Carries d ((modelCat E).id Y) :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- If `g : Y → Y'` carries `d` to `d'` and `g' : Y' → Y''` carries `d'` to `d''`, then the
composite `g' ∘ g` (written `(modelCat E).comp g' g`) carries `d` to `d''`; used in the proof of
`lem:set-relative-cylinder-unique`. -/
theorem CylDatum.Carries.comp {Y Y' Y'' : Mod E} {d : CylDatum O W A Y}
    {d' : CylDatum O W A Y'} {d'' : CylDatum O W A Y''} {g : (modelCat E).Hom Y Y'}
    {g' : (modelCat E).Hom Y' Y''} (h₁ : d.Carries d' g) (h₂ : d'.Carries d'' g') :
    d.Carries d'' ((modelCat E).comp g' g) :=
  ⟨Eq.trans (congrArg (PresheafHom.comp (PresheafHom.restrictAlong E.incl g')) h₁.1) h₂.1,
    Eq.trans (congrArg (PresheafHom.comp (PresheafHom.restrictAlong E.incl g')) h₁.2.1) h₂.2.1,
    fun n w hw => Eq.trans (congrArg (g'.app _) (h₁.2.2 n w hw)) (h₂.2.2 n w hw)⟩

variable (O W A)

/-- A *relative cylinder* of a sub-presheaf `A` of a globular set `W`, for the composition
operations `O` (blueprint `def:set-relative-cylinder`): a model `Z` of `E` with a cylinder datum `d`
for `A ⊆ W` in `Z` such that for every model `Y` of `E` and every cylinder datum `d'` for `A ⊆ W`
in `Y` there is exactly one morphism of models `g : Z → Y` that carries `d` to `d'`. -/
def IsRelCylinder (Z : Mod E) (d : CylDatum O W A Z) : Prop :=
  ∀ (Y : Mod E) (d' : CylDatum O W A Y),
    ∃ g : (modelCat E).Hom Z Y,
      d.Carries d' g ∧ ∀ g' : (modelCat E).Hom Z Y, d.Carries d' g' → g' = g

/-- The definition of `IsRelCylinder` as an equivalence, for rewriting. -/
theorem isRelCylinder_def (Z : Mod E) (d : CylDatum O W A Z) :
    IsRelCylinder O W A Z d ↔
      ∀ (Y : Mod E) (d' : CylDatum O W A Y),
        ∃ g : (modelCat E).Hom Z Y,
          d.Carries d' g ∧ ∀ g' : (modelCat E).Hom Z Y, d.Carries d' g' → g' = g := Iff.rfl

variable {O W A}

/-- *Two relative cylinders are isomorphic* (blueprint `lem:set-relative-cylinder-unique`). Let
`E` be a globular extension with composition operations `O`, `W` a globular set, `A` a
sub-presheaf of `W`, and `(Z, d)` and `(Z', d')` relative cylinders of `A ⊆ W`. Then there is an
isomorphism of models `e : Z ≅ Z'` whose morphism `Z → Z'` carries `d` to `d'`. -/
theorem IsRelCylinder.exists_iso {Z Z' : Mod E} {d : CylDatum O W A Z} {d' : CylDatum O W A Z'}
    (h : IsRelCylinder O W A Z d) (h' : IsRelCylinder O W A Z' d') :
    ∃ e : Iso (C := modelCat E) Z Z', d.Carries d' e.hom :=
  -- `g : Z → Z'` carries `d` to `d'` and `g' : Z' → Z` carries `d'` to `d`. The composite
  -- `g' ∘ g` and the identity both carry `d` to itself, so they are equal by the uniqueness clause
  -- for `(Z, d)` applied to `d` itself; in the same way `g ∘ g'` is the identity of `Z'`.
  Exists.elim (h Z' d') (fun g hg => Exists.elim (h' Z d) (fun g' hg' =>
    Exists.elim (h Z d) (fun _ hi => Exists.elim (h' Z' d') (fun _ hi' =>
      ⟨⟨g, g', Eq.trans (hi.2 _ (hg.1.comp hg'.1)) (hi.2 _ d.carries_id).symm,
          Eq.trans (hi'.2 _ (hg'.1.comp hg.1)) (hi'.2 _ d'.carries_id).symm⟩, hg.1⟩))))

/-! ### The cylinder generators -/

variable (W A)

/-- The set `G_{W,A}` of *cylinder generators* of a sub-presheaf `A` of a globular set `W`
(blueprint `def:set-cylinder-generators`): three elements `b(w)`, `t(w)` and `m(w)` (the
constructors `bot`, `top` and `mid`) for every `n`-cell `w` of `W` outside `A`. They index the
cells `β(w)`, `θ(w)` and `μ_w` of a cylinder datum (`CylDatum.cellOf`). Each constructor also takes
the proof `hw` that `w` lies outside `A`; since proofs of a proposition are equal, the element does
not depend on it, and the elements are pairwise distinct because the constructors are. -/
inductive SetCylCell : Type where
  | bot (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w) : SetCylCell
  | top (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w) : SetCylCell
  | mid (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w) : SetCylCell

variable {W A}

/-- The dimension of a cylinder generator (blueprint `def:set-cylinder-generators`): `n` for
`b(w)` and `t(w)`, and `n + 1` for `m(w)`, where `w` is an `n`-cell. -/
def SetCylCell.dim : SetCylCell W A → Nat
  | SetCylCell.bot n _ _ => n
  | SetCylCell.top n _ _ => n
  | SetCylCell.mid n _ _ => n + 1

/-- The rank of a cylinder generator (blueprint `def:set-cylinder-generators`): `2 dp_A(w)` for
`b(w)` and `t(w)`, and `2 dp_A(w) + 1` for `m(w)`, where `dp_A(w)` is the depth of `w` relative to
`A` (`def:depth`). In the presentation of `thm:set-relative-cylinder-exists` (b), the cell of the
relative cylinder at a cylinder generator is attached at the stage given by its rank. -/
noncomputable def SetCylCell.rank : SetCylCell W A → Nat
  | SetCylCell.bot n w _ => 2 * depth W A n w
  | SetCylCell.top n w _ => 2 * depth W A n w
  | SetCylCell.mid n w _ => 2 * depth W A n w + 1

/-- The cell `d(c)` of a cylinder datum `d = (β, θ, μ)` for `A ⊆ W` in `Y` at a cylinder generator
`c`, together with its dimension (blueprint `def:set-cylinder-generators`): `(n, β(w))` at `b(w)`,
`(n, θ(w))` at `t(w)` and `(n + 1, μ_w)` at `m(w)`. The value is a pair of a natural number `k` and
a `k`-cell of `Y`, since the cells of different dimensions form different types; its first
component is the dimension of `c`. -/
def CylDatum.cellOf {Y : Mod E} (d : CylDatum O W A Y) : SetCylCell W A → Σ k : Nat, Y.val.Cell k
  | SetCylCell.bot n w _ => ⟨n, d.bot.app n w⟩
  | SetCylCell.top n w _ => ⟨n, d.top.app n w⟩
  | SetCylCell.mid n w hw => ⟨n + 1, d.mid n w hw⟩

end HomotopyHypothesis.Model
