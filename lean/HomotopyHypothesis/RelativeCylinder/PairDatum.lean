import HomotopyHypothesis.RelativeCylinder.MarkingCylinderExists
import HomotopyHypothesis.RelativeCylinder.ConjugateCompatible
import HomotopyHypothesis.PresentedComplexes.Pairs
import HomotopyHypothesis.PresentedComplexes.Subcomplex
import HomotopyHypothesis.PresentedComplexes.Preimage

/-!
# Cylinder data for pairs

Let `E` be a globular extension, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`, with
base map `i : B → Z` and attached cells `z_a`, and `Y` a model of `E`. This file defines cylinder
data `d = (f₀, f₁, x)` for `(Z, A)` in `Y`, their images `g_* d` under morphisms of models
`g : Y → Y'`, and the relation "`g` carries `d` to `d'`" (blueprint `def:pair-cylinder-datum`), and
proves that the bottom and the top of a cylinder datum agree on the whole subcomplex `Z_A` and that
`g` carries `d` to `d'` exactly when `g_* d = d'` (`lem:pair-cylinder-datum`). It then defines the
sub-pair of `(Z, A)` on a closed set `G` of indices, its inclusion, and the restriction `d|_G` of a
cylinder datum to it (`def:sub-pair`). Finally, it defines when a partial family `V` of cells of `Y`
is compatible with `d` at a cell (`def:family-compatible-at`) and proves that this corresponds along
a morphism of models that preserves and reflects the subcomplexes
(`cor:family-compatible-transport`); for a morphism of models `u : D^{T'} → Z` and a marking `S'` of
`T'` with the same cells as `u^{-1} Z_A`, it proves that `e ↦ Ṽ(u(e))` is compatible at every mark
of `S'` (`lem:pull-compatible`) and defines the cylinder datum `u^* d` for `S'` pulled back along
`u` and its lift `Cyl(u) : J_{T',S'} → Y` (`def:datum-pullback`). All of these are in the
subsections "Cylinder data for pairs" and "The datum pulled back along a morphism out of a
representable" of the section `sec:relcylinders-fillersets`.

A cylinder datum asks `f₀ ∘ i = f₁ ∘ i` and `f₀(z_a) = f₁(z_a)` for `a ∈ A`. For a pair of
complexes, `B` is the empty model and the first equation holds for every two morphisms
(`eq_emptyHom`).

The formalization follows the blueprint, with three differences of encoding. A partial family `V`
is a function with values in `Option`, the value `none` marking the cells at which `V` is
undefined, and its extension `Ṽ` by identity cells (the identity cell of `f₀(z)` where `V` is
undefined) is `(V z).getD _`. The middle cell of `u^* d` at a mark `e` is written as `Ṽ(u(e))`; it
equals `V(u(e))`, as in the blueprint, because `V` is defined at `u(e)` by hypothesis. The marking
`S'` is related to the preimage `u^{-1} Z_A` by a cell-by-cell equivalence `hS'` rather than by an
equation (`rem:datum-pullback`). The type `PairCell` and the map `PairCylDatum.cellOf`, which
enumerate the attached cells of a cylinder of a pair, are mentioned in `rem:pair-cylinder-datum`
and have no blueprint node of their own.

The main declarations are `PairCylDatum`, `PairCylDatum.map`, `PairCylDatum.Carries`,
`PairCylDatum.agree_mem`, `ComplexPair.subPair`, `PairCylDatum.restrict`,
`PairCylDatum.IsCompatibleAt`, `PairCylDatum.isCompatibleAt_along_iff`, `PairCylDatum.pull` and
`PairCylDatum.pullMor`. The extensionality lemma `PairCylDatum.ext` and the unfolding equation
`PairCylDatum.isCompatibleAt_def` have no blueprint node.

## Background

In Lean, `(modelCat E).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E).comp g f` is the composite `g ∘ f`, and `g.app _ x` is the cell `g(x)`.

A *complex over `E` relative to `B`* (`RelComplex E B`, in `PresentedComplexes/Complexes.lean`,
blueprint `def:presented-complex`) is a model `Z` (`Z.model`) with a base map `i : B → Z`
(`Z.base`) and a presentation `Q` of `i` as a relative cell complex (`Z.pres`). A *pair over `E`
relative to `B`* (`ComplexPair E B`, in `PresentedComplexes/Pairs.lean`, `def:complex-pair`) is a
complex `Z` relative to `B` (`P.cx`) together with a closed set `A` (`P.sub`) of indices of its
presentation `Q`. The indices of `Q` form the type `P.cx.pres.Idx`, and `P.cx.pres.cellOf a` is the
pair `(k, z_a)` of the dimension of the attached cell `z_a` and the cell. A cell `z` of `Z` lies in
the subcomplex `Z_A` (`P.Mem z`) if it belongs to the submodel `P.cx.pres.submodelOn P.sub` of `Z`
on `A`, the least submodel containing `i(B)` and the `z_a` with `a ∈ A`. A pair of complexes is a
pair relative to the empty model.

A globular extension is *cellular* (`IsCellular`, in `Cellular/Tower.lean`, blueprint
`def:cellular`) if it has a relative cellular morphism from a globular completion. For a cellular
`E` and a pair `(Z, G)` relative to `B`, the subcomplex `(Z_G, i_G, Q^G)` of the pair as a complex
relative to `B` (`ComplexPair.subcomplex`, in `PresentedComplexes/Subcomplex.lean`,
`def:complex-subcomplex`) comes with the inclusion `j_G : Z_G → Z` (`ComplexPair.subcomplexIncl`),
which satisfies `j_G ∘ i_G = i`, and the index map `k_G : A_{Q^G} → A_Q`
(`ComplexPair.subcomplexIdx`); a set `A` of indices of `Q` is read in the subcomplex as
`A|_G = {t | k_G(t) ∈ A}` (`ComplexPair.subcomplexSet`, `def:complex-subcomplex-set`).

Composition operations `O` on `E` (`CompositionOps E`, in `Coherator/CompositionOps.lean`)
give composites, reversals and identity cells in every model; `O.identity Y y` is the identity cell
`1_y`. For graded maps `f₀, f₁` from a globular set `W` to `Y` and a family `h` of middle cells for a
sub-presheaf `A ⊆ W`, the family `h` is *compatible at* a `k`-cell `v` of `W` outside `A`
(`IsCompatibleAt`, in `RelativeCylinder/ConjugateDefs.lean`, `def:compatible-at`) if
`s(h(v)) = (f₀(v))^h` and `t(h(v)) = f₁(v)`, the conjugate of `f₀(v)` along `v` by `h` being formed
with `O` relative to `A`. Here `W` is the underlying globular set of `Z` (`globCells`) and the
sub-presheaf is that of `Z_A` (`globSub`).

The representable `D^{T'}` of a table `T'` (`tableRep E T'`) comes with the generating cells
`c_♯(e)` of the cells `e` of `[T']` (`tableGen E T'`); for a morphism `u : D^{T'} → Z` we write
`u(e)` for `u(c_♯(e))`. The *preimage* `u^{-1} Z_A` (`tablePreimage`, in
`PresentedComplexes/Preimage.lean`, `def:table-preimage`) is the sub-presheaf of the cells `e`
of `[T']` with `u(e) ∈ Z_A`. A *cylinder datum* `(f₀, f₁, h)` for a marking `S'` of `T'` in `Y`
(`MarkingCylDatum`, in `RelativeCylinder/MarkingDatum.lean`, `def:marking-cylinder-datum`) consists
of morphisms `f₀, f₁ : D^{T'} → Y` agreeing on the cells of `S'` and of a middle cell `h(v)` at
every mark `v`, compatible at `v` with `f̲₀` and `f̲₁` (`tableCellMap`). The chosen relative cylinder
`J_{T',S'}` of `S'` (`relCyl O S'`, in `RelativeCylinder/MarkingCylinderExists.lean`,
`def:chosen-relative-cylinder`) has, for every such datum `d'`, a lift `lift(d') : J_{T',S'} → Y`
(`RelCylinder.lift`, `def:relative-cylinder-lift`), the unique morphism of models carrying the
datum of `J_{T',S'}` to `d'`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- A *cylinder datum* `d = (f₀, f₁, x)` for a pair `(Z, A)` over `E` relative to a model `B`, with
base map `i : B → Z`, in a model `Y` of `E` (blueprint `def:pair-cylinder-datum` (1)). It consists of
two morphisms of models `f₀, f₁ : Z → Y`, the bottom `bot` and the top `top`, such that
`f₀ ∘ i = f₁ ∘ i` (`agree_base`) and `f₀(z_a) = f₁(z_a)` for every index `a ∈ A` (`agree`), and of a
`(k+1)`-cell `x_a` of `Y`, the component `comp a ha`, for every index `a ∉ A` whose attached cell
`z_a` has dimension `k`. The component takes as argument the proof `ha` that `a ∉ A`. No
compatibility condition is imposed (`rem:pair-cylinder-datum`). -/
structure PairCylDatum {B : Mod E} (P : ComplexPair E B) (Y : Mod E) : Type where
  bot : (modelCat E).Hom P.cx.model Y
  top : (modelCat E).Hom P.cx.model Y
  comp : (a : P.cx.pres.Idx) → ¬ P.sub a → Y.val.Cell ((P.cx.pres.cellOf a).1 + 1)
  agree_base : (modelCat E).comp bot P.cx.base = (modelCat E).comp top P.cx.base
  agree : ∀ a : P.cx.pres.Idx, P.sub a →
    bot.app _ (P.cx.pres.cellOf a).2 = top.app _ (P.cx.pres.cellOf a).2

variable {B : Mod E} {P : ComplexPair E B}

/-- Two cylinder data for a pair in the same model are equal when their bottoms, their tops and their
components at every index outside the closed set are equal. It is used to prove
`PairCylDatum.carries_iff_eq_map`. -/
theorem PairCylDatum.ext {Y : Mod E} {d d' : PairCylDatum P Y} (hb : d.bot = d'.bot)
    (ht : d.top = d'.top) (hc : ∀ a ha, d.comp a ha = d'.comp a ha) : d = d' := by
  cases d with
  | mk b t c ab a =>
    cases d' with
    | mk b' t' c' ab' a' =>
      have hb' : b = b' := hb
      have ht' : t = t' := ht
      subst hb'
      subst ht'
      have hc' : c = c' := funext fun a => funext fun ha => hc a ha
      subst hc'
      rfl

/-- The *image* of a cylinder datum `d = (f₀, f₁, x)` for a pair `(Z, A)` in `Y` under a morphism of
models `g : Y → Y'` (blueprint `def:pair-cylinder-datum` (2)): the cylinder datum
`g_* d = (g ∘ f₀, g ∘ f₁, (g(x_a))_{a ∉ A})` for `(Z, A)` in `Y'`. The equation
`(g ∘ f₀) ∘ i = (g ∘ f₁) ∘ i` follows from `f₀ ∘ i = f₁ ∘ i` by associativity. -/
def PairCylDatum.map {Y Y' : Mod E} (d : PairCylDatum P Y) (g : (modelCat E).Hom Y Y') :
    PairCylDatum P Y' where
  bot := (modelCat E).comp g d.bot
  top := (modelCat E).comp g d.top
  comp a ha := g.app _ (d.comp a ha)
  agree_base := Eq.trans ((modelCat E).assoc g d.bot P.cx.base)
    (Eq.trans (congrArg ((modelCat E).comp g) d.agree_base)
      ((modelCat E).assoc g d.top P.cx.base).symm)
  agree a ha := congrArg (g.app _) (d.agree a ha)

/-- Carrying one cylinder datum to another (blueprint `def:pair-cylinder-datum` (3)). Let
`d = (f₀, f₁, x)` and `d' = (f'₀, f'₁, x')` be cylinder data for a pair `(Z, A)` in models `Y` and
`Y'`, and `g : Y → Y'` a morphism of models. Then `g` carries `d` to `d'` if `g ∘ f₀ = f'₀`,
`g ∘ f₁ = f'₁` and `g(x_a) = x'_a` for every index `a ∉ A`. -/
def PairCylDatum.Carries {Y Y' : Mod E} (d : PairCylDatum P Y) (d' : PairCylDatum P Y')
    (g : (modelCat E).Hom Y Y') : Prop :=
  (modelCat E).comp g d.bot = d'.bot ∧ (modelCat E).comp g d.top = d'.top ∧
    ∀ (a : P.cx.pres.Idx) (ha : ¬ P.sub a), g.app _ (d.comp a ha) = d'.comp a ha

/-- A morphism carries a datum to its image (blueprint `lem:pair-cylinder-datum` (b)): for a cylinder
datum `d` for a pair `(Z, A)` in a model `Y` and a morphism of models `g : Y → Y'`, the morphism `g`
carries `d` to `g_* d`. -/
theorem PairCylDatum.carries_map {Y Y' : Mod E} (d : PairCylDatum P Y) (g : (modelCat E).Hom Y Y') :
    d.Carries (d.map g) g :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Carrying is being the image (blueprint `lem:pair-cylinder-datum` (c)): for cylinder data `d` and
`d'` for a pair `(Z, A)` in models `Y` and `Y'` and a morphism of models `g : Y → Y'`, the morphism
`g` carries `d` to `d'` if and only if `g_* d = d'`. -/
theorem PairCylDatum.carries_iff_eq_map {Y Y' : Mod E} (d : PairCylDatum P Y)
    (d' : PairCylDatum P Y') (g : (modelCat E).Hom Y Y') : d.Carries d' g ↔ d.map g = d' :=
  ⟨fun h => PairCylDatum.ext h.1 h.2.1 h.2.2,
    fun h => by
      subst h
      exact d.carries_map g⟩

/-- Bottom and top agree on the subcomplex (blueprint `lem:pair-cylinder-datum` (a)): for a cylinder
datum `(f₀, f₁, x)` for a pair `(Z, A)` relative to `B` in a model `Y`, every `k ≥ 0` and every
`k`-cell `z` of `Z` that lies in `Z_A`, `f₀(z) = f₁(z)`. The datum requires the equation on the base,
`f₀ ∘ i = f₁ ∘ i`, and at the attached cells `z_a` with `a ∈ A`; it extends to `Z_A` by
`lem:agree-on-submodel-on` (`RelCellComplex.app_eq_of_mem_submodelOn`). -/
theorem PairCylDatum.agree_mem {Y : Mod E} (d : PairCylDatum P Y) {k : Nat}
    {z : P.cx.model.val.Cell k} (hz : P.Mem z) : d.bot.app _ z = d.top.app _ z :=
  P.cx.pres.app_eq_of_mem_submodelOn P.sub d.bot d.top d.agree_base d.agree hz

/-- **The cylinder indices** of a pair `(Z, A)` (blueprint `def:pair-datum-cells` (1)): one index
`bot a` for every index `a` of the presentation of `Z`, and two indices `top a ha` and `comp a ha`
for every index `a ∉ A`. They index the attached cells of a cylinder of the pair
(`RelativeCylinder/PairCylinder.lean`). -/
inductive PairCell (P : ComplexPair E B) : Type where
  | bot (a : P.cx.pres.Idx) : PairCell P
  | top (a : P.cx.pres.Idx) (ha : ¬ P.sub a) : PairCell P
  | comp (a : P.cx.pres.Idx) (ha : ¬ P.sub a) : PairCell P

/-- **The family of cells** of a cylinder datum `(f₀, f₁, x)` for a pair `(Z, A)` (blueprint
`def:pair-datum-cells` (2)), indexed by the cylinder indices, each cell with its dimension:
`f₀(z_a)` at `bot a`, `f₁(z_a)` at `top a ha`, and `x_a` at `comp a ha`. -/
def PairCylDatum.cellOf {Y : Mod E} (d : PairCylDatum P Y) : PairCell P → Σ k : Nat, Y.val.Cell k
  | PairCell.bot a => ⟨(P.cx.pres.cellOf a).1, d.bot.app _ (P.cx.pres.cellOf a).2⟩
  | PairCell.top a _ => ⟨(P.cx.pres.cellOf a).1, d.top.app _ (P.cx.pres.cellOf a).2⟩
  | PairCell.comp a ha => ⟨(P.cx.pres.cellOf a).1 + 1, d.comp a ha⟩

/-! ### Sub-pairs -/

/-- The *sub-pair* on a closed set of indices (blueprint `def:sub-pair` (1)). Let `E` be a cellular
globular extension (the hypothesis `hE`), `B` a model of `E`, `(Z, A)` a pair over `E` relative to
`B` with presentation `Q`, and `G` a closed set of indices of `Q` (the hypothesis `hG`). The sub-pair
of `(Z, A)` on `G` is the pair `(Z_G, A|_G)` relative to `B`: the subcomplex `Z_G` of the pair
`(Z, G)` as a complex relative to `B`, with the set `A` read in it. No relation between `G` and `A`
is assumed (`rem:sub-pair`). The set `A|_G` is closed by `lem:complex-subcomplex-closed` (3). -/
noncomputable def ComplexPair.subPair (hE : IsCellular E) (P : ComplexPair E B)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) : ComplexPair E B where
  cx := (⟨P.cx, G, hG⟩ : ComplexPair E B).subcomplex hE
  sub := ComplexPair.subcomplexSet hE ⟨P.cx, G, hG⟩ P.sub
  closed := ComplexPair.isClosedSet_subcomplexSet hE ⟨P.cx, G, hG⟩ P.closed

/-- The *inclusion* of the sub-pair on `G` (blueprint `def:sub-pair` (2)): for a cellular globular
extension `E`, a pair `(Z, A)` over `E` relative to a model `B` and a closed set `G` of indices of
its presentation, the morphism of models `j_G : Z_G → Z`. -/
def ComplexPair.subPairIncl (hE : IsCellular E) (P : ComplexPair E B) (G : P.cx.pres.Idx → Prop)
    (hG : P.cx.pres.IsClosedSet G) :
    (modelCat E).Hom (P.subPair hE G hG).cx.model P.cx.model :=
  ComplexPair.subcomplexIncl hE ⟨P.cx, G, hG⟩

/-- The inclusion of the sub-pair on `G` composed with the base map of the sub-pair is the base map
of the pair: `j_G ∘ i_G = i`, for a cellular globular extension `E`, a pair `(Z, A)` over `E`
relative to a model `B` with base map `i : B → Z`, and a closed set `G` of indices. It holds by
definition of `i_G`, the corestriction of `i` (`def:submodel-on-model`); no node of its own. -/
theorem ComplexPair.subPairIncl_comp_base (hE : IsCellular E) (P : ComplexPair E B)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) :
    (modelCat E).comp (P.subPairIncl hE G hG) (P.subPair hE G hG).cx.base = P.cx.base := rfl

/-- The *restriction* of a cylinder datum to a sub-pair (blueprint `def:sub-pair` (3)). Let `E` be a
cellular globular extension, `(Z, A)` a pair over `E` relative to a model `B`, with base map
`i : B → Z` and presentation `Q`, `G` a closed set of indices of `Q`, `Y` a model of `E` and
`d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`. The restriction of `d` to the sub-pair on `G`
is the cylinder datum `d|_G = (f₀ ∘ j_G, f₁ ∘ j_G, (x_{k_G(t)})_{t ∉ A|_G})` for `(Z_G, A|_G)` in
`Y`. An index `t` lies outside `A|_G` exactly when `k_G(t) ∉ A`, which is how the proof `ht` is
passed to `x`. The equation on the base holds since `j_G ∘ i_G = i`, by definition of `i_G`. -/
noncomputable def PairCylDatum.restrict (hE : IsCellular E) {Y : Mod E} (d : PairCylDatum P Y)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) :
    PairCylDatum (P.subPair hE G hG) Y where
  bot := (modelCat E).comp d.bot (P.subPairIncl hE G hG)
  top := (modelCat E).comp d.top (P.subPairIncl hE G hG)
  comp t ht := d.comp (ComplexPair.subcomplexIdx hE ⟨P.cx, G, hG⟩ t) ht
  agree_base := by
    -- `(f₀ ∘ j_G) ∘ i_G = f₀ ∘ (j_G ∘ i_G) = f₀ ∘ i`, and likewise for `f₁`.
    rw [(modelCat E).assoc, (modelCat E).assoc, P.subPairIncl_comp_base hE G hG]
    exact d.agree_base
  agree t ht := by
    -- The inclusion `j_G` sends the attached cell of `t` to `z_{k_G(t)}`
    -- (`lem:complex-subcomplex-indices` (3)), at which `f₀` and `f₁` agree since `k_G(t) ∈ A`.
    have hc := ComplexPair.subcomplexIncl_cellOf hE ⟨P.cx, G, hG⟩ t
    have h := d.agree _ ht
    rw [← hc] at h
    exact h

/-! ### The datum pulled back along a morphism out of a representable -/

/-- Compatibility of a partial family at a cell (blueprint `def:family-compatible-at`). Let `E` be a
globular extension with composition operations `O`, `(Z, A)` a pair over `E` relative to a model
`B`, `Y` a model of `E`, `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`, and `V` a partial
family assigning to some `k`-cells `z` of `Z` a `(k+1)`-cell `V(z)` of `Y`. Its extension `Ṽ` by
identity cells sends a cell `v` outside `Z_A` to `V(v)` if `V` is defined at `v` and to the identity
cell `1_{f₀(v)}` otherwise. For a `k`-cell `y` of `Z` outside `Z_A`, the family `V` is compatible
with `d` at `y` if `V` is defined at `y` and `Ṽ` is compatible at `y` with `f₀` and `f₁`
(`def:compatible-at`), that is, `V(y) : (f₀(y))^{Ṽ} ⇒ f₁(y)`, the conjugate being formed along `y`
relative to `Z_A`.

In Lean, `V z = none` means that `V` is undefined at `z`, and `Ṽ(z)` is
`(V z).getD (O.identity Y (f₀(z)))`. -/
def PairCylDatum.IsCompatibleAt (O : CompositionOps E) {Y : Mod E} (d : PairCylDatum P Y)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))) {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y) : Prop :=
  ∃ v, V y = some v ∧
    Model.IsCompatibleAt O (globCells P.cx.model.val) (globSub (P.cx.pres.submodelOn P.sub))
      (fun _ z => d.bot.app _ z) (fun _ z => d.top.app _ z)
      (fun _ z _ => (V z).getD (O.identity Y (d.bot.app _ z))) y hy

/-- The definition of `PairCylDatum.IsCompatibleAt` as an equivalence, for rewriting. -/
theorem PairCylDatum.isCompatibleAt_def (O : CompositionOps E) {Y : Mod E} (d : PairCylDatum P Y)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))) {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y) :
    d.IsCompatibleAt O V y hy ↔ ∃ v, V y = some v ∧
      Model.IsCompatibleAt O (globCells P.cx.model.val) (globSub (P.cx.pres.submodelOn P.sub))
        (fun _ z => d.bot.app _ z) (fun _ z => d.top.app _ z)
        (fun _ z _ => (V z).getD (O.identity Y (d.bot.app _ z))) y hy := Iff.rfl

/-- **Compatibility of partial families along a morphism** (blueprint
`cor:family-compatible-transport`). Let `E` be a globular extension with composition operations `O`,
`(Z, A)` and `(Z', A')` pairs over `E` relative to models `B` and `B'`, `Y` a model of `E`,
`j : Z → Z'` a morphism of models with `z ∈ Z_A` if and only if `j(z) ∈ Z'_{A'}` (`hmem`), and
`d = (f₀, f₁, x)`, `d' = (f'₀, f'₁, x')` cylinder data in `Y` with `f₀ = f'₀ ∘ j` and `f₁ = f'₁ ∘ j`
(`hb`, `ht`). Let `V`, `V'` be partial families and `y ∉ Z_A` a cell with `V(y) = V'(j(y))` (`h₀`)
and `V(v) = V'(j(v))` at the proper faces `v ∉ Z_A` of `y` (`hf`). Then `V` is compatible with `d`
at `y` if and only if `V'` is compatible with `d'` at `j(y)`, which lies outside `Z'_{A'}` by `hmem`. -/
theorem PairCylDatum.isCompatibleAt_along_iff (O : CompositionOps E) {B' : Mod E}
    {P' : ComplexPair E B'} {Y : Mod E} (d : PairCylDatum P Y) (d' : PairCylDatum P' Y)
    (j : (modelCat E).Hom P.cx.model P'.cx.model)
    (hmem : ∀ (k : Nat) (z : P.cx.model.val.Cell k), P.Mem z ↔ P'.Mem (j.app _ z))
    (hb : (modelCat E).comp d'.bot j = d.bot) (ht : (modelCat E).comp d'.top j = d.top)
    {V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))}
    {V' : {k : Nat} → P'.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))} {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y) (h₀ : V y = V' (j.app _ y))
    (hf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace _ hi ε y) →
      V (cellFace _ hi ε y) = V' (j.app _ (cellFace _ hi ε y))) :
    d.IsCompatibleAt O V y hy ↔
      d'.IsCompatibleAt O V' (j.app _ y) (fun hm => hy ((hmem k y).mpr hm)) := by
  -- The bottom and the top of `d` are `f'₀ ∘ j` and `f'₁ ∘ j`.
  cases d with
  | mk b t c ab ag =>
  subst hb ht
  -- `lem:compatible-transport` along `j`, which preserves and reflects the subcomplexes (`hmem`), for
  -- the extensions `Ṽ` and `Ṽ'` by identity cells.
  have key := isCompatibleAt_transport_iff (O := O) (A := globSub (P'.cx.pres.submodelOn P'.sub))
    (A' := globSub (P.cx.pres.submodelOn P.sub)) (PresheafHom.restrictAlong E.incl j) hmem
    (f₀ := fun _ z => d'.bot.app _ z) (f₁ := fun _ z => d'.top.app _ z)
    (f'₀ := fun _ z => ((modelCat E).comp d'.bot j).app _ z)
    (f'₁ := fun _ z => ((modelCat E).comp d'.top j).app _ z)
    (h := fun _ z _ => (V' z).getD (O.identity Y (d'.bot.app _ z)))
    (h' := fun _ z _ => (V z).getD (O.identity Y (((modelCat E).comp d'.bot j).app _ z))) y hy rfl rfl
    (congrArg (fun r => Option.getD r _) h₀)
    (fun i hi ε hn => congrArg (fun r => Option.getD r _) (hf i hi ε hn))
  constructor
  · exact fun hc => Exists.elim hc (fun v hv => ⟨v, Eq.trans h₀.symm hv.1, key.mp hv.2⟩)
  · exact fun hc => Exists.elim hc (fun v hv => ⟨v, Eq.trans h₀ hv.1, key.mpr hv.2⟩)

/-- **The pulled-back middle cells are compatible** (blueprint `lem:pull-compatible`). Let `E` be a
globular extension with composition operations `O`, `(Z, A)` a pair over `E` relative to a model
`B`, `Y` a model of `E`, `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y` and `V` a partial
family. Let `T'` be a table, `u : D^{T'} → Z` a morphism of models and `S'` a marking of `T'` such
that, for every cell `e` of `[T']`, `e ∈ S'` if and only if `u(e) ∈ Z_A` (the hypothesis `hS'`), and
suppose that `V` is compatible with `d` at `u(e)` for every mark `e` of `S'` (the hypothesis `hV`).
Then for every mark `e` of `S'` the family `e' ↦ Ṽ(u(e'))` is compatible at `e` with `f̲₀ ∘ u` and
`f̲₁ ∘ u` (written `tableCellMap (f₀ ∘ u)` and `tableCellMap (f₁ ∘ u)`), relative to `S' ⊆ [T']`. -/
theorem PairCylDatum.pull_compatible (O : CompositionOps E) {Y : Mod E} (d : PairCylDatum P Y)
    {T' : Table} (u : (modelCat E).Hom (tableRep E T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1)))
    (hV : ∀ {k : Nat} (e : T'.Cells k) (he : S'.IsMark e),
      d.IsCompatibleAt O V (u.app _ ((tableGen E T').app k e)) (fun hm => he ((hS' k e).mpr hm)))
    {k : Nat} (e : T'.Cells k) (he : S'.IsMark e) :
    Model.IsCompatibleAt O T'.cellSet S'.cells
      (tableCellMap ((modelCat E).comp d.bot u)).app (tableCellMap ((modelCat E).comp d.top u)).app
      (fun _ e _ => (V (u.app _ ((tableGen E T').app _ e))).getD
        (O.identity Y (d.bot.app _ (u.app _ ((tableGen E T').app _ e))))) e he := by
  refine Exists.elim (hV e he) (fun v hv => ?_)
  -- `lem:compatible-transport` along `e' ↦ u(e')`, which satisfies `e' ∈ S'` if and only if
  -- `u(e') ∈ Z_A` by `hS'`; along it the bottoms, the tops and the families agree by definition.
  exact (isCompatibleAt_transport_iff (O := O) (A := globSub (P.cx.pres.submodelOn P.sub))
    (A' := S'.cells) (tableCellMap u) hS'
    (f₀ := fun _ z => d.bot.app _ z) (f₁ := fun _ z => d.top.app _ z)
    (f'₀ := (tableCellMap ((modelCat E).comp d.bot u)).app)
    (f'₁ := (tableCellMap ((modelCat E).comp d.top u)).app)
    (h := fun _ z _ => (V z).getD (O.identity Y (d.bot.app _ z)))
    (h' := fun _ e _ => (V (u.app _ ((tableGen E T').app _ e))).getD
      (O.identity Y (d.bot.app _ (u.app _ ((tableGen E T').app _ e)))))
    e he rfl rfl rfl (fun _ _ _ _ => rfl)).mpr hv.2

/-- The *datum pulled back along `u`* (blueprint `def:datum-pullback` (1)). Let `E` be a globular
extension with composition operations `O`, `(Z, A)` a pair over `E` relative to a model `B`, `Y` a
model of `E`, `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y` and `V` a partial family. Let
`T'` be a table, `u : D^{T'} → Z` a morphism of models and `S'` a marking of `T'` such that, for
every cell `e` of `[T']`, `e ∈ S'` if and only if `u(e) ∈ Z_A` (the hypothesis `hS'`), and suppose
that `V` is compatible with `d` at `u(e)` for every mark `e` of `S'` (the hypothesis `hV`). Then
`u^* d = (f₀ ∘ u, f₁ ∘ u, e ↦ V(u(e)))` is a cylinder datum for `S'` in `Y`. The middle cell is
written `Ṽ(u(e))`, which equals `V(u(e))` at every mark `e` because `V` is defined at `u(e)`; the
agreement of the bottom and the top on `S'` is `PairCylDatum.agree_mem`, and the compatibility is
`PairCylDatum.pull_compatible`. -/
noncomputable def PairCylDatum.pull (O : CompositionOps E) {Y : Mod E} (d : PairCylDatum P Y)
    {T' : Table} (u : (modelCat E).Hom (tableRep E T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1)))
    (hV : ∀ {k : Nat} (e : T'.Cells k) (he : S'.IsMark e),
      d.IsCompatibleAt O V (u.app _ ((tableGen E T').app k e)) (fun hm => he ((hS' k e).mpr hm))) :
    MarkingCylDatum O S' Y where
  bot := (modelCat E).comp d.bot u
  top := (modelCat E).comp d.top u
  mid e _ := (V (u.app _ ((tableGen E T').app _ e))).getD
    (O.identity Y (d.bot.app _ (u.app _ ((tableGen E T').app _ e))))
  agree e he := d.agree_mem ((hS' _ e).mp he)
  compatible e he := d.pull_compatible O u S' hS' V hV e he

/-- The lift of the datum pulled back along `u` (blueprint `def:datum-pullback` (2)): under the
hypotheses of `PairCylDatum.pull`, the lift `lift(u^* d) : J_{T',S'} → Y` of the pulled-back datum
out of the chosen relative cylinder of `S'`. When `V` is the family of the values of `d` it is the
morphism `Cyl(u)` of `def:pair-compatible` (3). -/
noncomputable def PairCylDatum.pullMor (O : CompositionOps E) {Y : Mod E} (d : PairCylDatum P Y)
    {T' : Table} (u : (modelCat E).Hom (tableRep E T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1)))
    (hV : ∀ {k : Nat} (e : T'.Cells k) (he : S'.IsMark e),
      d.IsCompatibleAt O V (u.app _ ((tableGen E T').app k e)) (fun hm => he ((hS' k e).mpr hm))) :
    (modelCat E).Hom (relCyl O S').cx.model Y :=
  (relCyl O S').lift (d.pull O u S' hS' V hV)

end HomotopyHypothesis.Model
