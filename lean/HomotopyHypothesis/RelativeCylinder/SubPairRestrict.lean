import HomotopyHypothesis.RelativeCylinder.ValuesAlong

/-!
# Values on sub-pairs

Let `(Z, A)` be a pair relative to a model `B` over a presented extension `E` over a globular
completion, `d = (f₀, f₁, x)` a cylinder datum for it in a model `Y`, and `Φ` a filler set on `E`
for composition operations `O`; values and compatibility are taken relative to `Φ`. This file proves
`lem:pair-datum-restrict` (subsection "Morphisms of pairs and sub-pairs" of `sec:relcylinders-values`).
For a closed set `G` with `A ⊆ G`, the restriction `d|_G` has at each cell `z` of `Z_G` the value of
`d` at `j_G(z)` (`value_restrict`), is compatible at `z` and its faces exactly when `d` is at
`j_G(z)` (`isCompatibleAtFaces_restrict_iff`), and is compatible exactly when `d` is compatible at
`z_a` and its faces for every `a ∈ G` outside `A` (`isCompatible_restrict_iff`).

Parts (a) and (b) are `lem:values-pair-morphism` (ValuesAlong.lean) for the inclusion `j_G`: it is a
morphism of pairs by `lem:complex-subcomplex-closed` (2), which uses `A ⊆ G`; the bottom and the top
of `d|_G` are those of `d` composed with `j_G` by definition; and the component of `d|_G` at an index
`t` outside `A|_G` is `x_{k_G(t)}`, the value of `d` at `j_G(z_t) = z_{k_G(t)}`
(`lem:pair-values-unfold` (b)). Part (c) applies part (b) at the attached cells.

## Background

`hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`), and
`E.isCellular hΘ` proves that `E.ext` is cellular (`lem:presented-cellular`). For a complex `Z`
relative to `B`, `Z.base : B → Z` is its base map and `Z.pres` its presentation `Q` with indices
`Z.pres.Idx`; `Z.pres.cellOf a` is the pair `(k, z_a)` of the dimension
and the attached cell of `a`; `(Z.pres.submodelOn G).mem _ y` says that `y` lies in the submodel `Z_G`
(`Supports/Submodel.lean`, `def:submodel-on`); and `Z.pres.IsClosedSet G` says that `G` is closed
(`Supports/Closed.lean`, `def:closed-index-set`).

A pair `P : ComplexPair E.ext B` (`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is `(Z, A)`:
`P.cx` is the complex `Z` relative to `B`, `P.sub` is `A`, and `P.Mem z` says that `z` lies in
`Z_A`, which contains the old cells. For a closed set `G`,
`P.subPair hE G hG` is the sub-pair `(Z_G, A|_G)`, `P.subPairIncl hE G hG` its inclusion
`j_G : Z_G → Z`, and `d.restrict hE G hG` the restriction `d|_G = (f₀ ∘ j_G, f₁ ∘ j_G, (x_{k_G(t)}))`
(`PairDatum.lean`, `def:sub-pair`), where `k_G` is the index map, with `j_G(z_t) = z_{k_G(t)}`, and
`A|_G = {t | k_G(t) ∈ A}`. A datum `d : PairCylDatum P Y` has `d.bot = f₀`, `d.top = f₁` and
`d.comp a ha = x_a`. A partial family `V` gives some `k`-cells of `Z` a `(k+1)`-cell of `Y` and is
`none` elsewhere; `d.IsCompatibleAt O V y hy` (`def:family-compatible-at`) says that `V` is defined at
the cell `y` outside `Z_A` and `V(y) : (f₀(y))^{Ṽ} ⇒ f₁(y)`, `Ṽ` putting identity cells where `V` is
undefined. `value hΘ Φ d z` is `d̂(z)`, `none` where undefined (`Values.lean`, `def:pair-values`);
`IsCompatibleAtFaces hΘ Φ d z` and `IsCompatible hΘ Φ d` say that `d` is compatible at `z` and its
faces, and compatible (`def:pair-compatible`). `cellFace _ hi ε y` is `s_i(y)` for `ε = σ` and
`t_i(y)` for `ε = τ`.

For `u : D^T → Z`, `u.app _ ((tableGen E.ext T).app k e)` is `u(e)`; the code names a generator `W`
and writes `X[u]` as `E.generated W u` (`def:generated-cell`); `tablePreimage u (Z_A)` is `u⁻¹(Z_A)`
(`def:table-preimage`). `Φ.val W S' = some x` says that `Φ` is defined at `(X, S')` with value the
cell `x` of the chosen relative cylinder `J_{T,S'}` (`relCyl O S'`), and `d.pullMor O u S' hS' V hV`
is the lift `J_{T,S'} → Y` of the datum pulled back along `u` with `V` (`PairDatum.lean`,
`def:datum-pullback`), which is `Cyl(u)` when `V` is the family of the values of `d`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The inclusion of a sub-pair is a morphism of pairs. For a pair `(Z, A)` over `E` relative to a
model `B` and a closed set `G` of indices of `Z` with `A ⊆ G` (the hypothesis `hle`), a cell `z̃` of
`Z_G` lies in the subcomplex of the sub-pair `(Z_G, A|_G)` if and only if `j_G(z̃)` lies in `Z_A`.
This is `lem:complex-subcomplex-closed` (2) (`ComplexPair.mem_subcomplexSet_iff`) restated for
sub-pairs; no blueprint node of its own. -/
theorem mem_subPair_iff (hΘ : IsCompletion Θ) {B : Mod E.ext} (P : ComplexPair E.ext B)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a) {k : Nat}
    (z : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k) :
    (P.subPair (E.isCellular hΘ) G hG).Mem z ↔ P.Mem ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z) :=
  ComplexPair.mem_subcomplexSet_iff (E.isCellular hΘ) ⟨P.cx, G, hG⟩ (S' := P.sub) hle z

/-- The components of a restriction are values: for a pair `(Z, A)` over `E` relative to a model
`B`, a cylinder datum `d = (f₀, f₁, x)` for it in `Y` and a closed set `G` of indices, the value of
`d` at `j_G(z_t)` is defined and equals the component `x_{k_G(t)}` of `d|_G` at every index `t` of
the sub-pair outside `A|_G`. Indeed `j_G(z_t) = z_{k_G(t)}` and `k_G(t) ∉ A` hold by definition
(`lem:complex-subcomplex-indices` (3)), and the value of `d` at `z_{k_G(t)}` is `x_{k_G(t)}`
(`lem:pair-values-unfold` (b)). It is the hypothesis of `lem:values-pair-morphism` on the components,
for `j_G`; no blueprint node of its own. -/
theorem value_restrict_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (G : P.cx.pres.Idx → Prop)
    (hG : P.cx.pres.IsClosedSet G) (t : (P.subPair (E.isCellular hΘ) G hG).cx.pres.Idx)
    (ht : ¬ (P.subPair (E.isCellular hΘ) G hG).sub t) :
    value hΘ Φ d ((P.subPairIncl (E.isCellular hΘ) G hG).app _
        ((P.subPair (E.isCellular hΘ) G hG).cx.pres.cellOf t).2)
      = some ((d.restrict (E.isCellular hΘ) G hG).comp t ht) := by
  cases t with
  | mk n x => exact value_cellOf hΘ Φ d ⟨n, x.val⟩ ht

/-- **Values on a sub-pair** (blueprint `lem:pair-datum-restrict` (a)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`
with presentation `Q`, `Y` a model of `E`, `d` a cylinder datum for `(Z, A)` in `Y`, and `G` a closed set of indices
of `Q` with `A ⊆ G`. For every cell `z` of `Z_G`, the value of `d|_G` at `z` relative to `Φ` is
defined if and only if `d̂(j_G(z))` is, and then the two are equal; in Lean this is one equation
between optional cells. -/
theorem value_restrict (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (G : P.cx.pres.Idx → Prop)
    (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a) {k : Nat}
    (z : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k) :
    value hΘ Φ (d.restrict (E.isCellular hΘ) G hG) z
      = value hΘ Φ d ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z) :=
  value_pairMorphism hΘ Φ (P.subPairIncl (E.isCellular hΘ) G hG)
    (mem_subPair_iff hΘ P G hG hle) (d.restrict (E.isCellular hΘ) G hG) d rfl rfl
    (value_restrict_cellOf hΘ Φ d G hG) z

/-- **Compatibility on a sub-pair** (blueprint `lem:pair-datum-restrict` (b)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`
with presentation `Q`, `Y` a model of `E`, `d` a cylinder datum for `(Z, A)` in `Y`, and `G` a closed set of indices
of `Q` with `A ⊆ G`. For every cell `z` of `Z_G`, the datum `d|_G` is compatible at `z` and its faces
relative to `Φ` if and only if `d` is compatible at `j_G(z)` and its faces. -/
theorem isCompatibleAtFaces_restrict_iff (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a) {k : Nat}
    (z : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k) :
    IsCompatibleAtFaces hΘ Φ (d.restrict (E.isCellular hΘ) G hG) z ↔
      IsCompatibleAtFaces hΘ Φ d ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z) :=
  isCompatibleAtFaces_pairMorphism_iff hΘ Φ (P.subPairIncl (E.isCellular hΘ) G hG)
    (mem_subPair_iff hΘ P G hG hle) (d.restrict (E.isCellular hΘ) G hG) d rfl rfl
    (value_restrict_cellOf hΘ Φ d G hG) z

/-- **Compatibility of the restriction** (blueprint `lem:pair-datum-restrict` (c)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`
with presentation `Q` and attached cells `z_a`, `Y` a model of `E`, `d` a cylinder datum for `(Z, A)` in `Y`, and `G` a
closed set of indices of `Q` with `A ⊆ G`. The datum `d|_G` is compatible relative to `Φ` if and
only if `d` is compatible at `z_a` and its faces for every `a ∈ G` with `a ∉ A`. -/
theorem isCompatible_restrict_iff (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (G : P.cx.pres.Idx → Prop)
    (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a) :
    IsCompatible hΘ Φ (d.restrict (E.isCellular hΘ) G hG) ↔
      ∀ a : P.cx.pres.Idx, G a → ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2 := by
  -- Both directions apply `isCompatibleAtFaces_restrict_iff` at attached cells, with
  -- `j_G(z_t) = z_{k_G(t)}` (lem:complex-subcomplex-indices (3)).
  constructor
  · -- Step 1: an index `a ∈ G` with `a ∉ A` is `k_G(t)` for the index `t = (a, a ∈ G)` of `Z_G`,
    -- which lies outside `A|_G`.
    intro h a hGa hna
    have h₁ := (isCompatibleAtFaces_restrict_iff hΘ Φ d G hG hle
      ((P.subPair (E.isCellular hΘ) G hG).cx.pres.cellOf ⟨a.1, ⟨a.2, hGa⟩⟩).2).mp (h _ hna)
    exact isCompatibleAtFaces_of_sigma_eq hΘ Φ d
      (ComplexPair.subcomplexIncl_cellOf (E.isCellular hΘ) ⟨P.cx, G, hG⟩ ⟨a.1, ⟨a.2, hGa⟩⟩).symm h₁
  · -- Step 2: an index `t` of `Z_G` outside `A|_G` has `k_G(t) ∈ G` (lem:complex-subcomplex-indices
    -- (1)) and `k_G(t) ∉ A`.
    intro h t ht
    have h₁ := h _ (ComplexPair.subcomplexIdx_mem (E.isCellular hΘ) ⟨P.cx, G, hG⟩ t) ht
    exact (isCompatibleAtFaces_restrict_iff hΘ Φ d G hG hle _).mpr
      (isCompatibleAtFaces_of_sigma_eq hΘ Φ d
        (ComplexPair.subcomplexIncl_cellOf (E.isCellular hΘ) ⟨P.cx, G, hG⟩ t) h₁)

end Globular.FillerSet

end HomotopyHypothesis
