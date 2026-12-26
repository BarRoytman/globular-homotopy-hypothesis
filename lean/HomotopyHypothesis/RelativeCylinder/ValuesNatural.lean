import HomotopyHypothesis.RelativeCylinder.Fillers

/-!
# Values under morphisms of models

This file proves the first part of the blueprint section `sec:relcylinders-values`. Throughout, `E`
is a presented extension over a globular completion `Θ`, `O` composition operations on its globular
extension, `B` a model of `E`, `d` a cylinder datum for a pair `(Z, A)` over `E` relative to `B` in a
model `Y`, and `g : Y → Y'` a morphism of models. The results are `isCompatibleAt_map_of`
(`lem:family-compatible-natural`: compatibility of a partial family at one cell passes to the image
`g_*d`), `value_map`, `isCompatibleAtFaces_map` and `cylMor_map` (`lem:values-natural`: values,
compatibility and the morphisms `Cyl(u)` pass to `g_*d`) and `isCompatible_map`
(`cor:compatible-image`). The results relative to a larger filler set (`lem:values-mono`,
`cor:filler-mono`) are in `ValuesMono.lean`.

The proofs are those of the blueprint. The induction of part (a) of `lem:values-natural` runs on the cells
of `Z` over the base (`lem:relative-cell-induction`); at an old cell, which lies in `Z_A`, there is
no value. The first assertion of `lem:values-natural` (c) is not stated separately: it supplies the
compatibility hypothesis of the right-hand side of `cylMor_map`.

## Background

The notions below are in `PairDatum.lean`, `Values.lean` and `Fillers.lean`. For a pair
`P = (Z, A)` relative to `B` (`ComplexPair E.ext B`), `Z` is `P.cx.model`, `P.cx.base : B → Z` is
its base map, `P.sub a` says that `a ∈ A`, and `P.Mem z` that the cell `z` lies in `Z_A`, which
contains the old cells. A cylinder datum `d = (f₀, f₁, x)` (`PairCylDatum`,
`def:pair-cylinder-datum`) has bottom `d.bot` and top `d.top`; `g_*d` is `d.map g`. A partial family
`V` (optional `(k+1)`-cells of `Y` at the `k`-cells of `Z`) is compatible with `d` at `y ∉ Z_A`
(`PairCylDatum.IsCompatibleAt`, `def:family-compatible-at`) if `V(y)` is defined and
`V(y) : (f₀(y))^{Ṽ} ⇒ f₁(y)`, where `Ṽ` extends `V` by identity cells `1_{f₀(v)}`. The values
`d̂(z)` relative to a filler set `Φ` (`value`, `def:pair-values`) form a partial family. The datum is
compatible at `z` and its faces (`IsCompatibleAtFaces`, `def:pair-compatible`) if the values are
compatible with `d` at `z`, when `z ∉ Z_A`, and at each proper face of `z` outside `Z_A`. For
`u : D^{T'} → Z` and `S' = u^{-1}(Z_A)`, `Cyl(u) : J_{T',S'} → Y` (`cylMor`) lifts the datum pulled
back along `u` with the values of `d`; the cell `u(e)` is `u.app _ ((tableGen E.ext T').app k e)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Compatibility at one cell under morphisms of models** (blueprint
`lem:family-compatible-natural`). Let `d` be a cylinder datum for `(Z, A)` in `Y`, `g : Y → Y'` a
morphism of models, `y` a `k`-cell of `Z` outside `Z_A` (`hy`) and `V`, `V'` partial families of
cells of `Y` and `Y'`. Suppose that
`V` is compatible with `d` at `y` and at every proper face of `y` outside `Z_A`, and that
`V'(y') = g(V(y'))` whenever `V` is defined at `y'`, for `y'` equal to `y` (`hm₀`) or to a proper
face of `y` (`hmf`). Then `V'` is compatible with `g_*d` at `y`. -/
theorem isCompatibleAt_map_of {B : Mod E.ext} {P : ComplexPair E.ext B} {Y Y' : Mod E.ext} (d : PairCylDatum P Y)
    (g : (modelCat E.ext).Hom Y Y')
    {V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))}
    {V' : {k : Nat} → P.cx.model.val.Cell k → Option (Y'.val.Cell (k + 1))} {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y) (h : d.IsCompatibleAt O V y hy)
    (hfc : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (hn : ¬ P.Mem (cellFace P.cx.model.val hi ε y)), d.IsCompatibleAt O V _ hn)
    (hm₀ : ∀ w, V y = some w → V' y = some (g.app _ w))
    (hmf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (w : Y.val.Cell (i + 1)),
      V (cellFace P.cx.model.val hi ε y) = some w →
        V' (cellFace P.cx.model.val hi ε y) = some (g.app _ w)) :
    (d.map g).IsCompatibleAt O V' y hy := by
  refine Exists.elim h (fun v hv => ⟨g.app _ v, hm₀ v hv.1, ?_, ?_⟩)
  -- The source of `g(v)` is `g((f₀(y))^{Ṽ})` (`hsrc`), which is the conjugate of `g(f₀(y))` by the
  -- extension `Ṽ'` of `V'` by identity cells (`hmap`, `lem:conjugate-natural`): at the proper faces of
  -- `y` outside `Z_A` the family `V` is defined, and `Ṽ'` takes there the images of its cells (`hmf`).
  · have hget : (V' y).getD (O.identity Y' ((d.map g).bot.app _ y)) = g.app _ v :=
      congrArg (fun t => Option.getD t _) (hm₀ v hv.1)
    have hget₀ : (V y).getD (O.identity Y (d.bot.app _ y)) = v :=
      congrArg (fun t => Option.getD t _) hv.1
    have hsrc : Y.val.src v = conjugate O (globCells P.cx.model.val)
        (globSub (P.cx.pres.submodelOn P.sub)) Y y (d.bot.app _ y)
        (fun k' _ z _ => (V z).getD (O.identity Y (d.bot.app _ z))) :=
      Eq.trans (congrArg Y.val.src hget₀).symm hv.2.1
    have hmap := map_conjugateUpTo g (W := globCells P.cx.model.val)
      (A := globSub (P.cx.pres.submodelOn P.sub)) (f₀ := fun _ z => d.bot.app _ z)
      (f₁ := fun _ z => d.top.app _ z) (fun _ z hz => d.agree_mem hz) (Nat.le_refl k) (Nat.le_refl k)
      y (fun i hi ε hn => Exists.elim (hfc i hi ε hn) (fun _ hw => hw.2)) (d.bot.app _ y)
      (fun i hi ε => (cellFace_map d.bot hi ε y).symm)
      (h' := fun i _ z _ => (V' z).getD (O.identity Y' ((d.map g).bot.app _ z)))
      (fun i hi ε hn => Exists.elim (hfc i hi ε hn) (fun w hw =>
        Eq.trans (congrArg (fun t => Option.getD t _) (hmf i hi ε w hw.1))
          (congrArg (fun t => g.app _ (Option.getD t _)) hw.1).symm)) k (Nat.le_refl k)
    refine Eq.trans (congrArg Y'.val.src hget) ?_
    refine Eq.trans (g.naturality _ v).symm ?_
    refine Eq.trans (congrArg (g.app _) hsrc) ?_
    exact hmap
  · have hget : (V' y).getD (O.identity Y' ((d.map g).bot.app _ y)) = g.app _ v :=
      congrArg (fun t => Option.getD t _) (hm₀ v hv.1)
    have hget₀ : (V y).getD (O.identity Y (d.bot.app _ y)) = v :=
      congrArg (fun t => Option.getD t _) hv.1
    refine Eq.trans (congrArg Y'.val.tgt hget) ?_
    refine Eq.trans (g.naturality _ v).symm ?_
    exact congrArg (g.app _) (Eq.trans (congrArg Y.val.tgt hget₀).symm hv.2.2)

/-- **Values under morphisms of models** (blueprint `lem:values-natural` (a)). Let `Φ` be a filler
set, `z` a `k`-cell of `Z` and `v` a `(k+1)`-cell of `Y`. If the value `d̂(z)` relative to `Φ` is
defined and equals `v`, then the value of `g_*d` at `z` is defined and equals `g(v)`. -/
theorem value_map (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext} {P : ComplexPair E.ext B} {Y Y' : Mod E.ext}
    (d : PairCylDatum P Y) (g : (modelCat E.ext).Hom Y Y') {k : Nat} {z : P.cx.model.val.Cell k}
    {v : Y.val.Cell (k + 1)} (h : value hΘ Φ d z = some v) :
    value hΘ Φ (d.map g) z = some (g.app _ v) := by
  -- Induction on the cells of `Z` over the base (`lem:relative-cell-induction`), using only the
  -- members.
  refine (E.rel_cell_induction hΘ P.cx.pres
    (fun s => ∀ v, value hΘ Φ d s.2 = some v → value hΘ Φ (d.map g) s.2 = some (g.app _ v)) ?_ ?_
    ?_ ⟨k, z⟩) v h
  -- At an old cell `i(b)`: it lies in `Z_A`, so there is no value (`lem:pair-values-unfold` (a)).
  · intro _ b v hv
    have hn := value_of_mem hΘ Φ d (P.cx.pres.base_mem_submodelOn P.sub b)
    exact absurd (Eq.trans hn.symm hv) (fun h => Option.some_ne_none v h.symm)
  -- At `z_a`: no value if `a ∈ A`, else the values `x_a` and `g(x_a)` (`lem:pair-values-unfold`).
  · intro a _ v hv
    by_cases ha : P.sub a
    · have hn := value_of_mem hΘ Φ d (P.cx.pres.cellOf_mem_submodelOn ha)
      exact absurd (Eq.trans hn.symm hv) (fun h => Option.some_ne_none v h.symm)
    · have h₁ := Eq.trans (value_cellOf hΘ Φ d a ha).symm hv
      refine Eq.trans (value_cellOf hΘ Φ (d.map g) a ha) ?_
      exact congrArg (fun t => some (g.app _ t)) (Option.some.inj h₁)
  -- At `W[u] ∉ Z_A`: `Φ(W, u^{-1}(Z_A)) = x`, the values of `d` are compatible with `d` at the
  -- cells `u(e)` for the marks `e`, and `v = Cyl(u)(x)` (`lem:pair-values-unfold` (c)).
  · intro T n W u _ hmem _ _ v hv
    by_cases hout : P.Mem (E.generated W u)
    · have hn := value_of_mem hΘ Φ d hout
      exact absurd (Eq.trans hn.symm hv) (fun h => Option.some_ne_none v h.symm)
    · refine Exists.elim ((value_generated hΘ Φ d W u hout v).mp hv) (fun x hx => ?_)
      refine Exists.elim hx (fun hxv hx' => Exists.elim hx' (fun hV hvx => ?_))
      have hface : ∀ {k' : Nat} (e : T.Cells k') {i : Nat} (hi : i < k') (ε : Globe.Face),
          cellFace P.cx.model.val hi ε (u.app _ ((tableGen E.ext T).app k' e))
            = u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e)) := fun e i hi ε =>
        Eq.trans (cellFace_map u hi ε _).symm
          (congrArg (u.app _) ((tableGen E.ext T).naturality (Globe.face i _ hi ε) e).symm)
      -- `lem:family-compatible-natural` and the induction hypothesis at the members `u(e)` and
      -- their faces.
      have hV' : ∀ {k' : Nat} (e : T.Cells k')
          (he : (E.preimageMarking hΘ P W u hout).IsMark e),
          (d.map g).IsCompatibleAt O (value hΘ Φ (d.map g)) (u.app _ ((tableGen E.ext T).app k' e))
            he := by
        intro k' e he
        refine isCompatibleAt_map_of d g _ he (hV e he) (fun i hi ε hn => ?_)
          (fun w hw => hmem _ e w hw) (fun i hi ε w hw => ?_)
        · have hn' : ¬ P.Mem (u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e))) := by
            intro hm
            exact hn (Eq.mpr (congrArg P.Mem (hface e hi ε)) hm)
          exact PairCylDatum.isCompatibleAt_of_eq O d _ (hface e hi ε) hn hn' (hV _ hn')
        · have hw' : value hΘ Φ d (u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e)))
              = some w := by
            have hw₀ : value hΘ Φ d (cellFace P.cx.model.val hi ε
                (u.app _ ((tableGen E.ext T).app _ e))) = some w := hw
            rw [hface e hi ε] at hw₀
            exact hw₀
          show value hΘ Φ (d.map g) (cellFace P.cx.model.val hi ε
            (u.app _ ((tableGen E.ext T).app _ e))) = some (g.app _ w)
          rw [hface e hi ε]
          exact hmem _ _ w hw'
      refine (value_generated hΘ Φ (d.map g) W u hout (g.app _ v)).mpr ⟨x, hxv, @hV', ?_⟩
      -- The datum pulled back from `g_*d` is the image under `g` of the one pulled back from `d`,
      -- so `g ∘ Cyl(u)` is `Cyl(u)` formed with `g_*d` (`lem:marking-relative-cylinder`).
      have hpull : (d.map g).pull O u _ (fun _ _ => Iff.rfl) (value hΘ Φ (d.map g)) @hV'
          = (d.pull O u _ (fun _ _ => Iff.rfl) (value hΘ Φ d) @hV).map g :=
        MarkingCylDatum.ext rfl rfl (fun e he => Exists.elim (hV e he) (fun w hw =>
          Eq.trans (congrArg (fun t => Option.getD t _) (hmem _ e w hw.1))
            (congrArg (fun t => g.app _ (Option.getD t _)) hw.1).symm))
      have hlift : (d.map g).pullMor O u _ (fun _ _ => Iff.rfl) (value hΘ Φ (d.map g)) @hV'
          = (modelCat E.ext).comp g (d.pullMor O u _ (fun _ _ => Iff.rfl) (value hΘ Φ d) @hV) := by
        show (relCyl O _).lift _ = _
        rw [hpull]
        exact ((relCyl O _).lift_unique _ _
          (((relCyl O _).lift_carries _).comp (MarkingCylDatum.carries_map _ g))).symm
      rw [hlift, hvx]
      rfl

/-- **Compatibility under morphisms of models** (blueprint `lem:values-natural` (b)). Let `Φ` be a
filler set and `z` a cell of `Z`. If `d` is compatible at `z` and its faces relative to `Φ`, then so
is `g_*d`. -/
theorem isCompatibleAtFaces_map (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext} {P : ComplexPair E.ext B}
    {Y Y' : Mod E.ext} (d : PairCylDatum P Y) (g : (modelCat E.ext).Hom Y Y') {k : Nat}
    {z : P.cx.model.val.Cell k} (h : IsCompatibleAtFaces hΘ Φ d z) :
    IsCompatibleAtFaces hΘ Φ (d.map g) z := by
  -- `lem:family-compatible-natural` at `z` and at its proper faces, with part (a); faces of faces
  -- of `z` are faces of `z`.
  constructor
  · intro hz
    exact isCompatibleAt_map_of d g z hz (h.1 hz) h.2 (fun _ hw => value_map hΘ Φ d g hw)
      (fun _ _ _ _ hw => value_map hΘ Φ d g hw)
  · intro i hi ε hy
    refine isCompatibleAt_map_of d g _ hy (h.2 i hi ε hy) (fun j hj ε' hn => ?_)
      (fun _ hw => value_map hΘ Φ d g hw) (fun _ _ _ _ hw => value_map hΘ Φ d g hw)
    have heq := cellFace_cellFace P.cx.model.val hj hi ε' ε z
    have hn' : ¬ P.Mem (cellFace P.cx.model.val (Nat.lt_trans hj hi) ε' z) :=
      fun hm => hn (Eq.mpr (congrArg P.Mem heq) hm)
    exact PairCylDatum.isCompatibleAt_of_eq O d _ heq hn hn' (h.2 _ _ ε' hn')

/-- **Images of compatible data** (blueprint `cor:compatible-image`). Let `Φ` be a filler set. If
`d` is compatible relative to `Φ`, then so is `g_*d`. -/
theorem isCompatible_map (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext} {P : ComplexPair E.ext B}
    {Y Y' : Mod E.ext} (d : PairCylDatum P Y) (g : (modelCat E.ext).Hom Y Y')
    (h : IsCompatible hΘ Φ d) : IsCompatible hΘ Φ (d.map g) :=
  fun a ha => isCompatibleAtFaces_map hΘ Φ d g (h a ha)

/-- **The morphisms `Cyl(u)` under morphisms of models** (blueprint `lem:values-natural` (c)). Let
`Φ` be a filler set, `T'` a table, `u : D^{T'} → Z` a morphism of models and `S'` a marking of `T'`
with `S' = u^{-1}(Z_A)` (`hS'`, cell by cell), and suppose that `d` is compatible at `u(e)` and its
faces for every mark `e` of `S'`. Then `g ∘ c = c'`, where `c : J_{T',S'} → Y` is `Cyl(u)` formed
with `d` and `c'` the one formed with `g_*d` (compatible by `isCompatibleAtFaces_map`). -/
theorem cylMor_map (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext} {P : ComplexPair E.ext B}
    {Y Y' : Mod E.ext} (d : PairCylDatum P Y) (g : (modelCat E.ext).Hom Y Y') {T' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e))) :
    (modelCat E.ext).comp g (cylMor hΘ Φ d u S' hS' hc)
      = cylMor hΘ Φ (d.map g) u S' hS' (fun e he => isCompatibleAtFaces_map hΘ Φ d g (hc e he)) := by
  -- The datum pulled back from `g_*d` is the image under `g` of the one pulled back from `d`, by
  -- part (a) at the cells `u(e)`. Uniqueness of lifts (`lem:marking-relative-cylinder`) concludes.
  have hpull : (d.map g).pull O u S' hS' (value hΘ Φ (d.map g))
      (fun e he => (isCompatibleAtFaces_map hΘ Φ d g (hc e he)).1 _)
      = (d.pull O u S' hS' (value hΘ Φ d) (fun e he => (hc e he).1 _)).map g :=
    MarkingCylDatum.ext rfl rfl (fun e he => Exists.elim ((hc e he).1 (fun hm => he ((hS' _ e).mpr hm)))
      (fun w hw => Eq.trans (congrArg (fun t => Option.getD t _) (value_map hΘ Φ d g hw.1))
        (congrArg (fun t => g.app _ (Option.getD t _)) hw.1).symm))
  show _ = (relCyl O S').lift _
  rw [hpull]
  exact (relCyl O S').lift_unique _ _
    (((relCyl O S').lift_carries _).comp (MarkingCylDatum.carries_map _ g))

end HomotopyHypothesis.Globular.FillerSet
