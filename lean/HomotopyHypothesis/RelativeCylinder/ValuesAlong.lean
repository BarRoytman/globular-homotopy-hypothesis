import HomotopyHypothesis.RelativeCylinder.ValuesDefined

/-!
# Values under a morphism of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension and `Φ` a filler set on `E` for `O`; values and compatibility are taken
relative to `Φ`. Let `(Z, A)` and `(Z', A')` be pairs over `E` relative to models `B` and `B'`; no
relation between `B` and `B'` is assumed. A *morphism of pairs*
`j : (Z, A) → (Z', A')` is here a morphism of models `j : Z → Z'` such that a cell `z` of `Z` lies
in `Z_A` if and only if `j(z)` lies in `Z'_{A'}`. Let `d = (f₀, f₁, x)` and `d' = (f'₀, f'₁, x')` be
cylinder data for the two pairs in one model `Y` with `f₀ = f'₀ ∘ j`, `f₁ = f'₁ ∘ j`, and such that
for every index `a ∉ A` the value of `d'` at `j(z_a)` is defined and equals `x_a`. This file proves
that `d` has at every cell `z` of `Z` the value of `d'` at `j(z)` (`value_pairMorphism`, blueprint
`lem:values-pair-morphism` (a)), and that `d` is compatible at `z` and its faces if and only if `d'`
is compatible at `j(z)` and its faces (`isCompatibleAtFaces_pairMorphism_iff`,
`lem:values-pair-morphism` (b)). The correspondence of compatibility at one cell, on which both rest,
is `cor:family-compatible-transport` (`PairCylDatum.isCompatibleAt_along_iff`, in `PairDatum.lean`).
The induction of part (a) runs on the cells of `Z` over its base (`lem:relative-cell-induction`); an
old cell of `Z` lies in `Z_A`, so its image lies in `Z'_{A'}`, and neither has a value.

Lemma `lem:pair-datum-restrict` (a), (b) (SubPairRestrict.lean) is the case of the inclusion
`j_G : Z_G → Z` of a sub-pair, and is derived from this file. The case used in the construction of
cylinders of pairs is the inclusion of the sub-pair on one stage into the sub-pair on the next stage
(PairStageIncl.lean); the hypothesis on the components is stated through values so that no map
between the index sets of the two presentations is needed. At a generated cell `X[u]`, the image
under `j` is `X[j ∘ u]` by the definition of generated cells, but the preimage marking formed for
`(Z, A)` is not syntactically `(j ∘ u)⁻¹(Z'_{A'})`; the two have the same cells, and
`value_generated_of` (no blueprint node) restates `lem:pair-values-unfold` (c) for every marking with
the cells of the preimage. Where the proof concludes that two lifts out of a relative cylinder agree,
the two pulled-back data are equal, so the lifts agree without the uniqueness in
`lem:marking-relative-cylinder`.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is the cell `g(y)`. A pair
`P : ComplexPair E.ext B` (`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is `(Z, A)`: `P.cx`
is the complex `Z` relative to `B`, with presentation `P.cx.pres` and attached cells
`P.cx.pres.cellOf a = ⟨k, z_a⟩`; `P.sub` is `A`; and `P.Mem z` says that `z` lies in `Z_A`, which
contains the old cells. A cylinder datum `d : PairCylDatum P Y`
(`RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) has bottom `d.bot = f₀`, top
`d.top = f₁` and components `d.comp a ha = x_a` for `a ∉ A`. A partial family `V` gives some
`k`-cells of `Z` a `(k+1)`-cell of `Y` and is `none` elsewhere, and `d.IsCompatibleAt O V y hy`
(`def:family-compatible-at`) says that `V` is defined at the cell `y` outside `Z_A` and that
`V(y) : (f₀(y))^{Ṽ} ⇒ f₁(y)`, where `Ṽ` puts identity cells where `V` is undefined. The value
`value hΘ Φ d z` is `d̂(z)`, `none` where it is undefined (`RelativeCylinder/Values.lean`,
`def:pair-values`), and `IsCompatibleAtFaces hΘ Φ d z` says that `d` is compatible at `z` and its
faces (`def:pair-compatible`). The cell `cellFace _ hi ε y` is the face `s_i(y)` for `ε = σ` and
`t_i(y)` for `ε = τ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The value at a generated cell, read with a marking given by its cells: `value_generated`
(`lem:pair-values-unfold` (c)) with the marking `u⁻¹(Z_A)` replaced by a marking `S'` of `T` with
the same cells (hypothesis `hS'`). For `X[u]` outside `Z_A`, `d̂(X[u]) = v` if and only if `Φ` is
defined at `(X, S')` with a value `x`, the values of `d` are compatible with `d` at `u(e)` for every
mark `e` of `S'`, and `v = Cyl(u)(x)`. It serves where the preimage marking arises in another form,
in `value_pairMorphism` and in `PersistenceCompatible.lean`. -/
theorem value_generated_of (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T : Table} {n : Nat} (W : E.Gen T n)
    (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model) (hout : ¬ P.Mem (E.generated W u))
    (S' : T.Marking)
    (hS' : ∀ (k : Nat) (e : T.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (v : Y.val.Cell (n + 2)) :
    value hΘ Φ d (E.generated W u) = some v ↔
      ∃ (x : (relCyl O S').cx.model.val.Cell (n + 2)) (_ : Φ.val W S' = some x)
        (hV : ∀ {k : Nat} (e : T.Cells k) (he : S'.IsMark e),
          d.IsCompatibleAt O (value hΘ Φ d) (u.app _ ((tableGen E.ext T).app k e))
            (fun hm => he ((hS' k e).mpr hm))),
        v = (d.pullMor O u S' hS' (value hΘ Φ d) hV).app _ x := by
  have hSeq : S' = E.preimageMarking hΘ P W u hout := Table.Marking.ext' (subPresheaf_eq hS')
  subst hSeq
  exact value_generated hΘ Φ d W u hout v

/-- **Values under a morphism of pairs** (blueprint `lem:values-pair-morphism` (a)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a filler set on `E` for `O`, `(Z, A)` and `(Z', A')` pairs over `E` relative to models
`B` and `B'`, with attached cells `z_a` and `z'_{a'}`, `j : Z → Z'` a morphism of models such that a cell `z` of `Z`
lies in `Z_A` if and only if `j(z)` lies in `Z'_{A'}` (hypothesis `hmem`), `Y` a model of `E`, and
`d = (f₀, f₁, x)`, `d' = (f'₀, f'₁, x')` cylinder data for `(Z, A)` and `(Z', A')` in `Y` with
`f₀ = f'₀ ∘ j`, `f₁ = f'₁ ∘ j`, and such that for every index `a ∉ A` the value of `d'` at `j(z_a)`
relative to `Φ` is defined and equals `x_a` (hypothesis `hc`). Then for every `k`-cell `z` of `Z`,
the value of `d` at `z` is defined if and only if the value of `d'` at `j(z)` is, and then the two
are equal; in Lean this is one equation between optional cells. -/
theorem value_pairMorphism (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B B' : Mod E.ext} {P : ComplexPair E.ext B}
    {P' : ComplexPair E.ext B'}
    {Y : Mod E.ext} (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hmem : ∀ {k : Nat} (z : P.cx.model.val.Cell k), P.Mem z ↔ P'.Mem (j.app _ z))
    (d : PairCylDatum P Y) (d' : PairCylDatum P' Y)
    (hb : (modelCat E.ext).comp d'.bot j = d.bot) (ht : (modelCat E.ext).comp d'.top j = d.top)
    (hc : ∀ (a : P.cx.pres.Idx) (ha : ¬ P.sub a),
      value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2) = some (d.comp a ha))
    {k : Nat} (z : P.cx.model.val.Cell k) :
    value hΘ Φ d z = value hΘ Φ d' (j.app _ z) := by
  -- Induction on the cells of `Z` over its base (lem:relative-cell-induction).
  refine E.rel_cell_induction hΘ P.cx.pres
    (fun s => value hΘ Φ d s.2 = value hΘ Φ d' (j.app _ s.2)) ?_ ?_ ?_ ⟨k, z⟩
  · -- An old cell lies in `Z_A`, so its image lies in `Z'_{A'}`, and neither has a value.
    intro _ x
    have hm := P.cx.pres.base_mem_submodelOn P.sub x
    exact Eq.trans (value_of_mem hΘ Φ _ hm) (value_of_mem hΘ Φ _ ((hmem _).mp hm)).symm
  · -- Step 1: at an attached cell `z_a`. If `a ∈ A`, then `z_a` lies in `Z_A` and `j(z_a)` in
    -- `Z'_{A'}`, and neither has a value (lem:pair-values-unfold (a)); otherwise the value of `d` is
    -- `x_a` (lem:pair-values-unfold (b)), which is the value of `d'` at `j(z_a)` by `hc`.
    intro a _
    refine Or.elim (Classical.em (P.sub a)) (fun ha => ?_) (fun ha => ?_)
    · have hm : P.Mem (P.cx.pres.cellOf a).2 := P.cx.pres.cellOf_mem_submodelOn ha
      exact Eq.trans (value_of_mem hΘ Φ _ hm) (value_of_mem hΘ Φ _ ((hmem _).mp hm)).symm
    · exact Eq.trans (value_cellOf hΘ Φ d a ha) (hc a ha).symm
  · -- Step 2: at a generated cell `X[u]`. Inside `Z_A` neither cell has a value. Outside it,
    -- `j(X[u]) = X[j ∘ u]` by the definition of generated cells, the preimage marking of `u` has the
    -- cells of `(j ∘ u)⁻¹(Z'_{A'})` (`hS`), the values at the members agree by induction, so
    -- compatibility at the marks corresponds (`hiff`) and the two pulled-back data are equal
    -- (`hpull`); `value_generated` and `value_generated_of` then give the same value.
    intro T n W u _ hval _ _
    refine Or.elim (Classical.em (P.Mem (E.generated W u))) (fun hout => ?_) (fun hout => ?_)
    · exact Eq.trans (value_of_mem hΘ Φ _ hout) (value_of_mem hΘ Φ _ ((hmem _).mp hout)).symm
    · have hout' : ¬ P'.Mem (E.generated W ((modelCat E.ext).comp j u)) :=
        fun h => hout ((hmem _).mpr h)
      have hS : ∀ (k' : Nat) (e : T.Cells k'),
          (E.preimageMarking hΘ P W u hout).cells.mem k' e ↔
            (tablePreimage ((modelCat E.ext).comp j u) (P'.cx.pres.submodelOn P'.sub)).mem k' e :=
        fun _ e => hmem (u.app _ ((tableGen E.ext T).app _ e))
      have hface : ∀ {k' : Nat} (e : T.Cells k') {i : Nat} (hi : i < k') (ε : Globe.Face),
          cellFace _ hi ε (u.app _ ((tableGen E.ext T).app k' e))
            = u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e)) := fun e i hi ε =>
        Eq.trans (cellFace_map u hi ε _).symm
          (congrArg (u.app _) ((tableGen E.ext T).naturality (Globe.face i _ hi ε) e).symm)
      have hiff : ∀ {k' : Nat} (e : T.Cells k')
          (he : (E.preimageMarking hΘ P W u hout).IsMark e),
          d.IsCompatibleAt O (value hΘ Φ d) (u.app _ ((tableGen E.ext T).app k' e)) he ↔
            d'.IsCompatibleAt O (value hΘ Φ d') (j.app _ (u.app _ ((tableGen E.ext T).app k' e)))
              (fun hm => he ((hS k' e).mpr hm)) := by
        intro k' e he
        refine PairCylDatum.isCompatibleAt_along_iff O d d' j (fun _ z => hmem z) hb ht
          (u.app _ ((tableGen E.ext T).app k' e)) he (hval _ e) (fun i hi ε _ => ?_)
        rw [hface e hi ε]
        exact hval _ _
      refine Option.ext (fun v => Iff.trans (value_generated hΘ Φ d W u hout v) (Iff.trans ?_
        (value_generated_of hΘ Φ d' W _ hout' _ hS v).symm))
      -- The pulled-back data have the bottoms `f₀ ∘ u = f'₀ ∘ (j ∘ u)` and the tops
      -- `f₁ ∘ u = f'₁ ∘ (j ∘ u)` (`hb`, `ht`), and the same middle cells by induction.
      have hbu : (modelCat E.ext).comp d.bot u
          = (modelCat E.ext).comp d'.bot ((modelCat E.ext).comp j u) :=
        congrArg (fun f => (modelCat E.ext).comp f u) hb.symm
      have htu : (modelCat E.ext).comp d.top u
          = (modelCat E.ext).comp d'.top ((modelCat E.ext).comp j u) :=
        congrArg (fun f => (modelCat E.ext).comp f u) ht.symm
      have hpull : ∀ hV hV', d.pull O u _ (fun _ _ => Iff.rfl) (value hΘ Φ d) hV
          = d'.pull O ((modelCat E.ext).comp j u) _ hS (value hΘ Φ d') hV' :=
        fun _ _ => MarkingCylDatum.ext hbu htu (fun e _ =>
          Eq.trans (congrArg (fun r => Option.getD r _) (hval _ e))
            (congrArg (fun w => Option.getD
                (value hΘ Φ d' (j.app _ (u.app _ ((tableGen E.ext T).app _ e)))) (O.identity Y w))
              (PresheafHom.congr_app hb.symm _ _)))
      constructor
      · exact fun h => Exists.elim h (fun x hx => Exists.elim hx (fun hxv hx' => Exists.elim hx'
          (fun hV hvx => ⟨x, hxv, fun e he => (hiff e he).mp (hV e he),
            Eq.trans hvx (congrArg (fun r => (relCyl O _).lift r |>.app _ x) (hpull _ _))⟩)))
      · exact fun h => Exists.elim h (fun x hx => Exists.elim hx (fun hxv hx' => Exists.elim hx'
          (fun hV hvx => ⟨x, hxv, fun e he => (hiff e he).mpr (hV e he),
            Eq.trans hvx (congrArg (fun r => (relCyl O _).lift r |>.app _ x) (hpull _ _).symm)⟩)))

/-- **Compatibility under a morphism of pairs** (blueprint `lem:values-pair-morphism` (b)). Let `Θ`
be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on its
globular extension, `Φ` a filler set on `E` for `O`, `(Z, A)` and `(Z', A')` pairs over `E` relative
to models `B` and `B'`, with attached cells `z_a` and `z'_{a'}`, `j : Z → Z'` a morphism of models such that a cell `z`
of `Z` lies in `Z_A` if and only if `j(z)` lies in `Z'_{A'}` (hypothesis `hmem`), `Y` a model of
`E`, and `d = (f₀, f₁, x)`, `d' = (f'₀, f'₁, x')` cylinder data for `(Z, A)` and `(Z', A')` in `Y`
with `f₀ = f'₀ ∘ j`, `f₁ = f'₁ ∘ j`, and such that for every index `a ∉ A` the value of `d'` at
`j(z_a)` relative to `Φ` is defined and equals `x_a` (hypothesis `hc`). Then for every `k`-cell `z`
of `Z`, the datum `d` is compatible at `z` and its faces relative to `Φ` if and only if `d'` is
compatible at `j(z)` and its faces. -/
theorem isCompatibleAtFaces_pairMorphism_iff (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    {B B' : Mod E.ext} {P : ComplexPair E.ext B}
    {P' : ComplexPair E.ext B'} {Y : Mod E.ext} (j : (modelCat E.ext).Hom P.cx.model P'.cx.model)
    (hmem : ∀ {k : Nat} (z : P.cx.model.val.Cell k), P.Mem z ↔ P'.Mem (j.app _ z))
    (d : PairCylDatum P Y) (d' : PairCylDatum P' Y)
    (hb : (modelCat E.ext).comp d'.bot j = d.bot) (ht : (modelCat E.ext).comp d'.top j = d.top)
    (hc : ∀ (a : P.cx.pres.Idx) (ha : ¬ P.sub a),
      value hΘ Φ d' (j.app _ (P.cx.pres.cellOf a).2) = some (d.comp a ha))
    {k : Nat} (z : P.cx.model.val.Cell k) :
    IsCompatibleAtFaces hΘ Φ d z ↔ IsCompatibleAtFaces hΘ Φ d' (j.app _ z) := by
  -- Step 1: `j` commutes with faces (lem:iterated-face-face).
  have hfeq : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      cellFace _ hi ε (j.app _ z) = j.app _ (cellFace _ hi ε z) :=
    fun i hi ε => (cellFace_map j hi ε z).symm
  -- Step 2: at every cell `y` of `Z` outside `Z_A`, the values of `d` are compatible with `d` at `y`
  -- if and only if those of `d'` are compatible with `d'` at `j(y)`
  -- (`cor:family-compatible-transport`, the values agreeing by `value_pairMorphism`).
  have hB : ∀ {m : Nat} (y : P.cx.model.val.Cell m) (hy : ¬ P.Mem y) (hy' : ¬ P'.Mem (j.app _ y)),
      d.IsCompatibleAt O (value hΘ Φ d) y hy ↔ d'.IsCompatibleAt O (value hΘ Φ d') _ hy' :=
    fun y hy _ => PairCylDatum.isCompatibleAt_along_iff O d d' j (fun _ z => hmem z) hb ht y hy
      (value_pairMorphism hΘ Φ j hmem d d' hb ht hc y)
      (fun _ _ _ _ => value_pairMorphism hΘ Φ j hmem d d' hb ht hc _)
  -- Step 3: apply Step 2 at `z` and at each proper face of `z`, whose image is the corresponding face
  -- of `j(z)`.
  constructor
  · intro h
    refine ⟨fun hz => (hB z (fun hm => hz ((hmem z).mp hm)) hz).mp (h.1 _), fun i hi ε hy => ?_⟩
    have hy₁ : ¬ P'.Mem (j.app _ (cellFace _ hi ε z)) :=
      fun hm => hy (Eq.mpr (congrArg (fun w => P'.Mem w) (hfeq i hi ε)) hm)
    have hy₂ : ¬ P.Mem (cellFace _ hi ε z) := fun hm => hy₁ ((hmem _).mp hm)
    exact d'.isCompatibleAt_of_eq O _ (hfeq i hi ε) hy hy₁ ((hB _ hy₂ hy₁).mp (h.2 i hi ε hy₂))
  · intro h
    refine ⟨fun hz => (hB z hz (fun hm => hz ((hmem z).mpr hm))).mpr (h.1 _), fun i hi ε hy => ?_⟩
    have hy₁ : ¬ P'.Mem (j.app _ (cellFace _ hi ε z)) := fun hm => hy ((hmem _).mpr hm)
    have hy₂ : ¬ P'.Mem (cellFace _ hi ε (j.app _ z)) :=
      fun hm => hy₁ (Eq.mp (congrArg (fun w => P'.Mem w) (hfeq i hi ε)) hm)
    exact (hB _ hy hy₁).mpr
      (d'.isCompatibleAt_of_eq O _ (hfeq i hi ε).symm hy₁ hy₂ (h.2 i hi ε hy₂))

end HomotopyHypothesis.Globular.FillerSet
