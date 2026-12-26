import HomotopyHypothesis.RelativeCylinder.PersistenceConjugates

/-!
# Values and compatibility of the restriction along a matching

Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O`
and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for `O`
and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(Z, A)` be a pair of
complexes over `E` with attached cells `z_a`, `(Z', A')` a pair of complexes over `E'` with attached
cells `z'_{a'}`, and `η : Z → σ^*Z'` a morphism of models of `E`. For a matching `(e, η)` of
`(Z, A)` with `(Z', A')` and a cylinder datum `d'` for `(Z', A')`, this file proves part (a) of
`lem:persist-values`, a value of `η^*d'` relative to `Φ` at `z` is the value of `d'` relative to
`Φ'` at `η(z)` (`value_restrictAlong`); part (b), if `η^*d'` is compatible relative to `Φ`, then
`d'` is compatible relative to `Φ'` (`isCompatible_of_restrictAlong`); and its converse when `Φ` is
consistent and defined at the faces of `(Z, A)` (`isCompatible_restrictAlong`,
`lem:persist-values-converse`).

Step 3 of the proof of part (a), the compatibility of `d'` at the cells `η(u(e₀))`, is
`isCompatibleAt_of_matching` (PersistenceConjugates.lean), and Step 4 identifies
`σ^*Cyl(u') ∘ ζ̄^σ_{S'}` with `Cyl(u)` through the uniqueness of lifts out of a relative cylinder,
with `MarkingCylDatum.Carries.restrict` carrying the datum through the restriction along `σ`.

The proof of `lem:persist-values-converse` is by induction on the rank of the attached cells rather
than on their step, and it uses no sub-pairs: for an index `a ∉ A`, compatibility at every subterm
outside `Z_A` of a proper face of `z_a` is proved by induction on cells
(`lem:presented-cell-induction`), with the induction hypothesis at attached subterms
(`lem:subterm-rank`, `lem:relative-rank-faces`) and, at a generated subterm `X[u]`,
`lem:values-generated-compatible`, since `Φ` is defined at `(X, u^{-1}Z_A)` by the hypothesis on the
faces; at `z_a` itself it applies `lem:matching-conjugates` (b). The notation is that of
PersistenceMatching.lean. -/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-- Transport along an equation `s = t` of pairs of a dimension and a cell commutes with reading
cells in `τ^*Y` and back: a `(k+1)`-cell of `Y` transported along `s = t` is the cell read in
`τ^*Y`, transported there, and read back in `Y`. -/
theorem cast_cellOfRestrict {E₀ E₁ : GlobularExtension} (τ : GlobularFunctor E₀ E₁) {Z' Y : Mod E₁}
    {s t : Σ k : Nat, Z'.val.Cell k} (h : s = t) (x : Y.val.Cell (s.1 + 1)) :
    cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k => Y.val.Cell (r.1 + 1)) h) x
      = Presheaf.cellOfRestrict τ Y.val
          (cast (congrArg (fun r : Σ k : Nat, Z'.val.Cell k => (restrictModel τ Y).val.Cell (r.1 + 1)) h)
            (Presheaf.cellToRestrict τ Y.val x)) := by
  subst h
  exact (Presheaf.cellOfRestrict_cellToRestrict τ Y.val x).symm

/-- Restriction along a morphism of globular extensions preserves carrying. Let `τ : E₀ → E₁` be a
morphism of globular extensions, `O₀` and `O₁` composition operations on `E₀` and on `E₁` with
`τ_♯O₀ = O₁`, `S` a marking of a table `T`, `d` and `d'` cylinder data for `S` in models `Y` and
`Y'` of `E₁`, and `g : Y → Y'` a morphism of models that carries `d` to `d'`. Then `τ^*g` carries
the restriction `τ^*d` to `τ^*d'` (`def:marking-datum-restriction`). It follows from
`lem:cell-to-restrict-map` (1) and is used in Step 4 of the proof of `lem:persist-values` (a). -/
theorem _root_.HomotopyHypothesis.Model.MarkingCylDatum.Carries.restrict {E₀ E₁ : GlobularExtension}
    (τ : GlobularFunctor E₀ E₁) {O₀ : CompositionOps E₀} {O₁ : CompositionOps E₁}
    (hO : O₀.image τ = O₁) {T : Table} {S : T.Marking} {Y Y' : Mod E₁}
    {d : MarkingCylDatum O₁ S Y} {d' : MarkingCylDatum O₁ S Y'} {g : (modelCat E₁).Hom Y Y'}
    (h : d.Carries d' g) : (d.restrict τ hO).Carries (d'.restrict τ hO) (restrictModelHom τ g) :=
  ⟨congrArg (fun f => (modelCat E₀).comp (restrictModelHom τ f) (repCompare τ T)) h.1,
    congrArg (fun f => (modelCat E₀).comp (restrictModelHom τ f) (repCompare τ T)) h.2.1,
    fun v hv => Eq.trans (Presheaf.cellToRestrict_map τ g _)
      (congrArg (Presheaf.cellToRestrict τ Y'.val) (h.2.2 v hv))⟩

/-- **Values along a matching**, part (a) (blueprint `lem:persist-values`). Let `Θ` be a globular
completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'` composition
operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for `O` and `Φ'` a filler
set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(e, η)` be a matching of `(Z, A)` with
`(Z', A')` along `η : Z → σ^*Z'`, `Y` a model of `E'`, `d'` a cylinder datum for `(Z', A')` in `Y`
and `η^*d'` its restriction along the matching. Let `z` be a `k`-cell of `Z` and `v` a `(k+1)`-cell
of `σ^*Y`. If the value of `η^*d'` relative to `Φ` at `z` is defined and equals `v`, then the value
of `d'` relative to `Φ'` at `η(z)`, read in `Z'`, is defined and equals `v` read in `Y`. -/
theorem value_restrictAlong (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y) {k : Nat}
    {z : P.cx.model.val.Cell k} {v : (restrictModel σ.map Y).val.Cell (k + 1)}
    (h : value hΘ Φ (d'.restrictAlong M) z = some v) :
    value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ z))
      = some (Presheaf.cellOfRestrict σ.map _ v) := by
  -- Induction on cells (`lem:presented-cell-induction`) for the property `ValueCarried`. In both
  -- cases a cell in `Z_A` has no value (`lem:pair-values-unfold` (a)).
  subst hO
  suffices hc : ValueCarried hΘ Φ Φ' M d' z from hc v h
  refine E.cell_induction hΘ P.cx (fun s => ValueCarried hΘ Φ Φ' M d' s.2) (fun a _ t ht => ?_)
    (fun T n W u hmem _ _ t ht => ?_) ⟨k, z⟩
  -- Attached cells: for `a ∉ A`, the value at `z_a` is the component `x'_{e(a)}`, which is the value
  -- of `d'` at `z'_{e(a)} = η(z_a)` (`lem:pair-values-unfold` (b) on both sides).
  · by_cases ha : P.sub a
    · exact absurd (Eq.trans (value_of_mem hΘ Φ _ (P.cx.pres.cellOf_mem_submodelOn ha)).symm ht)
        (fun h' => Option.some_ne_none t h'.symm)
    · have ht' : t = (d'.restrictAlong M).comp a ha :=
        (Option.some.inj (Eq.trans (value_cellOf hΘ Φ _ a ha).symm ht)).symm
      subst ht'
      refine Eq.trans (value_eq_of_sigma_eq hΘ Φ' d' (M.cellOf_idx a)
        (value_cellOf hΘ Φ' d' (M.idx a) (fun h' => ha ((M.sub_iff a).mpr h')))) (congrArg some ?_)
      exact cast_cellOfRestrict σ.map (M.cellOf_idx a) _
  -- Generated cells `W[u]` outside `Z_A`, with `S' = u^{-1}Z_A` and `u'` the factorization of `η ∘ u`
  -- through `ζ^σ_T` (`lem:pair-values-unfold` (c)). Step 1 of the blueprint proof:
  -- `η(W[u]) = γ(W)[u']` (`lem:hom-output`, through `PresentedExt.Hom.cellOfRestrict_generated`)
  -- and `u'^{-1}Z'_{A'} = S'`.
  · by_cases hout : P.Mem (E.generated W u)
    · exact absurd (Eq.trans (value_of_mem hΘ Φ _ hout).symm ht)
        (fun h' => Option.some_ne_none t h'.symm)
    refine Exists.elim ((value_generated hΘ Φ (d'.restrictAlong M) W u hout t).mp ht) (fun x hx => ?_)
    refine Exists.elim hx (fun hxv hx' => Exists.elim hx' (fun hV hvx => ?_))
    have hgen := σ.cellOfRestrict_generated η W u
    have hout' : ¬ P'.Mem (E'.generated (σ.gen W)
        ((isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u))) :=
      fun hm => hout ((mem_iff_of_matching hΘ σ M _).mpr
        (Eq.subst (motive := fun r => P'.Mem r) hgen.symm hm))
    have hSeq := preimageMarking_matching hΘ M W u hout hout'
    have hS' : ∀ (k : Nat) (e : T.Cells k), (E.preimageMarking hΘ P W u hout).cells.mem k e ↔
        (tablePreimage ((isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u))
          (P'.cx.pres.submodelOn P'.sub)).mem k e := fun k e =>
      Eq.subst (motive := fun S₀ : T.Marking =>
        (E.preimageMarking hΘ P W u hout).cells.mem k e ↔ S₀.cells.mem k e) hSeq.symm Iff.rfl
    have h1e : ∀ (k : Nat) (e : T.Cells k),
        ((isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u)).app _
          ((tableGen E'.ext T).app k e) = (matchingMap η).app k (u.app _ ((tableGen E.ext T).app k e)) :=
      fun k e => lift_repCompare_tableGen σ.map T P'.cx.model ((modelCat E.ext).comp η u) e
    have hface : ∀ {k' : Nat} (e : T.Cells k') {i : Nat} (hi : i < k') (ε : Globe.Face),
        cellFace P.cx.model.val hi ε (u.app _ ((tableGen E.ext T).app k' e))
          = u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e)) := fun e i hi ε =>
      Eq.trans (cellFace_map u hi ε _).symm
        (congrArg (u.app _) ((tableGen E.ext T).naturality (Globe.face i _ hi ε) e).symm)
    -- Step 3: `d'` is compatible at `u'(e₀) = η(u(e₀))` for every mark `e₀` of `S'`
    -- (`isCompatibleAt_of_matching`, with the induction hypothesis at the members `u(e₀)`).
    have hV' : ∀ {k' : Nat} (e : T.Cells k') (he : (E.preimageMarking hΘ P W u hout).IsMark e),
        d'.IsCompatibleAt (O.image σ.map) (value hΘ Φ' d')
          (((isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u)).app _
            ((tableGen E'.ext T).app k' e)) (fun hm => he ((hS' k' e).mpr hm)) := by
      intro k' e he
      have hy' : ¬ P'.Mem ((matchingMap η).app k' (u.app _ ((tableGen E.ext T).app k' e))) :=
        fun hm => he ((mem_iff_of_matching hΘ σ M _).mpr hm)
      refine PairCylDatum.isCompatibleAt_of_eq _ d' _ (h1e k' e) _ hy' ?_
      refine isCompatibleAt_of_matching hΘ M d' (k' + 1) (Nat.lt_succ_self k') _ he hy' (hV e he)
        (hmem k' e) (fun i hi ε => ?_)
      exact Eq.subst (motive := fun r => ∀ hw : ¬ P.Mem r,
          (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) r hw ∧
            ValueCarried hΘ Φ Φ' M d' r) (hface e hi ε).symm (fun hw => ⟨hV _ hw, hmem _ _⟩)
    -- Step 4: the datum pulled back along `u'`, restricted along `σ`, is the datum pulled back along
    -- `u`; so `σ^*Cyl(u') ∘ ζ̄^σ_{S'}` carries the datum of `J_{S'}` to it, and equals `Cyl(u)` by the
    -- uniqueness in `lem:marking-relative-cylinder` (`relCylCompare_carries`,
    -- `MarkingCylDatum.Carries.restrict`).
    have hpull : (d'.pull (O.image σ.map) _ _ hS' (value hΘ Φ' d') @hV').restrict σ.map rfl
        = (d'.restrictAlong M).pull O u _ (fun _ _ => Iff.rfl) (value hΘ Φ (d'.restrictAlong M)) @hV := by
      have hb := (isFreeModel_repCompare σ.map T).lift_unit P'.cx.model ((modelCat E.ext).comp η u)
      refine MarkingCylDatum.ext (congrArg ((modelCat E.ext).comp (restrictModelHom σ.map d'.bot)) hb)
        (congrArg ((modelCat E.ext).comp (restrictModelHom σ.map d'.top)) hb) (fun e he => ?_)
      refine Exists.elim (hV e he) (fun w hw => ?_)
      have hw' := Eq.trans (congrArg (value hΘ Φ' d') (h1e _ e)) (hmem _ e w hw.1)
      show Presheaf.cellToRestrict σ.map Y.val (Option.getD (value hΘ Φ' d' _) _)
        = Option.getD (value hΘ Φ (d'.restrictAlong M) _) _
      have hw1 : value hΘ Φ (d'.restrictAlong M) (u.app _ ((tableGen E.ext T).app _ e)) = some w := hw.1
      rw [hw', hw1]
      exact Presheaf.cellToRestrict_cellOfRestrict σ.map Y.val w
    have hK : (modelCat E.ext).comp
          (restrictModelHom σ.map (d'.pullMor (O.image σ.map) _ _ hS' (value hΘ Φ' d') @hV'))
          (relCylCompare O σ.map rfl (E.preimageMarking hΘ P W u hout))
        = (d'.restrictAlong M).pullMor O u _ (fun _ _ => Iff.rfl) (value hΘ Φ (d'.restrictAlong M)) @hV := by
      refine (relCyl O _).lift_unique _ _ ?_
      rw [← hpull]
      exact MarkingCylDatum.Carries.comp (relCylCompare_carries O σ.map rfl _)
        (MarkingCylDatum.Carries.restrict σ.map rfl ((relCyl (O.image σ.map) _).lift_carries _))
    -- Conclusion, with Step 2 of the blueprint proof: `Φ'(γ(W), S') = ζ̄^σ_{S'}(Φ(W, S'))` because
    -- `Φ'` extends `Φ`, so the value of `d'` at `γ(W)[u']` is `Cyl(u')(ζ̄^σ_{S'}(Φ(W, S')))`, which
    -- is `t` read in `Y` by Step 4.
    show value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ (E.generated W u))) = _
    rw [hgen]
    refine (value_generated_of hΘ Φ' d' (σ.gen W) _ hout' _ hS' _).mpr
      ⟨_, hext W _ x hxv, @hV', ?_⟩
    rw [hvx, ← hK]
    exact (Presheaf.cellOfRestrict_map σ.map _ _).symm

/-- Compatibility at a cell and its faces passes along a matching. Let `Θ` be a globular completion,
`(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` composition operations on `E`,
`Φ` a filler set on `E` for `O` and `Φ'` a filler set on `E'` for `σ_♯O` that extends `Φ` along
`(σ, γ)`. Let `(e, η)` be a matching of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`, `Y` a model
of `E'`, `d'` a cylinder datum for `(Z', A')` in `Y` and `y` a cell of `Z`. If `η^*d'` is compatible
relative to `Φ` at `y` and its faces, then `d'` is compatible relative to `Φ'` at `η(y)` and its
faces. It is the step of the proof of `lem:persist-values` (b) at one attached cell. -/
theorem isCompatibleAtFaces_of_matching (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {Φ : FillerSet E O} {Φ' : FillerSet E' (O.image σ.map)} (hext : Extends σ rfl Φ Φ')
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y) {k : Nat}
    (y : P.cx.model.val.Cell k) (hc : IsCompatibleAtFaces hΘ Φ (d'.restrictAlong M) y) :
    IsCompatibleAtFaces hΘ Φ' d' ((matchingMap η).app k y) := by
  have hcar : ∀ {i : Nat} (w : P.cx.model.val.Cell i), ValueCarried hΘ Φ Φ' M d' w :=
    fun _ _ ht => value_restrictAlong hΘ σ rfl hext M d' ht
  have key : ∀ {i : Nat} (w : P.cx.model.val.Cell i) (hw : ¬ P.Mem w)
      (hw' : ¬ P'.Mem ((matchingMap η).app i w)),
      (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) w hw →
      (∀ (i' : Nat) (hi' : i' < i) (ε' : Globe.Face) (hu : ¬ P.Mem (cellFace P.cx.model.val hi' ε' w)),
        (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) _ hu) →
      d'.IsCompatibleAt (O.image σ.map) (value hΘ Φ' d') ((matchingMap η).app i w) hw' :=
    fun w hw hw' hcw hfw => isCompatibleAt_of_matching hΘ M d' _ (Nat.lt_succ_self _) w hw hw' hcw
      (hcar w) (fun i' hi' ε' hu => ⟨hfw i' hi' ε' hu, hcar _⟩)
  refine ⟨fun hz' => key y _ hz' (hc.1 (fun hm => hz' ((mem_iff_of_matching hΘ σ M y).mp hm)))
    (fun i hi ε hu => hc.2 i hi ε hu), fun i hi ε hy' => ?_⟩
  -- At a proper face of `η(y)`: it is the image of the corresponding face of `y`, which lies outside
  -- `Z_A` by `lem:matching-subcomplexes`.
  have hfe := matching_cellFace η hi ε y
  have hy : ¬ P.Mem (cellFace P.cx.model.val hi ε y) := fun hm =>
    hy' (Eq.subst (motive := fun r => P'.Mem r) hfe ((mem_iff_of_matching hΘ σ M _).mp hm))
  have hyi : ¬ P'.Mem ((matchingMap η).app i (cellFace P.cx.model.val hi ε y)) := fun hm =>
    hy ((mem_iff_of_matching hΘ σ M _).mpr hm)
  refine PairCylDatum.isCompatibleAt_of_eq _ d' _ hfe.symm hy' hyi (key _ hy hyi (hc.2 i hi ε hy)
    (fun i' hi' ε' => ?_))
  exact Eq.subst (motive := fun r => ∀ hu : ¬ P.Mem r,
      (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) r hu)
    (cellFace_cellFace P.cx.model.val hi' hi ε' ε y).symm (hc.2 i' (Nat.lt_trans hi' hi) ε')

/-- **Values along a matching**, part (b) (blueprint `lem:persist-values`). Let `Θ` be a globular
completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'` composition
operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for `O` and `Φ'` a filler
set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(e, η)` be a matching of `(Z, A)` with
`(Z', A')` along `η : Z → σ^*Z'`, `Y` a model of `E'` and `d'` a cylinder datum for `(Z', A')` in
`Y`. If the restriction `η^*d'` is compatible relative to `Φ`, then `d'` is compatible relative to
`Φ'`. -/
theorem isCompatible_of_restrictAlong (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y)
    (h : IsCompatible hΘ Φ (d'.restrictAlong M)) : IsCompatible hΘ Φ' d' := by
  -- An index `a' ∉ A'` is `e(a)` with `a ∉ A`, and `z'_{e(a)} = η(z_a)`; apply
  -- `isCompatibleAtFaces_of_matching` at `z_a`.
  subst hO
  intro a' ha'
  refine Exists.elim (M.bijective.2 a') (fun a hidx => ?_)
  subst hidx
  have hna : ¬ P.sub a := fun h' => ha' ((M.sub_iff a).mp h')
  exact isCompatibleAtFaces_of_sigma_eq hΘ Φ' d' (M.cellOf_idx a)
    (isCompatibleAtFaces_of_matching hΘ σ hext M d' _ (h a hna))

/-- **Compatibility of the restriction** (blueprint `lem:persist-values-converse`). Let `Θ` be a
globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'`
composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a consistent filler set on `E` for
`O`, and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. Let `(Z, A)` be a pair
of complexes over `E` such that `Φ` is defined at the faces of `(Z, A)`, `(Z', A')` a pair of
complexes over `E'`, `(e, η)` a matching of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'`, `Y` a
model of `E'` and `d'` a cylinder datum for `(Z', A')` in `Y`. If `d'` is compatible relative to
`Φ'`, then its restriction `η^*d'` along the matching is compatible relative to `Φ`.

As the blueprint proof records, the induction is on the rank of the attached cells, and the
compatibility at the faces of `z_a` is proved directly, without sub-pairs. -/
theorem isCompatible_restrictAlong (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) (hP : DefinedAtFaces hΘ Φ P) {Y : Mod E'.ext}
    (d' : PairCylDatum P' Y) (h : IsCompatible hΘ Φ' d') : IsCompatible hΘ Φ (d'.restrictAlong M) := by
  subst hO
  have hd'a : ∀ a, ¬ P.sub a →
      IsCompatibleAtFaces hΘ Φ' d' ((matchingMap η).app _ (P.cx.pres.cellOf a).2) := fun a ha =>
    isCompatibleAtFaces_of_sigma_eq hΘ Φ' d' (M.cellOf_idx a).symm
      (h (M.idx a) (fun h' => ha ((M.sub_iff a).mpr h')))
  have hcar : ∀ {i : Nat} (w : P.cx.model.val.Cell i), ValueCarried hΘ Φ Φ' M d' w :=
    fun _ _ ht => value_restrictAlong hΘ σ rfl hext M d' ht
  -- Strong induction on the rank `ρ(z_a)` of the attached cells, in place of the blueprint's
  -- induction on the step.
  suffices hall : ∀ (N : Nat) (a : P.cx.pres.Idx), E.relRank hΘ P.cx.pres (P.cx.pres.cellOf a) < N →
      ¬ P.sub a → IsCompatibleAtFaces hΘ Φ (d'.restrictAlong M) (P.cx.pres.cellOf a).2 from
    fun a ha => hall _ a (Nat.lt_succ_self _) ha
  intro N
  induction N with
  | zero => exact fun a hN => absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    intro a hN ha
    -- Step 1, the faces: `η^*d'` is compatible at every subterm `x` outside `Z_A` of a proper face of
    -- `z_a`, and at the faces of `x`, by induction on `x` (`lem:presented-cell-induction`). An
    -- attached subterm `z_b` has smaller rank than `z_a` (`lem:subterm-rank`,
    -- `lem:relative-rank-faces`), and the induction on the rank applies. At a generated subterm `W[u]`, `Φ` is defined at
    -- `(W, u^{-1}Z_A)` because it is defined at the faces of `(Z, A)`, the induction hypothesis
    -- holds at the members, and `lem:values-generated-compatible` applies.
    have hclaim : ∀ (i : Nat) (hi : i < (P.cx.pres.cellOf a).1) (ε : Globe.Face)
        (x : Σ k : Nat, P.cx.model.val.Cell k),
        E.IsSubterm x ⟨i, cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2⟩ → ¬ P.Mem x.2 →
          IsCompatibleAtFaces hΘ Φ (d'.restrictAlong M) x.2 := by
      intro i hi ε x
      refine E.cell_induction hΘ P.cx (fun x => E.IsSubterm x ⟨i, cellFace P.cx.model.val hi ε
          (P.cx.pres.cellOf a).2⟩ → ¬ P.Mem x.2 → IsCompatibleAtFaces hΘ Φ (d'.restrictAlong M) x.2)
        (fun b _ hsub hout => ?_) (fun T n W u hmem _ _ hsub hout => ?_) x
      · refine ih b ?_ (fun hb => hout (P.cx.pres.cellOf_mem_submodelOn hb))
        exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (E.rank_le_of_isSubterm hΘ P.cx hsub)
          (E.relRank_cellFace_lt hΘ P.cx.pres _ (fun h => Exists.elim h (fun x _ => Empty.elim x))
            hi ε)) (Nat.le_of_lt_succ hN)
      · exact isCompatibleAtFaces_generated hΘ Φ hΦ (d'.restrictAlong M) W u hout
          (hP a ha i hi ε W u hsub hout)
          (fun e he => hmem _ e (PresentedExt.IsSubterm.member W u hsub e) he)
    have hfaces : ∀ (i : Nat) (hi : i < (P.cx.pres.cellOf a).1) (ε : Globe.Face)
        (hw : ¬ P.Mem (cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2)),
        IsCompatibleAtFaces hΘ Φ (d'.restrictAlong M) (cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2) :=
      fun i hi ε hw => hclaim i hi ε _ (PresentedExt.IsSubterm.refl _) hw
    refine ⟨fun hz => ?_, fun i hi ε hw => (hfaces i hi ε hw).1 hw⟩
    -- Step 2, the cell `z_a`: part (b) of `lem:matching-conjugates` at `z_a`, from the compatibility
    -- of `d'` at `z'_{e(a)} = η(z_a)` and its faces, with the values carried by part (a).
    have hz' : ¬ P'.Mem ((matchingMap η).app _ (P.cx.pres.cellOf a).2) :=
      fun hm => hz ((mem_iff_of_matching hΘ σ M _).mpr hm)
    refine (isCompatibleAt_restrictAlong_iff hΘ M d' _ hz hz' (fun i hi ε hu => ?_)
      (fun i hi ε _ hu' => ?_)
      ⟨_, value_cellOf hΘ Φ _ a ha, hcar _ _ (value_cellOf hΘ Φ _ a ha)⟩).mpr ((hd'a a ha).1 hz')
    · exact Exists.elim ((hfaces i hi ε hu).1 hu) (fun t ht => ⟨t, ht.1, hcar _ t ht.1⟩)
    · have hfe := matching_cellFace η hi ε (P.cx.pres.cellOf a).2
      have hu'' : ¬ P'.Mem (cellFace P'.cx.model.val hi ε ((matchingMap η).app _ (P.cx.pres.cellOf a).2)) :=
        fun hm => hu' (Eq.subst (motive := fun r => P'.Mem r) hfe.symm hm)
      exact PairCylDatum.isCompatibleAt_of_eq _ d' _ hfe hu' hu'' ((hd'a a ha).2 i hi ε hu'')

end Globular.FillerSet

end HomotopyHypothesis
