import HomotopyHypothesis.RelativeCylinder.ValuesPullbackSteps

/-!
# Values along a pulled-back datum

This file proves `lem:values-pullback` and `lem:values-compose` (section `sec:relcylinders-values`).
Let `Φ` be a filler set for composition operations `O` on a presented extension `E` over a globular
completion `Θ`, `d` a cylinder datum for a pair `(Z, A)` relative to a model `B` in a model `Y`,
`u : D^{T'} → Z` a morphism of models with `S' = u⁻¹(Z_A)` such that `d` is compatible at `u(e)`
and its faces for every mark `e` of `S'`, and `δ_{J_{S'}}` the datum of `J_{T',S'}` for the pair of
complexes `(D^{T'}, indices(S'))`. The results are `value_app_eq_cylMor`
(`d̂(u(y)) = Cyl(u)(μ^{S'}_y)`) and `isCompatibleAtFaces_app` (compatibility of `δ_{J_{S'}}` at `y`
gives that of `d` at `u(y)`), the parts of `lem:values-pullback`, and `tablePreimage_comp_iff`
(`w'⁻¹⟨⟨S'⟩⟩ = (u ∘ w')⁻¹(Z_A)`) and `cylMor_comp` (`Cyl(u ∘ w') = Cyl(u) ∘ Cyl(w')`), the parts
of `lem:values-compose`.

The proof of `lem:values-pullback` (a) is the blueprint proof, an induction on the cells of the
representable complex of `T'`. It does not use `lem:values-natural`: at a generated cell `X'[w']`,
`pullMor_comp_of` shows directly that `Cyl(u)` carries the datum pulled back along `w'` from
`δ_{J_{S'}}` to the one pulled back along `u ∘ w'` from `d`, and concludes by the uniqueness of
lifts (`lem:marking-relative-cylinder` (2)); only `lem:family-compatible-natural`
(`isCompatibleAt_map_of`) enters, inside `isCompatibleAt_app_of`. The induction proves part (a)
alone; the compatibility of `d` at the cells `u(w'(e'))` is recovered in the inductive step from
`isCompatibleAt_app_of` and the induction hypothesis. The lemmas `mem_iff_app_of`,
`isCompatibleAt_app_of` and `pullMor_comp_of`, the steps of these proofs, are in
`ValuesPullbackSteps.lean`.

## Background

A pair `(Z, A)` relative to `B` (`ComplexPair E.ext B`) is a complex `P.cx` relative to `B` with a
closed set `P.sub` of indices; `P.Mem z` means `z ∈ Z_A`. A filler set (`FillerSet`) assigns to
some marked generators `(X, S)` a cell of the chosen relative cylinder `J_{T,S}` (`relCyl O S`).
The marks of `S'` (`S'.IsMark e`) are the cells of `[T']` outside `S'`; a cell `e` of `[T']` is read
in `D^{T'}` as `(tableGen E.ext T').app k e`. The preimage `w⁻¹V` (`tablePreimage w V`,
`def:table-preimage`) consists of the cells `e` of `[T]` with `w(e) ∈ V`, and `⟨⟨V⟩⟩`
(`tableSubmodel`, `def:table-generated-submodel`) is the subcomplex of `(D^T, indices(V))`
(`tableSubmodelPair`); an equation `S' = u⁻¹(Z_A)` is passed cellwise. A partial family `V` (`none`
where undefined) is compatible with `d` at `y ∉ Z_A` (`PairCylDatum.IsCompatibleAt`,
`def:family-compatible-at`) if `V(y)` is defined and runs from the conjugate of `f₀(y)` along `y`
by `V` extended by identity cells to `f₁(y)`. The values `d̂` (`value`, `def:pair-values`) are such
a family; `IsCompatibleAtFaces` (`def:pair-compatible` (1)) asks that `d̂` be compatible with `d` at
`z` and at its proper faces outside `Z_A`. `PairCylDatum.pullMor` lifts out of `J_{T',S'}` the
datum `(f₀ ∘ u, f₁ ∘ u, e ↦ V(u(e)))` pulled back along `u` (`def:datum-pullback`); `Cyl(u)`
(`cylMor`, `def:pair-compatible` (3)) is that lift for `V = d̂`. The datum `δ_{J_S}`
(`(relCyl O S).pairDatum`, `def:canonical-cells`) is `(β, θ, μ)` read for `(D^T, indices(S))`; its
values are the canonical cells `μ^S_ψ` (`canonicalCell`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Values along a pulled-back datum**, part (a) (blueprint `lem:values-pullback` (a)). Let `Φ` be
a filler set for composition operations `O` on a presented extension `E` over a globular
completion `Θ`, `d` a cylinder datum for a pair `(Z, A)` in a model `Y`, `u : D^{T'} → Z` a
morphism of models and `S'` a marking of `T'` with `S' = u⁻¹(Z_A)` (`hS'`), and let `d` be
compatible relative to `Φ` at `u(e)` and its faces for every mark `e` of `S'` (`hc`). If `y` is a
`k`-cell of `D^{T'}` whose canonical cell `μ^{S'}_y` is defined and equals `m` (`hm`), then
`d̂(u(y))` is defined and equals `Cyl(u)(m)`. -/
theorem value_app_eq_cylMor (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e)))
    {k : Nat} (y : (tableRep E.ext T').val.Cell k) {m : (relCyl O S').cx.model.val.Cell (k + 1)}
    (hm : canonicalCell hΘ Φ S' y = some m) :
    value hΘ Φ d (u.app _ y) = some ((cylMor hΘ Φ d u S' hS' hc).app _ m) := by
  -- Induction on the rank of `y` (`lem:presented-cell-induction`).
  refine (E.cell_induction hΘ (tableRepComplex E.ext T')
    (fun s => ∀ m, canonicalCell hΘ Φ S' s.2 = some m →
      value hΘ Φ d (u.app _ s.2) = some ((cylMor hΘ Φ d u S' hS' hc).app _ m)) ?_ ?_ ⟨k, y⟩) m hm
  · -- An attached cell is the generating cell of some `e` in `[T']`; `e ∈ S'` has no canonical cell,
    -- and for a mark `e` the canonical cell is `μ_e` (`lem:canonical-cell-output` (a)), carried by
    -- `Cyl(u)` to the middle cell `d̂(u(e))` of the pulled-back datum, defined by `hc`.
    intro a _
    have hgen : ∀ {i : Nat} (e : T'.Cells i) (m : (relCyl O S').cx.model.val.Cell (i + 1)),
        canonicalCell hΘ Φ S' ((tableGen E.ext T').app i e) = some m →
          value hΘ Φ d (u.app _ ((tableGen E.ext T').app i e))
            = some ((cylMor hΘ Φ d u S' hS' hc).app _ m) := by
      intro i e m hm
      refine Classical.byCases (p := S'.cells.mem i e) (fun he => ?_) (fun he => ?_)
      · have hn := value_of_mem hΘ Φ (relCyl O S').pairDatum
          (mem_tableSubmodel_of_mem E.ext T' S'.cells e he)
        exact absurd (Eq.trans hn.symm hm) (fun h => Option.some_ne_none m h.symm)
      · have hmm : (relCyl O S').datum.mid e he = m :=
          Option.some.inj (Eq.trans (canonicalCell_tableGen hΘ Φ S' e he).symm hm)
        subst hmm
        refine Exists.elim ((hc e he).1 (fun h => he ((hS' i e).mpr h))) (fun v hv => ?_)
        have hcar := (relCyl O S').lift_carries
          (d.pull O u S' hS' (value hΘ Φ d) (fun e he => (hc e he).1 _))
        refine Eq.trans hv.1 (congrArg some ?_)
        exact (Eq.trans (hcar.2.2 e he) (congrArg (fun t => Option.getD t _) hv.1)).symm
    have key : ∀ c : Σ i : Nat, (tableRep E.ext T').val.Cell i,
        c = ⟨(tableRepCell E.ext T' a).1, (tableGen E.ext T').app _ (tableRepCell E.ext T' a).2⟩ →
          ∀ m, canonicalCell hΘ Φ S' c.2 = some m →
            value hΘ Φ d (u.app _ c.2) = some ((cylMor hΘ Φ d u S' hS' hc).app _ m) := by
      intro c hc'
      subst hc'
      exact hgen _
    exact key _ ((tableRepCell_spec E.ext T').2.2 a).1
  · -- A generated cell `y = X'[w']` (generator `W'`): `u(y) ∉ Z_A`, `m = Cyl(w')(Φ(X', S''))` for
    -- `S'' = w'⁻¹⟨⟨S'⟩⟩ = (u ∘ w')⁻¹(Z_A)` (`lem:pair-values-unfold` (c),
    -- `thm:membership-preimage` (b)).
    intro T'' n W' w' hmem _ _ m hm
    have hcan : value hΘ Φ (relCyl O S').pairDatum (E.generated W' w') = some m := hm
    have hout' : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem (E.generated W' w') := fun hin =>
      Option.some_ne_none m (Eq.trans hcan.symm (value_of_mem hΘ Φ (relCyl O S').pairDatum hin))
    have hout : ¬ P.Mem (E.generated W' ((modelCat E.ext).comp u w')) :=
      fun h => hout' ((mem_iff_app_of hΘ u S' hS' _).mpr h)
    refine Exists.elim ((value_generated hΘ Φ (relCyl O S').pairDatum W' w' hout' m).mp hcan)
      (fun x hx => ?_)
    refine Exists.elim hx (fun hxW hx' => Exists.elim hx' (fun hV' hmx => ?_))
    have hiff : ∀ (i : Nat) (e : T''.Cells i),
        (E.preimageMarking hΘ (tableSubmodelPair E.ext T' S'.cells) W' w' hout').cells.mem i e ↔
          (tablePreimage ((modelCat E.ext).comp u w') (P.cx.pres.submodelOn P.sub)).mem i e :=
      fun i e => by
        have hQ : S'.cells = tablePreimage u (P.cx.pres.submodelOn P.sub) := subPresheaf_eq hS'
        show (tablePreimage w' (tableSubmodel E.ext T' S'.cells)).mem i e ↔ _
        rw [hQ]
        exact (E.tablePreimage_comp hΘ P u w' i e).symm
    have hface : ∀ {k' : Nat} (e : T''.Cells k') {i : Nat} (hi : i < k') (ε : Globe.Face),
        cellFace (tableRep E.ext T').val hi ε (w'.app _ ((tableGen E.ext T'').app k' e))
          = w'.app _ ((tableGen E.ext T'').app i (gsFace T''.cellSet hi ε e)) := fun e i hi ε =>
      Eq.trans (cellFace_map w' hi ε _).symm
        (congrArg (w'.app _) ((tableGen E.ext T'').naturality (Globe.face i _ hi ε) e).symm)
    -- `d` is compatible at `u(w'(e'))`, `e'` a mark of `S''`: Step 1 at `w'(e')`, with the
    -- induction hypothesis at `w'(e')` and at its faces `w'(e'')`, `e''` a face of `e'`.
    have hV₂ : ∀ {k' : Nat} (e : T''.Cells k')
        (he : (E.preimageMarking hΘ P W' ((modelCat E.ext).comp u w') hout).IsMark e),
        d.IsCompatibleAt O (value hΘ Φ d)
          (((modelCat E.ext).comp u w').app _ ((tableGen E.ext T'').app k' e)) he := by
      intro k' e he
      have he₁ : (E.preimageMarking hΘ (tableSubmodelPair E.ext T' S'.cells) W' w' hout').IsMark e := fun h => he ((hiff k' e).mp h)
      refine isCompatibleAt_app_of hΘ Φ d u S' hS' hc (w'.app _ ((tableGen E.ext T'').app k' e)) he₁ he
        (hV' e he₁) (fun i hi ε hn => ?_)
        (hmem _ e) (fun i hi ε w hw => ?_)
      · have hn' : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem
            (w'.app _ ((tableGen E.ext T'').app i (gsFace T''.cellSet hi ε e))) :=
          fun h => hn (Eq.mpr (congrArg _ (hface e hi ε)) h)
        exact PairCylDatum.isCompatibleAt_of_eq O _ _ (hface e hi ε) hn hn' (hV' _ hn')
      · have hw' : value hΘ Φ (relCyl O S').pairDatum
            (w'.app _ ((tableGen E.ext T'').app i (gsFace T''.cellSet hi ε e))) = some w := by
          have hw₀ : value hΘ Φ (relCyl O S').pairDatum (cellFace (tableRep E.ext T').val hi ε
              (w'.app _ ((tableGen E.ext T'').app k' e))) = some w := hw
          rw [hface e hi ε] at hw₀
          exact hw₀
        rw [hface e hi ε]
        exact hmem _ _ w hw'
    -- Finally, `Cyl(u ∘ w') = Cyl(u) ∘ Cyl(w')` (`pullMor_comp_of`), and by `lem:pair-values-unfold`
    -- (c) for `d` the value `d̂(u(y))` is `Cyl(u ∘ w')(Φ(X', S'')) = Cyl(u)(m)`.
    have hcells : E.preimageMarking hΘ (tableSubmodelPair E.ext T' S'.cells) W' w' hout'
        = E.preimageMarking hΘ P W' ((modelCat E.ext).comp u w') hout :=
      Table.Marking.ext' (subPresheaf_eq hiff)
    have key : ∀ (S₂ : T''.Marking) (_ : E.preimageMarking hΘ (tableSubmodelPair E.ext T' S'.cells) W' w' hout' = S₂)
        (hc₂ : ∀ (i : Nat) (e : T''.Cells i), S₂.cells.mem i e ↔
          (tablePreimage ((modelCat E.ext).comp u w') (P.cx.pres.submodelOn P.sub)).mem i e)
        (hV₂ : ∀ {k' : Nat} (e : T''.Cells k') (he : S₂.IsMark e),
          d.IsCompatibleAt O (value hΘ Φ d)
            (((modelCat E.ext).comp u w').app _ ((tableGen E.ext T'').app k' e))
            (fun h => he ((hc₂ _ e).mpr h))),
        ∃ x₂, Φ.val W' S₂ = some x₂ ∧ (cylMor hΘ Φ d u S' hS' hc).app _ m
          = (d.pullMor O ((modelCat E.ext).comp u w') S₂ hc₂ (value hΘ Φ d) @hV₂).app _ x₂ := by
      intro S₂ hS₂ hc₂ hV₂
      subst hS₂
      refine ⟨x, hxW, ?_⟩
      rw [hmx]
      exact congrArg (fun f => PresheafHom.app f _ x) (pullMor_comp_of hΘ Φ d u S' hS' hc w' _
        (fun _ _ => Iff.rfl) @hV' hc₂ @hV₂ (fun e _ m' hm' => hmem _ e m' hm')).symm
    refine Exists.elim (key _ hcells (fun _ _ => Iff.rfl) @hV₂) (fun x₂ hx₂ => ?_)
    exact (value_generated hΘ Φ d W' ((modelCat E.ext).comp u w') hout _).mpr
      ⟨x₂, hx₂.1, @hV₂, hx₂.2⟩

/-- **Values along a pulled-back datum**, part (b) (blueprint `lem:values-pullback` (b)). Let `Φ` be
a filler set for composition operations `O` on a presented extension `E` over a globular
completion `Θ`, `d` a cylinder datum for a pair `(Z, A)` in a model `Y`, `u : D^{T'} → Z` a
morphism of models and `S'` a marking of `T'` with `S' = u⁻¹(Z_A)` (`hS'`), and let `d` be
compatible relative to `Φ` at `u(e)` and its faces for every mark `e` of `S'` (`hc`). If
`δ_{J_{S'}}` is compatible at a cell `y` of `D^{T'}` and its faces, then `d` is compatible at
`u(y)` and its faces. -/
theorem isCompatibleAtFaces_app (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e)))
    {k : Nat} (y : (tableRep E.ext T').val.Cell k)
    (hy : IsCompatibleAtFaces hΘ Φ (relCyl O S').pairDatum y) :
    IsCompatibleAtFaces hΘ Φ d (u.app _ y) := by
  constructor
  · -- At `u(y) ∉ Z_A`: Step 1 at `y ∉ ⟨⟨S'⟩⟩`, with part (a) at `y` and at its faces.
    intro hz
    have hy' : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem y :=
      fun h => hz ((mem_iff_app_of hΘ u S' hS' y).mp h)
    exact isCompatibleAt_app_of hΘ Φ d u S' hS' hc y hy' hz (hy.1 hy') hy.2
      (fun _ hw => value_app_eq_cylMor hΘ Φ d u S' hS' hc y hw)
      (fun _ _ _ _ hw => value_app_eq_cylMor hΘ Φ d u S' hS' hc _ hw)
  · -- At a proper face of `u(y)` outside `Z_A`, the image of the face `y' ∉ ⟨⟨S'⟩⟩` of `y` with the
    -- same label: Step 1 at `y'`, whose proper faces are proper faces of `y`.
    intro i hi ε hn
    have heq : u.app _ (cellFace (tableRep E.ext T').val hi ε y)
        = cellFace P.cx.model.val hi ε (u.app _ y) := cellFace_map u hi ε y
    have hn₁ : ¬ P.Mem (u.app _ (cellFace (tableRep E.ext T').val hi ε y)) :=
      fun h => hn (Eq.mpr (congrArg P.Mem heq.symm) h)
    have hy' : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem (cellFace (tableRep E.ext T').val hi ε y) :=
      fun h => hn₁ ((mem_iff_app_of hΘ u S' hS' _).mp h)
    refine PairCylDatum.isCompatibleAt_of_eq O d _ heq.symm hn hn₁ ?_
    refine isCompatibleAt_app_of hΘ Φ d u S' hS' hc (cellFace (tableRep E.ext T').val hi ε y) hy' hn₁
      (hy.2 i hi ε hy') (fun j hj ε' hn' => ?_)
      (fun _ hw => value_app_eq_cylMor hΘ Φ d u S' hS' hc _ hw)
      (fun _ _ _ _ hw => value_app_eq_cylMor hΘ Φ d u S' hS' hc _ hw)
    have hff := cellFace_cellFace (tableRep E.ext T').val hj hi ε' ε y
    have hn'' : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem
        (cellFace (tableRep E.ext T').val (Nat.lt_trans hj hi) ε' y) :=
      fun h => hn' (Eq.mpr (congrArg _ hff) h)
    exact PairCylDatum.isCompatibleAt_of_eq O _ _ hff hn' hn'' (hy.2 _ _ ε' hn'')

/-- **Pulling back along composites**, part (a) (blueprint `lem:values-compose` (a)). Let `E` be a
presented extension over a globular completion `Θ`, `(Z, A)` a pair relative to a model `B`, and
`u : D^{T'} → Z`, `w' : D^{T''} → D^{T'}` morphisms of models. If `S' = u⁻¹(Z_A)` (`hS'`) and
`S'' = w'⁻¹⟨⟨S'⟩⟩` (`hS''`), then `S'' = (u ∘ w')⁻¹(Z_A)`, stated cellwise. -/
theorem tablePreimage_comp_iff (hΘ : IsCompletion Θ) {B : Mod E.ext} {P : ComplexPair E.ext B}
    {T' T'' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (w' : (modelCat E.ext).Hom (tableRep E.ext T'') (tableRep E.ext T')) (S'' : T''.Marking)
    (hS'' : ∀ (k : Nat) (e : T''.Cells k),
      S''.cells.mem k e ↔ (tablePreimage w' (tableSubmodel E.ext T' S'.cells)).mem k e)
    (k : Nat) (e : T''.Cells k) :
    S''.cells.mem k e ↔
      (tablePreimage ((modelCat E.ext).comp u w') (P.cx.pres.submodelOn P.sub)).mem k e := by
  have hQ : S'.cells = tablePreimage u (P.cx.pres.submodelOn P.sub) := subPresheaf_eq hS'
  refine Iff.trans (hS'' k e) ?_
  rw [hQ]
  exact (E.tablePreimage_comp hΘ P u w' k e).symm

/-- **Pulling back along composites**, part (b) (blueprint `lem:values-compose` (b)). Let `Φ` be a
filler set for composition operations `O` on a presented extension `E` over a globular completion
`Θ`, `d` a cylinder datum for a pair `(Z, A)` in a model `Y`, `u : D^{T'} → Z` and
`w' : D^{T''} → D^{T'}` morphisms of models, `S' = u⁻¹(Z_A)` (`hS'`), `S'' = w'⁻¹⟨⟨S'⟩⟩` (`hS''`).
If, relative to `Φ`, `d` is compatible at `u(e)` and its faces for every mark `e` of `S'` (`hc`) and
`δ_{J_{S'}}` at `w'(e')` and its faces for every mark `e'` of `S''` (`hc'`), then
`Cyl(u ∘ w') = Cyl(u) ∘ Cyl(w')`, with `Cyl(w')` formed with `δ_{J_{S'}}` and `Cyl(u ∘ w')` with the
proofs of `tablePreimage_comp_iff` and `isCompatibleAtFaces_app` (`rem:values-pullback-encoding`).
-/
theorem cylMor_comp (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T' T'' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e)))
    (w' : (modelCat E.ext).Hom (tableRep E.ext T'') (tableRep E.ext T')) (S'' : T''.Marking)
    (hS'' : ∀ (k : Nat) (e : T''.Cells k),
      S''.cells.mem k e ↔ (tablePreimage w' (tableSubmodel E.ext T' S'.cells)).mem k e)
    (hc' : ∀ {k : Nat} (e : T''.Cells k), S''.IsMark e →
      IsCompatibleAtFaces hΘ Φ (relCyl O S').pairDatum (w'.app _ ((tableGen E.ext T'').app k e))) :
    cylMor hΘ Φ d ((modelCat E.ext).comp u w') S'' (tablePreimage_comp_iff hΘ u S' hS' w' S'' hS'')
        (fun e he => isCompatibleAtFaces_app hΘ Φ d u S' hS' hc _ (hc' e he))
      = (modelCat E.ext).comp (cylMor hΘ Φ d u S' hS' hc)
          (cylMor hΘ Φ (relCyl O S').pairDatum w' S'' hS'' hc') := by
  -- `pullMor_comp_of`, with part (a) of `lem:values-pullback` at the cells `w'(e')`.
  exact pullMor_comp_of hΘ Φ d u S' hS' hc w' S'' hS'' (fun e he => (hc' e he).1 _)
    (tablePreimage_comp_iff hΘ u S' hS' w' S'' hS'')
    (fun e he => (isCompatibleAtFaces_app hΘ Φ d u S' hS' hc _ (hc' e he)).1 _)
    (fun _ _ _ hm => value_app_eq_cylMor hΘ Φ d u S' hS' hc _ hm)

end HomotopyHypothesis.Globular.FillerSet
