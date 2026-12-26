import HomotopyHypothesis.RelativeCylinder.ValuesNatural

/-!
# Steps of the proofs of the lemmas on pulled-back data

This file proves the steps of the proofs of `lem:values-pullback` and `lem:values-compose`
(section `sec:relcylinders-values`), whose statements are proved in `ValuesPullback.lean`. Let `Φ`
be a filler set for composition operations `O` on a presented extension `E` over a globular
completion `Θ`, `d` a cylinder datum for a pair `(Z, A)` relative to a model `B` in a model `Y`, and
`u : D^{T'} → Z` a morphism of models with `S' = u⁻¹(Z_A)` such that `d` is compatible at `u(e)`
and its faces for every mark `e` of `S'`. The lemmas are `mem_iff_app_of` (`thm:membership-preimage`
(a) for a marking with the cells of `u⁻¹(Z_A)`), `isCompatibleAt_app_of` (Step 1 of the proof of
`lem:values-pullback`, through `cor:family-compatible-transport`) and `pullMor_comp_of` (the
equation of `lem:values-compose` (b) under explicit hypotheses). None has a blueprint node of its own.

## Background

A pair `(Z, A)` relative to `B` (`ComplexPair E.ext B`) is a complex `P.cx` relative to `B` with a
closed set `P.sub` of indices; `P.Mem z` means `z ∈ Z_A`. The marks of `S'` (`S'.IsMark e`) are the
cells of `[T']` outside `S'`; a cell `e` of `[T']` is read in `D^{T'}` as
`(tableGen E.ext T').app k e`. The preimage `w⁻¹V` (`tablePreimage w V`, `def:table-preimage`)
consists of the cells `e` of `[T]` with `w(e) ∈ V`, and `⟨⟨V⟩⟩` (`tableSubmodel`,
`def:table-generated-submodel`) is the subcomplex of `(D^T, indices(V))` (`tableSubmodelPair`). A
partial family `V` (`none` where undefined) is compatible with `d` at `y ∉ Z_A`
(`PairCylDatum.IsCompatibleAt`, `def:family-compatible-at`) if `V(y)` is defined and runs from the
conjugate of `f₀(y)` along `y` by `V` extended by identity cells to `f₁(y)`. The values `d̂`
(`value`, `def:pair-values`) are such a family; `IsCompatibleAtFaces` (`def:pair-compatible` (1))
asks that `d̂` be compatible with `d` at `z` and at its proper faces outside `Z_A`.
`PairCylDatum.pullMor` lifts out of `J_{T',S'}` the datum `(f₀ ∘ u, f₁ ∘ u, e ↦ V(u(e)))` pulled
back along `u` (`def:datum-pullback`); `Cyl(u)` (`cylMor`, `def:pair-compatible` (3)) is that lift
for `V = d̂`. The datum `δ_{J_S}` (`(relCyl O S).pairDatum`, `def:canonical-cells`) is `(β, θ, μ)`
read for `(D^T, indices(S))`; its values are the canonical cells `μ^S_ψ` (`canonicalCell`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- `thm:membership-preimage` (a) with `u⁻¹(Z_A)` replaced by a marking `S'` with `S' = u⁻¹(Z_A)`
(`hS'`): a cell `z` of `D^{T'}` lies in `⟨⟨S'⟩⟩` if and only if `u(z)` lies in `Z_A`. -/
theorem mem_iff_app_of (hΘ : IsCompletion Θ) {B : Mod E.ext} {P : ComplexPair E.ext B}
    {T' : Table} (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    {k : Nat} (z : (tableRep E.ext T').val.Cell k) :
    (tableSubmodelPair E.ext T' S'.cells).Mem z ↔ P.Mem (u.app _ z) := by
  have hQ : S'.cells = tablePreimage u (P.cx.pres.submodelOn P.sub) := subPresheaf_eq hS'
  show (tableSubmodel E.ext T' S'.cells).mem _ z ↔ _
  rw [hQ]
  exact (E.mem_iff_mem_tableSubmodel hΘ P u z).symm

/-- Step 1 of the proof of `lem:values-pullback`. In the setting of `value_app_eq_cylMor`, let `y`
be a cell of `D^{T'}` outside `⟨⟨S'⟩⟩` with `u(y) ∉ Z_A`, such that the canonical cells are
compatible with `δ_{J_{S'}}` at `y` (`h₁`) and at its proper faces outside `⟨⟨S'⟩⟩` (`hf`), and
`d̂(u(y')) = Cyl(u)(m)` whenever `μ^{S'}_{y'} = m`, for `y' = y` (`hA₀`) and for `y'` a proper face
of `y` (`hAf`). Then the values of `d` are compatible with `d` at `u(y)`. -/
theorem isCompatibleAt_app_of (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e)))
    {k : Nat} (y : (tableRep E.ext T').val.Cell k) (hy' : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem y)
    (hy : ¬ P.Mem (u.app _ y))
    (h₁ : (relCyl O S').pairDatum.IsCompatibleAt O (value hΘ Φ (relCyl O S').pairDatum) y hy')
    (hf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (hn : ¬ (tableSubmodelPair E.ext T' S'.cells).Mem (cellFace (tableRep E.ext T').val hi ε y)),
      (relCyl O S').pairDatum.IsCompatibleAt O (value hΘ Φ (relCyl O S').pairDatum) _ hn)
    (hA₀ : ∀ w, value hΘ Φ (relCyl O S').pairDatum y = some w →
      value hΘ Φ d (u.app _ y) = some ((cylMor hΘ Φ d u S' hS' hc).app _ w))
    (hAf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (w : (relCyl O S').cx.model.val.Cell (i + 1)),
      value hΘ Φ (relCyl O S').pairDatum (cellFace (tableRep E.ext T').val hi ε y) = some w →
        value hΘ Φ d (u.app _ (cellFace (tableRep E.ext T').val hi ε y))
          = some ((cylMor hΘ Φ d u S' hS' hc).app _ w)) :
    d.IsCompatibleAt O (value hΘ Φ d) (u.app _ y) hy := by
  -- First, `z ↦ d̂(u(z))` is compatible at `y` with `Cyl(u)_* δ_{J_{S'}}` (`lem:family-compatible-natural`).
  have hmap := isCompatibleAt_map_of (relCyl O S').pairDatum (cylMor hΘ Φ d u S' hS' hc)
    (V' := fun z => value hΘ Φ d (u.app _ z)) y hy' h₁ hf hA₀ hAf
  -- Next, `Cyl(u) ∘ β = f₀ ∘ u` and `Cyl(u) ∘ θ = f₁ ∘ u`; `cor:family-compatible-transport` along
  -- `u`, which preserves and reflects the subcomplexes (`thm:membership-preimage` (a)).
  have hcar := (relCyl O S').lift_carries
    (d.pull O u S' hS' (value hΘ Φ d) (fun e he => (hc e he).1 _))
  have hb : (modelCat E.ext).comp d.bot u
      = ((relCyl O S').pairDatum.map (cylMor hΘ Φ d u S' hS' hc)).bot := hcar.1.symm
  have ht : (modelCat E.ext).comp d.top u
      = ((relCyl O S').pairDatum.map (cylMor hΘ Φ d u S' hS' hc)).top := hcar.2.1.symm
  exact (PairCylDatum.isCompatibleAt_along_iff O
    ((relCyl O S').pairDatum.map (cylMor hΘ Φ d u S' hS' hc)) d u
    (fun _ z => mem_iff_app_of hΘ u S' hS' z) hb ht y hy' rfl (fun _ _ _ _ => rfl)).mp hmap

/-- The equation of `lem:values-compose` (b) under explicit hypotheses. In the setting of
`value_app_eq_cylMor`, let `w' : D^{T''} → D^{T'}` and `S'' = w'⁻¹⟨⟨S'⟩⟩ = (u ∘ w')⁻¹(Z_A)` (`hS''`,
`hcomp`), and for every mark `e'` of `S''` let the canonical cells be compatible with `δ_{J_{S'}}` at
`w'(e')` (`hV'`), the values of `d` with `d` at `u(w'(e'))` (`hV`), and `d̂(u(w'(e'))) = Cyl(u)(m)`
whenever `μ^{S'}_{w'(e')} = m` (`hA`). Then the lift of the datum pulled back along `u ∘ w'` from
`d` is `Cyl(u) ∘ Cyl(w')`, with `Cyl(w')` formed with `δ_{J_{S'}}`. -/
theorem pullMor_comp_of (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T' T'' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') P.cx.model) (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (P.cx.pres.submodelOn P.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e)))
    (w' : (modelCat E.ext).Hom (tableRep E.ext T'') (tableRep E.ext T')) (S'' : T''.Marking)
    (hS'' : ∀ (k : Nat) (e : T''.Cells k),
      S''.cells.mem k e ↔ (tablePreimage w' (tableSubmodel E.ext T' S'.cells)).mem k e)
    (hV' : ∀ {k : Nat} (e : T''.Cells k) (he : S''.IsMark e),
      (relCyl O S').pairDatum.IsCompatibleAt O (value hΘ Φ (relCyl O S').pairDatum)
        (w'.app _ ((tableGen E.ext T'').app k e)) (fun hm => he ((hS'' k e).mpr hm)))
    (hcomp : ∀ (k : Nat) (e : T''.Cells k), S''.cells.mem k e ↔
      (tablePreimage ((modelCat E.ext).comp u w') (P.cx.pres.submodelOn P.sub)).mem k e)
    (hV : ∀ {k : Nat} (e : T''.Cells k) (he : S''.IsMark e),
      d.IsCompatibleAt O (value hΘ Φ d) (((modelCat E.ext).comp u w').app _ ((tableGen E.ext T'').app k e))
        (fun hm => he ((hcomp k e).mpr hm)))
    (hA : ∀ {k : Nat} (e : T''.Cells k), S''.IsMark e →
      ∀ m, value hΘ Φ (relCyl O S').pairDatum (w'.app _ ((tableGen E.ext T'').app k e)) = some m →
        value hΘ Φ d (u.app _ (w'.app _ ((tableGen E.ext T'').app k e)))
          = some ((cylMor hΘ Φ d u S' hS' hc).app _ m)) :
    d.pullMor O ((modelCat E.ext).comp u w') S'' hcomp (value hΘ Φ d) @hV
      = (modelCat E.ext).comp (cylMor hΘ Φ d u S' hS' hc)
          ((relCyl O S').pairDatum.pullMor O w' S'' hS'' (value hΘ Φ (relCyl O S').pairDatum) @hV') := by
  have hcar := (relCyl O S').lift_carries
    (d.pull O u S' hS' (value hΘ Φ d) (fun e he => (hc e he).1 _))
  -- First, `Cyl(u)` carries the datum pulled back along `w'` from `δ_{J_{S'}}` to the one pulled back along
  -- `u ∘ w'` from `d`: ends by `lem:marking-relative-cylinder` (1), middle cells by `hA`.
  have hstep : ((relCyl O S').pairDatum.pull O w' S'' hS'' (value hΘ Φ (relCyl O S').pairDatum)
      @hV').Carries (d.pull O ((modelCat E.ext).comp u w') S'' hcomp (value hΘ Φ d) @hV)
      (cylMor hΘ Φ d u S' hS' hc) := by
    refine ⟨congrArg (fun f => (modelCat E.ext).comp f w') hcar.1,
      congrArg (fun f => (modelCat E.ext).comp f w') hcar.2.1, fun e he => ?_⟩
    refine Exists.elim (hV' e he) (fun m hm => ?_)
    have h₁ : (value hΘ Φ (relCyl O S').pairDatum (w'.app _ ((tableGen E.ext T'').app _ e))).getD
        (O.identity _ ((relCyl O S').pairDatum.bot.app _ (w'.app _ ((tableGen E.ext T'').app _ e))))
        = m := congrArg (fun t => Option.getD t _) hm.1
    have h₂ := hA e he m hm.1
    refine Eq.trans (congrArg ((cylMor hΘ Φ d u S' hS' hc).app _) h₁) ?_
    exact (congrArg (fun t => Option.getD t _) h₂).symm
  -- Then `Cyl(u) ∘ Cyl(w')` is the lift of the latter (`lem:marking-relative-cylinder` (2)).
  exact ((relCyl O S'').lift_unique _ _ (((relCyl O S'').lift_carries _).comp hstep)).symm

end HomotopyHypothesis.Globular.FillerSet
