import HomotopyHypothesis.VerticalExtension.BelowSquares
import HomotopyHypothesis.RelativeCylinder.ValuesPullback

/-!
# Values of formal cylinder data

Let `Θ` be a globular completion, `𝓐` and `E` presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, and
`ι : 𝓐 → E` a morphism of presented extensions; the blueprint writes this morphism `υ`. Let `Φ` be a filler set
on `E` for the operations `𝒪^ι` with formal fillers, `(Z, A)` a pair of complexes over `E`, `Y` a complex over `E`,
and `d = (f₀, f₁, x)` a formal cylinder datum for `(Z, A)` in `Y`. Values are relative to `Φ`. This file proves the
three parts of `lem:below-values` (section `sec:verticalext-bounds`):

* (a) if `z` is a cell of `Z` over the formal coherences and the value `d̂(z)` is defined, then
  `d̂(z)` is over the formal coherences (`VerticalExt.isOverFormal_value`);
* (b) if `Φ` moreover has bounded fillers for an ancestry `α` of `E` over a presented extension
  `𝓜` and a level function `ρ`, and `z` is below `(g, h)`, then a defined value `d̂(z)` is below
  `(g, h + 1)` (`VerticalExt.Ancestry.isBelow_value`);
* (c) for a formal morphism `u : D^{T'} → Z` such that `d` is compatible at `u(e)` and its faces
  for every mark `e` of `S' = u^{-1}Z_A`, the morphism `Cyl(u) : J_{T',S'} → Y` is formal
  (`VerticalExt.isFormalHom_cylMor`).

The parts are proved in the order (a), (c), (b), as in the blueprint. Both inductions are on the
rank of `z` (`lem:presented-cell-induction`). Two points, both recorded in the blueprint proof:
in (a), the proof first shows that `Cyl(u)` is formal, using the induction hypothesis at the
members `u(e)` of `z`, and then applies `lem:formal-morphisms` (a) (`isOverFormal_app`). In case
(iii) of the proof of (b), the morphism `Cyl(u)` is the lift that `lem:pair-values-unfold` (c)
provides, which comes with the compatibility of the values at the cells `u(e)` but not at their
faces, the hypothesis of `FillerSet.cylMor`. The proof therefore repeats the argument of (c) for
this lift instead of citing `isFormalHom_cylMor`.

Two lemmas have no blueprint node. `VerticalExt.isOverFormal_tableGen_of_isFormalHom` says that
a formal morphism `f : D^T → Y` sends every cell `e` of `[T]` to a cell `f(e)` over the formal
coherences. `VerticalExt.pullMor_cellOf_of` is the first of the two facts that the blueprint
proof uses throughout: the lift of a pulled-back datum sends the attached cells `β(e)`, `θ(v)`,
`μ_v` of `J_{T',S'}` to `f₀(u(e))`, `f₁(u(v))` and `V(u(v))`. It is stated for an arbitrary
property of cells, so that it serves both for cells over the formal coherences and for cells
below `(g, h + 1)`.

## Background

Recall from `VerticalExtension/Below.lean` (`def:formal-morphism`) that a morphism of models
`p : Z' → Y` out of a complex is *formal* (`VerticalExt.IsFormalHom ι Z' p`) if it sends every
attached cell of `Z'` to a cell over the formal coherences along `ι`
(`AraCoherator.IsOverFormal ι`, `def:formal-coherences-of-extension`), and that a cylinder datum
`(f₀, f₁, x)` for a pair is *formal* (`VerticalExt.IsFormalDatum ι d`) if `f₀` and `f₁` are
formal and every component `x_a` is over the formal coherences. A cell is *below `(g, h)`*
(`VerticalExt.Ancestry.IsBelow lv α ι g h`, `def:below`) if every occurrence `(W, f)` of it has `W`
a formal coherence, or an ancestor of level less than `ρ(g)`, or the ancestor `g`, a generation less
than `h` and `f` formal. Here an *ancestry* `α` of `E` over `𝓜` (`VerticalExt.Ancestry`,
`def:ancestry`) assigns to every generator of `E` an ancestor, a generator of `𝓜` or none, and a
generation, a natural number, and the level function `ρ` (`lv`) is a function from the generators
of `𝓜` to the natural numbers.

Recall from `VerticalExtension/BelowAlong.lean` (`def:bounds` (2) and (3)) that `Φ` has *formal fillers*
(`VerticalExt.HasFormalFillers`) if `Φ(ι X₀, S)` is over the formal coherences wherever it is defined, and *bounded
fillers* (`VerticalExt.Ancestry.BoundedFillers`) if `Φ(W, S)` is below `(g, generation(W) + 2)` wherever it is
defined, for every generator `W` with ancestor `g`. The operations `𝒪^ι` (`AraCoherator.extensionOps`,
`def:extension-ops`) are the image of the operations `O(χ)` of `𝓐` along `ι`. A filler set `Φ` (`FillerSet`,
`def:filler-set`) assigns to a marked generator `(W, S)`, with `W ∈ Gen_{T,n}`, nothing or an `(n + 2)`-cell
`Φ.val W S` of the chosen relative cylinder `J_{T,S}` (`relCyl O S`).

Recall from `RelativeCylinder/Values.lean` (`def:pair-values`) that the value `d̂(z)` of a cylinder
datum `d` for a pair of complexes `(Z, A)` (`ComplexPair E.ext (emptyModel E.ext)`, `PairCylDatum`) at a
`k`-cell `z` is an optional
`(k + 1)`-cell (`FillerSet.value hΘ Φ d z`), `none` where it is undefined; so the hypothesis that
`d̂(z)` is defined and equals `v` is the equation `FillerSet.value hΘ Φ d z = some v`. For a morphism
`u : D^{T'} → Z`, a marking `S'` of `T'` with `e ∈ S'` exactly when `u(e) ∈ Z_A` (the cell-by-cell
hypothesis `hS'` on `tablePreimage`), and a partial family `V` compatible with `d` at `u(e)` for
every mark `e` of `S'` (`PairCylDatum.IsCompatibleAt`, `def:family-compatible-at`), the morphism
`d.pullMor O u S' hS' V hV : J_{T',S'} → Y` (`RelativeCylinder/PairDatum.lean`,
`def:datum-pullback`) is the lift of the datum `(f₀ ∘ u, f₁ ∘ u, e ↦ V(u(e)))`; `Cyl(u)`
(`FillerSet.cylMor`, `def:pair-compatible` (3)) is this lift for `V = d̂`, under the hypothesis
that `d` is compatible at `u(e)` and its faces (`FillerSet.IsCompatibleAtFaces`) for every mark
`e`. The attached cells of `J_{T',S'}` are the cells `β(e)` for the cells `e` of `[T']` and `θ(v)`
and `μ_v` for the marks `v` of `S'` (`def:marking-cylinder-cells`). For a morphism `f : D^T → Y`
and a `k`-cell `e` of `[T]`, the cell `f(e)` is written `f.app _ ((tableGen E.ext T).app k e)`, and
`tableRepComplex E.ext T` is `D^T` as a complex, whose attached cells are these generating cells
(`lem:representable-complex-cells`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

open AraCoherator

variable {E : PresentedExt Θ}

/-- Let `E` be a presented extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `T` a table, `Y`
a model of `E` and `f : D^T → Y` a formal morphism out of the representable complex of `T`. For every `k`-cell `e` of
`[T]`, the cell `f(e)` is over the formal coherences along `ι`. The attached cells of the representable complex are
the generating cells of the cells of `[T]` (`lem:representable-complex-cells`). No blueprint node; the proofs of parts
(b) and (c) of `lem:below-values` apply it to the cells `u(e)` of a formal morphism `u`. -/
theorem isOverFormal_tableGen_of_isFormalHom {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {T : Table} {Y : Mod E.ext}
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) (hf : IsFormalHom ι (tableRepComplex E.ext T) f) (k : Nat)
    (e : T.Cells k) : IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  obtain ⟨a, ha⟩ := (tableRepCell_spec E.ext T).2.1 ⟨k, e⟩
  have h := hf a
  rw [((tableRepCell_spec E.ext T).2.2 a).1, ha] at h
  exact h

/-- The images of the attached cells of a relative cylinder under the lift of a pulled-back datum.
Let `O` be composition operations on `E`, `(Z, A)` a pair of complexes over `E`, `Y` a model of `E`,
`d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`, `T'` a table, `u : D^{T'} → Z` a morphism
of models, `S'` a marking of `T'` such that `e ∈ S'` if and only if `u(e) ∈ Z_A` for every cell `e`
of `[T']`, and `V` a partial family compatible with `d` at `u(e)` for every mark `e` of `S'`. Let
`R` be a property of cells of `Y` that holds at `f₀(u(e))` for every cell `e` of `[T']`, and at
`f₁(u(e))` and at the cell `V(u(e))` for every mark `e` of `S'`. Then `R` holds at the image under
`lift(u^* d) : J_{T',S'} → Y` of every attached cell of `J_{T',S'}`.

No blueprint node; it is the first of the two facts used throughout the proof of
`lem:below-values`, for an arbitrary property `R`. The attached cells are `β(e)`, `θ(v)` and `μ_v`
(`def:marking-cylinder-cells`, property (ii) of `def:marking-relative-cylinder`), and the lift
carries them to `f₀(u(e))`, `f₁(u(v))` and `V(u(v))` (`lem:marking-relative-cylinder` (1)). -/
theorem pullMor_cellOf_of {O : CompositionOps E.ext} {Q : ComplexPair E.ext (emptyModel E.ext)} {Y : Mod E.ext}
    (d : PairCylDatum Q Y) {T' : Table} (u : (modelCat E.ext).Hom (tableRep E.ext T') Q.cx.model)
    (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (Q.cx.pres.submodelOn Q.sub)).mem k e)
    (V : {k : Nat} → Q.cx.model.val.Cell k → Option (Y.val.Cell (k + 1)))
    (hV : ∀ {k : Nat} (e : T'.Cells k) (he : S'.IsMark e),
      d.IsCompatibleAt O V (u.app _ ((tableGen E.ext T').app k e)) (fun hm => he ((hS' k e).mpr hm)))
    (R : (Σ k : Nat, Y.val.Cell k) → Prop)
    (hb : ∀ (k : Nat) (e : T'.Cells k), R ⟨k, d.bot.app _ (u.app _ ((tableGen E.ext T').app k e))⟩)
    (ht : ∀ (k : Nat) (e : T'.Cells k), S'.IsMark e →
      R ⟨k, d.top.app _ (u.app _ ((tableGen E.ext T').app k e))⟩)
    (hm : ∀ (k : Nat) (e : T'.Cells k), S'.IsMark e → ∀ w : Y.val.Cell (k + 1),
      V (u.app _ ((tableGen E.ext T').app k e)) = some w → R ⟨k + 1, w⟩)
    (a : (relCyl O S').cx.pres.Idx) :
    R ⟨((relCyl O S').cx.pres.cellOf a).1,
      (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').cx.pres.cellOf a).2⟩ := by
  obtain ⟨ℓ, _, _, hℓ⟩ := (relCyl O S').attaches
  have hcell : (relCyl O S').datum.cellOf (ℓ a) = (relCyl O S').cx.pres.cellOf a := (hℓ a).1
  rw [← hcell]
  have hcar := (relCyl O S').lift_carries (d.pull O u S' hS' V hV)
  generalize ℓ a = c
  cases c with
  | bot e =>
    -- The cell `β(e)` goes to `f₀(u(e))`.
    have h₁ : (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').datum.bot.app _ ((tableGen E.ext T').app _ e))
        = d.bot.app _ (u.app _ ((tableGen E.ext T').app _ e)) :=
      congrArg (fun φ => φ.app _ ((tableGen E.ext T').app _ e)) hcar.1
    show R ⟨_, (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').datum.bot.app _ ((tableGen E.ext T').app _ e))⟩
    rw [h₁]
    exact hb _ e
  | top v hv =>
    -- The cell `θ(v)` goes to `f₁(u(v))`.
    have h₁ : (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').datum.top.app _ ((tableGen E.ext T').app _ v))
        = d.top.app _ (u.app _ ((tableGen E.ext T').app _ v)) :=
      congrArg (fun φ => φ.app _ ((tableGen E.ext T').app _ v)) hcar.2.1
    show R ⟨_, (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').datum.top.app _ ((tableGen E.ext T').app _ v))⟩
    rw [h₁]
    exact ht _ v hv
  | mid v hv =>
    -- The cell `μ_v` goes to `V(u(v))`, which is defined because `V` is compatible with `d` at `u(v)`.
    obtain ⟨w, hw, _⟩ := hV v hv
    have h₁ : (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').datum.mid v hv)
        = (V (u.app _ ((tableGen E.ext T').app _ v))).getD
            (O.identity Y (d.bot.app _ (u.app _ ((tableGen E.ext T').app _ v)))) :=
      hcar.2.2 v hv
    have hw' : V (u.app _ ((tableGen E.ext T').app _ v)) = some w := hw
    have h₂ : (V (u.app _ ((tableGen E.ext T').app _ v))).getD
        (O.identity Y (d.bot.app _ (u.app _ ((tableGen E.ext T').app _ v)))) = w :=
      congrArg (fun o => Option.getD o (O.identity Y (d.bot.app _ (u.app _ ((tableGen E.ext T').app _ v))))) hw'
    show R ⟨_, (d.pullMor O u S' hS' V hV).app _ ((relCyl O S').datum.mid v hv)⟩
    exact Eq.subst (motive := fun c => R ⟨_, c⟩) (Eq.trans h₁ h₂).symm (hm _ v hv w hw')

/-- **Values of formal cylinder data are over the formal coherences** (blueprint `lem:below-values` (a)). Let
`Θ` be a globular completion, `𝓐` a presented extension over `Θ`, `χ` an admissible contraction of `𝓐`, `E` a
presented extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `Φ` a filler set on `E` for the
operations `𝒪^ι` with formal fillers, `(Z, A)` a pair of complexes over `E`, `Y` a complex over `E`, and `d` a formal
cylinder datum for `(Z, A)` in `Y`. Let `z` be a `k`-cell of `Z` over the formal coherences along `ι`, and `v` a
`(k + 1)`-cell of `Y` such that the value `d̂(z)` relative to `Φ` is defined and equal to `v`. Then `v` is over the
formal coherences along `ι`. -/
theorem isOverFormal_value (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (extensionOps χ ι)) (hF : HasFormalFillers χ ι Φ) {Q : ComplexPair E.ext (emptyModel E.ext)}
    (Y : CellComplex E.ext) (d : PairCylDatum Q Y.model) (hd : IsFormalDatum ι d) {k : Nat}
    (z : Q.cx.model.val.Cell k) {v : Y.model.val.Cell (k + 1)} (hv : FillerSet.value hΘ Φ d z = some v)
    (hz : IsOverFormal ι ⟨k, z⟩) : IsOverFormal ι ⟨k + 1, v⟩ := by
  -- Induction on the rank of `z` (`lem:presented-cell-induction`), for all `v` at once.
  suffices hall : ∀ s : Σ k : Nat, Q.cx.model.val.Cell k, ∀ v : Y.model.val.Cell (s.1 + 1),
      FillerSet.value hΘ Φ d s.2 = some v → IsOverFormal ι s → IsOverFormal ι ⟨s.1 + 1, v⟩ from
    hall ⟨k, z⟩ v hv hz
  refine E.cell_induction hΘ Q.cx _ ?_ ?_
  · -- Attached cells `z_a`: the value is undefined for `a ∈ A` and is the component `x_a` for `a ∉ A`
    -- (`lem:pair-values-unfold` (a) and (b)), formal because `d` is.
    intro a _ v hv _
    refine Classical.byCases (fun ha : Q.sub a => ?_) (fun ha : ¬ Q.sub a => ?_)
    · have hnone : FillerSet.value hΘ Φ d (Q.cx.pres.cellOf a).2 = none :=
        FillerSet.value_of_mem hΘ Φ d (Q.cx.pres.cellOf_mem_submodelOn ha)
      rw [hnone] at hv
      exact absurd hv (fun h => Option.some_ne_none v h.symm)
    · rw [FillerSet.value_cellOf hΘ Φ d a ha] at hv
      have hva : d.comp a ha = v := Option.some.inj hv
      subst hva
      exact hd.2.2 a ha
  · -- Generated cells `W[u]` outside `Z_A`: the value is `Cyl(u)(x)` with `x = Φ(W, S')` and
    -- `S' = u^{-1}Z_A` (`lem:pair-values-unfold` (c)).
    intro T n W u hmem _ _ v hv hz
    have hout : ¬ Q.Mem (E.generated W u) := fun hm => by
      rw [FillerSet.value_of_mem hΘ Φ d hm] at hv
      exact absurd hv (fun h => Option.some_ne_none v h.symm)
    obtain ⟨x, hx, hV, hvx⟩ := (FillerSet.value_generated hΘ Φ d W u hout v).mp hv
    subst hvx
    -- `(W, u)` is an occurrence of `z`, so `W` is a formal coherence and `x` is over the formal coherences
    -- (formal fillers). The members `u(e)` are subterms of `z`, hence over the formal coherences.
    have hz' : IsOverFormal ι ⟨n + 1, E.generated W u⟩ := hz
    obtain ⟨X₀, hX₀⟩ := hz' T n W u (PresentedExt.IsSubterm.refl _)
    have hu : ∀ (k : Nat) (e : T.Cells k), IsOverFormal ι ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩ :=
      fun k e => PresentedExt.IsOver.of_isSubterm hz'
        (PresentedExt.IsSubterm.member W u (PresentedExt.IsSubterm.refl _) e)
    subst hX₀
    have hxf : IsOverFormal ι ⟨n + 2, x⟩ := hF X₀ _ x hx
    -- `Cyl(u)` is formal: it sends `β(e)` and `θ(e)` to `f₀(u(e))` and `f₁(u(e))`, over the formal coherences by
    -- `lem:formal-morphisms` (a), and `μ_e` to `d̂(u(e))`, over them by the induction hypothesis at the member
    -- `u(e)`. Then `v = Cyl(u)(x)` is over the formal coherences by `lem:formal-morphisms` (a).
    have hpull : IsFormalHom ι (relCyl (extensionOps χ ι) _).cx
        (d.pullMor (extensionOps χ ι) u _ (fun _ _ => Iff.rfl) (FillerSet.value hΘ Φ d) hV) :=
      pullMor_cellOf_of d u _ (fun _ _ => Iff.rfl) (FillerSet.value hΘ Φ d) hV (IsOverFormal ι)
        (fun k e => isOverFormal_app hΘ ι (Z' := Q.cx) (Z := Y) d.bot hd.1 _ (hu k e))
        (fun k e _ => isOverFormal_app hΘ ι (Z' := Q.cx) (Z := Y) d.top hd.2.1 _ (hu k e))
        (fun k e _ w hw => hmem k e w hw (hu k e))
    exact isOverFormal_app hΘ ι (Z := Y) _ hpull x hxf

/-- **The morphism `Cyl(u)` of a formal cylinder datum is formal** (blueprint `lem:below-values` (c)). Let `Θ`
be a globular completion, `𝓐` a presented extension over `Θ`, `χ` an admissible contraction of `𝓐`, `E` a presented
extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `Φ` a filler set on `E` for the operations `𝒪^ι`
with formal fillers, `(Z, A)` a pair of complexes over `E`, `Y` a complex over `E`, and `d` a formal cylinder datum
for `(Z, A)` in `Y`. Let `T'` be a table, `u : D^{T'} → Z` a formal morphism out of the representable complex of `T'`,
and `S'` a marking of `T'` such that, for every cell `e` of `[T']`, `e ∈ S'` if and only if `u(e) ∈ Z_A`. Suppose that
`d` is compatible at `u(e)` and its faces relative to `Φ` for every mark `e` of `S'`. Then the morphism
`Cyl(u) : J_{T',S'} → Y` is formal. The hypothesis `hS'` states `S' = u^{-1}Z_A` cell by cell (`rem:datum-pullback`). -/
theorem isFormalHom_cylMor (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (extensionOps χ ι)) (hF : HasFormalFillers χ ι Φ) {Q : ComplexPair E.ext (emptyModel E.ext)}
    (Y : CellComplex E.ext) (d : PairCylDatum Q Y.model) (hd : IsFormalDatum ι d) {T' : Table}
    (u : (modelCat E.ext).Hom (tableRep E.ext T') Q.cx.model) (hu : IsFormalHom ι (tableRepComplex E.ext T') u)
    (S' : T'.Marking)
    (hS' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage u (Q.cx.pres.submodelOn Q.sub)).mem k e)
    (hc : ∀ {k : Nat} (e : T'.Cells k), S'.IsMark e →
      FillerSet.IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T').app k e))) :
    IsFormalHom ι (relCyl (extensionOps χ ι) S').cx (FillerSet.cylMor hΘ Φ d u S' hS' hc) := by
  -- `Cyl(u)` sends `β(e)` and `θ(e)` to `f₀(u(e))` and `f₁(u(e))`, over the formal coherences by
  -- `lem:formal-morphisms` (a) since `u(e)` is, and `μ_e` to `d̂(u(e))`, which is defined by the compatibility at
  -- `u(e)` and over the formal coherences by part (a).
  have hue : ∀ (k : Nat) (e : T'.Cells k), IsOverFormal ι ⟨k, u.app _ ((tableGen E.ext T').app k e)⟩ :=
    isOverFormal_tableGen_of_isFormalHom ι u hu
  intro a
  exact pullMor_cellOf_of d u S' hS' (FillerSet.value hΘ Φ d) (fun e he => (hc e he).1 _) (IsOverFormal ι)
    (fun k e => isOverFormal_app hΘ ι (Z' := Q.cx) (Z := Y) d.bot hd.1 _ (hue k e))
    (fun k e _ => isOverFormal_app hΘ ι (Z' := Q.cx) (Z := Y) d.top hd.2.1 _ (hue k e))
    (fun k e _ w hw => isOverFormal_value hΘ χ ι Φ hF Y d hd _ hw (hue k e)) a

end VerticalExt

namespace VerticalExt

variable {𝓜 E : PresentedExt Θ}

/-- **Values of formal cylinder data at cells below an ancestor** (blueprint `lem:below-values` (b)). Let `Θ`
be a globular completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`,
`ρ = lv` a level function on `𝓜`, `α = A` an ancestry of `E` over `𝓜`, `ι : 𝓐 → E` a morphism of presented extensions,
and `Φ` a filler set on `E` for the operations `𝒪^ι` with formal fillers and with bounded fillers for `ρ`, `α` and
`ι`. Let `(Z, A)` be a pair of complexes over `E`, `Y` a complex over `E`, and `d` a formal cylinder datum for
`(Z, A)` in `Y`. Let `g` be a generator of `𝓜`, `h` a natural number, `z` a `k`-cell of `Z` below `(g, h)`, and `v` a
`(k + 1)`-cell of `Y` such that the value `d̂(z)` relative to `Φ` is defined and equal to `v`. Then `v` is below
`(g, h + 1)`. -/
theorem Ancestry.isBelow_value (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hF : VerticalExt.HasFormalFillers χ ι Φ)
    (hFillers : A.BoundedFillers lv χ ι Φ) {Q : ComplexPair E.ext (emptyModel E.ext)} (Y : CellComplex E.ext)
    (d : PairCylDatum Q Y.model) (hd : VerticalExt.IsFormalDatum ι d) {k : Nat} (z : Q.cx.model.val.Cell k)
    {v : Y.model.val.Cell (k + 1)} (hv : FillerSet.value hΘ Φ d z = some v) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) (hz : A.IsBelow lv ι g h ⟨k, z⟩) : A.IsBelow lv ι g (h + 1) ⟨k + 1, v⟩ := by
  -- Induction on the rank of `z` (`lem:presented-cell-induction`), for all `v` at once.
  suffices hall : ∀ s : Σ k : Nat, Q.cx.model.val.Cell k, ∀ v : Y.model.val.Cell (s.1 + 1),
      FillerSet.value hΘ Φ d s.2 = some v → A.IsBelow lv ι g h s → A.IsBelow lv ι g (h + 1) ⟨s.1 + 1, v⟩ from
    hall ⟨k, z⟩ v hv hz
  refine E.cell_induction hΘ Q.cx _ ?_ ?_
  · -- Attached cells `z_a`: the value is the component `x_a`, over the formal coherences, hence below `(g, h + 1)`
    -- (`lem:below-basic` (a)).
    intro a _ v hv _
    refine Classical.byCases (fun ha : Q.sub a => ?_) (fun ha : ¬ Q.sub a => ?_)
    · have hnone : FillerSet.value hΘ Φ d (Q.cx.pres.cellOf a).2 = none :=
        FillerSet.value_of_mem hΘ Φ d (Q.cx.pres.cellOf_mem_submodelOn ha)
      rw [hnone] at hv
      exact absurd hv (fun h => Option.some_ne_none v h.symm)
    · rw [FillerSet.value_cellOf hΘ Φ d a ha] at hv
      have hva : d.comp a ha = v := Option.some.inj hv
      subst hva
      exact Ancestry.isBelow_of_isOverFormal g (h + 1) _ (hd.2.2 a ha)
  · -- Generated cells `W[u]` outside `Z_A`: the value is `Cyl(u)(x)` with `x = Φ(W, S')`, and every occurrence of
    -- it falls under one of the two cases of `lem:subterms-image` (b) for `Cyl(u)`.
    intro T n W u hmem _ _ v hv hz
    have hout : ¬ Q.Mem (E.generated W u) := fun hm => by
      rw [FillerSet.value_of_mem hΘ Φ d hm] at hv
      exact absurd hv (fun h => Option.some_ne_none v h.symm)
    obtain ⟨x, hx, hV, hvx⟩ := (FillerSet.value_generated hΘ Φ d W u hout v).mp hv
    subst hvx
    have hz' : A.IsBelow lv ι g h ⟨n + 1, E.generated W u⟩ := hz
    have hu : ∀ (k : Nat) (e : T.Cells k), A.IsBelow lv ι g h ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩ :=
      fun k e => Ancestry.IsBelow.of_isSubterm hz'
        (PresentedExt.IsSubterm.member W u (PresentedExt.IsSubterm.refl _) e)
    intro T' n' W' g' hocc
    cases E.isOccurrence_image hΘ (relCyl (AraCoherator.extensionOps χ ι) _).cx Y
        (d.pullMor (AraCoherator.extensionOps χ ι) u _ (fun _ _ => Iff.rfl) (FillerSet.value hΘ Φ d) hV)
        ⟨n + 2, x⟩ W' g' hocc with
    | inr hatt =>
      -- An occurrence of the image `f₀(u(e))`, `f₁(u(e))` or `d̂(u(e))` of an attached cell of `J_{T',S'}`. The member
      -- `u(e)` is below `(g, h)` (`lem:below-basic` (c)), hence below `(g, h + 1)`; the first two images are bounded
      -- by `lem:formal-morphisms` (a), the value by the induction hypothesis.
      obtain ⟨a, _, ha⟩ := hatt
      have hcyl := VerticalExt.pullMor_cellOf_of d u _ (fun _ _ => Iff.rfl) (FillerSet.value hΘ Φ d) hV
        (A.IsBelow lv ι g (h + 1))
        (fun k e => Ancestry.isBelow_app hΘ (Z' := Q.cx) (Z := Y) d.bot hd.1 g (h + 1) _
          ((hu k e).mono (Nat.le_succ h)))
        (fun k e _ => Ancestry.isBelow_app hΘ (Z' := Q.cx) (Z := Y) d.top hd.2.1 g (h + 1) _
          ((hu k e).mono (Nat.le_succ h)))
        (fun k e _ w hw => hmem k e w hw (hu k e)) a
      exact hcyl T' n' W' g' ha
    | inl hocc' =>
      -- An occurrence `(W', Cyl(u) ∘ f')` for an occurrence `(W', f')` of `x`. Cases on the condition of `def:below`
      -- that the occurrence `(W, u)` of `z` satisfies.
      obtain ⟨f', hf', hg'⟩ := hocc'
      subst hg'
      cases hz' T n W u (PresentedExt.IsSubterm.refl _) with
      | inl hW =>
        obtain ⟨X₀, hX₀⟩ := hW
        subst hX₀
        -- (i) `W` is a formal coherence: `x` is over the formal coherences (formal fillers), so `W'` is a formal
        -- coherence.
        have hxf : AraCoherator.IsOverFormal ι ⟨n + 2, x⟩ := hF X₀ _ x hx
        exact Or.inl (hxf T' n' W' f' hf')
      | inr hW =>
        cases hW with
        | inl hlow =>
          -- (ii) the ancestor `g₁` of `W` has `ρ(g₁) < ρ(g)`: `x` is below `(g₁, generation(W) + 2)` (bounded
          -- fillers), so the occurrence satisfies (i) or (ii).
          obtain ⟨T₁, n₁, g₁, hanc, hlt⟩ := hlow
          cases hFillers W _ x g₁ hx hanc T' n' W' f' hf' with
          | inl hf => exact Or.inl hf
          | inr hr =>
            cases hr with
            | inl hl =>
              obtain ⟨T₂, n₂, g₂, hanc₂, hlt₂⟩ := hl
              exact Or.inr (Or.inl ⟨T₂, n₂, g₂, hanc₂, Nat.lt_trans hlt₂ hlt⟩)
            | inr hs => exact Or.inr (Or.inl ⟨T₁, n₁, g₁, hs.1, hlt⟩)
        | inr hsame =>
          -- (iii) the ancestor of `W` is `g`, `generation(W) < h` and `u` is formal: `x` is below
          -- `(g, generation(W) + 2)` (bounded fillers).
          obtain ⟨hanc, hgen, hfor⟩ := hsame
          cases hFillers W _ x g hx hanc T' n' W' f' hf' with
          | inl hf => exact Or.inl hf
          | inr hr =>
            cases hr with
            | inl hl => exact Or.inr (Or.inl hl)
            | inr hs =>
              -- The occurrence `(W', f')` of `x` has the ancestor `g`, a generation less than `generation(W) + 2`,
              -- which is at most `h + 1`, and `f'` formal. The lift `Cyl(u)` is formal by the argument of part (c),
              -- run on the compatibility at the cells `u(e)` that `lem:pair-values-unfold` (c) gives; then
              -- `Cyl(u) ∘ f'` is formal (`lem:formal-morphisms` (b)).
              have hue : ∀ (k : Nat) (e : T.Cells k),
                  AraCoherator.IsOverFormal ι ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩ :=
                VerticalExt.isOverFormal_tableGen_of_isFormalHom ι u hfor
              have hpull : VerticalExt.IsFormalHom ι (relCyl (AraCoherator.extensionOps χ ι) _).cx
                  (d.pullMor (AraCoherator.extensionOps χ ι) u _ (fun _ _ => Iff.rfl)
                    (FillerSet.value hΘ Φ d) hV) :=
                VerticalExt.pullMor_cellOf_of d u _ (fun _ _ => Iff.rfl) (FillerSet.value hΘ Φ d) hV
                  (AraCoherator.IsOverFormal ι)
                  (fun k e => VerticalExt.isOverFormal_app hΘ ι (Z' := Q.cx) (Z := Y) d.bot hd.1 _ (hue k e))
                  (fun k e _ => VerticalExt.isOverFormal_app hΘ ι (Z' := Q.cx) (Z := Y) d.top hd.2.1 _
                    (hue k e))
                  (fun k e _ w hw => VerticalExt.isOverFormal_value hΘ χ ι Φ hF Y d hd _ hw (hue k e))
              have hle : A.generation W + 2 ≤ h + 1 := Nat.succ_le_succ hgen
              exact Or.inr (Or.inr ⟨hs.1, Nat.lt_of_lt_of_le hs.2.1 hle,
                VerticalExt.IsFormalHom.comp_tableRep hΘ ι hpull hs.2.2⟩)

end VerticalExt

end HomotopyHypothesis.Globular
