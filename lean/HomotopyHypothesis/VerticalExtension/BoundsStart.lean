import HomotopyHypothesis.VerticalExtension.BelowConjugate
import HomotopyHypothesis.VerticalExtension.GeneratorFaces
import HomotopyHypothesis.VerticalExtension.WellDefined

/-!
# The bounds at the first stage

This file proves that the three bounds of `def:bounds` hold at the stage `0` of the vertical extension
(blueprint `lem:vertical-bounds-start`, in the section "The bounds along the construction", `sec:verticalext-bounds`).
Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ`
an admissible contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular
tower, `s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented
extension of `(P, s)`. Bounds are taken for the level function `g ↦ lev(g)` on `𝓜`. The stage `0` is
`(𝓝₀(𝓜), ϖ⁰_{0,∞}, (ϖ⁰_{0,∞})_!Φ^𝓐, V_0)`, with the ancestry `α_0`. Part (a), `bounds_start_faces`, says that `α_0`
has bounded faces for `ϖ⁰_{0,∞}`; part (b), `bounds_start_formal`, says that `(ϖ⁰_{0,∞})_!Φ^𝓐` has formal fillers;
part (c), `bounds_start_fillers`, says that `(ϖ⁰_{0,∞})_!Φ^𝓐` has bounded fillers for `α_0`.

The proofs are those of the blueprint. In part (a), the ancestor of a generator `i g` for `α_0` is the generator
chosen in the definition of `α_0` (`rem:extended-ancestry-choice`), and the proof identifies it with `g` by the
injectivity of the map of generators of `i` (`extendedInclusionGen_injective`). In part (b), the hypothesis of
`lem:below-along` (a) that the comparison `ζ̄^{ϖ⁰_{0,∞}}_S` sends attached cells to attached cells is the second
condition of the matching of the partial ends (`rem:matching-instances`,
`Model.RelCylinder.partialEndsIdxMap_cellOf`). As in the blueprint, the proof of part (b) does not use that the marked
generator is a formal coherence: every value of `(ϖ⁰_{0,∞})_!Φ^𝓐` is over the formal coherences along `ϖ⁰_{0,∞}`.

The record `StageBounds` collects the three bounds at a stage `r` (`def:stage-bounds`), and
`bounds_start` is the record at `r = 0`: it is the base case of the induction `stage_bounds` of
`Bounds.lean`, which proves `prop:vertical-bounds`. The lemma `FillerSet.exists_of_read_eq_some`,
which has no blueprint node, describes the values of a filler set read along a morphism; parts (b)
and (c) use it for the reading along `ϖ⁰_{0,∞}`, and `Bounds.lean` uses it for the reading along the
step `ϖ_r`.

## Background

Here `𝓐` is a presented extension over `Θ`, and the formal coherences of a presented extension `E` along a morphism of
presented extensions `υ : 𝓐 → E` are the generators `υX₀` (`def:formal-coherences-of-extension`). From `Stages.lean`
(`def:vertical-stages`): `stage hΘ hA χ P s r` is the stage `(𝓝_r, υ_r, Φ_r, V_r)` of the vertical extension, with
`υ_r = fromCoherator` and `Φ_r = fillers`, and the stage `0` is `(𝓝₀(𝓜), ϖ⁰_{0,∞}, (ϖ⁰_{0,∞})_!Φ^𝓐, V_0)`. Here
`𝓝₀(𝓜) = extendedCoherator 𝓐 P s` is `𝓐` extended by `𝓜`, `ϖ⁰_{0,∞} = extendedLeg 𝓐 P s 0` is its leg `𝓐 → 𝓝₀(𝓜)`,
`i = extendedInclusion 𝓐 P s` is the inclusion `𝓜 → 𝓝₀(𝓜)` (`def:extended-coherator`, `def:extended-inclusion`), and
`Φ^𝓐 = AraCoherator.coheratorFillerSet hΘ hA χ` is the filler set `Φ^𝓐` of `𝓐` (`def:coherator-filler-set`). From
`Ancestry.lean` (`def:vertical-ancestry`): `stageAncestry hΘ hA χ P s r` is the ancestry `α_r` of `𝓝_r` over `𝓜`; the
ancestry `α_0` gives the generator `i g` the ancestor `g` and every other generator no ancestor, and gives every
generator the generation `0`. The level `lev(g)` of a generator `g` of `𝓜` (`PresentedExt.RelCellularGen.level`,
`ExtendedStages.lean`, `def:generator-level`) is the level in the tower of the generator of `P` from which `g` is
made.

The three bounds (`def:bounds`, `BelowAlong.lean`) are taken for a level function `ρ` on `𝓜`, an ancestry `α` of `E`
over `𝓜`, a morphism `υ : 𝓐 → E` and a filler set `Φ` on `E` for the operations `𝒪^υ`. The ancestry `α` has bounded
faces (`Ancestry.BoundedFaces`) if, for every generator `W` of `E` with an ancestor `g`, every proper face of the
output `φ_W` is below `(g, generation(W))`. The filler set `Φ` has formal fillers (`VerticalExt.HasFormalFillers`) if
every value `Φ(υX₀, S)` is over the formal coherences, and bounded fillers (`Ancestry.BoundedFillers`) if every value
`Φ(W, S)` at a generator `W` with an ancestor `g` is below `(g, generation(W) + 2)`. A cell is below `(g, h)`
(`def:below`) if every occurrence `(W, f)` of it satisfies one of three conditions: (i) `W` is a formal coherence;
(ii) the ancestor of `W` is a generator `g'` of `𝓜` with `ρ(g') < ρ(g)`; (iii) the ancestor of `W` is `g`, the
generation of `W` is less than `h`, and `f` is formal.

For a morphism of presented extensions `σ : E → E'` and composition operations `O` on `E` and `O'` on
`E'` with `σ_♯O = O'`, the reading `σ_!Φ = Φ.read σ hO` of a filler set `Φ` on `E` for `O`
(`def:filler-set-read`, `RelativeCylinder/FillerSets.lean`) is defined at a marked generator
`(X', S)` exactly when `X' = σX` for a generator `X` at which `Φ` is defined, with the value
`ζ̄^σ_S(Φ(X, S))`. The comparison `ζ̄^σ_S = relCylCompare O σ.map hO S : J^E_S → σ^*J^{E'}_S` of the
relative cylinders of `S` is that of `def:relative-cylinder-comparison`, and
`Presheaf.cellOfRestrict` reads a cell of `σ^*J^{E'}_S` as a cell of `J^{E'}_S`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The bounds at a stage** (blueprint `def:stage-bounds`). Let `Θ` be a globular completion, `𝓐` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a
presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` a family of globular sum structures
on the arities of the generators of `P`, and `r ≥ 0`. The bounds hold at the stage `r` if, for the level function
`g ↦ lev(g)` on `𝓜`, (i) the ancestry `α_r` has bounded faces for `υ_r`, (ii) `Φ_r` has formal fillers, and (iii)
`Φ_r` has bounded fillers for `α_r` (the three bounds of `def:bounds`). The induction `stage_bounds` of `Bounds.lean`
proves them for every `r` (`rem:vertical-bounds`). -/
structure StageBounds (r : Nat) : Prop where
  /-- `α_r` has bounded faces for `υ_r`. -/
  faces : (stageAncestry hΘ hA χ P s r).BoundedFaces (@PresentedExt.RelCellularGen.level Θ M base P s)
    (stage hΘ hA χ P s r).fromCoherator
  /-- `Φ_r` has formal fillers. -/
  formal : VerticalExt.HasFormalFillers χ (stage hΘ hA χ P s r).fromCoherator (stage hΘ hA χ P s r).fillers
  /-- `Φ_r` has bounded fillers for `α_r`. -/
  fillers : (stageAncestry hΘ hA χ P s r).BoundedFillers (@PresentedExt.RelCellularGen.level Θ M base P s) χ
    (stage hΘ hA χ P s r).fromCoherator (stage hΘ hA χ P s r).fillers

open Classical in
/-- The values of a read filler set. Let `σ : E → E'` be a morphism of presented extensions over `Θ`,
`O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, and `Φ` a filler set on `E`
for `O`. If `σ_!Φ` is defined at a marked generator `(X', S)` with the value `x`, then there is a
generator `X` of `E` with `σX = X'` such that `Φ` is defined at `(X, S)` and `x = ζ̄^σ_S(Φ(X, S))`.
It unfolds `def:filler-set-read` (1) and has no blueprint node; the generator `X` is the one chosen
in the definition of the reading. -/
theorem _root_.HomotopyHypothesis.Globular.FillerSet.exists_of_read_eq_some {E E' : PresentedExt Θ}
    {O : CompositionOps E.ext} {O' : CompositionOps E'.ext} (Φ : FillerSet E O) (σ : PresentedExt.Hom E E')
    (hO : O.image σ.map = O') {T : Table} {n : Nat} {X' : E'.Gen T n} {S : T.Marking}
    {x : (relCyl O' S).cx.model.val.Cell (n + 2)} (hx : (Φ.read σ hO).val X' S = some x) :
    ∃ (X : E.Gen T n) (y : (relCyl O S).cx.model.val.Cell (n + 2)), σ.gen X = X' ∧ Φ.val X S = some y ∧
      Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ y) = x := by
  have hx' : (if h : ∃ X, σ.gen X = X' then
      Option.map (fun x => Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ x))
        (Φ.val (Classical.choose h) S) else none) = some x := hx
  by_cases h : ∃ X, σ.gen X = X'
  · rw [dite_eq_left h] at hx'
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 hx'
    exact ⟨Classical.choose h, y, Classical.choose_spec h, hy, hyx⟩
  · rw [dite_eq_right h] at hx'
    exact absurd hx'.symm (Option.some_ne_none x)

/-- **The bounds at the first stage**, part (b) (blueprint `lem:vertical-bounds-start` (b)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower,
`s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented extension of
`(P, s)`. Then the filler set `Φ_0 = (ϖ⁰_{0,∞})_!Φ^𝓐` on `𝓝₀(𝓜)` has formal fillers: for every table `T`, every
`n ≥ 0`, every generator `X₀ ∈ Gen^𝓐_{T,n}` and every marking `S` of `T` such that `Φ_0` is defined at
`(ϖ⁰_{0,∞} X₀, S)`, the `(n + 2)`-cell `Φ_0(ϖ⁰_{0,∞} X₀, S)` of `J_{T,S}` is over the formal coherences along
`ϖ⁰_{0,∞}`. -/
theorem bounds_start_formal :
    VerticalExt.HasFormalFillers χ (stage hΘ hA χ P s 0).fromCoherator (stage hΘ hA χ P s 0).fillers := by
  intro T n X₀ S x hx
  -- The value `x` is `ζ̄^{ϖ⁰_{0,∞}}_S(y)` for the value `y = Φ^𝓐(X, S)` at a generator `X` with
  -- `ϖ⁰_{0,∞} X = ϖ⁰_{0,∞} X₀`.
  obtain ⟨X, y, _, _, hyx⟩ := FillerSet.exists_of_read_eq_some _ _ _ hx
  subst hyx
  -- By `lem:below-along` (a) for the identity of `𝓐` followed by `ϖ⁰_{0,∞}`, whose hypothesis on attached cells is
  -- `partialEndsIdxMap_cellOf`, it suffices that `y` be over the formal coherences along the identity.
  refine (VerticalExt.isOverFormal_map_iff hΘ (PresentedExt.Hom.id 𝓐)
    (extendedLeg 𝓐 P s 0) (relCyl (AraCoherator.coheratorOps χ) S).cx
    (relCyl (AraCoherator.extensionOps χ (extendedLeg 𝓐 P s 0)) S).cx
    (relCylCompare _ (extendedLeg 𝓐 P s 0).map (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0)) S)
    (fun a => ⟨Model.RelCylinder.partialEndsIdxMap _ _ S a,
      Model.RelCylinder.partialEndsIdxMap_cellOf (extendedLeg 𝓐 P s 0)
        (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0)) S a⟩) ⟨n + 2, y⟩).2 ?_
  -- Every generator `W` of `𝓐` is a formal coherence along the identity of `𝓐`.
  intro T' n' W _ _
  exact ⟨W, rfl⟩

/-- **The bounds at the first stage**, part (c) (blueprint `lem:vertical-bounds-start` (c)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower,
`s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented extension of
`(P, s)`. Then the filler set `Φ_0 = (ϖ⁰_{0,∞})_!Φ^𝓐` on `𝓝₀(𝓜)` has bounded fillers for the ancestry `α_0` and the
level function `lev`: for every table `T`, every `n ≥ 0`, every generator `W ∈ Gen_{T,n}` of `𝓝₀(𝓜)` whose ancestor
for `α_0` is a generator `g` of `𝓜`, and every marking `S` of `T` such that `Φ_0` is defined at `(W, S)`, the
`(n + 2)`-cell `Φ_0(W, S)` of `J_{T,S}` is below `(g, generation(W) + 2)` for `lev`, `α_0` and `ϖ⁰_{0,∞}`. -/
theorem bounds_start_fillers :
    (stageAncestry hΘ hA χ P s 0).BoundedFillers (@PresentedExt.RelCellularGen.level Θ M base P s) χ
      (stage hΘ hA χ P s 0).fromCoherator (stage hΘ hA χ P s 0).fillers := by
  intro T n W S x T₀ n₀ g hx hg
  -- Since `Φ_0` is defined at `(W, S)`, `W = ϖ⁰_{0,∞} X` is a formal coherence, so `W` has no ancestor because `α_0` is
  -- exact (`lem:vertical-ancestry` (a)); this contradicts the ancestor `g`.
  obtain ⟨X, _, hX, _, _⟩ := FillerSet.exists_of_read_eq_some _ _ _ hx
  have hn := (extendedAncestry_isExact P s W).2 ⟨X, hX⟩
  have hc : (stageAncestry hΘ hA χ P s 0).ancestor W = none := hn
  rw [hg] at hc
  exact absurd hc (Option.some_ne_none _)

open Classical in
/-- **The bounds at the first stage**, part (a) (blueprint `lem:vertical-bounds-start` (a)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower,
`s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented extension of
`(P, s)`. Then the ancestry `α_0` of `𝓝₀(𝓜)` has bounded faces for the level function `lev` and the leg `ϖ⁰_{0,∞}`:
for every table `T`, every `n ≥ 0`, every generator `W ∈ Gen_{T,n}` of `𝓝₀(𝓜)` whose ancestor for `α_0` is a generator
`g` of `𝓜`, every `k < n + 1` and every label `ε` of a face (source or target), the face `ε_{k,n+1}^*φ_W` of the
output of `W`, a cell of `D^T`, is below `(g, generation(W))` for `lev`, `α_0` and `ϖ⁰_{0,∞}`. -/
theorem bounds_start_faces :
    (stageAncestry hΘ hA χ P s 0).BoundedFaces (@PresentedExt.RelCellularGen.level Θ M base P s)
      (stage hΘ hA χ P s 0).fromCoherator := by
  intro T n W T₀ n₀ g hg k hk ε T' n' W' f hocc
  -- Unfold the ancestor of `W` for `α_0`, and split on whether `W = i g₁` for a generator `g₁` of `𝓜`.
  have hg' : (if h : ∃ g₁ : PresentedExt.RelCellularGen P s T n, (extendedInclusion 𝓐 P s).gen g₁ = W then
      some (⟨T, n, Classical.choose h⟩ : Σ T' : Table, Σ n' : Nat, PresentedExt.RelCellularGen P s T' n')
      else none) = some ⟨T₀, n₀, g⟩ :=
    Eq.trans (extendedAncestry_ancestor 𝓐 P s W).symm hg
  by_cases h : ∃ g₁ : PresentedExt.RelCellularGen P s T n, (extendedInclusion 𝓐 P s).gen g₁ = W
  · rw [dite_eq_left h] at hg'
    have hlev : (Classical.choose h).level = g.level :=
      congrArg (fun z : Σ T : Table, Σ n : Nat, PresentedExt.RelCellularGen P s T n => z.2.2.level)
        (Option.some.inj hg')
    have hW := Classical.choose_spec h
    rw [← hW] at hocc
    -- Here `W = i g₁`, with `g₁` of the level of `g`. By `lem:extended-generator-faces` (b), the occurrence
    -- has the generator `W' = i g'` for a generator `g'` with `lev(g') < lev(g)`.
    obtain ⟨g', hlt, hg'W⟩ := isOver_face_output_inclusion 𝓐 P s hΘ (Classical.choose h) hk ε T' n' W' f hocc
    subst hg'W
    refine Or.inr (Or.inl ⟨T', n', g', ?_, Eq.subst (motive := fun t => g'.level < t) hlev hlt⟩)
    -- Condition (ii) of `def:below`: the ancestor of `i g'` is `g'`, because the map of generators of `i` is
    -- injective.
    refine Eq.trans (extendedAncestry_ancestor 𝓐 P s ((extendedInclusion 𝓐 P s).gen g')) ?_
    have h' : ∃ g₁ : PresentedExt.RelCellularGen P s T' n', (extendedInclusion 𝓐 P s).gen g₁
        = (extendedInclusion 𝓐 P s).gen g' := ⟨g', rfl⟩
    rw [dite_eq_left h']
    have hc : Classical.choose h' = g' := extendedInclusionGen_injective 𝓐 P s (Classical.choose_spec h')
    rw [hc]
    rfl
  -- The other case: `W` has no ancestor, which contradicts the ancestor `g`.
  · rw [dite_eq_right h] at hg'
    exact absurd hg'.symm (Option.some_ne_none _)

/-- The three bounds of `def:bounds` at the stage `0`, as the record `StageBounds`: parts (a), (b) and
(c) of `lem:vertical-bounds-start`. It is the base case of the induction `stage_bounds` of
`Bounds.lean`. -/
theorem bounds_start : StageBounds hΘ hA χ P s 0 :=
  ⟨bounds_start_faces hΘ hA χ P s, bounds_start_formal hΘ hA χ P s, bounds_start_fillers hΘ hA χ P s⟩

end VerticalExt

end HomotopyHypothesis.Globular
