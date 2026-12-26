import HomotopyHypothesis.AraCoherator.Truncation
import HomotopyHypothesis.AraCoherator.Generators
import HomotopyHypothesis.PresentedComplexes.EnlargeTables

/-!
# Truncated cells over the formal coherences

This file formalizes the second part of the section "Truncation in representables" of the
chapter "Ara coherators" (blueprint `sec:aracoherators-truncation`), namely
`lem:truncated-formal-pairs`, one theorem for each of its three parts. Let `Θ` be a globular
completion, `𝒜` and `E` presented extensions over `Θ`, `(υ, γ) : 𝒜 → E` a morphism of presented
extensions, `U` a table, `m ≥ 0` and `V = U_{≤m+1}`. If the generators of `𝒜` have the dimension
property, every `m`-cell `c` of `D^U_E` over `im γ` is `ϱ̂_{m+1}(υ(c₀))` for some `m`-cell `c₀` of
`D^V_𝒜` (`exists_truncated`, part (a)); this cell `c₀` is unique (`truncated_unique`, part (b)); and
two `m`-cells of `D^V_𝒜` whose images under `ϱ̂_{m+1} ∘ υ` are parallel are themselves parallel
(`parallel_of_truncated`, part (c)). Parts (b) and (c) need no dimension property. The chosen
fillers of `ChosenFillers.lean` (`sec:aracoherators-chosen`) are defined from these lifts.

Each proof combines the corresponding part of `thm:truncation-models` for the truncation morphism
`ϱ̂_{m+1}` of `E` with `thm:enlarge` for the map `z ↦ υ(z)`, applied to the representable complex
of `V` over `𝒜` (`thm:representable-complex`) and to the comparison morphism `ζ^υ_V`, which
exhibits `D^V_E` as a free model on `D^V_𝒜` along `υ` (`thm:representable-comparison-free` (b)).
Part (a) lifts one cell at a time, and parts (b) and (c) hold for all `m`-cells of `D^V_𝒜`,
without the hypothesis that their images are over `im γ`. The admissibility of a lifted pair, that
is `dim V ≤ m + 1`, is not part of these statements: it is `Table.dim_truncate_le`
(`lem:table-truncate-dim`), which `ChosenFillers.lean` applies where it needs it
(`rem:truncated-formal-pairs-admissible`).

## Background

The predicate `IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A
presented extension `E : PresentedExt Θ` (`def:presented-extension`) is a globular extension `E.ext`
with sets of generators and their outputs; a morphism `ι : PresentedExt.Hom 𝓐 E`
(`def:presented-hom`) is the pair `(υ, γ)`, with `υ = ι.map` the morphism of globular extensions
and `γ = ι.gen` the injective maps of generators. The representable `D^U_E` of the table `U` is
`tableRep E U` (`def:table-representable`). For a cell `z` of `D^V_𝒜`, `repCompareCell ι.map V z`
is the image `υ(z)`: the value `ζ^υ_V(z)` of the comparison morphism, read as a cell of `D^V_E`
(`PresentedComplexes/RepCellImage.lean`, `def:repcell-image`). The source truncation `U_{≤q}` is `U.truncate q`
(`def:table-truncate`), and the truncation morphism `ϱ̂_q : D^{U_{≤q}}_E → D^U_E` is
`truncRep E U q` (`Truncation.lean`, `def:truncation-morphism`), the morphism of models named by
the generating cells of the truncation family of `U` at `q`. The predicate `IsOverFormal ι ⟨m, c⟩`
(`Generators.lean`, `def:formal-coherences-of-extension`) says that the `m`-cell `c` is over
`im γ`: every generator of an occurrence of `c` lies in the image of `γ`. The predicate
`HasDimensionProperty` (`def:generator-dimension-property`) says that `dim T ≤ n + 1` for every
generator of arity table `T` and dimension `n` of a set. The predicate `Parallel E m y y'`
(`def:parallel-pair`) holds when `m = 0`, and otherwise when `y` and `y'` have the same source and
the same target.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace AraCoherator

/-- **Truncated cells over the formal coherences**, existence (blueprint
`lem:truncated-formal-pairs` (a)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `E` a presented extension over `Θ`,
`(υ, γ) : 𝒜 → E` (written `ι`) a morphism of presented extensions, `U` a table, `m ≥ 0`, and `c` an
`m`-cell of `D^U_E` over `im γ`. Then there is an `m`-cell `c₀` of `D^{U_{≤m+1}}_𝒜` with
`ϱ̂_{m+1}(υ(c₀)) = c`. -/
theorem exists_truncated (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (ι : PresentedExt.Hom 𝓐 E) (U : Table)
    {m : Nat} (c : (tableRep E.ext U).val.Cell m) (hc : IsOverFormal ι ⟨m, c⟩) :
    ∃ c₀ : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m,
      (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀) = c := by
  -- The formal coherences have the dimension property (`lem:formal-dimension-property`) and
  -- `m < m + 1`, so `c` lifts along `ϱ̂_{m+1}` to an `m`-cell `ĉ` of `D^{U_{≤m+1}}_E` over `im γ`
  -- (thm:truncation-models (b)).
  refine Exists.elim (E.exists_truncRep_preimage hΘ (hasDimensionProperty_formal hA ι) U
    (Nat.lt_succ_self m) c hc) (fun ĉ hĉ => ?_)
  -- A cell over `im γ` is `υ(z)` for a cell `z` of `D^{U_{≤m+1}}_𝒜` (thm:enlarge (c)); the
  -- comparison keeps dimensions, so `z` is an `m`-cell.
  have hz := (ι.mem_range_freeUnit_iff hΘ (tableRepComplex 𝓐.ext (U.truncate (m + 1)))
    (isFreeModel_repCompare ι.map (U.truncate (m + 1))) ⟨m, ĉ⟩).2 hĉ.right
  refine Exists.elim hz (fun z hz' => ?_)
  cases z with
  | mk k z =>
    have h1 := Sigma.mk.inj hz'
    cases h1 with
    | intro hk hzz =>
      subst hk
      have h2 : ĉ = repCompareCell ι.map (U.truncate (m + 1)) z := eq_of_heq hzz
      exact ⟨z, Eq.trans (congrArg (fun t => (truncRep E.ext U (m + 1)).app _ t) h2.symm) hĉ.left⟩

/-- **Truncated cells over the formal coherences**, uniqueness (blueprint
`lem:truncated-formal-pairs` (b)). Let `Θ` be a globular completion, `𝒜` and `E` presented
extensions over `Θ`, `(υ, γ) : 𝒜 → E` (written `ι`) a morphism of presented extensions, `U` a table
and `m ≥ 0`. If `c₀` and `c₀'` are `m`-cells of `D^{U_{≤m+1}}_𝒜` with
`ϱ̂_{m+1}(υ(c₀)) = ϱ̂_{m+1}(υ(c₀'))`, then `c₀ = c₀'`. Both maps are injective on `m`-cells:
`ϱ̂_{m+1}` by `thm:truncation-models` (a), and `z ↦ υ(z)` by `thm:enlarge` (a). -/
theorem truncated_unique (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat}
    (c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m)
    (h : (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀)
      = (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀')) : c₀ = c₀' :=
  repCompareCell_injective hΘ ι (U.truncate (m + 1)) m (E.truncRep_injective hΘ U (m + 1) m h)

/-- **Truncated cells over the formal coherences**, parallelism (blueprint
`lem:truncated-formal-pairs` (c)). Let `Θ` be a globular completion, `𝒜` and `E` presented
extensions over `Θ`, `(υ, γ) : 𝒜 → E` (written `ι`) a morphism of presented extensions, `U` a table
and `m ≥ 0`. If `c₀` and `c₀'` are `m`-cells of `D^{U_{≤m+1}}_𝒜` such that `ϱ̂_{m+1}(υ(c₀))` and
`ϱ̂_{m+1}(υ(c₀'))` are parallel, then `c₀` and `c₀'` are parallel. -/
theorem parallel_of_truncated (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat}
    (c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m)
    (h : Parallel E.ext m ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀))
      ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀'))) :
    Parallel 𝓐.ext m c₀ c₀' := by
  -- `υ(c₀)` and `υ(c₀')` are parallel (thm:truncation-models (c)).
  have hp := E.parallel_of_truncRep hΘ U (m + 1) _ _ h
  -- Case split on `m`. For `m = k + 1`, `υ` commutes with sources and targets, and is injective
  -- on `n`-cells (thm:enlarge (a)).
  cases m with
  | zero => exact True.intro
  | succ k =>
    have hinj := repCompareCell_injective hΘ ι (U.truncate (k + 1 + 1)) k
    exact ⟨hinj (Eq.trans (repCompareCell_src ι.map _ c₀)
        (Eq.trans hp.left (repCompareCell_src ι.map _ c₀').symm)),
      hinj (Eq.trans (repCompareCell_tgt ι.map _ c₀)
        (Eq.trans hp.right (repCompareCell_tgt ι.map _ c₀').symm))⟩

end AraCoherator

end HomotopyHypothesis.Globular
