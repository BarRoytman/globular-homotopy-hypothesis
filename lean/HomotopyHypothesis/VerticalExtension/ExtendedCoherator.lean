import HomotopyHypothesis.VerticalExtension.ExtendedStages
import HomotopyHypothesis.PresentedComplexes.AdjoinPairs
import HomotopyHypothesis.PresentedComplexes.Colimit

/-!
# A presented extension extended by `𝓜`

This file formalizes the second half of the blueprint section `sec:verticalext-extended`:
`def:extended-coherator`, `def:extended-inclusion` and `lem:extended-coherator`. The stages it starts from are those of
`def:extended-stages`, formalized in `ExtendedStages.lean`, for a presented extension `𝓐` over `Θ`.

The presented extension `𝓐` extended by `𝓜` is the chosen colimit `𝓝₀(𝓜)` of the chain of the stages `𝓝_{0,n}`
and the steps `ϖ⁰_n` (`extendedCoherator`), with legs `ϖ⁰_{n,∞} : 𝓝_{0,n} → 𝓝₀(𝓜)` (`extendedLeg`). The inclusion of
`𝓜` is the morphism of presented extensions `i : 𝓜 → 𝓝₀(𝓜)` (`extendedInclusion`). Its morphism of globular extensions
is the mediating morphism with `i ∘ λ_n = ϖ⁰_{n,∞} ∘ i_n` for every `n ≥ 0` (`extendedInclusion_leg`), and its map of
generators sends the generator `g = (n, j)` of `𝓜` to `ϖ⁰_{n+1,∞}(ν_g)`. Lemma `lem:extended-coherator` says that `i`
is the only morphism of globular extensions with these equations (`extendedInclusion_unique`, part (a)), and that
every generator of `𝓝₀(𝓜)` is `ϖ⁰_{0,∞}(X₀)` for a generator `X₀` of `𝓐` or `i g` for a generator `g` of `𝓜`
(`extended_gen_cases`), but never both (`extended_gen_disjoint`), which is part (b).

The proofs are those of the blueprint. The formalization departs from it in the following points.
The morphism of globular extensions of `i` (`extendedInclusionMap`) and its map of generators
(`extendedInclusionGen`) are separate declarations, and each condition of a morphism of presented
extensions is a separate lemma. For injectivity on generators, the blueprint observes that `i(n, j)` is
the element `(n, ν_{(n,j)})` of the second summand of the generators of the chosen colimit, and that these
elements are distinct. The formalization reads `(n, j)` back from such an element (`colimNewIndex`), and
proves injectivity first for generators of possibly different arity tables and dimensions. In part (b)
of the lemma, the induction over the stages is the separate lemma `extendedLeg_gen_cases`.

## Background

Recall from `PresentedComplexes/Presented.lean` that a *presented extension* `𝓔` over `Θ`
(`PresentedExt Θ`, `def:presented-extension`) is a globular extension `𝓔.ext` with a base
`Θ → 𝓔.ext`, sets `𝓔.Gen T m` of generators of arity table `T` and dimension `m`, and, for every
generator `X`, an output `φ_X`, an `(m+1)`-cell of the representable `D^T_𝓔`, such that the outputs
present the base over the identity of `Θ`. A *morphism of presented extensions* `𝓔 → 𝓔'`
(`PresentedExt.Hom`, `def:presented-hom`) is a morphism `σ` of globular extensions (`map`) that
commutes with the bases, together with an injective map of generators (`gen`) such that
`φ_{σX} = ζ^σ_T(φ_X)`. Here `ζ^σ_T` is the comparison morphism `repCompare σ T`
(`def:representable-comparison`), and `Presheaf.cellOfRestrict σ _ ((repCompare σ T).app _ x)` is the
cell written `ζ^σ_T(x)`, read in the representable over the target. Such a morphism is *cellular*
(`PresentedExt.CellularHom`, `def:presented-cellular-hom`) if the outputs of the generators of `𝓔'`
that are not images present `σ` over the base of `𝓔`. The composite `τ ∘ σ` of morphisms of globular
extensions is `GlobularFunctor.comp τ σ`.

The morphism `base` is the morphism `λ : Θ → M` of globular extensions, and `P : RelCellular base` is a
presentation of `λ` as a relative cellular morphism (`def:rel-cellular`, `Cellular/Tower.lean`). It
consists of a cellular tower, with steps `F_n : 𝓜_n → 𝓜_{n+1}` (`P.tower.chain.step n`) and filler data
`K_n = (I_n, p_n, h_n)` (`P.tower.fillers n`), and of a colimit cocone under its chain with legs `λ_n`
(`P.cocone.leg n`) and `λ_0 = λ`. The generators of `P` are the pairs `g = (n, j)` with `j ∈ I_n`
(`P.tower.Gen`, `def:tower-generator`). The family `s` gives a globular sum structure `s_g`, of table
`T_g`, on the arity of each generator `g` (`P.genArity g`, an object of `Θ`). As in the blueprint, `𝓜`
also denotes the presented extension of `(P, s)` (`PresentedExt.ofRelCellular base P s`,
`def:presented-of-relcellular`): the globular extension `M` with base `λ` and one generator of arity
table `T_g` for each generator `g` of `P` (`PresentedExt.RelCellularGen.mk g`).

The *chosen colimit* of a chain of cellular morphisms of presented extensions `𝓔_n → 𝓔_{n+1}`
(`PresentedExt.chosenColim`, `PresentedExt.chosenColimLeg`, `def:chosen-chain-colimit`,
`PresentedComplexes/AdjoinPairs.lean`) is its colimit along a colimit cocone chosen once and for all. Its
generators of arity table `T` and dimension `m` form the disjoint union of the generators of `𝓔_0`
(`Sum.inl`) and of the pairs `(n, X')` with `X'` a generator of `𝓔_{n+1}` that is not the image of a
generator of `𝓔_n` (`Sum.inr`) (`def:presented-colimit-generators`). Its leg at `0` sends `X` to the
element `X` of the first summand, and its leg at `n+1` sends such an `X'` to `(n, X')`.

From `ExtendedStages.lean` (`def:extended-stages`) this file uses the stages `𝓝_{0,n}` (`extendedStage`),
with `𝓝_{0,0} = 𝓐`, for any presented extension `𝓐` over `Θ`;
the cellular steps `ϖ⁰_n : 𝓝_{0,n} → 𝓝_{0,n+1}` (`extendedStep`), whose map of generators is the
inclusion of the old generators; the morphisms of presented extensions `i_n : 𝓜_n → 𝓝_{0,n}`
(`extendedStageInclusion`), which satisfy `i_{n+1} ∘ F_n = ϖ⁰_n ∘ i_n`; and, for a generator `g = (n, j)`
of `P`, the new generator `ν_g` of `𝓝_{0,n+1}` (`extendedNewGen 𝓐 P s n j`), of arity table `T_g`, which is
the image under `i_{n+1}` of the new generator `j` of `𝓜_{n+1}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (𝓐 : PresentedExt Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The presented extension `𝓐` extended by `𝓜`** (blueprint `def:extended-coherator`). Let `Θ` be a
globular extension, `𝓐` a presented extension over `Θ`, `λ : Θ → M` a morphism of globular extensions, `P` a
presentation of `λ` as a relative cellular morphism, and `s` a family of globular sum structures `s_g` on the arities
of the generators `g` of `P`. The extension `𝓝₀(𝓜)` of `𝓐` by `𝓜` is the chosen colimit of the chain of the stages
`𝓝_{0,n}` (with `𝓝_{0,0} = 𝓐`) and the steps `ϖ⁰_n`, a presented extension over `Θ`. -/
noncomputable def extendedCoherator : PresentedExt Θ :=
  PresentedExt.chosenColim (extendedStage 𝓐 P s) (extendedStep 𝓐 P s)

/-- **The legs of `𝓐` extended by `𝓜`** (blueprint `def:extended-coherator`). Let `Θ` be a globular
extension, `𝓐` a presented extension over `Θ`, `λ : Θ → M` a morphism of globular extensions, `P` a presentation of
`λ` as a relative cellular morphism, and `s` a family of globular sum structures on the arities of the generators of
`P`. For `n ≥ 0`, the leg `ϖ⁰_{n,∞} : 𝓝_{0,n} → 𝓝₀(𝓜)` is the leg at `n` of the chosen colimit, a morphism of
presented extensions. -/
noncomputable def extendedLeg (n : Nat) : PresentedExt.Hom (extendedStage 𝓐 P s n) (extendedCoherator 𝓐 P s) :=
  PresentedExt.chosenColimLeg (extendedStage 𝓐 P s) (extendedStep 𝓐 P s) n

/-- The legs commute with the steps on generators: `ϖ⁰_{n+1,∞}(ϖ⁰_n X) = ϖ⁰_{n,∞}(X)` for every generator `X`
of `𝓝_{0,n}`. It is `lem:presented-colimit-steps` for the chain of the stages. -/
theorem extendedLeg_gen_succ (n : Nat) {T : Table} {m : Nat} (X : (extendedStage 𝓐 P s n).Gen T m) :
    (extendedLeg 𝓐 P s (n + 1)).gen ((extendedStep 𝓐 P s n).gen X) = (extendedLeg 𝓐 P s n).gen X :=
  PresentedExt.colimLeg_gen_succ _ _ _ _ n X

/-- The legs commute with the steps: `ϖ⁰_{n+1,∞} ∘ ϖ⁰_n = ϖ⁰_{n,∞}` as morphisms of globular extensions. It is
`lem:presented-colimit-steps` for the chain of the stages. -/
theorem extendedLeg_map_succ (n : Nat) :
    GlobularFunctor.comp (extendedLeg 𝓐 P s (n + 1)).map (extendedStep 𝓐 P s n).map = (extendedLeg 𝓐 P s n).map :=
  PresentedExt.colimLeg_map_succ _ _ _ _ n

/-- For a generator `g = (n, j)` of `P`, the generator `ϖ⁰_{n+1,∞}(ν_g)` of `𝓝₀(𝓜)` is the element
`(n, ν_g)` of the second summand of the generators of the chosen colimit
(`def:presented-colimit-generators` (3)). The element carries the proof that `ν_g` is not `ϖ⁰_n` of a
generator of `𝓝_{0,n}`. -/
theorem extendedLeg_gen_new (n : Nat) (j : (P.tower.fillers n).Index) :
    (extendedLeg 𝓐 P s (n + 1)).gen (extendedNewGen 𝓐 P s n j)
      = Sum.inr ⟨n, ⟨extendedNewGen 𝓐 P s n j, fun X hX =>
          PresentedExt.adjoinGen_old_ne_new _ (extendedFillerData 𝓐 P s n) (fun j => s ⟨n, j⟩) j X hX⟩⟩ := by
  have hn : ¬ ∃ X : (extendedStage 𝓐 P s n).Gen (s ⟨n, j⟩).table ((P.tower.fillers n).pair j).dim,
      (extendedStep 𝓐 P s n).gen X = extendedNewGen 𝓐 P s n j :=
    fun h => Exists.elim h (fun X hX =>
      PresentedExt.adjoinGen_old_ne_new _ (extendedFillerData 𝓐 P s n) (fun j => s ⟨n, j⟩) j X hX)
  exact PresentedExt.colimLegGen_succ_of_new _ _ n hn

/-- For a generator `X₀` of `𝓐 = 𝓝_{0,0}`, the generator `ϖ⁰_{0,∞}(X₀)` of `𝓝₀(𝓜)` is the element `X₀` of the
first summand of the generators of the chosen colimit, by definition. -/
theorem extendedLeg_gen_zero {T : Table} {m : Nat} (X₀ : (extendedStage 𝓐 P s 0).Gen T m) :
    (extendedLeg 𝓐 P s 0).gen X₀ = Sum.inl X₀ := rfl

/-! ### The inclusion of `𝓜` -/

/-- **The cocone of the inclusion of `𝓜`** (blueprint `def:extended-inclusion` (1)). The cocone
`(ϖ⁰_{n,∞} ∘ i_n)_{n ≥ 0}` under the chain of the tower of `P`, with vertex the globular extension of `𝓝₀(𝓜)`. Its
cocone condition is the first step of the blueprint proof of `def:extended-inclusion`. -/
noncomputable def extendedCocone : P.tower.chain.CoconeAt (C := extCat) (extendedCoherator 𝓐 P s).ext where
  leg n := GlobularFunctor.comp (extendedLeg 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map
  leg_step n := by
    -- By `lem:extended-steps` (b), `ϖ⁰_{n+1,∞} ∘ i_{n+1} ∘ F_n = ϖ⁰_{n+1,∞} ∘ ϖ⁰_n ∘ i_n`, and this composite
    -- is `ϖ⁰_{n,∞} ∘ i_n` by `lem:presented-colimit-steps`.
    show GlobularFunctor.comp (GlobularFunctor.comp (extendedLeg 𝓐 P s (n + 1)).map
        (extendedStageInclusion 𝓐 P s (n + 1)).map) (P.tower.chain.step n) = _
    refine Eq.trans (congrArg (GlobularFunctor.comp (extendedLeg 𝓐 P s (n + 1)).map)
      (extendedStageInclusion_step 𝓐 P s n)) ?_
    exact congrArg (fun G => GlobularFunctor.comp G (extendedStageInclusion 𝓐 P s n).map)
      (extendedLeg_map_succ 𝓐 P s n)

/-- The leg of `extendedCocone` at `n` is `ϖ⁰_{n,∞} ∘ i_n`, by definition. -/
theorem extendedCocone_leg (n : Nat) :
    (extendedCocone 𝓐 P s).leg n
      = GlobularFunctor.comp (extendedLeg 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map := rfl

/-- The morphism of globular extensions `M → 𝓝₀(𝓜)` of the inclusion `i` (blueprint `def:extended-inclusion` (2)):
the mediating morphism from the colimit cocone `(λ_n)_{n ≥ 0}` of `P` to the cocone `(ϖ⁰_{n,∞} ∘ i_n)_{n ≥ 0}`. -/
noncomputable def extendedInclusionMap : GlobularFunctor M (extendedCoherator 𝓐 P s).ext :=
  P.isColimit.desc (extendedCocone 𝓐 P s)

/-- The defining equation `i ∘ λ_n = ϖ⁰_{n,∞} ∘ i_n` of the mediating morphism, for every `n ≥ 0`. -/
theorem extendedInclusionMap_leg (n : Nat) :
    GlobularFunctor.comp (extendedInclusionMap 𝓐 P s) (P.cocone.leg n)
      = GlobularFunctor.comp (extendedLeg 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map :=
  P.isColimit.desc_leg (extendedCocone 𝓐 P s) n

/-- The map of generators of the inclusion `i` (blueprint `def:extended-inclusion` (2)): the generator `g = (n, j)`
of `𝓜` goes to `ϖ⁰_{n+1,∞}(ν_g)`. -/
noncomputable def extendedInclusionGen :
    {T : Table} → {m : Nat} → PresentedExt.RelCellularGen P s T m → (extendedCoherator 𝓐 P s).Gen T m
  | _, _, PresentedExt.RelCellularGen.mk r => (extendedLeg 𝓐 P s (r.1 + 1)).gen (extendedNewGen 𝓐 P s r.1 r.2)

/-- Reads the generator `(n, j)` of `P` back from a generator of `𝓝₀(𝓜)`. An element `(n, X')` of the
second summand with `X' = ν_{(n,j)}` gives `(n, j)`, and every other generator gives nothing. It serves
only to prove that the map of generators of `i` is injective. -/
noncomputable def colimNewIndex {T : Table} {m : Nat} :
    (extendedCoherator 𝓐 P s).Gen T m → Option (Σ a : Nat, (P.tower.fillers a).Index)
  | Sum.inl _ => none
  | Sum.inr q => Option.map (fun j => ⟨q.1, j⟩)
      ((extendedStage 𝓐 P s q.1).adjoinIndex (extendedFillerData 𝓐 P s q.1) (fun j => s ⟨q.1, j⟩) q.2.val)

/-- The generator `(n, j)` read back from `ϖ⁰_{n+1,∞}(ν_{(n,j)})` is `(n, j)`. -/
theorem colimNewIndex_new (n : Nat) (j : (P.tower.fillers n).Index) :
    colimNewIndex 𝓐 P s ((extendedLeg 𝓐 P s (n + 1)).gen (extendedNewGen 𝓐 P s n j)) = some ⟨n, j⟩ := by
  rw [extendedLeg_gen_new]
  rfl

/-- The map of generators of `i` is injective across tables and dimensions: if two generators `g` and
`g'` of `𝓜`, of arity tables `T`, `T'` and dimensions `m`, `m'`, have images that are equal as elements
of the disjoint union over all tables and dimensions, then `(T, m, g) = (T', m', g')`. -/
theorem extendedInclusionGen_sigma_injective {T T' : Table} {m m' : Nat}
    (g : PresentedExt.RelCellularGen P s T m) (g' : PresentedExt.RelCellularGen P s T' m')
    (h : (⟨T, m, extendedInclusionGen 𝓐 P s g⟩ : Σ T : Table, Σ m : Nat, (extendedCoherator 𝓐 P s).Gen T m)
      = ⟨T', m', extendedInclusionGen 𝓐 P s g'⟩) :
    (⟨T, m, g⟩ : Σ T : Table, Σ m : Nat, PresentedExt.RelCellularGen P s T m) = ⟨T', m', g'⟩ := by
  cases g with
  | mk r =>
    cases g' with
    | mk r' =>
      cases r with
      | mk a j =>
        cases r' with
        | mk a' j' =>
          -- Both images are elements of the second summand; reading back gives `(a, j) = (a', j')`.
          have hc : colimNewIndex 𝓐 P s ((extendedLeg 𝓐 P s (a + 1)).gen (extendedNewGen 𝓐 P s a j))
              = colimNewIndex 𝓐 P s ((extendedLeg 𝓐 P s (a' + 1)).gen (extendedNewGen 𝓐 P s a' j')) :=
            congrArg (fun z : Σ T : Table, Σ m : Nat, (extendedCoherator 𝓐 P s).Gen T m =>
              colimNewIndex 𝓐 P s z.2.2) h
          rw [colimNewIndex_new, colimNewIndex_new] at hc
          have hk : (⟨a, j⟩ : Σ a : Nat, (P.tower.fillers a).Index) = ⟨a', j'⟩ := Option.some.inj hc
          cases hk
          rfl

/-- The map of generators of `i` is injective, for generators of a fixed arity table and dimension. -/
theorem extendedInclusionGen_injective {T : Table} {m : Nat} :
    Function.Injective (@extendedInclusionGen Θ M base 𝓐 P s T m) := by
  intro g g' h
  have h1 := extendedInclusionGen_sigma_injective 𝓐 P s g g'
    (congrArg (fun x => (⟨T, m, x⟩ : Σ T : Table, Σ m : Nat, (extendedCoherator 𝓐 P s).Gen T m)) h)
  have h2 : (⟨m, g⟩ : Σ m : Nat, PresentedExt.RelCellularGen P s T m) = ⟨m, g'⟩ := eq_of_heq (Sigma.mk.inj h1).2
  exact eq_of_heq (Sigma.mk.inj h2).2

/-- The inclusion `i` keeps outputs: for a generator `g` of `𝓜` of arity table `T`,
`φ_{i g} = ζ^i_T(φ_g)` in `D^T_{𝓝₀(𝓜)}`. This is the last step of the blueprint proof of
`def:extended-coherator`. -/
theorem extendedInclusionGen_output {T : Table} {m : Nat} (g : PresentedExt.RelCellularGen P s T m) :
    (extendedCoherator 𝓐 P s).output (extendedInclusionGen 𝓐 P s g)
      = Presheaf.cellOfRestrict (extendedInclusionMap 𝓐 P s) (tableRep (extendedCoherator 𝓐 P s).ext T).val
          ((repCompare (extendedInclusionMap 𝓐 P s) T).app _
            ((PresentedExt.ofRelCellular base P s).output g)) := by
  cases g with
  | mk r =>
    cases r with
    | mk a j =>
      -- First, `φ_{ϖ⁰_{a+1,∞}(ν)} = ζ^{ϖ⁰_{a+1,∞}}_T(φ_ν)` and `φ_ν = ζ^{i_{a+1}}_T(ψ^{a+1}_j)`, since `ϖ⁰_{a+1,∞}`
      -- and `i_{a+1}` are morphisms of presented extensions and `i_{a+1}` sends the new generator `j` to `ν`.
      refine Eq.trans ((extendedLeg 𝓐 P s (a + 1)).output_gen
        ((extendedStageInclusion 𝓐 P s (a + 1)).gen (PresentedExt.TowerStageGen.new j))) ?_
      refine Eq.trans (congrArg (fun x => Presheaf.cellOfRestrict (extendedLeg 𝓐 P s (a + 1)).map
        (tableRep (extendedCoherator 𝓐 P s).ext _).val ((repCompare (extendedLeg 𝓐 P s (a + 1)).map _).app _ x))
        ((extendedStageInclusion 𝓐 P s (a + 1)).output_gen (PresentedExt.TowerStageGen.new j))) ?_
      -- Second, comparison morphisms compose, and `ϖ⁰_{a+1,∞} ∘ i_{a+1} = i ∘ λ_{a+1}`.
      refine Eq.trans (cellOfRestrict_repCompare_comp (extendedLeg 𝓐 P s (a + 1)).map
        (extendedStageInclusion 𝓐 P s (a + 1)).map _ _) ?_
      refine Eq.trans (congrArg (fun G : GlobularFunctor (P.tower.chain.obj (a + 1)) (extendedCoherator 𝓐 P s).ext =>
        Presheaf.cellOfRestrict G (tableRep (extendedCoherator 𝓐 P s).ext _).val ((repCompare G _).app _
          (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))))
        (extendedInclusionMap_leg 𝓐 P s (a + 1)).symm) ?_
      refine Eq.trans (cellOfRestrict_repCompare_comp (extendedInclusionMap 𝓐 P s) (P.cocone.leg (a + 1)) _
        (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))).symm ?_
      -- Finally, `ζ^{λ_{a+1}}_T(ψ^{a+1}_j) = φ_g` by `lem:tower-stage-leg` (2).
      exact congrArg (fun x => Presheaf.cellOfRestrict (extendedInclusionMap 𝓐 P s)
        (tableRep (extendedCoherator 𝓐 P s).ext _).val ((repCompare (extendedInclusionMap 𝓐 P s) _).app _ x))
        (PresentedExt.towerStageLeg_output P s (a + 1) (PresentedExt.TowerStageGen.new j)).symm

/-- **The inclusion of `𝓜`** (blueprint `def:extended-inclusion` (2)). Let `Θ` be a globular extension, `𝓐` a
presented extension over `Θ`, `λ : Θ → M` a morphism of globular extensions, `P` a presentation of `λ` as a relative
cellular morphism, with colimit cocone `(λ_n)_{n ≥ 0}`, and `s` a family of globular sum structures `s_g` on the
arities of the generators `g` of `P`. The inclusion of `𝓜` is the morphism of presented extensions `i : 𝓜 → 𝓝₀(𝓜)`
whose morphism of globular extensions is the mediating morphism with `i ∘ λ_n = ϖ⁰_{n,∞} ∘ i_n` for every `n ≥ 0`, and
whose map of generators sends the generator `g = (n, j)` of `𝓜` to `i g = ϖ⁰_{n+1,∞}(ν_g)`. -/
noncomputable def extendedInclusion :
    PresentedExt.Hom (PresentedExt.ofRelCellular base P s) (extendedCoherator 𝓐 P s) where
  map := extendedInclusionMap 𝓐 P s
  -- The base of `𝓜` is `λ = λ_0`, and `i ∘ λ_0 = ϖ⁰_{0,∞} ∘ i_0` is the base of `𝓝₀(𝓜)` by definition.
  base_comp := by
    refine Eq.trans (congrArg (GlobularFunctor.comp (extendedInclusionMap 𝓐 P s)) P.leg_zero.symm) ?_
    refine Eq.trans (extendedInclusionMap_leg 𝓐 P s 0) ?_
    rfl
  gen := extendedInclusionGen 𝓐 P s
  gen_injective h := extendedInclusionGen_injective 𝓐 P s h
  output_gen := extendedInclusionGen_output 𝓐 P s

/-- The morphism of globular extensions of `i` is `extendedInclusionMap`, by definition. -/
theorem extendedInclusion_map : (extendedInclusion 𝓐 P s).map = extendedInclusionMap 𝓐 P s := rfl

/-- The inclusion `i` sends the generator `g = (n, j)` of `𝓜` to `ϖ⁰_{n+1,∞}(ν_g)`, by definition. -/
theorem extendedInclusion_gen (r : P.tower.Gen) :
    (extendedInclusion 𝓐 P s).gen (PresentedExt.RelCellularGen.mk r)
      = (extendedLeg 𝓐 P s (r.1 + 1)).gen (extendedNewGen 𝓐 P s r.1 r.2) := rfl

/-! ### The inclusion of `𝓜` and the generators of `𝓝₀(𝓜)` -/

/-- The defining equation of the inclusion: `i ∘ λ_n = ϖ⁰_{n,∞} ∘ i_n` for every `n ≥ 0`, as morphisms of
globular extensions `𝓜_n → 𝓝₀(𝓜)`. Together with `extendedInclusion_unique` (`lem:extended-coherator` (a)),
it characterizes the morphism of globular extensions of `i`. -/
theorem extendedInclusion_leg (n : Nat) :
    GlobularFunctor.comp (extendedInclusion 𝓐 P s).map (P.cocone.leg n)
      = GlobularFunctor.comp (extendedLeg 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map :=
  extendedInclusionMap_leg 𝓐 P s n

/-- **Uniqueness of the inclusion of `𝓜`** (blueprint `lem:extended-coherator` (a)). Let `Θ` be a globular
extension, `𝓐` a presented extension over `Θ`, `λ : Θ → M` a morphism of globular extensions, `P` a presentation of
`λ` as a relative cellular morphism, with colimit cocone `(λ_n)_{n ≥ 0}`, and `s` a family of globular sum structures
on the arities of the generators of `P`. Let `U : M → 𝓝₀(𝓜)` be a morphism of globular extensions such that
`U ∘ λ_n = ϖ⁰_{n,∞} ∘ i_n` for every `n ≥ 0`. Then `U` is the morphism of globular extensions of `i`. -/
theorem extendedInclusion_unique (U : GlobularFunctor M (extendedCoherator 𝓐 P s).ext)
    (hU : ∀ n : Nat, GlobularFunctor.comp U (P.cocone.leg n)
      = GlobularFunctor.comp (extendedLeg 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map) :
    U = (extendedInclusion 𝓐 P s).map :=
  P.isColimit.hom_ext U (extendedInclusionMap 𝓐 P s)
    (fun n => Eq.trans (hU n) (extendedInclusionMap_leg 𝓐 P s n).symm)

/-- The induction over the stages in the proof of `lem:extended-coherator` (b): for every `n ≥ 0` and
every generator `X` of `𝓝_{0,n}` of arity table `T` and dimension `m`, the generator `ϖ⁰_{n,∞}(X)` is
`ϖ⁰_{0,∞}(X₀)` for some generator `X₀` of `𝓐` of arity table `T` and dimension `m`, or `i g` for some
generator `g` of `𝓜` of arity table `T` and dimension `m`. -/
theorem extendedLeg_gen_cases : ∀ (n : Nat) {T : Table} {m : Nat} (X : (extendedStage 𝓐 P s n).Gen T m),
    (∃ X₀ : 𝓐.Gen T m, (extendedLeg 𝓐 P s 0).gen X₀ = (extendedLeg 𝓐 P s n).gen X) ∨
      ∃ g : PresentedExt.RelCellularGen P s T m, (extendedInclusion 𝓐 P s).gen g = (extendedLeg 𝓐 P s n).gen X
  | 0, _, _, X => Or.inl ⟨X, rfl⟩
  -- A generator of `𝓝_{0,n}` read in `𝓝_{0,n+1}`: `ϖ⁰_{n+1,∞}(ϖ⁰_n X) = ϖ⁰_{n,∞}(X)`, and induction applies.
  | n + 1, _, _, PresentedExt.AdjoinGen.old X => by
    have e : (extendedLeg 𝓐 P s (n + 1)).gen (PresentedExt.AdjoinGen.old X) = (extendedLeg 𝓐 P s n).gen X :=
      extendedLeg_gen_succ 𝓐 P s n X
    rw [e]
    exact extendedLeg_gen_cases n X
  -- The new generator `ν_{(n,j)}`: its image `ϖ⁰_{n+1,∞}(ν_{(n,j)})` is `i(n, j)` by definition.
  | n + 1, _, _, PresentedExt.AdjoinGen.new j => Or.inr ⟨PresentedExt.RelCellularGen.mk ⟨n, j⟩, rfl⟩

/-- **The generators of `𝓝₀(𝓜)`** (blueprint `lem:extended-coherator` (b), first statement). Let `Θ` be a
globular extension, `𝓐` a presented extension over `Θ`, `λ : Θ → M` a morphism of globular extensions, `P` a
presentation of `λ` as a relative cellular morphism, and `s` a family of globular sum structures on the arities of the
generators of `P`. Let `T` be a table, `m ≥ 0`, and `W` a generator of `𝓝₀(𝓜)` of arity table `T` and dimension `m`.
Then `W = ϖ⁰_{0,∞}(X₀)` for some generator `X₀` of `𝓐` of arity table `T` and dimension `m`, or `W = i g` for some
generator `g` of `𝓜` of arity table `T` and dimension `m`. -/
theorem extended_gen_cases {T : Table} {m : Nat} (W : (extendedCoherator 𝓐 P s).Gen T m) :
    (∃ X₀ : 𝓐.Gen T m, (extendedLeg 𝓐 P s 0).gen X₀ = W) ∨
      ∃ g : PresentedExt.RelCellularGen P s T m, (extendedInclusion 𝓐 P s).gen g = W := by
  -- Every generator of the chosen colimit is `ϖ⁰_{n,∞}(X)` for some stage `n` (`thm:presented-colimit` (c)).
  obtain ⟨n, X, hX⟩ := PresentedExt.colimLeg_gen_surjective _ _ _ _ W
  rw [← hX]
  exact extendedLeg_gen_cases 𝓐 P s n X

/-- **The two kinds of generators of `𝓝₀(𝓜)` are disjoint** (blueprint `lem:extended-coherator` (b), second
statement). Let `Θ` be a globular extension, `𝓐` a presented extension over `Θ`, `λ : Θ → M` a morphism of globular
extensions, `P` a presentation of `λ` as a relative cellular morphism, and `s` a family of globular sum structures on
the arities of the generators of `P`. Let `T` be a table and `m ≥ 0`. Then `ϖ⁰_{0,∞}(X₀) ≠ i g` for every generator
`X₀` of `𝓐` and every generator `g` of `𝓜`, both of arity table `T` and dimension `m`. -/
theorem extended_gen_disjoint {T : Table} {m : Nat} (X₀ : 𝓐.Gen T m)
    (g : PresentedExt.RelCellularGen P s T m) :
    (extendedLeg 𝓐 P s 0).gen X₀ ≠ (extendedInclusion 𝓐 P s).gen g := by
  cases g with
  | mk r =>
    -- The generator `ϖ⁰_{0,∞}(X₀)` lies in the first summand of the generators of the chosen colimit, and
    -- `i g` lies in the second.
    intro h
    have h' : (Sum.inl X₀ : (extendedCoherator 𝓐 P s).Gen _ _)
        = (extendedLeg 𝓐 P s (r.1 + 1)).gen (extendedNewGen 𝓐 P s r.1 r.2) := h
    rw [extendedLeg_gen_new] at h'
    cases h'

end VerticalExt

end HomotopyHypothesis.Globular
