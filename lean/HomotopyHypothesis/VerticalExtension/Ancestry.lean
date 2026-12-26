import HomotopyHypothesis.VerticalExtension.Stages
import HomotopyHypothesis.VerticalTable.Table

/-!
# Ancestors and generations

This file formalizes the section "Ancestors and generations" of the chapter "The vertical extension"
(`sec:verticalext-ancestry`): ancestries and their two properties, exactness and bounded tables (`def:ancestry`), the
next ancestry of an ancestry of a stage (`def:vertical-step-ancestry`), the ancestries `α_r` of the stages of the
vertical extension (`def:vertical-ancestry`), and the properties of these ancestries (`lem:vertical-ancestry` and
`lem:vertical-ancestry-filler`).

An ancestry `α` of a presented extension `E` over a presented extension `𝓜` assigns to every generator `W` of
`E` an ancestor `ancestor(W)`, which is a generator of `𝓜` or none, and a generation `generation(W)`, a natural
number. The ancestry `α_0` of `𝓐` extended by `𝓜` gives the generator `i g` the ancestor `g`, every other generator no
ancestor, and every generator the generation `0`. The next ancestry of an ancestry `α` of a stage gives `σW` the
ancestor and the generation of `W`, and gives the new generator `V_new(X, S)` of a due marked generator `(X, S)` the
ancestor of `X` and the generation of `X` plus one. The ancestry `α_{r+1}` is the next ancestry of `α_r`. Lemma
`lem:vertical-ancestry` says that `α_r` is exact for `υ_r`, that `α_{r+k}(ϖ_{r,r+k} W) = α_r(W)`, and that `α_r` has
bounded tables. Lemma `lem:vertical-ancestry-filler` says that a vertical filler `V` of `(X, S)` at the stage `r`
satisfies `α_r(V) = (ancestor(X), generation(X) + 1)`.

The proofs are those of the blueprint, and the formalization departs from it in the following points.
The ancestor is an optional value, either none or a triple of a table `T'`, a number `n'` and a generator in
`Gen^𝓜_{T',n'}`, and an ancestry carries no condition; exactness and bounded tables are separate
predicates (`rem:ancestry-encoding`). The ancestor of a generator `W` of `𝓝₀(𝓜)` is a generator `g` with
`i g = W` chosen when one exists (`rem:extended-ancestry-choice`). No proof in this file needs the
uniqueness of `g`: the triple records the table of `W` itself, so the bound of tables at the stage `0` holds
with equality, and exactness at the stage `0` uses only `lem:extended-coherator` (b). The cases `r = 0` of
parts (a) and (c) of `lem:vertical-ancestry` are the separate theorems `extendedAncestry_isExact` and
`extendedAncestry_boundedTables`, and part (b) is one conjunction of the equation of ancestors and the
equation of generations. The blueprint proof of `lem:vertical-ancestry-filler` splits the vertical fillers
of the next stage by `lem:vertical-step-vertical` (a) (`Stage.next_verticalFiller_gen`); that a new
generator has no vertical filler holds here by the definition of the vertical fillers of the next stage.
The three kinds of generators of a stage (`rem:vertical-ancestry-kinds`) are not formalized.

The main declarations are `Ancestry`, `Ancestry.IsExact`, `Ancestry.BoundedTables`, `extendedAncestry`,
`Stage.nextAncestry`, `stageAncestry`, `stageAncestry_isExact`, `stageAncestry_stageHom`,
`stageAncestry_boundedTables` and `stageAncestry_verticalFiller`. The theorems `extendedAncestry_ancestor`,
`stageAncestry_ancestor_old`, `stageAncestry_generation_old`, `stageAncestry_ancestor_new` and
`stageAncestry_generation_new` are unfolding equations with no blueprint node of their own.

## Background

A presented extension `E` over `Θ` (`PresentedExt Θ`, `PresentedComplexes/Presented.lean`, `def:presented-extension`)
is a globular extension with a base `Θ → E.ext` and sets `E.Gen T n` of generators of arity table `T` and dimension
`n`, each with an output, such that the outputs present the base. A morphism of presented extensions `σ : E → E'`
(`PresentedExt.Hom`, `def:presented-hom`) is a morphism of globular extensions commuting with the bases together with
an injective map of generators `σ.gen` that keeps arity tables, dimensions and outputs. A generator `W` of `E` is a
formal coherence along a morphism `υ : 𝓐 → E` from `𝓐` if `W = υ X₀` for a generator `X₀` of `𝓐`
(`AraCoherator.FormalGen υ T n W`, `def:formal-coherences-of-extension`).

The variables are those of the chapter: `P : RelCellular base` is a presentation of `λ = base : Θ → M` as a relative
cellular morphism by a cellular tower (`def:rel-cellular`), `s` assigns a globular sum structure to the arity of every
generator of `P` (`def:globular-sum-structure`), and `𝓜` is the presented extension
`PresentedExt.ofRelCellular base P s` of `(P, s)`, whose generators form the sets
`PresentedExt.RelCellularGen P s T n` (`def:presented-of-relcellular`). From `ExtendedCoherator.lean`
(`def:extended-coherator`, `def:extended-inclusion`): `extendedCoherator 𝓐 P s` is `𝓐` extended by `𝓜`, written
`𝓝₀(𝓜)`, `extendedLeg 𝓐 P s 0` is its leg `ϖ⁰_{0,∞} : 𝓐 → 𝓝₀(𝓜)`, and `extendedInclusion 𝓐 P s` is the inclusion
`i : 𝓜 → 𝓝₀(𝓜)`.

From `Stage.lean`: for a globular completion `Θ` (`hΘ : IsCompletion Θ`, `def:completion`), a stage for vertical fillers
`st : Stage χ` (`def:vertical-stage`) is a quadruple `(E, υ, Φ, V)` with `E = st.ext`, `υ = st.fromCoherator`,
`Φ = st.fillers`, and `V = st.verticalFiller`, which sends a marked generator `(X, S)`, with `X ∈ Gen_{T,n}`, to its
vertical filler in `Gen_{U_S,n+1}` or to none; here `U_S` is the vertical table `S.verticalTable` of the marking `S` of
`T` (`def:vertical-table`). An element `i : st.DueIndex` is a marked generator `(i.gen, i.marking)` due for a vertical
filler (`def:vertical-due`). The next stage `st.next` has the extension `st.nextExt` obtained by adjoining the due
vertical pairs (`def:vertical-step-components`, `def:adjoin-pairs`). Its generators are `AdjoinGen.old W`, the image
`σW` of a generator `W` of `E` under the step `σ`, and `AdjoinGen.new i`, the new generator `V_new(X, S)`
(`st.newVertical i`) of a due `i = (X, S)`. From `Stages.lean` (`def:vertical-stages`): `stage hΘ hA χ P s r` is the
stage `(𝓝_r, υ_r, Φ_r, V_r)`, `stageStep hΘ hA χ P s r` is the step `ϖ_r : 𝓝_r → 𝓝_{r+1}`, and
`stageHom hΘ hA χ P s r k` is the composite `ϖ_{r,r+k} : 𝓝_r → 𝓝_{r+k}` of the steps (`def:vertical-step-composites`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

/-- **Ancestries** (blueprint `def:ancestry` (1)). Let `Θ` be a globular extension and `E`, `𝓜` presented
extensions over `Θ`. An ancestry `α` of `E` over `𝓜` assigns to every table `T`, every `n ≥ 0` and every
generator `W ∈ Gen^E_{T,n}` an ancestor `ancestor(W)`, which is a generator of `𝓜` of some arity table and some
dimension or none, and a generation `generation(W) ∈ ℕ`. The ancestor is encoded as an optional triple
`⟨T', n', g⟩` with `g ∈ Gen^𝓜_{T',n'}` (`rem:ancestry-encoding`). -/
structure Ancestry (𝓜 E : PresentedExt Θ) : Type where
  /-- The ancestor of a generator, or none. -/
  ancestor : {T : Table} → {n : Nat} → E.Gen T n → Option (Σ T' : Table, Σ n' : Nat, 𝓜.Gen T' n')
  /-- The generation of a generator. -/
  generation : {T : Table} → {n : Nat} → E.Gen T n → Nat

/-- **Exact ancestries** (blueprint `def:ancestry` (2)). Let `Θ` be a globular extension, `𝓐`, `E` and `𝓜`
presented extensions over `Θ`, `α` an ancestry of `E` over `𝓜`, and `υ : 𝓐 → E` a morphism of presented extensions
from `𝓐`. The ancestry `α` is exact for `υ` if every generator `W` of `E` has no ancestor if and only if `W` is a
formal coherence of `E` along `υ`. The Lean variable `ι` is `υ`. -/
def Ancestry.IsExact {𝓐 𝓜 E : PresentedExt Θ} (A : Ancestry 𝓜 E)
    (ι : PresentedExt.Hom 𝓐 E) : Prop :=
  ∀ {T : Table} {n : Nat} (W : E.Gen T n), A.ancestor W = none ↔ AraCoherator.FormalGen ι T n W

/-- **Ancestries with bounded tables** (blueprint `def:ancestry` (3)). Let `Θ` be a globular extension, `E` and
`𝓜` presented extensions over `Θ`, and `α` an ancestry of `E` over `𝓜`. The ancestry `α` has bounded tables if
every generator `W ∈ Gen^E_{T,n}` with an ancestor `g ∈ Gen^𝓜_{T₀,n₀}` satisfies
`dim T ≤ dim T₀ + generation(W)`. -/
def Ancestry.BoundedTables {𝓜 E : PresentedExt Θ} (A : Ancestry 𝓜 E) : Prop :=
  ∀ {T : Table} {n : Nat} (W : E.Gen T n) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀),
    A.ancestor W = some ⟨T₀, n₀, g⟩ → T.dim ≤ T₀.dim + A.generation W

variable {M : GlobularExtension} {base : GlobularFunctor Θ M}

open Classical in
/-- **The ancestry of `𝓐` extended by `𝓜`** (blueprint `def:vertical-ancestry` (1)). Let `Θ` be a globular
extension, `𝓐` a presented extension over `Θ`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a
cellular tower, `s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented
extension of `(P, s)`. The ancestry `α_0` of `𝓝₀(𝓜)` over `𝓜` is `α_0(i g) = (g, 0)` for every generator `g` of `𝓜`,
and gives every other generator no ancestor and the generation `0`. The generator `g` with `i g = W` is chosen when
one exists; it is unique because the map of generators of `i` is injective (`rem:extended-ancestry-choice`). -/
noncomputable def extendedAncestry (𝓐 : PresentedExt Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    Ancestry (PresentedExt.ofRelCellular base P s) (extendedCoherator 𝓐 P s) where
  ancestor {T} {n} W :=
    if h : ∃ g : PresentedExt.RelCellularGen P s T n, (extendedInclusion 𝓐 P s).gen g = W then
      some ⟨T, n, Classical.choose h⟩ else none
  generation _ := 0

open Classical in
/-- The ancestor of a generator `W` for `α_0` is the chosen generator `g` with `i g = W`, recorded with the arity
table and the dimension of `W`, if one exists, and none otherwise; an unfolding equation. -/
theorem extendedAncestry_ancestor (𝓐 : PresentedExt Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ
    (P.genArity r))
    {T : Table} {n : Nat} (W : (extendedCoherator 𝓐 P s).Gen T n) :
    (extendedAncestry 𝓐 P s).ancestor W
      = if h : ∃ g : PresentedExt.RelCellularGen P s T n, (extendedInclusion 𝓐 P s).gen g = W then
          some (⟨T, n, Classical.choose h⟩ : Σ T' : Table, Σ n' : Nat, PresentedExt.RelCellularGen P s T' n')
        else none := rfl

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  {χ : AdmissibleContraction 𝓐.ext}

namespace Stage

/-- The ancestors of the next ancestry (`def:vertical-step-ancestry`): `σW` has the ancestor of `W`, and the new
generator of a due marked generator `(X, S)` has the ancestor of `X`. -/
def nextAncestor (st : Stage χ) {𝓜 : PresentedExt Θ} (A : Ancestry 𝓜 st.ext) :
    {T : Table} → {n : Nat} → (st.nextExt hΘ hA).Gen T n → Option (Σ T' : Table, Σ n' : Nat, 𝓜.Gen T' n')
  | _, _, PresentedExt.AdjoinGen.old W => A.ancestor W
  | _, _, PresentedExt.AdjoinGen.new i => A.ancestor i.gen

/-- The generations of the next ancestry (`def:vertical-step-ancestry`): `σW` has the generation of `W`, and the
new generator of a due marked generator `(X, S)` has the generation of `X` plus one. -/
def nextGeneration (st : Stage χ) {𝓜 : PresentedExt Θ} (A : Ancestry 𝓜 st.ext) :
    {T : Table} → {n : Nat} → (st.nextExt hΘ hA).Gen T n → Nat
  | _, _, PresentedExt.AdjoinGen.old W => A.generation W
  | _, _, PresentedExt.AdjoinGen.new i => A.generation i.gen + 1

/-- **The next ancestry** (blueprint `def:vertical-step-ancestry`). Let `Θ` be a globular completion, `𝓐` a
presented extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝓐`,
`(E, υ, Φ, V)` a stage for vertical fillers with next stage `(E', υ', Φ', V')` and step `σ : E → E'`, `𝓜` a presented
extension over `Θ`, and `α` an ancestry of `E` over `𝓜`. The next ancestry is the ancestry `α'` of `E'` over `𝓜` with
`α'(σW) = α(W)` for every generator `W` of `E`, and `α'(V_new(X, S)) = (ancestor(X), generation(X) + 1)` for every
marked generator `(X, S)` of `E` that is due for a vertical filler, the ancestor and the generation of `X` being those
for `α`. -/
def nextAncestry (st : Stage χ) {𝓜 : PresentedExt Θ} (A : Ancestry 𝓜 st.ext) : Ancestry 𝓜 (st.next hΘ hA).ext where
  ancestor := st.nextAncestor hΘ hA A
  generation := st.nextGeneration hΘ hA A

end Stage

variable (χ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The ancestries of the stages** (blueprint `def:vertical-ancestry` (2)). Let `Θ` be a globular completion,
`𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝓐`,
`P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` a family of globular sum
structures on the arities of the generators of `P`, and `𝓜` the presented extension of `(P, s)`. For `r ≥ 0` the
ancestry `α_r` of the stage `𝓝_r` over `𝓜` is defined by recursion on `r`: `α_0` is the ancestry of `𝓐` extended by
`𝓜`, and `α_{r+1}` is the next ancestry of `α_r`. -/
noncomputable def stageAncestry (r : Nat) : Ancestry (PresentedExt.ofRelCellular base P s) (stage hΘ hA χ P s r).ext :=
  Nat.rec (motive := fun r => Ancestry (PresentedExt.ofRelCellular base P s) (stage hΘ hA χ P s r).ext)
    (extendedAncestry 𝓐 P s) (fun r A => (stage hΘ hA χ P s r).nextAncestry hΘ hA A) r

/-- The equation `ancestor(ϖ_r W) = ancestor(W)` of the ancestors for `α_{r+1}` and `α_r`; an unfolding
equation. -/
theorem stageAncestry_ancestor_old (r : Nat) {T : Table} {n : Nat} (W : (stage hΘ hA χ P s r).ext.Gen T n) :
    (stageAncestry hΘ hA χ P s (r + 1)).ancestor ((stageStep hΘ hA χ P s r).gen W) = (stageAncestry hΘ hA χ P s
        r).ancestor W := rfl

/-- The equation `generation(ϖ_r W) = generation(W)` of the generations for `α_{r+1}` and `α_r`; an unfolding
equation. -/
theorem stageAncestry_generation_old (r : Nat) {T : Table} {n : Nat} (W : (stage hΘ hA χ P s r).ext.Gen T n) :
    (stageAncestry hΘ hA χ P s (r + 1)).generation ((stageStep hΘ hA χ P s r).gen W)
      = (stageAncestry hΘ hA χ P s r).generation W := rfl

/-- For a marked generator `(X, S)` of `𝓝_r` due for a vertical filler, the new generator `V_new(X, S)` has for
`α_{r+1}` the ancestor of `X` for `α_r`; an unfolding equation. -/
theorem stageAncestry_ancestor_new (r : Nat) (i : ((stage hΘ hA χ P s r).DueIndex hΘ)) :
    (stageAncestry hΘ hA χ P s (r + 1)).ancestor ((stage hΘ hA χ P s r).newVertical hΘ hA i)
      = (stageAncestry hΘ hA χ P s r).ancestor i.gen := rfl

/-- For a marked generator `(X, S)` of `𝓝_r` due for a vertical filler, the new generator `V_new(X, S)` has for
`α_{r+1}` the generation of `X` for `α_r` plus one; an unfolding equation. -/
theorem stageAncestry_generation_new (r : Nat) (i : ((stage hΘ hA χ P s r).DueIndex hΘ)) :
    (stageAncestry hΘ hA χ P s (r + 1)).generation ((stage hΘ hA χ P s r).newVertical hΘ hA i)
      = (stageAncestry hΘ hA χ P s r).generation i.gen + 1 := rfl

/-! ### The properties of the ancestries of the stages (`lem:vertical-ancestry`) -/

open Classical in
/-- The case `r = 0` of `lem:vertical-ancestry` (a): the ancestry `α_0` of `𝓝₀(𝓜)` is exact for the leg
`ϖ⁰_{0,∞} : 𝓐 → 𝓝₀(𝓜)`. It follows from `lem:extended-coherator` (b). -/
theorem extendedAncestry_isExact : (extendedAncestry 𝓐 P s).IsExact (extendedLeg 𝓐 P s 0) := by
  intro T n W
  rw [extendedAncestry_ancestor]
  by_cases h : ∃ g : PresentedExt.RelCellularGen P s T n, (extendedInclusion 𝓐 P s).gen g = W
  -- The case `W = i g`: `W` has an ancestor, and it is not of the form `ϖ⁰_{0,∞} X₀` (`extended_gen_disjoint`).
  · rw [dite_eq_left h]
    constructor
    · intro hc
      exact absurd hc (Option.some_ne_none _)
    · intro hf
      obtain ⟨X₀, hX₀⟩ := hf
      obtain ⟨g, hg⟩ := h
      exact absurd (Eq.trans hX₀ hg.symm) (extended_gen_disjoint 𝓐 P s X₀ g)
  -- The other case: `W` has no ancestor, and it is of the form `ϖ⁰_{0,∞} X₀` (`extended_gen_cases`).
  · rw [dite_eq_right h]
    constructor
    · intro _
      cases extended_gen_cases 𝓐 P s W with
      | inl h₀ => exact h₀
      | inr h₁ => exact absurd h₁ h
    · intro _
      rfl

/-- **The ancestries of the stages are exact** (blueprint `lem:vertical-ancestry` (a)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` a
family of globular sum structures on the arities of the generators of `P`, `𝓜` the presented extension of `(P, s)`,
and `r ≥ 0`. Then the ancestry `α_r` is exact for the morphism `υ_r : 𝓐 → 𝓝_r`. -/
theorem stageAncestry_isExact : ∀ r : Nat, (stageAncestry hΘ hA χ P s r).IsExact (stage hΘ hA χ P s r).fromCoherator
  | 0 => extendedAncestry_isExact P s
  | r + 1 => fun W => by
    cases W with
    | old W =>
      -- A generator `σW`: it is a formal coherence along `σ ∘ υ` if and only if `W` is one along `υ`, since the
      -- map of generators of `σ` is injective; the induction hypothesis for `W` gives the claim.
      have ih := stageAncestry_isExact r W
      show (stageAncestry hΘ hA χ P s r).ancestor W = none ↔ _
      refine Iff.trans ih ⟨fun ⟨X₀, hX₀⟩ => ⟨X₀, congrArg PresentedExt.AdjoinGen.old hX₀⟩, fun ⟨X₀, hX₀⟩ => ?_⟩
      exact ⟨X₀, PresentedExt.AdjoinGen.old.inj hX₀⟩
    | new i =>
      -- The new generator of a due `(X, S)`: `X` is not a formal coherence (condition (i) of `def:vertical-due`),
      -- so it has an ancestor by the induction hypothesis, and a new generator is not of the form `σW`.
      have ih := stageAncestry_isExact r i.gen
      show (stageAncestry hΘ hA χ P s r).ancestor i.gen = none ↔ _
      constructor
      · intro hn
        exact absurd (ih.1 hn) i.due.1
      · intro hf
        obtain ⟨X₀, hX₀⟩ := hf
        cases hX₀

/-- **The steps keep ancestors and generations** (blueprint `lem:vertical-ancestry` (b)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` a
family of globular sum structures on the arities of the generators of `P`, `𝓜` the presented extension of `(P, s)`,
and `r ≥ 0`. Then for every `k ≥ 0` and every generator `W` of `𝓝_r`, `α_{r+k}(ϖ_{r,r+k} W) = α_r(W)`, stated as the
conjunction of the equation of ancestors and the equation of generations. The proof is an induction on `k`, both cases
holding by definition. -/
theorem stageAncestry_stageHom (r : Nat) : ∀ (k : Nat) {T : Table} {n : Nat} (W : (stage hΘ hA χ P s r).ext.Gen T n),
    (stageAncestry hΘ hA χ P s (r + k)).ancestor ((stageHom hΘ hA χ P s r k).gen W) = (stageAncestry hΘ hA χ P s
        r).ancestor W ∧
      (stageAncestry hΘ hA χ P s (r + k)).generation ((stageHom hΘ hA χ P s r k).gen W)
        = (stageAncestry hΘ hA χ P s r).generation W
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, _, _, W => stageAncestry_stageHom r k W

open Classical in
/-- The case `r = 0` of `lem:vertical-ancestry` (c): the ancestry `α_0` of `𝓝₀(𝓜)` has bounded tables. The
ancestor of a generator `W ∈ Gen_{T,n}` is recorded with the table `T` itself and the generation is `0`, so the
bound holds with equality. -/
theorem extendedAncestry_boundedTables : (extendedAncestry 𝓐 P s).BoundedTables := by
  intro T n W T₀ n₀ g hg
  have hg' := hg
  rw [extendedAncestry_ancestor] at hg'
  by_cases h : ∃ g : PresentedExt.RelCellularGen P s T n, (extendedInclusion 𝓐 P s).gen g = W
  · rw [dite_eq_left h] at hg'
    have hT : T = T₀ := congrArg Sigma.fst (Option.some.inj hg')
    subst hT
    exact Nat.le_refl _
  · rw [dite_eq_right h] at hg'
    exact absurd hg'.symm (Option.some_ne_none _)

/-- **The ancestries of the stages have bounded tables** (blueprint `lem:vertical-ancestry` (c)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower,
`s` a family of globular sum structures on the arities of the generators of `P`, `𝓜` the presented extension of
`(P, s)`, and `r ≥ 0`. Then the ancestry `α_r` has bounded tables. -/
theorem stageAncestry_boundedTables : ∀ r : Nat, (stageAncestry hΘ hA χ P s r).BoundedTables
  | 0 => extendedAncestry_boundedTables P s
  | r + 1 => fun W {_} {_} g hg => by
    cases W with
    | old W => exact stageAncestry_boundedTables r W g hg
    | new i =>
      -- The new generator of a due `(X, S)` with ancestor `g`: `dim U_S ≤ dim T_X + 1` by `lem:vertical-table-dim`,
      -- and `dim T_X + 1 ≤ dim T_g + generation(X) + 1` by the induction hypothesis for `X`.
      have hb := stageAncestry_boundedTables r i.gen g hg
      have hU := i.marking.dim_verticalTable_le
      exact Nat.le_trans hU (Nat.succ_le_succ hb)

/-- **The ancestry of a vertical filler** (blueprint `lem:vertical-ancestry-filler`). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` a
family of globular sum structures on the arities of the generators of `P`, `𝓜` the presented extension of `(P, s)`,
and `r ≥ 0`. Let `X ∈ Gen_{T,n}` be a generator of `𝓝_r` and `S` a marking of `T`. If the stage `r` has a vertical
filler `V ∈ Gen_{U_S,n+1}` at `(X, S)`, then `α_r(V) = (ancestor(X), generation(X) + 1)`, the ancestor and the
generation of `X` being those for `α_r`. The equation of ancestors is an equation of optional values. -/
theorem stageAncestry_verticalFiller : ∀ (r : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n)
    (S : T.Marking) (V : (stage hΘ hA χ P s r).ext.Gen S.verticalTable (n + 1)),
    (stage hΘ hA χ P s r).verticalFiller X S = some V →
      (stageAncestry hΘ hA χ P s r).ancestor V = (stageAncestry hΘ hA χ P s r).ancestor X ∧
        (stageAncestry hΘ hA χ P s r).generation V = (stageAncestry hΘ hA χ P s r).generation X + 1
  -- The stage `0` has no vertical filler.
  | 0, _, _, _, _, V, hV => absurd hV.symm (Option.some_ne_none V)
  | r + 1, T, n, X', S, V', hV => by
    cases X' with
    | old X =>
      -- By `lem:vertical-step-vertical` (a), either `V' = σV` for a vertical filler `V` of `(X, S)` at the stage
      -- `r` (induction hypothesis), or `(X, S)` is due and `V'` is its new generator (definition of `α_{r+1}`).
      cases ((stage hΘ hA χ P s r).next_verticalFiller_gen hΘ hA X S V').1 hV with
      | inl h =>
        obtain ⟨V, hV₀, hVV⟩ := h
        subst hVV
        exact stageAncestry_verticalFiller r X S V hV₀
      | inr h =>
        obtain ⟨hd, hVV⟩ := h
        subst hVV
        exact ⟨rfl, rfl⟩
    -- A new generator has no vertical filler, by the definition of the vertical fillers of the next stage.
    | new i => exact absurd hV.symm (Option.some_ne_none V')

end VerticalExt

end HomotopyHypothesis.Globular
