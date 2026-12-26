import HomotopyHypothesis.PresentedComplexes.AdjoinPairs
import HomotopyHypothesis.AraCoherator.Admissible

/-!
# The stages of the standard Ara coherator

This file constructs the standard Ara coherator `𝓕` over a globular extension `Θ` as the
colimit of a chain of presented extensions over `Θ`, each obtained from the previous one by
adjoining one generator for every admissible pair of it. It formalizes the subsection "The stages
and the standard Ara coherator" of the blueprint section `sec:aracoherators-construction`:
`def:admissible-family`, `def:std-ara-stages`, `def:std-ara-coherator` and
`lem:std-ara-stage-generators`.

The stages are `𝓕_0 = Θ` and `𝓕_{k+1} = 𝓕_k⟦Adm(𝓕_k)⟧` (`AraCoherator.stage`), where `Adm(𝓕_k)` is
the family of pairs of representables indexed by the admissible pairs of `𝓕_k`
(`PresentedExt.admissiblePairs`). The steps `(σ_k, γ_k) : 𝓕_k → 𝓕_{k+1}` are
`AraCoherator.stageHom`, and the generator `X_Q` adjoined at stage `k + 1` for an admissible pair
`Q` of `𝓕_k` is `AraCoherator.stageNew`. The standard Ara coherator is the chosen colimit of the
chain (`AraCoherator.standard`), with legs `(d_k, γ^∞_k) : 𝓕_k → 𝓕` (`AraCoherator.stageLeg`).
The results used in the rest of the chapter are `src_output_stageNew` and `tgt_output_stageNew`
(the faces of the output of `X_Q`) and `standard_gen_cases` (every generator of `𝓕` is
`γ^∞_{k+1}(X_Q)` for some `k` and `Q`).

The proofs are those of the blueprint. Part (b) of `lem:std-ara-stage-generators` is an equation of
triples formed by a table, a number and a generator of `𝓕` (`rem:std-ara-stage-generators`),
because `X_Q` has arity table `U` and dimension `m`, which are equal to `T` and `n` only through a
proof. The induction of its proof, `stageLeg_gen_cases`, is stated on the same triples.

## Background

A presented extension `E` over `Θ` (`PresentedExt Θ`, `def:presented-extension`,
`PresentedComplexes/Presented.lean`) is a globular extension `E.ext` with a base
`λ : Θ → E.ext`, sets `E.Gen T n` of generators of arity table `T` and dimension `n`, and for each
generator `X` an output `φ_X` (`E.output X`), an `(n+1)`-cell of the representable `D^T_E` of the
table `T` (`tableRep E.ext T`), such that the outputs present `λ`. An admissible pair of a globular
extension `E` (`AdmissiblePair E`, `def:admissible-pair`, `AraCoherator/Admissible.lean`) is a
quadruple `(U, m, y, y')` of a table `U`, a number `m` and parallel `m`-cells `y, y'` of `D^U_E`
with `dim U ≤ m + 1`. The trivial presented extension `PresentedExt.trivial Θ`
(`def:presented-trivial`) is `Θ` with base `id_Θ` and no generators.

A morphism of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom`, `def:presented-hom`,
`PresentedComplexes/PresentedHom.lean`) is a morphism `σ` of globular extensions (`map`) with
`σ ∘ λ = λ'`, together with injective maps `γ` (`gen`) of the generators of each arity table and
each dimension, such that `φ_{γ(X)} = σ(φ_X)`. It is cellular (`PresentedExt.CellularHom`,
`def:presented-cellular-hom`) when the outputs of the generators of `E'` outside the image of `γ`
present `σ`. For a morphism `σ : E → E'` of globular extensions and a cell `z` of `D^U_E`,
`repCompareCell σ U z` is the image `σ(z)`, a cell of `D^U_{E'}` (`def:repcell-image`,
`PresentedComplexes/RepCellImage.lean`). The composite `τ ∘ σ` is written `GlobularFunctor.comp τ σ`.

From `PresentedComplexes/AdjoinPairs.lean`: a family of pairs of representables
`P = (U_i, m_i, y_i, y'_i)_{i ∈ I}` of `E` (`PresentedExt.RepPairs`, `def:rep-pairs`) is a set `I`
and, for each `i ∈ I`, a table `U_i`, a number `m_i` and parallel `m_i`-cells `y_i, y'_i` of
`D^{U_i}_E`. The extension `E⟦P⟧` of `E` adjoining fillers of `P` (`PresentedExt.adjoinPairs`,
`def:adjoin-pairs`) comes with a cellular morphism `(F_P, γ_P) : E → E⟦P⟧`
(`PresentedExt.adjoinPairsHom`); its generators are the generators of `E`, as old generators
(`PresentedExt.AdjoinGen.old`), and one new generator `X_i` of arity table `U_i` and dimension
`m_i` for each `i ∈ I` (`PresentedExt.adjoinPairsNew`). The chosen colimit of a chain of cellular
morphisms of presented extensions (`PresentedExt.chosenColim`, `def:chosen-chain-colimit`) is the
colimit presented extension of `thm:presented-colimit` along a colimit cocone chosen once; its legs
`(d_n, γ^∞_n)` are `PresentedExt.chosenColimLeg`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- The output equation of a morphism of presented extensions `(σ, γ) : E → E'`,
`φ_{γ(X)} = σ(φ_X)` for every table `T`, every `n ≥ 0` and every generator `X ∈ Gen^E_{T,n}`
(def:presented-hom), with the right side written as `repCompareCell`. It is the field
`output_gen` of `PresentedExt.Hom`, restated for rewriting. -/
theorem PresentedExt.Hom.output_gen_eq {E E' : PresentedExt Θ} (σ : PresentedExt.Hom E E')
    {T : Table} {n : Nat} (X : E.Gen T n) :
    E'.output (σ.gen X) = repCompareCell σ.map T (E.output X) :=
  σ.output_gen X

/-! ### The family of admissible pairs -/

/-- **The family of admissible pairs** `Adm(E)` (blueprint `def:admissible-family`). For a
presented extension `E` over `Θ`, the family of pairs of representables of `E` indexed by the set of
the admissible pairs of `E`, whose member at an admissible pair `Q = (U, m, y, y')` is
`(U, m, y, y')`. -/
def PresentedExt.admissiblePairs (E : PresentedExt Θ) : E.RepPairs :=
  ⟨AdmissiblePair E.ext, fun Q => Q.table, fun Q => Q.dim, fun Q => Q.src, fun Q => Q.tgt,
    fun Q => Q.admissible.1⟩

/-- The index set of `Adm(E)` is the set of the admissible pairs of `E`, by definition; this
lets an index of the family be read as an admissible pair. -/
theorem PresentedExt.admissiblePairs_index (E : PresentedExt Θ) :
    E.admissiblePairs.Index = AdmissiblePair E.ext := rfl

namespace AraCoherator

/-! ### The stages -/

variable (Θ) in
/-- **The stages of the standard Ara coherator** (blueprint `def:std-ara-stages`). For a
globular extension `Θ`, the presented extensions `𝓕_k` over `Θ` defined by recursion on `k` by
`𝓕_0 = Θ`, the trivial presented extension (base `id_Θ`, no generators), and
`𝓕_{k+1} = 𝓕_k⟦Adm(𝓕_k)⟧`, which adjoins one generator filling each admissible pair of `𝓕_k`.
The recursion is written with the recursor of `Nat`; its two defining equations `stage_zero` and
`stage_succ` hold by definition. -/
noncomputable def stage : Nat → PresentedExt Θ :=
  fun k => Nat.rec (motive := fun _ => PresentedExt Θ) (PresentedExt.trivial Θ)
    (fun _ E => E.adjoinPairs E.admissiblePairs) k

/-- The defining equation `𝓕_0 = Θ` of the stages, for rewriting. -/
theorem stage_zero : stage Θ 0 = PresentedExt.trivial Θ := rfl

/-- The defining equation `𝓕_{k+1} = 𝓕_k⟦Adm(𝓕_k)⟧` of the stages, for rewriting. -/
theorem stage_succ (k : Nat) :
    stage Θ (k + 1) = (stage Θ k).adjoinPairs (stage Θ k).admissiblePairs := rfl

variable (Θ) in
/-- **The step** `(σ_k, γ_k) : 𝓕_k → 𝓕_{k+1}` of the stages (blueprint
`def:std-ara-stages`). For a globular extension `Θ` and `k ≥ 0`, the cellular morphism of presented
extensions `𝓕_k → 𝓕_k⟦Adm(𝓕_k)⟧` of `def:adjoin-pairs` (3) for the family `Adm(𝓕_k)`. -/
noncomputable def stageHom (k : Nat) : PresentedExt.CellularHom (stage Θ k) (stage Θ (k + 1)) :=
  (stage Θ k).adjoinPairsHom (stage Θ k).admissiblePairs

variable (Θ) in
/-- **The generator adjoined at stage `k + 1`** (blueprint `def:std-ara-stages`). For a
globular extension `Θ`, `k ≥ 0` and an admissible pair `Q = (U, m, y, y')` of `𝓕_k`, the new
generator `X_Q` of `𝓕_{k+1}` of the index `Q`, of arity table `U` and dimension `m`. -/
noncomputable def stageNew (k : Nat) (Q : AdmissiblePair (stage Θ k).ext) :
    (stage Θ (k + 1)).Gen Q.table Q.dim :=
  (stage Θ k).adjoinPairsNew (stage Θ k).admissiblePairs Q

/-- The step `γ_k` sends each generator `X` of `𝓕_k` to `X`, read as an old generator of
`𝓕_{k+1}` (`lem:adjoin-pairs` (a)); it holds by definition. -/
theorem stageHom_gen (k : Nat) {T : Table} {n : Nat} (X : (stage Θ k).Gen T n) :
    (stageHom Θ k).gen X = PresentedExt.AdjoinGen.old X := rfl

/-- **The faces of a generator adjoined at a stage**, source (blueprint
`lem:std-ara-stage-generators` (a)). For a globular extension `Θ`, `k ≥ 0` and an admissible pair
`Q = (U, m, y, y')` of `𝓕_k`, the output of the generator `X_Q` adjoined at stage `k + 1` satisfies
`s(φ_{X_Q}) = σ_k(y)` in `D^U_{𝓕_{k+1}}`. -/
theorem src_output_stageNew (k : Nat) (Q : AdmissiblePair (stage Θ k).ext) :
    (tableRep (stage Θ (k + 1)).ext Q.table).val.src ((stage Θ (k + 1)).output (stageNew Θ k Q))
      = repCompareCell (stageHom Θ k).map Q.table Q.src :=
  (stage Θ k).adjoinPairs_src_output (stage Θ k).admissiblePairs Q

/-- **The faces of a generator adjoined at a stage**, target (blueprint
`lem:std-ara-stage-generators` (a)). For a globular extension `Θ`, `k ≥ 0` and an admissible pair
`Q = (U, m, y, y')` of `𝓕_k`, the output of the generator `X_Q` adjoined at stage `k + 1` satisfies
`t(φ_{X_Q}) = σ_k(y')` in `D^U_{𝓕_{k+1}}`. -/
theorem tgt_output_stageNew (k : Nat) (Q : AdmissiblePair (stage Θ k).ext) :
    (tableRep (stage Θ (k + 1)).ext Q.table).val.tgt ((stage Θ (k + 1)).output (stageNew Θ k Q))
      = repCompareCell (stageHom Θ k).map Q.table Q.tgt :=
  (stage Θ k).adjoinPairs_tgt_output (stage Θ k).admissiblePairs Q

/-! ### The standard Ara coherator -/

variable (Θ) in
/-- **The standard Ara coherator** `𝓕` over `Θ` (blueprint `def:std-ara-coherator`). For a
globular extension `Θ`, the chosen colimit of the chain of the stages `𝓕_k` and the steps
`(σ_k, γ_k)`, a presented extension over `Θ` with base `d_0 ∘ id_Θ`. -/
noncomputable def standard : PresentedExt Θ :=
  PresentedExt.chosenColim (stage Θ) (stageHom Θ)

variable (Θ) in
/-- **The legs of the standard Ara coherator** (blueprint `def:std-ara-coherator`). For a
globular extension `Θ` and `k ≥ 0`, the leg `(d_k, γ^∞_k) : 𝓕_k → 𝓕` of the chosen colimit, a
morphism of presented extensions. -/
noncomputable def stageLeg (k : Nat) : PresentedExt.Hom (stage Θ k) (standard Θ) :=
  PresentedExt.chosenColimLeg (stage Θ) (stageHom Θ) k

/-- The legs agree along a step on generators: `γ^∞_{k+1}(γ_k(X)) = γ^∞_k(X)` for every
generator `X` of `𝓕_k`. It is the first equation of `lem:presented-colimit-steps` for the chain of
the stages, and the step of the induction of `lem:std-ara-stage-generators` (b). -/
theorem stageLeg_gen_succ (k : Nat) {T : Table} {n : Nat} (X : (stage Θ k).Gen T n) :
    (stageLeg Θ (k + 1)).gen ((stageHom Θ k).gen X) = (stageLeg Θ k).gen X :=
  PresentedExt.colimLeg_gen_succ (stage Θ) (stageHom Θ) _ _ k X

/-- The legs agree along a step: `d_{k+1} ∘ σ_k = d_k`. It is the second equation of
`lem:presented-colimit-steps` for the chain of the stages. -/
theorem stageLeg_map_succ (k : Nat) :
    GlobularFunctor.comp (stageLeg Θ (k + 1)).map (stageHom Θ k).map = (stageLeg Θ k).map :=
  PresentedExt.colimLeg_map_succ (stage Θ) (stageHom Θ) _ _ k

/-- Every generator `X` of `𝓕` of arity table `T` and dimension `n` is `γ^∞_k(X₀)` for some
`k` and some generator `X₀` of `𝓕_k` of arity table `T` and dimension `n`: `thm:presented-colimit`
(c) for the chain of the stages, the first step of the proof of `lem:std-ara-stage-generators`
(b). -/
theorem exists_stageLeg_gen {T : Table} {n : Nat} (X : (standard Θ).Gen T n) :
    ∃ (k : Nat) (X₀ : (stage Θ k).Gen T n), (stageLeg Θ k).gen X₀ = X :=
  PresentedExt.colimLeg_gen_surjective (stage Θ) (stageHom Θ) _ _ X

/-! ### The generators of the stages and of the standard Ara coherator -/

/-- The stage `𝓕_0` has no generators: `Gen^{𝓕_0}_{T,n}` is empty for every table `T` and
every `n ≥ 0` (`def:std-ara-stages`). -/
theorem stage_zero_gen (T : Table) (n : Nat) : (stage Θ 0).Gen T n = Empty := rfl

/-- The induction of the proof of `lem:std-ara-stage-generators` (b). For `k ≥ 0` and a
generator `X₀` of `𝓕_k` of arity table `T` and dimension `n`, there are `k'` and an admissible pair
`Q = (U, m, y, y')` of `𝓕_{k'}` with `(T, n, γ^∞_k(X₀)) = (U, m, γ^∞_{k'+1}(X_Q))`, an equation of
triples formed by a table, a number and a generator of `𝓕` of that arity table and dimension. -/
theorem stageLeg_gen_cases : ∀ (k : Nat) {T : Table} {n : Nat} (X : (stage Θ k).Gen T n),
    ∃ (k' : Nat) (Q : AdmissiblePair (stage Θ k').ext),
      (⟨T, n, (stageLeg Θ k).gen X⟩ : Σ T : Table, Σ n : Nat, (standard Θ).Gen T n)
        = ⟨Q.table, Q.dim, (stageLeg Θ (k' + 1)).gen (stageNew Θ k' Q)⟩
  -- The stage `𝓕_0` has no generators.
  | 0, _, _, X => Empty.elim X
  | k + 1, T, n, X => by
    cases X with
    | old X₀ =>
      -- An old generator `X = γ_k(X₀)`: the legs give `γ^∞_{k+1}(γ_k(X₀)) = γ^∞_k(X₀)`, and the
      -- induction hypothesis applies to `X₀`.
      have h : (stageLeg Θ (k + 1)).gen (PresentedExt.AdjoinGen.old X₀) = (stageLeg Θ k).gen X₀ :=
        stageLeg_gen_succ k X₀
      rw [h]
      exact stageLeg_gen_cases k X₀
    -- A new generator `X = X_Q` for an admissible pair `Q` of `𝓕_k`: take `k' = k`.
    | new Q => exact ⟨k, Q, rfl⟩

/-- **The generators of the standard Ara coherator** (blueprint
`lem:std-ara-stage-generators` (b)). For a globular extension `Θ`, a table `T`, `n ≥ 0` and a
generator `X ∈ Gen^𝓕_{T,n}`, there are `k ≥ 0` and an admissible pair `Q = (U, m, y, y')` of `𝓕_k`
such that `U = T`, `m = n` and `X = γ^∞_{k+1}(X_Q)`. The conclusion is the single equation of
triples `(T, n, X) = (U, m, γ^∞_{k+1}(X_Q))`, each formed by a table, a number and a generator of
`𝓕` of that arity table and dimension, because `X_Q` lies in `Gen^𝓕_{U,m}`, which is `Gen^𝓕_{T,n}`
only through the equations `U = T` and `m = n` (`rem:std-ara-stage-generators`). -/
theorem standard_gen_cases {T : Table} {n : Nat} (X : (standard Θ).Gen T n) :
    ∃ (k : Nat) (Q : AdmissiblePair (stage Θ k).ext),
      (⟨T, n, X⟩ : Σ T : Table, Σ n : Nat, (standard Θ).Gen T n)
        = ⟨Q.table, Q.dim, (stageLeg Θ (k + 1)).gen (stageNew Θ k Q)⟩ :=
  -- By thm:presented-colimit (c), `X = γ^∞_k(X₀)` for some `k` and some generator `X₀` of `𝓕_k`;
  -- then the induction on `k` of `stageLeg_gen_cases`.
  Exists.elim (exists_stageLeg_gen X) (fun k hk => Exists.elim hk (fun X₀ hX₀ => by
    rw [← hX₀]
    exact stageLeg_gen_cases k X₀))

end AraCoherator

end HomotopyHypothesis.Globular
