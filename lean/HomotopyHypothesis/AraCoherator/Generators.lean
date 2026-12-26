import HomotopyHypothesis.AraCoherator.Stages
import HomotopyHypothesis.PresentedComplexes.ColimitCellsStage

/-!
# Formal coherences

This file formalizes the section "Formal coherences" of the chapter "Ara coherators"
(blueprint `sec:aracoherators-generators`): `def:formal-coherences-of-extension` (`FormalGen`,
`IsOverFormal`), `lem:std-ara-dimension-property` (`arityTable_dim_le`, `hasDimensionProperty`),
`lem:formal-dimension-property` (`hasDimensionProperty_formal`), `thm:std-ara-fills`
(`exists_fills`), `thm:std-ara-is-ara` (`isAraCoherator`) and `def:formal-coherence`
(`formalCoherence`, `formalCoherence_spec`).

For presented extensions `𝒜` and `E` over `Θ` and a morphism of presented extensions
`(υ, γ) : 𝒜 → E`, the formal coherences of `E` along `(υ, γ)` are the generators `γ(X)`, `X` a
generator of `𝒜`; when the generators of `𝒜` have the dimension property, so do the formal
coherences. Write `𝓕` for the standard Ara coherator over `Θ`. Every generator `X ∈ Gen^𝓕_{U,m}`
satisfies `dim U ≤ m + 1`, with no completion hypothesis. When `Θ` is a globular completion, every
admissible pair `(y, y')` of `m`-cells of `D^U_𝓕` is filled by the output of some generator of
`𝓕` (`exists_fills`), so `𝓕` is an Ara coherator, and the formal coherence `coh_U(y, y')` is such a
generator, chosen.

The proofs follow the blueprint. Step 1 of the proof of `thm:std-ara-fills` is stated separately
(`src_output_stageLeg`, `tgt_output_stageLeg`, `src_output_stageLeg_new`,
`tgt_output_stageLeg_new`) and has no blueprint label. `PresentedExt.parallel_src_tgt_output` is
the instance of `lem:presheaf-src-tgt-parallel` that the blueprint cites without a label of its
own; `formalGen_def` and `isOverFormal_def` are unfolding equations.

## Background

A presented extension `E : PresentedExt Θ` (`def:presented-extension`) is a globular extension
`E.ext` with a base `Θ → E.ext`, sets `E.Gen T n` of generators (written `Gen^E_{T,n}`) of arity
table `T` and dimension `n`, and outputs `φ_X = E.output X`, `(n+1)`-cells of the representable
`D^T_E = tableRep E.ext T`, whose source and target are `(tableRep E.ext T).val.src` and
`.tgt`. A morphism `(σ, γ) : E → E'` (`PresentedExt.Hom`, `def:presented-hom`) is a morphism
`σ = σ.map` of globular extensions with injective maps `γ = σ.gen` of generators, keeping arity
tables and dimensions, such that `φ_{γ(X)} = σ(φ_X)`. Here, for a morphism `σ` of globular
extensions and a cell `z` of `D^U_E`, `σ(z) = repCompareCell σ U z` is the comparison `ζ^σ_U(z)`
read as a cell of `D^U_{E'}` (`PresentedComplexes/RepCellImage.lean`, `def:repcell-image`).

From `Stages.lean`: `stage Θ k` is the stage `𝓕_k` (`def:std-ara-stages`), `standard Θ` is `𝓕`,
and `stageLeg Θ k` is the leg `(d_k, γ^∞_k) : 𝓕_k → 𝓕` (`def:std-ara-coherator`). For an admissible
pair `Q : AdmissiblePair (stage Θ k).ext` (`def:admissible-pair`: a table `Q.table`, a number
`Q.dim` and parallel cells `Q.src`, `Q.tgt` of that dimension in `D^{Q.table}` with
`dim Q.table ≤ Q.dim + 1`), `stageNew Θ k Q` is the generator `X_Q` of `𝓕_{k+1}` adjoined for it.

The predicate `IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). The
predicate `Parallel E m y y'` (`def:parallel-pair`) holds when `m = 0`, and otherwise when `y` and
`y'` have the same source and the same target, and `IsAdmissiblePair E U y y'`
(`def:admissible-pair`) says that `y` and `y'` are parallel and `dim U ≤ m + 1`. For a model `Y`
of `E` and a set `H` of generators, given as a family of predicates on the sets `E.Gen T n`,
`E.IsOver H x` (`def:subterm`) says that `X ∈ H` for every occurrence `(X, f)` of the cell `x`,
and `E.HasDimensionProperty H` (`def:generator-dimension-property`) says that `dim T ≤ n + 1` for
every `X ∈ H` of arity table `T` and dimension `n`. A presented extension `𝒜` is an Ara coherator
(`PresentedExt.IsAraCoherator`, `def:ara-coherator`) when all its generators have the dimension
property and every admissible pair of every representable `D^U_𝒜` has a filler.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- The source and the target of an output are parallel: for a presented extension `E` over `Θ`,
a table `U`, `m ≥ 0` and a generator `X ∈ Gen^E_{U,m}`, the `m`-cells `s(φ_X)` and `t(φ_X)` of
`D^U_E` are parallel. This is `lem:presheaf-src-tgt-parallel` for the model `D^U_E`, restated with
the predicate `Parallel` of `E`. -/
theorem PresentedExt.parallel_src_tgt_output (E : PresentedExt Θ) {U : Table} {m : Nat}
    (X : E.Gen U m) :
    Parallel E.ext m ((tableRep E.ext U).val.src (E.output X)) ((tableRep E.ext U).val.tgt (E.output X)) :=
  parallel_of_yonedaModel m _ _ (Presheaf.parallel_src_tgt _ m (E.output X))

namespace AraCoherator

/-! ### Formal coherences of an extension -/

/-- **Formal coherences of an extension** (blueprint `def:formal-coherences-of-extension`
(1)). Let `𝒜` and `E` be presented extensions over `Θ` and `(υ, γ) : 𝒜 → E` a morphism of
presented extensions. A generator `X' ∈ Gen^E_{T,n}` is a formal coherence of `E` along `(υ, γ)` if
`X' = γ(X)` for some `X ∈ Gen^𝒜_{T,n}`; the formal coherences form the set `im γ`. The morphism
`(υ, γ)` is `ι`, with `γ = ι.gen`, and the set is given as the family of predicates
`FormalGen ι T n` on the sets `Gen^E_{T,n}`. -/
def FormalGen {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) :
    (T : Table) → (n : Nat) → E.Gen T n → Prop :=
  fun T n X' => ∃ X : 𝓐.Gen T n, ι.gen X = X'

/-- Unfolding equation of `FormalGen`, for rewriting. -/
theorem formalGen_def {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (T : Table)
    (n : Nat) (X' : E.Gen T n) : FormalGen ι T n X' ↔ ∃ X : 𝓐.Gen T n, ι.gen X = X' :=
  Iff.rfl

/-- **Cells over the formal coherences** (blueprint `def:formal-coherences-of-extension`
(2)). Let `𝒜` and `E` be presented extensions over `Θ`, `(υ, γ) : 𝒜 → E` a morphism of presented
extensions and `Y` a model of `E`. A cell `x` of `Y` is over the formal coherences if it is over
`im γ` (`def:subterm` (3)), that is, if `X ∈ im γ` for every occurrence `(X, f)` of `x`. The cell
is given with its dimension, as an element of `Σ k, Y.val.Cell k`. -/
def IsOverFormal {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {Y : Mod E.ext}
    (x : Σ k : Nat, Y.val.Cell k) : Prop :=
  E.IsOver (FormalGen ι) x

/-- Unfolding equation of `IsOverFormal`, for rewriting. -/
theorem isOverFormal_def {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    {Y : Mod E.ext} (x : Σ k : Nat, Y.val.Cell k) :
    IsOverFormal ι x ↔ E.IsOver (FormalGen ι) x := Iff.rfl

/-! ### The dimension property -/

/-- **The generators of the standard Ara coherator have the dimension property**, part (a)
(blueprint `lem:std-ara-dimension-property` (a)). Let `Θ` be a globular extension and `𝓕` the
standard Ara coherator over `Θ`. For every table `U`, every `m ≥ 0` and every generator
`X ∈ Gen^𝓕_{U,m}`, `dim U ≤ m + 1`. The inequality is the admissibility of the admissible pair of a
stage for which `X` was adjoined (`standard_gen_cases`). -/
theorem arityTable_dim_le {U : Table} {m : Nat} (X : (standard Θ).Gen U m) : U.dim ≤ m + 1 :=
  Exists.elim (standard_gen_cases X) (fun _ hk => Exists.elim hk (fun Q hQ => by
    have hT : U = Q.table := congrArg (fun s => s.1) hQ
    have hd : m = Q.dim := congrArg (fun s => s.2.1) hQ
    rw [hT, hd]
    exact Q.admissible.2))

/-- The pair formed by the source and the target of the output of a generator of the
standard Ara coherator is admissible: for a table `U`, `m ≥ 0` and `X ∈ Gen^𝓕_{U,m}`,
`(s(φ_X), t(φ_X))` is an admissible pair of `m`-cells of `D^U_𝓕`, by
`lem:presheaf-src-tgt-parallel` and `lem:std-ara-dimension-property` (a). It is the admissibility
used in `def:induced-by`. -/
theorem isAdmissiblePair_src_tgt_output {U : Table} {m : Nat} (X : (standard Θ).Gen U m) :
    IsAdmissiblePair (standard Θ).ext U ((tableRep (standard Θ).ext U).val.src ((standard Θ).output X))
      ((tableRep (standard Θ).ext U).val.tgt ((standard Θ).output X)) :=
  ⟨(standard Θ).parallel_src_tgt_output X, arityTable_dim_le X⟩

variable (Θ) in
/-- **The generators of the standard Ara coherator have the dimension property**, part (b)
(blueprint `lem:std-ara-dimension-property` (b)). For a globular extension `Θ`, the set of all
generators of the standard Ara coherator `𝓕` over `Θ` has the dimension property. The set of all
generators is the family of predicates that are constantly true. -/
theorem hasDimensionProperty : (standard Θ).HasDimensionProperty (fun _ _ _ => True) :=
  fun _ _ X _ => arityTable_dim_le X

/-- **The formal coherences have the dimension property** (blueprint
`lem:formal-dimension-property`). Let `Θ` be a globular extension, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `E` a presented extension over `Θ` and
`(υ, γ) : 𝒜 → E` (written `ι`) a morphism of presented extensions. Then the set `im γ` of the
formal coherences of `E` along `(υ, γ)` has the dimension property. -/
theorem hasDimensionProperty_formal {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (ι : PresentedExt.Hom 𝓐 E) :
    E.HasDimensionProperty (FormalGen ι) :=
  -- `im γ` is the image under `γ` of the set of all generators of `𝒜`, and images keep the
  -- dimension property (`lem:dimension-property-image`).
  fun T n X' hX' => hA.image ι T n X' (Exists.elim hX' (fun X hX => ⟨X, True.intro, hX⟩))

/-! ### Faces of outputs along the legs -/

/-- The source of the output of `γ^∞_k(X₀)`: for `k ≥ 0`, a table `U`, `m ≥ 0` and a
generator `X₀ ∈ Gen^{𝓕_k}_{U,m}`, `s(φ_{γ^∞_k(X₀)}) = d_k(s(φ_{X₀}))` in `D^U_𝓕`. Step 1 of the
proof of `thm:std-ara-fills`, first display; it has no blueprint label. -/
theorem src_output_stageLeg (k : Nat) {U : Table} {m : Nat} (X : (stage Θ k).Gen U m) :
    (tableRep (standard Θ).ext U).val.src ((standard Θ).output ((stageLeg Θ k).gen X))
      = repCompareCell (stageLeg Θ k).map U ((tableRep (stage Θ k).ext U).val.src
          ((stage Θ k).output X)) := by
  rw [PresentedExt.Hom.output_gen_eq]
  exact (repCompareCell_src _ U _).symm

/-- The target companion of `src_output_stageLeg`: `t(φ_{γ^∞_k(X₀)}) = d_k(t(φ_{X₀}))` in
`D^U_𝓕`. Step 1 of the proof of `thm:std-ara-fills`; it has no blueprint label. -/
theorem tgt_output_stageLeg (k : Nat) {U : Table} {m : Nat} (X : (stage Θ k).Gen U m) :
    (tableRep (standard Θ).ext U).val.tgt ((standard Θ).output ((stageLeg Θ k).gen X))
      = repCompareCell (stageLeg Θ k).map U ((tableRep (stage Θ k).ext U).val.tgt
          ((stage Θ k).output X)) := by
  rw [PresentedExt.Hom.output_gen_eq]
  exact (repCompareCell_tgt _ U _).symm

/-- The source of the output of a generator adjoined at a stage, read in the standard Ara
coherator: for `k ≥ 0` and an admissible pair `Q = (U, m, z, z')` of `𝓕_k`,
`s(φ_{γ^∞_{k+1}(X_Q)}) = d_k(z)` in `D^U_𝓕`. Step 1 of the proof of `thm:std-ara-fills`, second
display; it has no blueprint label. -/
theorem src_output_stageLeg_new (k : Nat) (Q : AdmissiblePair (stage Θ k).ext) :
    (tableRep (standard Θ).ext Q.table).val.src
        ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k Q)))
      = repCompareCell (stageLeg Θ k).map Q.table Q.src := by
  rw [src_output_stageLeg, AraCoherator.src_output_stageNew, ← repCompareCell_comp,
    stageLeg_map_succ]

/-- The target companion of `src_output_stageLeg_new`: `t(φ_{γ^∞_{k+1}(X_Q)}) = d_k(z')` in
`D^U_𝓕`. Step 1 of the proof of `thm:std-ara-fills`; it has no blueprint label. -/
theorem tgt_output_stageLeg_new (k : Nat) (Q : AdmissiblePair (stage Θ k).ext) :
    (tableRep (standard Θ).ext Q.table).val.tgt
        ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k Q)))
      = repCompareCell (stageLeg Θ k).map Q.table Q.tgt := by
  rw [tgt_output_stageLeg, AraCoherator.tgt_output_stageNew, ← repCompareCell_comp,
    stageLeg_map_succ]

/-! ### The standard Ara coherator is an Ara coherator -/

/-- **Admissible pairs of the standard Ara coherator are filled by generators** (blueprint
`thm:std-ara-fills`). Let `Θ` be a globular completion, `𝓕` the standard Ara coherator over `Θ`,
`U` a table, `m ≥ 0` and `(y, y')` an admissible pair of `m`-cells of `D^U_𝓕`. Then some generator
`X ∈ Gen^𝓕_{U,m}` satisfies `s(φ_X) = y` and `t(φ_X) = y'`. -/
theorem exists_fills (hΘ : IsCompletion Θ) (U : Table) {m : Nat}
    (y y' : (tableRep (standard Θ).ext U).val.Cell m)
    (h : IsAdmissiblePair (standard Θ).ext U y y') :
    ∃ X : (standard Θ).Gen U m,
      (tableRep (standard Θ).ext U).val.src ((standard Θ).output X) = y ∧
        (tableRep (standard Θ).ext U).val.tgt ((standard Θ).output X) = y' := by
  -- A stage `k` and parallel `m`-cells `z`, `z'` of `D^U_{𝓕_k}` with `y = d_k(z)` and
  -- `y' = d_k(z')` (`cor:colimit-cells-stage` (b), which needs the completion).
  have hst := PresentedExt.colim_exists_stage_pair hΘ (stage Θ) (stageHom Θ) _
    (PresentedExt.chosenColimCocone_isColimit (stage Θ) (stageHom Θ)) U y y'
    (parallel_yonedaModel m y y' h.1)
  refine Exists.elim hst (fun k hk => Exists.elim hk (fun z hz => Exists.elim hz
    (fun z' hz' => ?_)))
  have hy : y = repCompareCell (stageLeg Θ k).map U z := hz'.right.left
  have hy' : y' = repCompareCell (stageLeg Θ k).map U z' := hz'.right.right
  have hzz : Parallel (stage Θ k).ext m z z' := parallel_of_yonedaModel m z z' hz'.left
  -- `Q = (U, m, z, z')` is an admissible pair of `𝓕_k` (the inequality is that of `(y, y')`), and
  -- `γ^∞_{k+1}(X_Q)` fills `(y, y')` by Step 1.
  let Q : AdmissiblePair (stage Θ k).ext := ⟨U, m, z, z', ⟨hzz, h.2⟩⟩
  exact ⟨(stageLeg Θ (k + 1)).gen (stageNew Θ k Q),
    Eq.trans (src_output_stageLeg_new k Q) hy.symm, Eq.trans (tgt_output_stageLeg_new k Q) hy'.symm⟩

/-- **The standard Ara coherator is an Ara coherator** (blueprint `thm:std-ara-is-ara`). Let
`Θ` be a globular completion. The standard Ara coherator `𝓕` over `Θ` is an Ara coherator: its
generators have the dimension property (`lem:std-ara-dimension-property` (b)), and every admissible
pair of every representable `D^U_𝓕` has a filler, the output of a generator
(`thm:std-ara-fills`). -/
theorem isAraCoherator (hΘ : IsCompletion Θ) : (standard Θ).IsAraCoherator :=
  ⟨hasDimensionProperty Θ, fun U _ y y' h => Exists.elim (exists_fills hΘ U y y' h)
    (fun X hX => ⟨⟨(standard Θ).output X, hX⟩⟩)⟩

/-! ### The formal coherence of an admissible pair -/

/-- **The formal coherence of an admissible pair** (blueprint `def:formal-coherence`). Let `Θ`
be a globular completion, `𝓕` the standard Ara coherator over `Θ`, `U` a table, `m ≥ 0` and
`(y, y')` an admissible pair of `m`-cells of `D^U_𝓕`. A formal coherence of `(y, y')` is a
generator of `𝓕` of arity table `U` and dimension `m` whose output has source `y` and target `y'`;
`coh_U(y, y')` is the one chosen by the axiom of choice from `exists_fills`
(`rem:formal-coherence`). -/
noncomputable def formalCoherence (hΘ : IsCompletion Θ) (U : Table) {m : Nat}
    (y y' : (tableRep (standard Θ).ext U).val.Cell m)
    (h : IsAdmissiblePair (standard Θ).ext U y y') : (standard Θ).Gen U m :=
  Classical.choose (exists_fills hΘ U y y' h)

/-- The defining equations of the formal coherence (blueprint `def:formal-coherence`): under
the hypotheses of `formalCoherence`, `s(φ_{coh_U(y, y')}) = y` and `t(φ_{coh_U(y, y')}) = y'`. -/
theorem formalCoherence_spec (hΘ : IsCompletion Θ) (U : Table) {m : Nat}
    (y y' : (tableRep (standard Θ).ext U).val.Cell m)
    (h : IsAdmissiblePair (standard Θ).ext U y y') :
    (tableRep (standard Θ).ext U).val.src ((standard Θ).output (formalCoherence hΘ U y y' h)) = y ∧
      (tableRep (standard Θ).ext U).val.tgt ((standard Θ).output (formalCoherence hΘ U y y' h)) = y' :=
  Classical.choose_spec (exists_fills hΘ U y y' h)

end AraCoherator

end HomotopyHypothesis.Globular
