import HomotopyHypothesis.AraCoherator.Generators
import HomotopyHypothesis.AraCoherator.AdmissibleContraction

/-!
# The morphism induced by an admissible contraction

This file formalizes the first part of the section "The universal property of the standard Ara
coherator and the operations of a global contraction" (blueprint `sec:aracoherators-universal`):
`def:induced-by` (`IsInducedBy`), `def:induced-stage-morphisms` (`inducedFillers`, `inducedStage`),
`def:induced-morphism` (`inducedCocone`, `induced`), `lem:induced-stages` (`inducedStage_extends`,
`inducedStage_succ_comp`, `induced_comp_stageLeg`) and the existence half of `thm:std-ara-universal`
(`isInducedBy_induced`). The uniqueness half is in `InducedUnique.lean`.

Let `Θ` and `C` be globular extensions, `β : Θ → C` a morphism of globular extensions and `χ` an
admissible contraction of `C`. A morphism `τ : 𝓕 → C` out of the standard Ara coherator is induced
by `χ` over `β` when `τ ∘ λ = β` and `τ` sends the output of every generator of `𝓕` to the filler
that `χ` assigns to the image of the pair formed by the source and the target of that output. The
morphism `ind_{β,χ}` is built along the stages: `τ_0 = β`, the morphism `τ_{k+1} : 𝓕_{k+1} → C`
extends `τ_k` along the step `σ_k` and carries the fillers `h_Q` adjoined by `σ_k` to the fillers
`ψ^{τ_k}_Q` prescribed by `χ`, and `ind_{β,χ}` is the mediating morphism from the chosen colimit of
the stages to the cocone of the `τ_k`. No statement of the file assumes that `Θ` is a globular
completion. The main declarations are `induced` and `isInducedBy_induced`; `InducedUnique.lean` also
uses `inducedFillers`, `inducedStage_extends` and `induced_comp_stageLeg`.

The blueprint writes `n` for the dimension of a pair and `Q` for an admissible pair; the Lean
binders are `m` (or `P.dim`) and `P`. The morphism `τ_{k+1}` is selected by the axiom of choice
among the extensions whose existence `def:is-filling-by` asserts (`rem:induced-morphism`), and
`inducedCocone` is the cocone `τ_•` of `def:induced-morphism` (1). Steps 1 to 3 of the blueprint
proof of `lem:induced-restrictions` show that the condition of `def:induced-by` at the generator
adjoined for `Q` implies an equation of fillers; that implication, used for uniqueness, is
`extends_of_output_stageNew` in `InducedUnique.lean`. The existence half of the blueprint proof of
`thm:std-ara-universal` proves the converse, which is `repCompareCell_output_stageNew` here, stated
for morphisms out of the stages `𝓕_k` and `𝓕_{k+1}`. Its comparison of two image cocones is
`sumCompare_mapCocone_assoc`, and it applies `repCompareCell_sumCompare_chosen`, which restates
`lem:representable-comparison-image-cell` with images of cells of representables; neither has a
blueprint node of its own. The unfolding equations `isInducedBy_def` and `inducedStage_zero` and the
case `k = 0` of `lem:induced-stages` (b), `induced_comp_base`, have no node of their own either.

## Background

An admissible contraction `χ` of `C` (`AdmissibleContraction`, in `AdmissibleContraction.lean`)
assigns to every table `U`, every `n ≥ 0` and every pair `(y, y')` of parallel `n`-cells of `D^U_C`
with `dim U ≤ n + 1` a filler `χ_U(y, y')`. In Lean the value is `χ U n y y' h`, where `h` is a
proof that the pair is admissible, and its cell is `.cell`.

From `Stages.lean`: `standard Θ` is the standard Ara coherator `𝓕` with base
`λ = (standard Θ).base`; `stage Θ k` is the stage `𝓕_k` with base `λ_k`, where `𝓕_0 = Θ` and `λ_0`
is the identity; `(stageHom Θ k).map` is the step `σ_k : 𝓕_k → 𝓕_{k+1}`; `(stageLeg Θ k).map` is the
leg `d_k : 𝓕_k → 𝓕`. An admissible pair `P : AdmissiblePair (stage Θ k).ext` (`def:admissible-pair`)
has a table `P.table`, a dimension `P.dim`, parallel cells `P.src` and `P.tgt` of `D^{P.table}` over
`𝓕_k`, and a proof `P.admissible` that the pair is admissible; `stageNew Θ k P` is the generator
`X_Q` adjoined for it at stage `k + 1`.

From `PresentedComplexes/AdjoinPairs.lean`: `(stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs`
is the filler data of the step `σ_k` (`def:adjoin-pairs-map`), whose pair at `Q` is `p_Q` and whose
filler at `Q` is `h_Q`, and `isFillingBy_adjoinPairsData` says that `σ_k` adjoins exactly these fillers. From
`Cellular/Filling.lean`: a family of fillers along `τ` for this data (`FillerFamily`,
`def:filler-family`) gives a filler of the image pair `τ(p_Q)` for every `Q`, and `Extends K ψ τ'`
(`def:extends`) says that `τ' ∘ σ_k = τ` and that `τ'` carries each filler of `K` to the
corresponding member of `ψ`, read through the identity morphism that the first equation gives
between the two objects (`rem:extends-transport`).

For a morphism `σ : E → E'` and a cell `z` of `D^U_E`, `repCompareCell σ U z` is the image `σ(z)`, a
cell of `D^U_{E'}` (`PresentedComplexes/RepCellImage.lean`, `def:repcell-image`); `σ.cell x` is the image cell of a
cell `x` of `E` at an object `Z`, a cell at `σ(Z)`; `σ.mapCocone c` is the image cocone `σ_* c`
(`def:image-cocone`). For a colimit cocone `c` with proof `hc` and a cocone `c'` under the same
table diagram, `sumCompare hc c'` is the comparison `ζ_{c,c'}` of globular sums
(`def:globular-sum-comparison`). `chosenCocone E U` is the chosen cocone `c^E_U`, with vertex
`|U|_E`, and `GlobularSumOn.chosen Θ U` is `c^Θ_U` read as a globular sum structure on `|U|_Θ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ C : GlobularExtension}

namespace AraCoherator

/-- **Morphisms induced by an admissible contraction** (blueprint `def:induced-by`). Let `Θ` and
`C` be globular extensions, `β : Θ → C` a morphism of globular extensions, `χ` an admissible
contraction of `C` and `λ` the base of `𝓕`. A morphism of globular extensions `τ : 𝓕 → C` is induced
by `χ` over `β` if `τ ∘ λ = β` and, for every table `U`, every `n ≥ 0` and every generator
`X ∈ Gen^𝓕_{U,n}`, `τ(φ_X) = χ_U(τ(s(φ_X)), τ(t(φ_X)))` in `D^U_C`. The proof argument of `χ`,
that the image pair is admissible, is `IsAdmissiblePair.repCompareCell` applied to the admissibility
of `(s(φ_X), t(φ_X))` (`isAdmissiblePair_src_tgt_output`, from `lem:std-ara-dimension-property`
(a)). The Lean binder for the dimension is `m`. -/
def IsInducedBy (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C)
    (τ : GlobularFunctor (standard Θ).ext C) : Prop :=
  GlobularFunctor.comp τ (standard Θ).base = β ∧
    ∀ (U : Table) (m : Nat) (X : (standard Θ).Gen U m),
      repCompareCell τ U ((standard Θ).output X)
        = (χ U m (repCompareCell τ U ((tableRep (standard Θ).ext U).val.src ((standard Θ).output X)))
            (repCompareCell τ U ((tableRep (standard Θ).ext U).val.tgt ((standard Θ).output X)))
            ((isAdmissiblePair_src_tgt_output X).repCompareCell τ)).cell

/-- Unfolding equation of `IsInducedBy` (blueprint `def:induced-by`), for rewriting; it holds by
definition. -/
theorem isInducedBy_def (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C)
    (τ : GlobularFunctor (standard Θ).ext C) :
    IsInducedBy β χ τ ↔ GlobularFunctor.comp τ (standard Θ).base = β ∧
      ∀ (U : Table) (m : Nat) (X : (standard Θ).Gen U m),
        repCompareCell τ U ((standard Θ).output X)
          = (χ U m (repCompareCell τ U ((tableRep (standard Θ).ext U).val.src ((standard Θ).output X)))
              (repCompareCell τ U ((tableRep (standard Θ).ext U).val.tgt ((standard Θ).output X)))
              ((isAdmissiblePair_src_tgt_output X).repCompareCell τ)).cell := Iff.rfl

/-! ### The morphism along the stages -/

/-- **The fillers prescribed by an admissible contraction** (blueprint `def:induced-stage-morphisms`
(1)). Let `C` be a globular extension, `χ` an admissible contraction of `C`, `k ≥ 0` and
`τ : 𝓕_k → C` a morphism of globular extensions. For every admissible pair `Q = (U, n, y, y')` of
`𝓕_k`, the prescribed filler is `ψ^τ_Q = ζ_{c^C_U, τ_*((λ_k)_* c^Θ_U)}(χ_U(τ(y), τ(y')))`, an
`(n + 1)`-cell of `C` at `τ(λ_k(|U|_Θ))`; it is a filler of the image pair `τ(p_Q)`, so the family
`ψ^τ` is a family of fillers along `τ` for the filler data of the step `σ_k`. No condition relates
`τ` to a morphism `Θ → C`. -/
noncomputable def inducedFillers (χ : AdmissibleContraction C) (k : Nat)
    (τ : GlobularFunctor (stage Θ k).ext C) :
    FillerFamily ((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs) τ :=
  fun P =>
    ⟨(sumCompare (chosenCocone_isColimit C P.table)
        (τ.mapCocone ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone))).app _
        (χ P.table P.dim (repCompareCell τ P.table P.src) (repCompareCell τ P.table P.tgt)
          (P.admissible.repCompareCell τ)).cell,
      -- The source and the target: the comparison commutes with faces, and
      -- `lem:repcell-image-sum-comparison` carries `τ(y)` to the image cell `τ(ζ_Q(y))`.
      ⟨Eq.trans (Presheaf.map_src (sumCompare (chosenCocone_isColimit C P.table)
              (τ.mapCocone ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone)))
            (m := P.dim) (χ P.table P.dim _ _ (P.admissible.repCompareCell τ)).cell).symm
          (Eq.trans (congrArg (fun t => (sumCompare (chosenCocone_isColimit C P.table)
              (τ.mapCocone ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone))).app _ t)
            (χ P.table P.dim _ _ (P.admissible.repCompareCell τ)).is_filler.left)
            (sumCompare_repCompareCell τ
              ((stage Θ k).base.mapCocone_isColimit (GlobularSumOn.chosen Θ P.table).isColimit) P.src)),
        Eq.trans (Presheaf.map_tgt (sumCompare (chosenCocone_isColimit C P.table)
              (τ.mapCocone ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone)))
            (m := P.dim) (χ P.table P.dim _ _ (P.admissible.repCompareCell τ)).cell).symm
          (Eq.trans (congrArg (fun t => (sumCompare (chosenCocone_isColimit C P.table)
              (τ.mapCocone ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone))).app _ t)
            (χ P.table P.dim _ _ (P.admissible.repCompareCell τ)).is_filler.right)
            (sumCompare_repCompareCell τ
              ((stage Θ k).base.mapCocone_isColimit (GlobularSumOn.chosen Θ P.table).isColimit) P.tgt))⟩⟩

/-- **The morphisms of the stages** (blueprint `def:induced-stage-morphisms` (2)). Let `Θ` and `C`
be globular extensions, `β : Θ → C` a morphism of globular extensions and `χ` an admissible
contraction of `C`. The morphisms `τ_k : 𝓕_k → C` are defined by recursion on `k`: `τ_0 = β`, and
`τ_{k+1}` is the morphism that extends `τ_k` along the step `σ_k`, carrying the fillers `h` of the
step to the prescribed fillers `ψ^{τ_k}`. Such a morphism exists and is unique by
`def:is-filling-by`; the axiom of choice selects the witness of existence (`rem:induced-morphism`).
The recursion is written with the recursor of `Nat`; its first defining equation `inducedStage_zero`
holds by definition. -/
noncomputable def inducedStage (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    (k : Nat) → GlobularFunctor (stage Θ k).ext C :=
  fun k => Nat.rec (motive := fun k => GlobularFunctor (stage Θ k).ext C) β
    (fun k τ => Classical.choose
      (((stage Θ k).isFillingBy_adjoinPairsData (stage Θ k).admissiblePairs)
        C τ (inducedFillers χ k τ)).left) k

/-- The defining equation `τ_0 = β` of the morphisms of the stages, for rewriting. -/
theorem inducedStage_zero (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    inducedStage β χ 0 = β := rfl

/-- **The morphisms of the stages extend each other** (blueprint `lem:induced-stages` (a)). Let `Θ`
and `C` be globular extensions, `β : Θ → C` a morphism of globular extensions, `χ` an admissible
contraction of `C` and `k ≥ 0`. Then `τ_{k+1}` extends `τ_k` along the step `σ_k`, carrying the
fillers `h` of the step to the prescribed fillers `ψ^{τ_k}`. -/
theorem inducedStage_extends (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) (k : Nat) :
    Extends ((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs)
      (inducedFillers χ k (inducedStage β χ k)) (inducedStage β χ (k + 1)) :=
  Classical.choose_spec (((stage Θ k).isFillingBy_adjoinPairsData (stage Θ k).admissiblePairs)
    C (inducedStage β χ k) (inducedFillers χ k (inducedStage β χ k))).left

/-- **The morphisms of the stages form a cocone** (blueprint `lem:induced-stages` (a), last
sentence). Let `Θ` and `C` be globular extensions, `β : Θ → C` a morphism of globular extensions,
`χ` an admissible contraction of `C` and `k ≥ 0`. Then `τ_{k+1} ∘ σ_k = τ_k`. -/
theorem inducedStage_succ_comp (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) (k : Nat) :
    GlobularFunctor.comp (inducedStage β χ (k + 1)) (stageHom Θ k).map = inducedStage β χ k :=
  Exists.elim (inducedStage_extends β χ k) (fun h _ => GlobularFunctor.ext h)

/-- The cocone `τ_•` with vertex `C` and legs `τ_k` under the chain of the stages and steps
`(𝓕_k, σ_k)` (`def:induced-morphism` (1)); its cocone condition is `inducedStage_succ_comp`. -/
noncomputable def inducedCocone (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    (ChainFrom.ofSteps (C := extCat) (fun n => (stage Θ n).ext) (fun n => (stageHom Θ n).map)).CoconeAt C :=
  ChainFrom.ofStepsCocone (C := extCat) (inducedStage β χ) (inducedStage_succ_comp β χ)

/-- **The morphism induced by an admissible contraction** (blueprint `def:induced-morphism` (2)).
Let `Θ` and `C` be globular extensions, `β : Θ → C` a morphism of globular extensions and `χ` an
admissible contraction of `C`. The morphism `ind_{β,χ} : 𝓕 → C` is the mediating morphism from the
chosen colimit cocone `d` of the chain of the stages to the cocone `τ_•` of the morphisms of the
stages. -/
noncomputable def induced (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    GlobularFunctor (standard Θ).ext C :=
  (PresentedExt.chosenColimCocone_isColimit (stage Θ) (stageHom Θ)).desc (inducedCocone β χ)

/-- **The induced morphism on the stages** (blueprint `lem:induced-stages` (b)). Let `Θ` and `C` be
globular extensions, `β : Θ → C` a morphism of globular extensions, `χ` an admissible contraction
of `C` and `k ≥ 0`. Then `ind_{β,χ} ∘ d_k = τ_k`. -/
theorem induced_comp_stageLeg (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) (k : Nat) :
    GlobularFunctor.comp (induced β χ) (stageLeg Θ k).map = inducedStage β χ k := by
  cases k with
  | zero =>
    exact (PresentedExt.chosenColimCocone_isColimit (stage Θ) (stageHom Θ)).desc_leg
      (inducedCocone β χ) 0
  | succ k =>
    exact (PresentedExt.chosenColimCocone_isColimit (stage Θ) (stageHom Θ)).desc_leg
      (inducedCocone β χ) (k + 1)

/-- The first condition of `def:induced-by` for the induced morphism, `ind_{β,χ} ∘ λ = β`: it is
the case `k = 0` of `induced_comp_stageLeg`, since `λ = d_0 ∘ λ_0` with `λ_0` the identity of `Θ`
and `τ_0 = β` (proof of `thm:std-ara-universal`, existence). -/
theorem induced_comp_base (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    GlobularFunctor.comp (induced β χ) (standard Θ).base = β :=
  induced_comp_stageLeg β χ 0

/-! ### The image of the output of an adjoined generator -/

/-- `lem:representable-comparison-image-cell` stated with images of cells of representables: for a
morphism `σ : E → E'` of globular extensions, a table `U`, a globular sum `c` of `U` in `E` and an
`n`-cell `x` of `E` at its vertex, `σ(ζ_{c, c^E_U}(x)) = ζ_{σ_* c, c^{E'}_U}(σ(x))`, where on the
left `σ(-)` is the image of a cell of `D^U_E` and on the right the image cell. It is used in the
existence half of the proof of `thm:std-ara-universal`, and it is the reverse of
`sumCompare_repCompareCell`. -/
theorem repCompareCell_sumCompare_chosen {E E' : GlobularExtension} (σ : GlobularFunctor E E')
    {U : Table} {c : Cocone (Functor.comp E.incl U.functor)} (hc : IsColimit c) {n : Nat}
    (x : E.Cell n c.pt) :
    repCompareCell σ U ((sumCompare hc (chosenCocone E U)).app _ x)
      = (sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' U)).app _ (σ.cell x) := by
  show Presheaf.cellOfRestrict σ (tableRep E' U).val
      ((repCompare σ U).app _ ((sumCompare hc (chosenCocone E U)).app _ x)) = _
  rw [repCompare_sumCompare σ hc x]
  exact Presheaf.cellOfRestrict_cellToRestrict σ _ _

/-- For morphisms of globular extensions `K : Θ' → A`, `H : A → B` and `G : B → D`, a globular
sum `d` of a table `U` in `D` and a cocone `c` under the table diagram of `U` in `Θ'`, the
comparisons `ζ_{d, (G ∘ H)_*(K_* c)}` and `ζ_{d, G_*((H ∘ K)_* c)}` are equal: the two image
cocones have the vertex `G(H(K(Z)))` and equal legs, by `lem:image-cell-composite` (2) twice. It
is the comparison of image cocones in the existence half of the proof of `thm:std-ara-universal`. -/
theorem sumCompare_mapCocone_assoc {Θ' A B D : GlobularExtension} (G : GlobularFunctor B D)
    (H : GlobularFunctor A B) (K : GlobularFunctor Θ' A) {U : Table}
    {d : Cocone (Functor.comp D.incl U.functor)} (hd : IsColimit d)
    (c : Cocone (Functor.comp Θ'.incl U.functor)) :
    sumCompare hd ((GlobularFunctor.comp G H).mapCocone (K.mapCocone c))
      = sumCompare hd (G.mapCocone ((GlobularFunctor.comp H K).mapCocone c)) := by
  refine hom_ext_legs hd _ _ (fun i => ?_)
  -- Step 1: both comparisons send the leg `d_{L_i}` to the leg of their image cocone.
  show (sumCompare hd ((GlobularFunctor.comp G H).mapCocone (K.mapCocone c))).app _ (d.leg (Sum.inl i))
    = (sumCompare hd (G.mapCocone ((GlobularFunctor.comp H K).mapCocone c))).app _ (d.leg (Sum.inl i))
  rw [sumCompare_leg hd _ i, sumCompare_leg hd _ i]
  -- Step 2: both legs are `G(H(K(c_{L_i})))`.
  exact Eq.trans (GlobularFunctor.comp_cell G H (K.cell (c.leg (Sum.inl i))))
    (congrArg G.cell (GlobularFunctor.comp_cell H K (c.leg (Sum.inl i))).symm)

/-- The image of the output of a generator adjoined at stage `k + 1`. Let `C` be a globular
extension, `χ` an admissible contraction of `C`, `k ≥ 0`, `τ : 𝓕_k → C` a morphism of globular
extensions, and `τ' : 𝓕_{k+1} → C` a morphism that extends `τ` along the step `σ_k`, carrying the
fillers `h` of the step to the prescribed fillers `ψ^τ`. Then, for every admissible pair
`Q = (U, n, y, y')` of `𝓕_k`, `τ'(φ_{X_Q}) = χ_U(τ(y), τ(y'))` in `D^U_C`.

This is the computation of the existence half of the proof of `thm:std-ara-universal`, the converse
of the implication of Steps 1 to 3 of the proof of `lem:induced-restrictions`, stated here for
morphisms out of the stages; that proof applies it to `τ_k` and `τ_{k+1}`. -/
theorem repCompareCell_output_stageNew (χ : AdmissibleContraction C) (k : Nat)
    (τ : GlobularFunctor (stage Θ k).ext C) (τ' : GlobularFunctor (stage Θ (k + 1)).ext C)
    (hτ : Extends ((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs) (inducedFillers χ k τ) τ')
    (P : AdmissiblePair (stage Θ k).ext) :
    repCompareCell τ' P.table ((stage Θ (k + 1)).output (stageNew Θ k P))
      = (χ P.table P.dim (repCompareCell τ P.table P.src) (repCompareCell τ P.table P.tgt)
          (P.admissible.repCompareCell τ)).cell := by
  cases hτ with
  | intro hfun hfill =>
    -- The first condition of `def:extends` gives `τ = τ' ∘ σ_k`.
    have hτeq : GlobularFunctor.comp τ' (stageHom Θ k).map = τ := GlobularFunctor.ext hfun
    subst hτeq
    -- The second condition of `def:extends`: the image cell `τ'(h_Q)` is the prescribed filler
    -- `ψ^τ_Q`; once `τ = τ' ∘ σ_k` is substituted, the transport of `rem:extends-transport` is the
    -- identity.
    have hP : τ'.cell ((((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell)
        = (inducedFillers χ k (GlobularFunctor.comp τ' (stageHom Θ k).map) P).cell :=
      Eq.trans (Eq.trans (C.cat.id_comp _).symm
        (congrArg (fun t => C.cat.comp t _) (eqToHom_of_refl _).symm)) (hfill P)
    -- The output of `X_Q` is `ζ_{c, c^{𝓕_{k+1}}_U}(h_Q)` with `c = (σ_k ∘ λ_k)_* c^Θ_U`
    -- (`def:presented-adjoin-generators` (2)).
    have hout : (stage Θ (k + 1)).output (stageNew Θ k P)
        = (sumCompare ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
            (GlobularSumOn.chosen Θ P.table).isColimit) (chosenCocone (stage Θ (k + 1)).ext P.table)).app _
            ((((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell) := by
      show (sumCompare ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
            (GlobularSumOn.chosen Θ P.table).isColimit) (chosenCocone (stage Θ (k + 1)).ext P.table)).app _
            ((stage Θ (k + 1)).ext.cat.comp (eqToHom rfl)
              ((((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell)) = _
      rw [eqToHom_rfl]
      exact congrArg ((sumCompare
        ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
          (GlobularSumOn.chosen Θ P.table).isColimit) (chosenCocone (stage Θ (k + 1)).ext P.table)).app _)
        ((stage Θ (k + 1)).ext.cat.id_comp _)
    -- Existence half of the proof of `thm:std-ara-universal`: `τ'(φ_{X_Q}) = ζ_{τ'_* c, c^C_U}(τ'(h_Q))`
    -- (`lem:representable-comparison-image-cell`), and `τ'(h_Q) = ψ^τ_Q`.
    refine Eq.trans (congrArg (repCompareCell τ' P.table) hout) ?_
    refine Eq.trans (repCompareCell_sumCompare_chosen τ'
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
        (GlobularSumOn.chosen Θ P.table).isColimit)
      ((((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell)) ?_
    refine Eq.trans (congrArg ((sumCompare (τ'.mapCocone_isColimit
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
        (GlobularSumOn.chosen Θ P.table).isColimit)) (chosenCocone C P.table)).app _) hP) ?_
    -- Existence half of the proof of `thm:std-ara-universal`: the cocones `(τ' ∘ σ_k)_*((λ_k)_* c^Θ_U)`
    -- and `τ'_* c` give the same comparison, and the comparisons between this globular sum and
    -- `c^C_U` are inverse to each other (`lem:globular-sum-comparison` (b)).
    have hassoc := PresheafHom.congr_app (sumCompare_mapCocone_assoc τ' (stageHom Θ k).map
      (stage Θ k).base (chosenCocone_isColimit C P.table) (GlobularSumOn.chosen Θ P.table).cocone) _
      (χ P.table P.dim (repCompareCell (GlobularFunctor.comp τ' (stageHom Θ k).map) P.table P.src)
        (repCompareCell (GlobularFunctor.comp τ' (stageHom Θ k).map) P.table P.tgt)
        (P.admissible.repCompareCell _)).cell
    refine Eq.trans (congrArg ((sumCompare (τ'.mapCocone_isColimit
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
        (GlobularSumOn.chosen Θ P.table).isColimit)) (chosenCocone C P.table)).app _) hassoc) ?_
    have hcomp := PresheafHom.congr_app (sumCompare_comp (chosenCocone_isColimit C P.table)
      (τ'.mapCocone_isColimit
        ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
          (GlobularSumOn.chosen Θ P.table).isColimit)) (chosenCocone C P.table)) _
      (χ P.table P.dim (repCompareCell (GlobularFunctor.comp τ' (stageHom Θ k).map) P.table P.src)
        (repCompareCell (GlobularFunctor.comp τ' (stageHom Θ k).map) P.table P.tgt)
        (P.admissible.repCompareCell _)).cell
    exact Eq.trans hcomp (PresheafHom.congr_app (sumCompare_self (chosenCocone_isColimit C P.table)) _ _)

/-- **The universal property of the standard Ara coherator, existence** (blueprint
`thm:std-ara-universal`, first clause). Let `Θ` and `C` be globular extensions, `β : Θ → C` a
morphism of globular extensions and `χ` an admissible contraction of `C`. Then the morphism
`ind_{β,χ} : 𝓕 → C` is induced by `χ` over `β`. -/
theorem isInducedBy_induced (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    IsInducedBy β χ (induced β χ) := by
  refine ⟨induced_comp_base β χ, fun U m X => ?_⟩
  -- `X = γ^∞_{k+1}(X_Q)` for some `k` and an admissible pair `Q` of `𝓕_k`
  -- (`lem:std-ara-stage-generators` (b)).
  cases standard_gen_cases X with
  | intro k hk =>
    cases hk with
    | intro P hP =>
      cases hP
      -- `ind_{β,χ}(d_j(z)) = τ_j(z)` for every `j` and every cell `z` of `D^U` over `𝓕_j`
      -- (`lem:repcell-image-compose` (b) and `lem:induced-stages` (b)).
      have hleg : ∀ (j : Nat) {n : Nat} (z : (tableRep (stage Θ j).ext P.table).val.Cell n),
          repCompareCell (induced β χ) P.table (repCompareCell (stageLeg Θ j).map P.table z)
            = repCompareCell (inducedStage β χ j) P.table z := by
        intro j n z
        rw [← repCompareCell_comp, induced_comp_stageLeg β χ j]
      -- Step 1 of the proof of `lem:induced-restrictions`: `s(φ_X) = d_k(y)` and `t(φ_X) = d_k(y')`,
      -- so their images are `τ_k(y)` and `τ_k(y')`.
      have hsrc : repCompareCell (inducedStage β χ k) P.table P.src
          = repCompareCell (induced β χ) P.table ((tableRep (standard Θ).ext P.table).val.src
              ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k P)))) := by
        rw [src_output_stageLeg_new k P]
        exact (hleg k P.src).symm
      have htgt : repCompareCell (inducedStage β χ k) P.table P.tgt
          = repCompareCell (induced β χ) P.table ((tableRep (standard Θ).ext P.table).val.tgt
              ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k P)))) := by
        rw [tgt_output_stageLeg_new k P]
        exact (hleg k P.tgt).symm
      -- `φ_X = d_{k+1}(φ_{X_Q})` (`def:presented-hom`), whose image is
      -- `τ_{k+1}(φ_{X_Q}) = χ_U(τ_k(y), τ_k(y'))` by `repCompareCell_output_stageNew` and
      -- `lem:induced-stages` (a).
      have hout : repCompareCell (induced β χ) P.table
          ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k P)))
          = (χ P.table P.dim (repCompareCell (inducedStage β χ k) P.table P.src)
              (repCompareCell (inducedStage β χ k) P.table P.tgt)
              (P.admissible.repCompareCell _)).cell := by
        rw [PresentedExt.Hom.output_gen_eq, hleg (k + 1)]
        exact repCompareCell_output_stageNew χ k (inducedStage β χ k) (inducedStage β χ (k + 1))
          (inducedStage_extends β χ k) P
      -- The values of `χ` at equal pairs are equal (`AdmissibleContraction.cell_congr`).
      exact Eq.trans hout (χ.cell_congr P.table P.dim hsrc htgt _ _)

end AraCoherator

end HomotopyHypothesis.Globular
