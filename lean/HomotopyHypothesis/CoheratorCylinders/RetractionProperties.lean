import HomotopyHypothesis.CoheratorCylinders.Retraction
import HomotopyHypothesis.AraCoherator.InducedOps
import HomotopyHypothesis.AraCoherator.ImageComposites

/-!
# Properties of the retraction of the vertical extension

Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions (the variable `base`) with a
presentation `P` as a relative cellular morphism, `s` a family of globular sum structures on the arities of the
generators of `P`, and `κ` a global contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the
standard Ara coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`. This file proves that the retraction
`q_κ : 𝓝(C) → C` of the vertical extension for `κ` is a retraction of the vertical extension for `κ`, in particular a
left inverse of the inclusion `ῑ : C → 𝓝(C)`, and that it is the only one (blueprint `thm:vertical-retraction`). It
then computes what `q_κ` does to operations. The image `(q_κ)_♯O^{υ_∞}` of the operations of the vertical extension
is the family `O_κ` of composition operations of `κ` (`cor:retraction-operations`). In a model `Y` of `C`, the identity
cell `1_y` of a cell `y` with respect to `O_κ` is the identity cell `1_ȳ` computed with `O^{υ_∞}` in the restriction
`q_κ^*Y`, read back in `Y` (`cor:retraction-composites` (d)). These labels belong to the section "The retraction of
the vertical extension" (`sec:coheratorcylinders-retraction`).

The proofs follow the blueprint, split into lemmas. In part (a) of `thm:vertical-retraction`, condition (ii) is
`retraction_comp_fromCoherator`, and the equation `q⁰_κ ∘ i = id_C`, from which condition (i) follows, is
`retractionExtendedCoherator_comp_inclusion`. The two inductions of part (b) are
`comp_extendedLeg_of_isRetractionFor`, on the stages `𝓝_{0,n}` of `𝓕` extended by `C`, and
`comp_stageLeg_of_isRetractionFor`, on the stages `𝓝_r` of the vertical extension; the equation `q ∘ ϖ_{0,∞} = q⁰_κ`
that joins them is `comp_stageLeg_zero_of_isRetractionFor`. In Lean the fillers of `κ` along a morphism form a family
whose type depends on that morphism, so condition (iii) is moved along the equations `q_κ ∘ ϖ_{r,∞} = q_{κ,r}` by the
congruence `GlobalContraction.extends_fillerFamily_congr`; on paper the two families are the same. Parts (a), (b) and
(c) of `cor:retraction-composites` are `whiskerL_retraction` and `whiskerR_reversal_retraction`, the corresponding
results of the chapter "Ara coherators" (`cor:induced-composites`) with `retraction_comp_fromCoherator` as their
hypothesis; part (d) is `identity_retraction`.

The main results are `isRetractionFor_retraction`, `retraction_comp_inclusion`, `eq_retraction`,
`image_extensionOps_retraction`, `whiskerL_retraction`, `whiskerR_reversal_retraction` and `identity_retraction`.

## Background

The hypothesis `IsCompletion Θ` says that `Θ` is a globular completion (`Globular/Completion.lean`,
`def:completion`). The datum `P : RelCellular base` is a presentation of `λ` as a relative cellular morphism
(`Cellular/Tower.lean`, `def:rel-cellular`): a cellular tower with stages `C_n`, steps `F_n : C_n → C_{n+1}` and
filler data `K_n = (I_n, p_n, h_n)`, whose colimit cocone has the legs `λ_n = P.cocone.leg n : C_n → C`, with
`λ_0 = λ`. A global contraction `κ` of `C` (`GlobalContraction`, `Coherator/Coherator.lean`, `def:global-contraction`)
assigns a filler to every parallel pair of cells of `C`; `κ.admissibleContraction` is its admissible contraction `χ_κ`
(`def:gc-admissible-contraction`) and `κ.compositionOps` its composition operations `O_κ` (`def:gc-composition-ops`).
The standard Ara coherator `𝓕` over `Θ` is `AraCoherator.standard Θ` (`def:std-ara-coherator`); the proof
`AraCoherator.hasDimensionProperty Θ` says that its generators have the dimension property
(`lem:std-ara-dimension-property` (b)), and `AraCoherator.formalContraction hΘ` is its formal contraction `χ_𝓕`
(`def:formal-contraction`). For an admissible contraction `χ` of `C`, the morphism
`ind_{λ,χ} = AraCoherator.induced base χ : 𝓕 → C` is the morphism induced by `χ` over `λ` (`AraCoherator/Induced.lean`,
`def:induced-morphism`).

The vertical extension `𝓝(C) = extension hΘ hA χ P s`, with `hA = AraCoherator.hasDimensionProperty Θ` and
`χ = χ_𝓕` (`VerticalExtension/Stages.lean`, `def:vertical-extension`), is the chosen colimit of its stages `𝓝_r`
along the steps `ϖ_r`, with the legs `ϖ_{r,∞} = stageLeg hΘ hA χ P s r`, the morphism from `𝓕`
`υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞} = fromCoherator hΘ hA χ P s` and the inclusion `ῑ = ϖ_{0,∞} ∘ i = inclusion hΘ hA χ P s`
(`def:vertical-extension-morphisms`). Its stage `𝓝_0` is `𝓕` extended by `C`
(`VerticalExtension/ExtendedCoherator.lean`, `def:extended-coherator`): the chosen colimit `𝓝₀(C)` of the stages
`𝓝_{0,n}` along the steps `ϖ⁰_n`, with the legs `ϖ⁰_{n,∞} = extendedLeg 𝓕 P s n`, the morphisms
`i_n = extendedStageInclusion 𝓕 P s n : C_n → 𝓝_{0,n}` and the inclusion `i = extendedInclusion 𝓕 P s : C → 𝓝₀(C)`,
defined by the equations `i ∘ λ_n = ϖ⁰_{n,∞} ∘ i_n` (`def:extended-inclusion`). A morphism of presented extensions
composed with a morphism of globular extensions stands for its morphism of globular extensions (`.map`). The
operations of the vertical extension are `O^{υ_∞} = extensionOps χ_𝓕 υ_∞` (`AraCoherator/FormalOps.lean`,
`def:extension-ops`), and `O.image ρ` is the image `ρ_♯O` of composition operations `O` along a morphism `ρ`
(`def:ops-image`).

From `Retraction.lean`: `IsRetractionFor hΘ P s κ q` says that `q : 𝓝(C) → C` is a retraction of the vertical
extension for `κ` (`def:retraction-for`), that is, (i) `q ∘ ῑ = id_C`, (ii) `q ∘ υ_∞ = ind_{λ,χ_κ}`, and (iii) for
every `r ≥ 0` the morphism `q ∘ ϖ_{r+1,∞}` extends `q ∘ ϖ_{r,∞}` along `ϖ_r`, carrying the filler `h^𝓝_{r,i}` adjoined
for each due vertical pair to the filler `κ(q(ϖ_{r,∞}(p^𝓝_{r,i})))` that `κ` assigns to the image of its pair
`p^𝓝_{r,i}` (`GlobalContraction.fillerFamily`, `def:contraction-fillers`, in `Coherator/Coherator.lean`). The
retraction
`q_κ = retraction hΘ P s κ` (`def:vertical-retraction`) is the morphism out of the chosen colimit with
`q_κ ∘ ϖ_{r,∞} = q_{κ,r}`. Its stages (`def:retraction-stages`) are the morphisms `q⁰_{κ,n} : 𝓝_{0,n} → C`
(`(retractionExtendedData P s κ n).1`, paired with a proof of `q⁰_{κ,n} ∘ i_n = λ_n`), with
`q⁰_{κ,0} = ind_{λ,χ_κ}`, the morphism `q⁰_κ : 𝓝₀(C) → C` (`retractionExtendedCoherator`) with
`q⁰_κ ∘ ϖ⁰_{n,∞} = q⁰_{κ,n}`, and the morphisms `q_{κ,r} : 𝓝_r → C` (`retractionStage`) with `q_{κ,0} = q⁰_κ`.

In `identity_retraction`, `restrictModel ρ Y` is the restriction `ρ^*Y` of a model `Y` along `ρ`
(`Restriction/Restrict.lean`, `def:restrict-model`), and `Presheaf.cellToRestrict ρ Y.val y = ȳ` is a cell `y` of `Y`
read as a cell of `ρ^*Y`, with inverse `Presheaf.cellOfRestrict` (`Globular/RestrictCell.lean`,
`def:cell-to-restrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ C : GlobularExtension} {base : GlobularFunctor Θ C}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- Condition (ii) of `def:retraction-for` for the retraction: `q_κ ∘ υ_∞ = ind_{λ,χ_κ}` (proof of
`thm:vertical-retraction` (a)). It is also the hypothesis on `ρ = q_κ` of the results of the chapter "Ara coherators"
that `image_extensionOps_retraction` and the front file apply. -/
theorem retraction_comp_fromCoherator (κ : GlobalContraction C) :
    GlobularFunctor.comp (retraction hΘ P s κ)
      (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).map
      = AraCoherator.induced base κ.admissibleContraction := by
  -- `υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞}`; then `q_κ ∘ ϖ_{0,∞} = q⁰_κ` and `q⁰_κ ∘ ϖ⁰_{0,∞} = q⁰_{κ,0} = ind_{λ,χ_κ}`
  -- (`eq:retraction-legs`).
  show GlobularFunctor.comp (GlobularFunctor.comp (retraction hΘ P s κ)
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map)
    (extendedLeg (AraCoherator.standard Θ) P s 0).map = _
  rw [retraction_comp_stageLeg hΘ P s κ 0]
  exact retractionExtendedCoherator_comp_extendedLeg P s κ 0

/-- The equation `q⁰_κ ∘ i = id_C`, from which condition (i) of `def:retraction-for` for the retraction follows (proof
of `thm:vertical-retraction` (a)). -/
theorem retractionExtendedCoherator_comp_inclusion (κ : GlobalContraction C) :
    GlobularFunctor.comp (retractionExtendedCoherator P s κ) (extendedInclusion (AraCoherator.standard Θ) P s).map
      = GlobularFunctor.id C := by
  -- Both sides agree on every leg `λ_n` of the colimit cocone of `P` (`lem:chain-colimit-hom-ext`):
  -- `q⁰_κ ∘ i ∘ λ_n = q⁰_κ ∘ ϖ⁰_{n,∞} ∘ i_n = q⁰_{κ,n} ∘ i_n = λ_n`, by `def:extended-inclusion` (2),
  -- `def:retraction-stages` (2) and the equation `eq:retraction-stage-inclusion`.
  refine P.isColimit.hom_ext _ _ (fun n => ?_)
  show GlobularFunctor.comp (retractionExtendedCoherator P s κ)
    (GlobularFunctor.comp (extendedInclusion (AraCoherator.standard Θ) P s).map (P.cocone.leg n)) = P.cocone.leg n
  rw [extendedInclusion_leg (AraCoherator.standard Θ) P s n]
  show GlobularFunctor.comp (GlobularFunctor.comp (retractionExtendedCoherator P s κ)
      (extendedLeg (AraCoherator.standard Θ) P s n).map)
    (extendedStageInclusion (AraCoherator.standard Θ) P s n).map = P.cocone.leg n
  rw [retractionExtendedCoherator_comp_extendedLeg P s κ n]
  exact (retractionExtendedData P s κ n).2

/-- **Characterization of the retraction**, the equation of part (a) (blueprint `thm:vertical-retraction` (a)).
Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a global
contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ`
with its formal contraction `χ_𝓕`. Then the retraction `q_κ : 𝓝(C) → C` of the vertical extension for `κ` is a left
inverse of the inclusion `ῑ : C → 𝓝(C)`: `q_κ ∘ ῑ = id_C`. -/
theorem retraction_comp_inclusion (κ : GlobalContraction C) :
    GlobularFunctor.comp (retraction hΘ P s κ)
      (inclusion hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).map
      = GlobularFunctor.id C := by
  -- `ῑ = ϖ_{0,∞} ∘ i` and `q_κ ∘ ϖ_{0,∞} = q⁰_κ`; then `q⁰_κ ∘ i = id_C`.
  show GlobularFunctor.comp (GlobularFunctor.comp (retraction hΘ P s κ)
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map)
    (extendedInclusion (AraCoherator.standard Θ) P s).map = _
  rw [retraction_comp_stageLeg hΘ P s κ 0]
  exact retractionExtendedCoherator_comp_inclusion P s κ

/-- **Characterization of the retraction**, part (a) (blueprint `thm:vertical-retraction` (a)). Let `Θ` be a
globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative cellular
morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a global
contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ`
with its formal contraction `χ_𝓕`. Then the retraction `q_κ : 𝓝(C) → C` of the vertical extension for `κ` is a
retraction of the vertical extension for `κ` (`def:retraction-for`): `q_κ ∘ ῑ = id_C`, `q_κ ∘ υ_∞ = ind_{λ,χ_κ}`, and
for every `r ≥ 0` the morphism `q_κ ∘ ϖ_{r+1,∞}` extends `q_κ ∘ ϖ_{r,∞}` along the step `ϖ_r`, carrying each filler
`h^𝓝_{r,i}` to the filler `κ(q_κ(ϖ_{r,∞}(p^𝓝_{r,i})))`. -/
theorem isRetractionFor_retraction (κ : GlobalContraction C) : IsRetractionFor hΘ P s κ (retraction hΘ P s κ) where
  comp_inclusion := retraction_comp_inclusion hΘ P s κ
  comp_fromCoherator := retraction_comp_fromCoherator hΘ P s κ
  -- Condition (iii): `q_{κ,r+1}` extends `q_{κ,r}` with the fillers of `κ` along `q_{κ,r}` (`def:retraction-stages`
  -- (3)), moved along the equations `q_κ ∘ ϖ_{r,∞} = q_{κ,r}` at `r` and at `r + 1`.
  comp_stageLeg_succ r := κ.extends_fillerFamily_congr _ (retraction_comp_stageLeg hΘ P s κ r).symm
    (retraction_comp_stageLeg hΘ P s κ (r + 1)).symm (retractionStage_succ_extends hΘ P s κ r)

/-- The first induction of the proof of `thm:vertical-retraction` (b): a retraction `q` of the vertical extension for
`κ` satisfies `q ∘ ϖ_{0,∞} ∘ ϖ⁰_{n,∞} = q⁰_{κ,n}` for every `n ≥ 0`. The proof is by induction on `n`. -/
theorem comp_extendedLeg_of_isRetractionFor {κ : GlobalContraction C}
    {q : GlobularFunctor
      (extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C}
    (hq : IsRetractionFor hΘ P s κ q) : ∀ n : Nat,
    GlobularFunctor.comp (GlobularFunctor.comp q
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map)
      (extendedLeg (AraCoherator.standard Θ) P s n).map
      = (retractionExtendedData P s κ n).1
  -- At `0` the left side is `q ∘ υ_∞`, and the claim is condition (ii).
  | 0 => hq.comp_fromCoherator
  | n + 1 => by
    -- Write `Q = q ∘ ϖ_{0,∞} ∘ ϖ⁰_{n+1,∞}` and `q₀ = q ∘ ϖ_{0,∞}`. First, `Q ∘ i_{n+1} = q ∘ ῑ ∘ λ_{n+1} = λ_{n+1}`,
    -- by the defining equation `i ∘ λ_{n+1} = ϖ⁰_{n+1,∞} ∘ i_{n+1}` of `i` (`def:extended-inclusion` (2)) and
    -- condition (i).
    have ih := comp_extendedLeg_of_isRetractionFor hq n
    have hi := (extends_iff_cellT _ _ _).mp (extendedStageInclusion_extends (AraCoherator.standard Θ) P s n)
    let q₀ : GlobularFunctor (extendedCoherator (AraCoherator.standard Θ) P s).ext C := GlobularFunctor.comp q
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map
    have h₃ : GlobularFunctor.comp (GlobularFunctor.comp q₀ (extendedLeg (AraCoherator.standard Θ) P s (n + 1)).map)
        (extendedStageInclusion (AraCoherator.standard Θ) P s (n + 1)).map = P.cocone.leg (n + 1) := by
      refine Eq.trans (congrArg (GlobularFunctor.comp q₀)
        (extendedInclusion_leg (AraCoherator.standard Θ) P s (n + 1)).symm) ?_
      exact congrArg (fun t => GlobularFunctor.comp t (P.cocone.leg (n + 1))) hq.comp_inclusion
    -- Second, `Q` extends `q⁰_{κ,n}` along `ϖ⁰_n`, carrying `η^n_j` to `φ_{(n,j)} = λ_{n+1}(h_{n,j})`: the equation
    -- `Q ∘ ϖ⁰_n = q⁰_{κ,n}` comes from `ϖ⁰_{n+1,∞} ∘ ϖ⁰_n = ϖ⁰_{n,∞}` (`lem:presented-colimit-steps`) and the induction
    -- hypothesis, and `Q(η^n_j) = Q(i_{n+1}(h_{n,j})) = λ_{n+1}(h_{n,j})` from `lem:extended-steps` (b) and `h₃`.
    have hL : Extends (extendedFillerData (AraCoherator.standard Θ) P s n)
        (towerFillers (AraCoherator.standard Θ) P s n (retractionExtendedData P s κ n).1
          (retractionExtendedData P s κ n).2)
        (GlobularFunctor.comp q₀ (extendedLeg (AraCoherator.standard Θ) P s (n + 1)).map) := by
      refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun j => ?_⟩
      · exact Eq.trans (congrArg (GlobularFunctor.comp q₀) (extendedLeg_map_succ (AraCoherator.standard Θ) P s n)) ih
      · refine Eq.trans ?_ (towerFillers_cellT (AraCoherator.standard Θ) P s n _ _ j).symm
        refine Eq.trans (GlobularFunctor.cellT_congr _ (hi.2 j).symm) ?_
        refine Eq.trans (GlobularFunctor.cellT_comp _ _ _).symm ?_
        exact GlobularFunctor.cellT_eq_of_eq h₃ _
    -- `q⁰_{κ,n+1}` extends `q⁰_{κ,n}` in the same way, and `ϖ⁰_n` adjoins exactly the fillers of `L_n`
    -- (`lem:extended-steps` (a)); the uniqueness in `def:is-filling-by` gives `Q = q⁰_{κ,n+1}`.
    exact ((isFillingBy_extendedFillerData (AraCoherator.standard Θ) P s n) C _ _).2 _ _ hL
      (retractionExtendedNext_extends (AraCoherator.standard Θ) P s n _ _)

/-- The conclusion of the first induction of the proof of `thm:vertical-retraction` (b): a retraction `q` of the
vertical extension for `κ` satisfies `q ∘ ϖ_{0,∞} = q⁰_κ`. Both sides agree on every leg `ϖ⁰_{n,∞}` of the chosen
colimit `𝓝₀(C)` (`comp_extendedLeg_of_isRetractionFor`), which is a colimit cocone (`lem:chosen-chain-cocone`,
`lem:chain-colimit-hom-ext`). -/
theorem comp_stageLeg_zero_of_isRetractionFor {κ : GlobalContraction C}
    {q : GlobularFunctor
      (extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C}
    (hq : IsRetractionFor hΘ P s κ q) :
    GlobularFunctor.comp q
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map
      = retractionExtendedCoherator P s κ := by
  refine (PresentedExt.chosenColimCocone_isColimit (extendedStage (AraCoherator.standard Θ) P s)
    (extendedStep (AraCoherator.standard Θ) P s)).hom_ext _ _ (fun n => ?_)
  cases n with
  | zero =>
    show GlobularFunctor.comp (GlobularFunctor.comp q
        (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map)
        (extendedLeg (AraCoherator.standard Θ) P s 0).map
      = GlobularFunctor.comp (retractionExtendedCoherator P s κ) (extendedLeg (AraCoherator.standard Θ) P s 0).map
    rw [comp_extendedLeg_of_isRetractionFor hΘ P s hq 0, retractionExtendedCoherator_comp_extendedLeg]
  | succ n =>
    show GlobularFunctor.comp (GlobularFunctor.comp q
        (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map)
        (extendedLeg (AraCoherator.standard Θ) P s (n + 1)).map
      = GlobularFunctor.comp (retractionExtendedCoherator P s κ)
          (extendedLeg (AraCoherator.standard Θ) P s (n + 1)).map
    rw [comp_extendedLeg_of_isRetractionFor hΘ P s hq (n + 1), retractionExtendedCoherator_comp_extendedLeg]

/-- The second induction of the proof of `thm:vertical-retraction` (b): a retraction `q` of the vertical extension for
`κ` satisfies `q ∘ ϖ_{r,∞} = q_{κ,r}` for every `r ≥ 0`. The proof is by induction on `r`; the case `r = 0` is
`comp_stageLeg_zero_of_isRetractionFor`. -/
theorem comp_stageLeg_of_isRetractionFor {κ : GlobalContraction C}
    {q : GlobularFunctor
      (extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C}
    (hq : IsRetractionFor hΘ P s κ q) : ∀ r : Nat,
    GlobularFunctor.comp q
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).map
      = retractionStage hΘ P s κ r
  | 0 => comp_stageLeg_zero_of_isRetractionFor hΘ P s hq
  | r + 1 => by
    -- By condition (iii) and the induction hypothesis, `q ∘ ϖ_{r+1,∞}` extends `q_{κ,r}` along `ϖ_r` with the fillers
    -- of `κ` along `q_{κ,r}`, and so does `q_{κ,r+1}` (`def:retraction-stages` (3)). The step `ϖ_r` adjoins exactly
    -- the fillers of `K_{𝒫_r}` (`lem:adjoin-pairs-map`), so the uniqueness in `def:is-filling-by` gives the equation.
    have ih := comp_stageLeg_of_isRetractionFor hq r
    have h₁ := κ.extends_fillerFamily_congr _ ih rfl (hq.comp_stageLeg_succ r)
    exact ((PresentedExt.isFillingBy_adjoinPairsData
      (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext
      ((stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).duePairs hΘ
        (AraCoherator.hasDimensionProperty Θ))) C _ _).2 _ _ h₁ (retractionStage_succ_extends hΘ P s κ r)

/-- **Characterization of the retraction**, part (b) (blueprint `thm:vertical-retraction` (b)). Let `Θ` be a
globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative cellular
morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a global
contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ`
with its formal contraction `χ_𝓕`. Every morphism of globular extensions `q : 𝓝(C) → C` that is a retraction of the
vertical extension for `κ` is equal to the retraction `q_κ`. -/
theorem eq_retraction {κ : GlobalContraction C}
    {q : GlobularFunctor
      (extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C}
    (hq : IsRetractionFor hΘ P s κ q) : q = retraction hΘ P s κ := by
  -- `q ∘ ϖ_{r,∞} = q_{κ,r} = q_κ ∘ ϖ_{r,∞}` for every `r`, and the chosen colimit cocone of the stages `𝓝_r` is a
  -- colimit cocone (`lem:chosen-chain-cocone`, `lem:chain-colimit-hom-ext`).
  refine (PresentedExt.chosenColimCocone_isColimit
    (fun r => (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext)
    (stageStep hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).hom_ext _ _
    (fun r => ?_)
  cases r with
  | zero =>
    show GlobularFunctor.comp q
        (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map
      = GlobularFunctor.comp (retraction hΘ P s κ)
          (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s 0).map
    rw [comp_stageLeg_of_isRetractionFor hΘ P s hq 0, retraction_comp_stageLeg]
  | succ r =>
    show GlobularFunctor.comp q
        (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s (r + 1)).map
      = GlobularFunctor.comp (retraction hΘ P s κ)
          (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s (r + 1)).map
    rw [comp_stageLeg_of_isRetractionFor hΘ P s hq (r + 1), retraction_comp_stageLeg]

/-- **The retraction carries the operations of the vertical extension to those of `κ`** (blueprint
`cor:retraction-operations`). Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, `s` a family of globular sum structures on the arities of the
generators of `P`, and `κ` a global contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the
standard Ara coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`, and `O^{υ_∞} = (υ_∞)_♯O(χ_𝓕)` its operations.
Then the image along the retraction `q_κ` of `O^{υ_∞}` is the family of composition operations of `κ`:
`(q_κ)_♯O^{υ_∞} = O_κ`. -/
theorem image_extensionOps_retraction (κ : GlobalContraction C) :
    (AraCoherator.extensionOps (AraCoherator.formalContraction hΘ)
      (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).image
      (retraction hΘ P s κ) = κ.compositionOps :=
  -- `cor:induced-extension-ops` for `υ_∞` and `ρ = q_κ`; its hypothesis is condition (ii) of `def:retraction-for`.
  AraCoherator.image_extensionOps_eq hΘ
    (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s) base κ
    (retraction hΘ P s κ) (retraction_comp_fromCoherator hΘ P s κ)

/-- **Composites of `κ` computed along the retraction**, left composites (blueprint `cor:retraction-composites`
(a)). Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a
global contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over
`Θ` with its formal contraction `χ_𝓕`, and `O^{υ_∞}` its operations. Let `Y` be a model of `C`, let `j < b` be natural
numbers, and let `m` be a `(j + 1)`-cell and `x` a `b`-cell of `Y` such that the source of `m` is the face
`τ_{j,b}^* x` (the hypothesis `hc`). Then the composite `m ∗_j x` computed with `O_κ` (`def:ops-composites`) is the
composite `m̄ ∗_j x̄` computed with the operations `O^{υ_∞}` in the restriction `q_κ^*Y`, read as a cell of `Y`. -/
theorem whiskerL_retraction (κ : GlobalContraction C) (Y : Mod C) {j b : Nat}
    (h : j < b) (m : Y.val.Cell (j + 1)) (x : Y.val.Cell b) (hc : Y.val.src m = cellFace Y.val h Globe.Face.tau x) :
    κ.compositionOps.whiskerL Y h m x
      = Presheaf.cellOfRestrict (retraction hΘ P s κ) Y.val
          ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (fromCoherator hΘ
            (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).whiskerL
            (restrictModel (retraction hΘ P s κ) Y) h
            (Presheaf.cellToRestrict (retraction hΘ P s κ) Y.val m)
            (Presheaf.cellToRestrict (retraction hΘ P s κ) Y.val x)) :=
  -- `cor:induced-composites` (a) with the presented extension `𝓝(C)`, the morphism `υ_∞`, `β = λ` and `ρ = q_κ`; its
  -- hypothesis `q_κ ∘ υ_∞ = ind_{λ,χ_κ}` is condition (ii) of `def:retraction-for`.
  AraCoherator.whiskerL_contraction_eq hΘ
    (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s) base κ
    (retraction hΘ P s κ) (retraction_comp_fromCoherator hΘ P s κ) Y h m x hc

/-- **Composites of `κ` computed along the retraction**, right composites and reversals (blueprint
`cor:retraction-composites` (b) and (c)). Let `Θ` be a globular completion, `λ : Θ → C` a morphism of globular
extensions with a presentation `P` as a relative cellular morphism, `s` a family of globular sum structures on the
arities of the generators of `P`, `κ` a global contraction of `C`, and `Y` a model of `C`. Let `𝓝(C)` be the vertical
extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`, and `O^{υ_∞}`
its operations.

(b) Let `j < b` be natural numbers, and let `x` be a `b`-cell and `m` a `(j + 1)`-cell of `Y` such that the face
`σ_{j,b}^* x` is the target of `m`. Then the composite `x ∗_j m` computed with `O_κ` (`def:ops-composites`) is the
composite `x̄ ∗_j m̄` computed with the operations `O^{υ_∞}` in the restriction `q_κ^*Y`, read as a cell of `Y`.

(c) Let `j ≥ 0` and let `m` be a `(j + 1)`-cell of `Y`. Then the reversal `m⁻¹` computed with `O_κ` is the reversal
of `m̄` computed with `O^{υ_∞}` in `q_κ^*Y`, read as a cell of `Y`.

The conclusion is the conjunction of (b) and (c) (`rem:retraction-composites`). -/
theorem whiskerR_reversal_retraction (κ : GlobalContraction C) (Y : Mod C) :
    (∀ {j b : Nat} (h : j < b) (x : Y.val.Cell b) (m : Y.val.Cell (j + 1))
        (_ : cellFace Y.val h Globe.Face.sigma x = Y.val.tgt m),
        κ.compositionOps.whiskerR Y h x m
          = Presheaf.cellOfRestrict (retraction hΘ P s κ) Y.val
              ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (fromCoherator hΘ
                (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).whiskerR
                (restrictModel (retraction hΘ P s κ) Y) h
                (Presheaf.cellToRestrict (retraction hΘ P s κ) Y.val x)
                (Presheaf.cellToRestrict (retraction hΘ P s κ) Y.val m))) ∧
      ∀ {j : Nat} (m : Y.val.Cell (j + 1)),
        κ.compositionOps.reversal Y m
          = Presheaf.cellOfRestrict (retraction hΘ P s κ) Y.val
              ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ) (fromCoherator hΘ
                (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).reversal
                (restrictModel (retraction hΘ P s κ) Y)
                (Presheaf.cellToRestrict (retraction hΘ P s κ) Y.val m)) :=
  -- `cor:induced-composites` (b) and (c) with the same data as in `whiskerL_retraction`.
  AraCoherator.whiskerR_reversal_contraction_eq hΘ
    (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s) base κ
    (retraction hΘ P s κ) (retraction_comp_fromCoherator hΘ P s κ) Y

/-- **Identity cells of `κ` computed along the retraction** (blueprint `cor:retraction-composites` (d)). Let
`Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a global
contraction of `C`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ`
with its formal contraction `χ_𝓕`, and `O^{υ_∞}` its operations. Let `Y` be a model of `C`, `j ≥ 0` and `y ∈ Y_j`.
Then the identity cell `1_y` computed with the composition operations `O_κ` in `Y` is the identity cell `1_ȳ` computed
with `O^{υ_∞}` in the restriction `q_κ^*Y`, read back as a cell of `Y`. -/
theorem identity_retraction (κ : GlobalContraction C) (Y : Mod C) {j : Nat} (y : Y.val.Cell j) :
    κ.compositionOps.identity Y y
      = Presheaf.cellOfRestrict (retraction hΘ P s κ) Y.val
          ((AraCoherator.extensionOps (AraCoherator.formalContraction hΘ)
            (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).identity
            (restrictModel (retraction hΘ P s κ) Y) (Presheaf.cellToRestrict (retraction hΘ P s κ) Y.val y)) := by
  -- `O_κ = (q_κ)_♯O^{υ_∞}` (`cor:retraction-operations`), then `lem:ops-image-reversal` (b).
  rw [← image_extensionOps_retraction hΘ P s κ]
  exact CompositionOps.image_identity _ (retraction hΘ P s κ) Y y

end VerticalExt

end HomotopyHypothesis.Globular
