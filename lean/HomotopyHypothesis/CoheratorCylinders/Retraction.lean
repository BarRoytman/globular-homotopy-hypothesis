import HomotopyHypothesis.VerticalExtension.Stages
import HomotopyHypothesis.AraCoherator.Induced
import HomotopyHypothesis.AraCoherator.FormalOps
import HomotopyHypothesis.Coherator.Coherator
import HomotopyHypothesis.Globular.FillerCast
import HomotopyHypothesis.Cellular.Lift
import HomotopyHypothesis.Cellular.FillingIso

/-!
# The retraction of the vertical extension

This file formalizes the first part of the blueprint section "The retraction of the vertical extension"
(`sec:coheratorcylinders-retraction`): the conditions that make a morphism a retraction of the vertical extension
for a global contraction (`def:retraction-for`), the step of the retraction on the extended stages
(`def:retraction-extended-step`), the stages of the retraction (`def:retraction-stages`), and the retraction itself
(`def:vertical-retraction`). The characterization of the retraction (`thm:vertical-retraction`) and the composition
operations it carries to `C` (`cor:retraction-operations`) are proved in `RetractionProperties.lean`.

Throughout, `Θ` is a globular extension, `base` is a morphism of globular extensions `λ : Θ → C` with a presentation
`P` as a relative cellular morphism, `s` is a family of globular sum structures on the arities of the generators of
`P`, and `κ` is a global contraction of `C` with admissible contraction `χ_κ`. From the stages of the vertical
extension on, `Θ` is a globular completion, and the vertical extension `𝓝(C)` is formed over the standard Ara
coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`. The retraction `q_κ : 𝓝(C) → C` is defined along the two
chains whose colimits build the vertical extension. On the stages `𝓝_{0,n}` of `𝓕` extended by `C`, the morphism
`q⁰_{κ,0}` is `ind_{λ,χ_κ}`, and `q⁰_{κ,n+1}` extends `q⁰_{κ,n}` along the step `ϖ⁰_n`, carrying the adjoined fillers
`η^n_j` to the fillers `φ_{(n,j)} = λ_{n+1}(h_{n,j})` of the generators of `P` of level `n`. The morphism
`q⁰_κ : 𝓝₀(C) → C` is the mediating morphism of the `q⁰_{κ,n}`. On the stages `𝓝_r` of the vertical extension,
`q_{κ,0} = q⁰_κ`, and `q_{κ,r+1}` extends `q_{κ,r}` along the step `ϖ_r`, carrying the filler adjoined for each due
vertical pair to the filler that `κ` assigns to the image of the pair. The retraction `q_κ` is the mediating morphism
of the `q_{κ,r}`.

The formalization follows the blueprint, with the encodings of `rem:retraction-stages`. Each extension along a step is
chosen by the axiom of choice from the existence half of `def:is-filling-by`; the uniqueness half is used only in
`RetractionProperties.lean`. The step of the first recursion (`def:retraction-extended-step`: `towerFillers`,
`retractionExtendedNext`, `retractionExtendedNext_comp_incl`) never uses the start `q⁰_{κ,0} = ind_{λ,χ_κ}`, so it is
stated for any presented extension `𝓐` over `Θ` extended by `C`. It takes a morphism `G : 𝓝_{0,n} → C` together with a
proof of `G ∘ i_n = λ_n`, because the cells `φ_{(n,j)}` are fillers of the images under `G` of the pairs of `L_n` only
through this equation; the next morphism satisfies it at `n + 1` (`comp_extendedStageInclusion_succ`). So the value
at `n` of the recursion of `def:retraction-stages` (1) is the pair of `q⁰_{κ,n}` and a proof of `q⁰_{κ,n} ∘ i_n = λ_n`
(`eq:retraction-stage-inclusion`). The two recursions are written with the recursor `Nat.rec`, so that their steps
appear in the terms of the definitions.
Fillers are moved along equations of morphisms by `Filler.cast`, which is an identity on paper (`rem:filler-moves`,
`rem:transport`), and two cells at objects that are equal only through such an equation are compared as packaged
cells (`rem:packaged-cells`).

The main declarations are `VerticalExt.IsRetractionFor`,
`VerticalExt.retractionExtendedNext`, `VerticalExt.retractionExtendedData`, `VerticalExt.retractionExtendedCoherator`,
`VerticalExt.retractionStage` and `VerticalExt.retraction`. The other declarations are unfolding equations, defining
equations of the mediating morphisms and steps of the proofs.

## Background

Recall from `Coherator/Coherator.lean` that a global contraction `κ` of `C` (`GlobalContraction C`,
`def:global-contraction`) assigns to every parallel pair `p` of `C` a filler `κ(p)`, and that for filler data
`K = (I, p, h)` over a morphism and a morphism `G` into `C`, the fillers of `κ` along `G` for `K`
(`κ.fillerFamily K G`, `def:contraction-fillers`) are the fillers `κ(G(p_i))`. Its admissible contraction `χ_κ`
is `κ.admissibleContraction` (`AraCoherator/AdmissibleContraction.lean`, `def:gc-admissible-contraction`). The
standard Ara coherator `𝓕` over `Θ` is `AraCoherator.standard Θ` (`AraCoherator/Stages.lean`,
`def:std-ara-coherator`); `AraCoherator.hasDimensionProperty Θ` says that its generators have the dimension property
(`lem:std-ara-dimension-property` (b)), and `AraCoherator.formalContraction hΘ` is its formal contraction `χ_𝓕`
(`AraCoherator/FormalOps.lean`, `def:formal-contraction`). For an admissible contraction `χ` of `C`,
`AraCoherator.induced base χ` is the morphism `ind_{λ,χ} : 𝓕 → C` induced by `χ` over `λ` (`def:induced-morphism`).
The image pair `G(p)` of a parallel pair `p` under a morphism `G` is `ParallelPair.map G p` (`def:image-pair`).

Recall from `Cellular/Filling.lean` that filler data `K = (I, p, h)` over a morphism `F : E → E'` of globular
extensions (`FillerData F`, `def:filler-data`) consists of parallel pairs `p_i` of `E` and fillers `h_i` of their images
`F(p_i)`. A family of fillers for `K` along a morphism `G : E → D` (`FillerFamily K G`, `def:filler-family`) is a
filler `k_i` of `G(p_i)` for each `i ∈ I`. The predicate `Extends K k U` says that `U : E' → D` extends `G` along
`F`, carrying `h` to `k` (`def:extends`): `U ∘ F = G`, and `U(h_i) = k_i` for every `i`, read along the first
equation. The predicate `IsFillingBy K` says that `F` adjoins exactly the fillers of `K` (`def:is-filling-by`): for
every `G` and every family `k`, exactly one morphism `U` extends `G` along `F` carrying `h` to `k`. The packaged cell
`C.cellT x` of a cell `x` (`Globular/CellTriple.lean`, `rem:packaged-cells`) is the triple of its dimension, its object
and `x`.

The presentation `P` (`RelCellular base`, `def:rel-cellular`) has a cellular tower with steps `F_n : C_n → C_{n+1}`
(`P.tower.chain.step n`) and filler data `K_n = (I_n, p_n, h_n)` (`P.tower.fillers n`), and a colimit cocone with legs
`λ_n` (`P.cocone.leg n`), `λ_0 = λ` (`P.leg_zero`) and `λ_{n+1} ∘ F_n = λ_n` (`P.cocone.leg_step n`). The filler of the
generator `g = (n, j)` in `C` is `φ_g = λ_{n+1}(h_{n,j})` (`P.genFiller g`, `def:gen-filler`). From the chapter "The
vertical extension" we use the stages `𝓝_{0,n}` of a presented extension `𝓐` extended by `C` (`extendedStage 𝓐 P s`),
their steps `ϖ⁰_n` (`extendedStep`), the inclusions `i_n : C_n → 𝓝_{0,n}` (`extendedStageInclusion`), the filler data
`L_n` over `ϖ⁰_n` with pairs `i_n(p_{n,j})` and fillers `η^n_j` (`extendedFillerData`, `lem:extended-steps`), the
colimit `𝓝₀(C)` (`extendedCoherator`) and its legs `ϖ⁰_{n,∞}` (`extendedLeg`), all in
`VerticalExtension/ExtendedStages.lean` and `ExtendedCoherator.lean`. We also use, from `VerticalExtension/Stages.lean`,
the stages `𝓝_r` (`stage hΘ hA χ P s r`, with `hA` the dimension property of `𝓕` and `χ = χ_𝓕`), their steps `ϖ_r`
(`stageStep`), the vertical extension `𝓝(C)` (`extension`), its legs `ϖ_{r,∞}` (`stageLeg`), its morphism from `𝓕`,
`υ_∞` (`fromCoherator`), and its inclusion `ῑ : C → 𝓝(C)` (`inclusion`). The step `ϖ_r` is the chosen filling of the
family `𝒫_r` of due vertical pairs of the stage `r` (`(stage hΘ hA χ P s r).duePairs hΘ hA`, `def:vertical-due`). Its
filler data `K_{𝒫_r}` (`(stage hΘ hA χ P s r).ext.adjoinPairsData ((stage hΘ hA χ P s r).duePairs hΘ hA)`,
`def:adjoin-pairs-map`) has the pairs `p^𝓝_{r,i}` and the fillers `h^𝓝_{r,i}`, for `i ∈ I^𝓝_r`. A morphism of presented
extensions, such as a leg, a step or an inclusion, enters a composite with a morphism into `C` through its morphism of
globular extensions (`.map`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

/-- The extension condition with the fillers of `κ` is invariant under equations `G = G'` and `U = U'` of the
morphisms involved. It is used in `RetractionProperties.lean` to read condition (iii) of `def:retraction-for` through
equations between composites with the legs `ϖ_{r,∞}`. -/
theorem GlobalContraction.extends_fillerFamily_congr {C : GlobularExtension} (κ : GlobalContraction C)
    {E E' : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F) {G G' : GlobularFunctor E C}
    {U U' : GlobularFunctor E' C} (hG : G = G') (hU : U = U') (h : Extends K (κ.fillerFamily K G) U) :
    Extends K (κ.fillerFamily K G') U' := by
  subst hG
  subst hU
  exact h

variable {Θ C : GlobularExtension} {base : GlobularFunctor Θ C}

namespace VerticalExt

/-- **Retractions of the vertical extension for a global contraction** (blueprint `def:retraction-for`). Let
`Θ` be a globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a global
contraction of `C` with admissible contraction `χ_κ`. Let `𝓝(C)` be the vertical extension of `(P, s)` over the
standard Ara coherator `𝓕` over `Θ` with its formal contraction `χ_𝓕`. A morphism of globular extensions
`q : 𝓝(C) → C` is a retraction of the vertical extension for `κ` if the following hold.

* (i) The morphism `q` is a left inverse of the inclusion: `q ∘ ῑ = id_C` (`comp_inclusion`).
* (ii) On `𝓕`, `q` is the morphism induced by `χ_κ` over `λ`: `q ∘ υ_∞ = ind_{λ,χ_κ}` (`comp_fromCoherator`).
* (iii) For every `r ≥ 0`, the morphism `q ∘ ϖ_{r+1,∞}` extends `q ∘ ϖ_{r,∞}` along the step `ϖ_r`, carrying the
  fillers `h^𝓝_{r,i}` of `K_{𝒫_r}` to the fillers `κ(q(ϖ_{r,∞}(p^𝓝_{r,i})))` of `κ` along `q ∘ ϖ_{r,∞}`
  (`comp_stageLeg_succ`).

In (iii) the step `ϖ_r` appears through its filler data `K_{𝒫_r}`, which lies over the morphism of globular
extensions of `ϖ_r` by definition. -/
structure IsRetractionFor (hΘ : IsCompletion Θ) (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (κ : GlobalContraction C)
    (q : GlobularFunctor
      (extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C) :
    Prop where
  comp_inclusion : GlobularFunctor.comp q
      (inclusion hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).map
    = GlobularFunctor.id C
  comp_fromCoherator : GlobularFunctor.comp q
      (fromCoherator hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).map
    = AraCoherator.induced base κ.admissibleContraction
  comp_stageLeg_succ : ∀ r : Nat,
    Extends (PresentedExt.adjoinPairsData
        (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext
        ((stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).duePairs hΘ
          (AraCoherator.hasDimensionProperty Θ)))
      (κ.fillerFamily _ (GlobularFunctor.comp q
        (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).map))
      (GlobularFunctor.comp q
        (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s (r + 1)).map)

/-! ### A presented extension extended by `C` -/

section Extended

variable (𝓐 : PresentedExt Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The fillers of the generators of level `n` along `G`** (blueprint `def:retraction-extended-step` (1)). For a
presented extension `𝓐` over `Θ` and `G : 𝓝_{0,n} → C` with `G ∘ i_n = λ_n`, the family of fillers for `L_n` along `G`
whose member at `j` is `φ_{(n,j)} = λ_{n+1}(h_{n,j})`, a filler of `λ_{n+1}(F_n(p_{n,j}))`, read as a filler of
`G(i_n(p_{n,j}))` along `λ_{n+1} ∘ F_n = λ_n = G ∘ i_n` (`Filler.toComp`, `Filler.cast`, `Filler.ofComp`). -/
noncomputable def towerFillers (n : Nat) (G : GlobularFunctor (extendedStage 𝓐 P s n).ext C)
    (hG : GlobularFunctor.comp G (extendedStageInclusion 𝓐 P s n).map = P.cocone.leg n) :
    FillerFamily (extendedFillerData 𝓐 P s n) G :=
  fun j => Filler.ofComp (Filler.cast (Eq.trans (P.cocone.leg_step n) hG.symm) (Filler.toComp (P.genFiller ⟨n, j⟩)))

/-- The filler of `towerFillers` at `j` has the packaged cell of `λ_{n+1}(h_{n,j})`: moving a filler along an
equation keeps its cell. -/
theorem towerFillers_cellT (n : Nat) (G : GlobularFunctor (extendedStage 𝓐 P s n).ext C)
    (hG : GlobularFunctor.comp G (extendedStageInclusion 𝓐 P s n).map = P.cocone.leg n)
    (j : (P.tower.fillers n).Index) :
    C.cellT (towerFillers 𝓐 P s n G hG j).cell
      = C.cellT ((P.cocone.leg (n + 1)).cell ((P.tower.fillers n).filler j).cell) :=
  Filler.cast_cellT (Eq.trans (P.cocone.leg_step n) hG.symm) (Filler.toComp (P.genFiller ⟨n, j⟩))

/-- **The next morphism** (blueprint `def:retraction-extended-step` (2)). For a presented extension `𝓐` over `Θ` and
a morphism `G : 𝓝_{0,n} → C` with `G ∘ i_n = λ_n`, the morphism `G' : 𝓝_{0,n+1} → C` that extends `G` along the step
`ϖ⁰_n`, carrying the fillers `η^n` of `L_n` to the fillers `φ_{(n,j)}` of `towerFillers`. It is chosen among the
morphisms that the existence half of `def:is-filling-by` for `L_n` provides (`lem:extended-steps` (a)). -/
noncomputable def retractionExtendedNext (n : Nat) (G : GlobularFunctor (extendedStage 𝓐 P s n).ext C)
    (hG : GlobularFunctor.comp G (extendedStageInclusion 𝓐 P s n).map = P.cocone.leg n) :
    GlobularFunctor (extendedStage 𝓐 P s (n + 1)).ext C :=
  Classical.choose ((isFillingBy_extendedFillerData 𝓐 P s n) C G (towerFillers 𝓐 P s n G hG)).1

/-- The morphism `retractionExtendedNext` extends `G` along `ϖ⁰_n`, carrying `η^n` to the fillers `φ_{(n,j)}`. -/
theorem retractionExtendedNext_extends (n : Nat) (G : GlobularFunctor (extendedStage 𝓐 P s n).ext C)
    (hG : GlobularFunctor.comp G (extendedStageInclusion 𝓐 P s n).map = P.cocone.leg n) :
    Extends (extendedFillerData 𝓐 P s n) (towerFillers 𝓐 P s n G hG) (retractionExtendedNext 𝓐 P s n G hG) :=
  Classical.choose_spec ((isFillingBy_extendedFillerData 𝓐 P s n) C G (towerFillers 𝓐 P s n G hG)).1

/-- Step 2 of the proof of `def:retraction-extended-step`. Let `L : 𝓝_{0,n+1} → C` be a morphism of globular
extensions with `L ∘ ϖ⁰_n ∘ i_n = λ_n` such that `L(η^n_j)` and `λ_{n+1}(h_{n,j})` have the same packaged cell
(`rem:packaged-cells`) for every `j ∈ I_n`. Then `L ∘ i_{n+1} = λ_{n+1}`. -/
theorem comp_extendedStageInclusion_succ (n : Nat) (L : GlobularFunctor (extendedStage 𝓐 P s (n + 1)).ext C)
    (hL : GlobularFunctor.comp (GlobularFunctor.comp L (extendedStep 𝓐 P s n).map) (extendedStageInclusion 𝓐 P s n).map
      = P.cocone.leg n)
    (hc : ∀ j : (P.tower.fillers n).Index, C.cellT (L.cell ((extendedFillerData 𝓐 P s n).filler j).cell)
      = C.cellT ((P.cocone.leg (n + 1)).cell ((P.tower.fillers n).filler j).cell)) :
    GlobularFunctor.comp L (extendedStageInclusion 𝓐 P s (n + 1)).map = P.cocone.leg (n + 1) := by
  -- Both sides extend `λ_n` along `F_n`, carrying `h_n` to the cells `φ_{(n,j)}` moved along `λ_{n+1} ∘ F_n = λ_n`.
  -- For `λ_{n+1}` this is the cocone equation.
  let k : FillerFamily (P.tower.fillers n) (P.cocone.leg n) := fun j =>
    Filler.cast (P.cocone.leg_step n) (imageFillers (P.tower.fillers n) (P.cocone.leg (n + 1)) j)
  have h₁ : Extends (P.tower.fillers n) k (P.cocone.leg (n + 1)) :=
    extends_of_eq (P.tower.fillers n) (P.cocone.leg (n + 1)) (P.cocone.leg_step n)
  -- For `L ∘ i_{n+1}`, by `lem:extended-steps` (b): `i_{n+1} ∘ F_n = ϖ⁰_n ∘ i_n` and `i_{n+1}(h_{n,j}) = η^n_j`.
  have hi := (extends_iff_cellT _ _ _).mp (extendedStageInclusion_extends 𝓐 P s n)
  have h₂ : Extends (P.tower.fillers n) k (GlobularFunctor.comp L (extendedStageInclusion 𝓐 P s (n + 1)).map) := by
    refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun j => ?_⟩
    · show GlobularFunctor.comp L (GlobularFunctor.comp (extendedStageInclusion 𝓐 P s (n + 1)).map
        (P.tower.chain.step n)) = P.cocone.leg n
      rw [extendedStageInclusion_step 𝓐 P s n]
      exact hL
    · refine Eq.trans (GlobularFunctor.cellT_comp L _ _) ?_
      refine Eq.trans (GlobularFunctor.cellT_congr L (hi.2 j)) ?_
      refine Eq.trans (hc j) ?_
      exact (Filler.cast_cellT (P.cocone.leg_step n) (imageFillers (P.tower.fillers n) (P.cocone.leg (n + 1)) j)).symm
  -- The uniqueness in `def:is-filling-by` for the step `F_n` of the tower.
  exact ((P.tower.free n) C (P.cocone.leg n) k).2 _ _ h₂ h₁

/-- **The next morphism keeps the inclusion equation** (blueprint `def:retraction-extended-step` (2), the displayed
equation). If `G : 𝓝_{0,n} → C` satisfies `G ∘ i_n = λ_n`, then its next morphism `G'` satisfies
`G' ∘ i_{n+1} = λ_{n+1}`. This is Step 2 of the blueprint proof, through `comp_extendedStageInclusion_succ`. -/
theorem retractionExtendedNext_comp_incl (n : Nat) (G : GlobularFunctor (extendedStage 𝓐 P s n).ext C)
    (hG : GlobularFunctor.comp G (extendedStageInclusion 𝓐 P s n).map = P.cocone.leg n) :
    GlobularFunctor.comp (retractionExtendedNext 𝓐 P s n G hG) (extendedStageInclusion 𝓐 P s (n + 1)).map
      = P.cocone.leg (n + 1) := by
  have he := (extends_iff_cellT _ _ _).mp (retractionExtendedNext_extends 𝓐 P s n G hG)
  refine comp_extendedStageInclusion_succ 𝓐 P s n _ ?_
    (fun j => Eq.trans (he.2 j) (towerFillers_cellT 𝓐 P s n G hG j))
  exact Eq.trans (congrArg (fun t => GlobularFunctor.comp t (extendedStageInclusion 𝓐 P s n).map) he.1) hG

/-- **The stages of the retraction on the standard Ara coherator extended by `C`** (blueprint
`def:retraction-stages` (1)). Let `Θ` be a globular extension, `λ : Θ → C` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, `s` a family of globular sum structures on the arities of the
generators of `P`, and `κ` a global contraction of `C` with admissible contraction `χ_κ`. Let `𝓝_{0,n}` be the stages
of the standard Ara coherator `𝓕` over `Θ` extended by `C`. For `n ≥ 0`, the morphism `q⁰_{κ,n} : 𝓝_{0,n} → C` is
defined together with the equation `q⁰_{κ,n} ∘ i_n = λ_n` (`eq:retraction-stage-inclusion`), by recursion on `n`. The
morphism `q⁰_{κ,0}` is `ind_{λ,χ_κ}`, and `q⁰_{κ,n+1}` extends `q⁰_{κ,n}` along `ϖ⁰_n`, carrying `η^n` to the fillers
`φ_{(n,j)}`: it is the next morphism of `q⁰_{κ,n}` (`def:retraction-extended-step` (2) with `𝓐 = 𝓕`). The value at
`n` is the pair of `q⁰_{κ,n}` and a proof of the equation. -/
noncomputable def retractionExtendedData (κ : GlobalContraction C) (n : Nat) :
    {G : GlobularFunctor (extendedStage (AraCoherator.standard Θ) P s n).ext C //
      GlobularFunctor.comp G (extendedStageInclusion (AraCoherator.standard Θ) P s n).map = P.cocone.leg n} :=
  Nat.rec (motive := fun n => {G : GlobularFunctor (extendedStage (AraCoherator.standard Θ) P s n).ext C //
      GlobularFunctor.comp G (extendedStageInclusion (AraCoherator.standard Θ) P s n).map = P.cocone.leg n})
    -- Step 1 of the blueprint proof: `ind_{λ,χ_κ} ∘ i_0 = λ = λ_0`, since `i_0` is the base of `𝓕`.
    ⟨AraCoherator.induced base κ.admissibleContraction,
      Eq.trans (AraCoherator.induced_comp_base base κ.admissibleContraction) P.leg_zero.symm⟩
    (fun n G => ⟨retractionExtendedNext (AraCoherator.standard Θ) P s n G.1 G.2,
      retractionExtendedNext_comp_incl (AraCoherator.standard Θ) P s n G.1 G.2⟩) n

/-- The equation `q⁰_{κ,0} = ind_{λ,χ_κ}` of `def:retraction-stages` (1), by definition. -/
theorem retractionExtendedData_zero (κ : GlobalContraction C) :
    (retractionExtendedData P s κ 0).1 = AraCoherator.induced base κ.admissibleContraction := rfl

/-- The morphism `q⁰_{κ,n+1}` is the step of the recursion applied to `q⁰_{κ,n}`, by definition. -/
theorem retractionExtendedData_succ (κ : GlobalContraction C) (n : Nat) :
    (retractionExtendedData P s κ (n + 1)).1
      = retractionExtendedNext (AraCoherator.standard Θ) P s n (retractionExtendedData P s κ n).1
          (retractionExtendedData P s κ n).2 := rfl

/-- The equation `q⁰_{κ,n+1} ∘ ϖ⁰_n = q⁰_{κ,n}`, condition (i) of `def:extends` for the step of the recursion. -/
theorem retractionExtendedData_step (κ : GlobalContraction C) (n : Nat) :
    GlobularFunctor.comp (retractionExtendedData P s κ (n + 1)).1 (extendedStep (AraCoherator.standard Θ) P s n).map
      = (retractionExtendedData P s κ n).1 :=
  ((extends_iff_cellT _ _ _).mp (retractionExtendedNext_extends (AraCoherator.standard Θ) P s n _ _)).1

/-- **The retraction on the standard Ara coherator extended by `C`** (blueprint `def:retraction-stages` (2)).
For `Θ`, `λ`, `P`, `s` and `κ` as in `retractionExtendedData`, the morphism `q⁰_κ : 𝓝₀(C) → C` out of the chosen
colimit `𝓝₀(C)` of the stages `𝓝_{0,n}` of `𝓕` extended by `C`, with `q⁰_κ ∘ ϖ⁰_{n,∞} = q⁰_{κ,n}` for every
`n ≥ 0`: the mediating morphism of the cocone of the `q⁰_{κ,n}`. -/
noncomputable def retractionExtendedCoherator (κ : GlobalContraction C) :
    GlobularFunctor (extendedCoherator (AraCoherator.standard Θ) P s).ext C :=
  (PresentedExt.chosenColimCocone_isColimit (extendedStage (AraCoherator.standard Θ) P s)
    (extendedStep (AraCoherator.standard Θ) P s)).desc
    (ChainFrom.ofStepsCocone (C := extCat) (fun n => (retractionExtendedData P s κ n).1)
      (retractionExtendedData_step P s κ))

/-- The equation `q⁰_κ ∘ ϖ⁰_{n,∞} = q⁰_{κ,n}` of `def:retraction-stages` (2), by `lem:chain-colimit-desc`. The legs of
the cocone of the `q⁰_{κ,n}` are defined by cases on `n`, so the equation is read in each case. -/
theorem retractionExtendedCoherator_comp_extendedLeg (κ : GlobalContraction C) (n : Nat) :
    GlobularFunctor.comp (retractionExtendedCoherator P s κ) (extendedLeg (AraCoherator.standard Θ) P s n).map
      = (retractionExtendedData P s κ n).1 := by
  cases n with
  | zero =>
    exact (PresentedExt.chosenColimCocone_isColimit (extendedStage (AraCoherator.standard Θ) P s)
      (extendedStep (AraCoherator.standard Θ) P s)).desc_leg
      (ChainFrom.ofStepsCocone (C := extCat) (fun n => (retractionExtendedData P s κ n).1)
        (retractionExtendedData_step P s κ)) 0
  | succ n =>
    exact (PresentedExt.chosenColimCocone_isColimit (extendedStage (AraCoherator.standard Θ) P s)
      (extendedStep (AraCoherator.standard Θ) P s)).desc_leg
      (ChainFrom.ofStepsCocone (C := extCat) (fun n => (retractionExtendedData P s κ n).1)
        (retractionExtendedData_step P s κ)) (n + 1)

end Extended

/-! ### The stages of the vertical extension -/

section Stages

variable (hΘ : IsCompletion Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The stages of the retraction on the vertical extension** (blueprint `def:retraction-stages` (3)). Let `Θ`
be a globular completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative cellular
morphism, `s` a family of globular sum structures on the arities of the generators of `P`, and `κ` a global
contraction of `C`. Let `𝓝_r` be the stages of the vertical extension of `(P, s)` over the standard Ara coherator `𝓕`
over `Θ` with its formal contraction `χ_𝓕`. For `r ≥ 0`, the morphism `q_{κ,r} : 𝓝_r → C` is defined by recursion on
`r`. The morphism `q_{κ,0}` is `q⁰_κ`, and `q_{κ,r+1}` extends `q_{κ,r}` along the step `ϖ_r`, carrying the fillers
`h^𝓝_{r,i}` of `K_{𝒫_r}` to the fillers `κ(q_{κ,r}(p^𝓝_{r,i}))` of `κ` along `q_{κ,r}`. It is chosen from the
existence half of `def:is-filling-by` for `K_{𝒫_r}` (`lem:adjoin-pairs-map`). -/
noncomputable def retractionStage (κ : GlobalContraction C) (r : Nat) :
    GlobularFunctor
      (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext.ext C :=
  Nat.rec (motive := fun r => GlobularFunctor
      (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext.ext C)
    (retractionExtendedCoherator P s κ)
    (fun r q => Classical.choose
      ((PresentedExt.isFillingBy_adjoinPairsData
        (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext
        ((stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).duePairs hΘ
          (AraCoherator.hasDimensionProperty Θ))) C q (κ.fillerFamily _ q)).1) r

/-- The equation `q_{κ,0} = q⁰_κ`, by definition. -/
theorem retractionStage_zero (κ : GlobalContraction C) :
    retractionStage hΘ P s κ 0 = retractionExtendedCoherator P s κ := rfl

/-- The morphism `q_{κ,r+1}` extends `q_{κ,r}` along `ϖ_r`, carrying the fillers of `K_{𝒫_r}` to the fillers of `κ`
along `q_{κ,r}`, as `def:retraction-stages` (3) requires. -/
theorem retractionStage_succ_extends (κ : GlobalContraction C) (r : Nat) :
    Extends (PresentedExt.adjoinPairsData
        (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext
        ((stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).duePairs hΘ
          (AraCoherator.hasDimensionProperty Θ)))
      (κ.fillerFamily _ (retractionStage hΘ P s κ r)) (retractionStage hΘ P s κ (r + 1)) :=
  Classical.choose_spec
    ((PresentedExt.isFillingBy_adjoinPairsData
      (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext
      ((stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).duePairs hΘ
        (AraCoherator.hasDimensionProperty Θ))) C
      (retractionStage hΘ P s κ r) (κ.fillerFamily _ (retractionStage hΘ P s κ r))).1

/-- The equation `q_{κ,r+1} ∘ ϖ_r = q_{κ,r}`, condition (i) of `def:extends` for the step of the recursion. -/
theorem retractionStage_succ_comp (κ : GlobalContraction C) (r : Nat) :
    GlobularFunctor.comp (retractionStage hΘ P s κ (r + 1))
      (stageStep hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).map
      = retractionStage hΘ P s κ r :=
  ((extends_iff_cellT _ _ _).mp (retractionStage_succ_extends hΘ P s κ r)).1

/-- **The retraction of the vertical extension** (blueprint `def:vertical-retraction`). Let `Θ` be a globular
completion, `λ : Θ → C` a morphism of globular extensions with a presentation `P` as a relative cellular morphism, `s`
a family of globular sum structures on the arities of the generators of `P`, and `κ` a global contraction of `C`. Let
`𝓝(C)` be the vertical extension of `(P, s)` over the standard Ara coherator `𝓕` over `Θ` with its formal contraction
`χ_𝓕`. The retraction of the vertical extension for `κ` is the morphism of globular extensions `q_κ : 𝓝(C) → C` out
of the chosen colimit with `q_κ ∘ ϖ_{r,∞} = q_{κ,r}` for every `r ≥ 0`, the mediating morphism of the cocone of the
`q_{κ,r}`. -/
noncomputable def retraction (κ : GlobalContraction C) :
    GlobularFunctor
      (extension hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s).ext C :=
  (PresentedExt.chosenColimCocone_isColimit
    (fun r => (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext)
    (stageStep hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).desc
    (ChainFrom.ofStepsCocone (C := extCat) (retractionStage hΘ P s κ) (retractionStage_succ_comp hΘ P s κ))

/-- The equation `q_κ ∘ ϖ_{r,∞} = q_{κ,r}` of `def:vertical-retraction`, by `lem:chain-colimit-desc`. The legs of the
cocone of the `q_{κ,r}` are defined by cases on `r`, so the equation is read in each case. -/
theorem retraction_comp_stageLeg (κ : GlobalContraction C) (r : Nat) :
    GlobularFunctor.comp (retraction hΘ P s κ)
      (stageLeg hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).map
      = retractionStage hΘ P s κ r := by
  cases r with
  | zero =>
    exact (PresentedExt.chosenColimCocone_isColimit
      (fun r => (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext)
      (stageStep hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).desc_leg
      (ChainFrom.ofStepsCocone (C := extCat) (retractionStage hΘ P s κ) (retractionStage_succ_comp hΘ P s κ)) 0
  | succ r =>
    exact (PresentedExt.chosenColimCocone_isColimit
      (fun r => (stage hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s r).ext)
      (stageStep hΘ (AraCoherator.hasDimensionProperty Θ) (AraCoherator.formalContraction hΘ) P s)).desc_leg
      (ChainFrom.ofStepsCocone (C := extCat) (retractionStage hΘ P s κ) (retractionStage_succ_comp hΘ P s κ))
        (r + 1)

end Stages

end VerticalExt

end HomotopyHypothesis.Globular
