import HomotopyHypothesis.VerticalExtension.StepSound
import HomotopyHypothesis.VerticalExtension.ExtendedCoherator
import HomotopyHypothesis.CoheratorFillers.FillerSet

/-!
# The stages of the vertical extension and their colimit

This file formalizes the subsection "The stages and their colimit" of the section "The vertical extension"
(`sec:verticalext-extension`): the stages of the vertical extension (`def:vertical-stages`), the composites of the
steps (`def:vertical-step-composites`), the vertical extension and its legs (`def:vertical-extension`), its morphism
from `𝓐` and its inclusion of `𝓜` (`def:vertical-extension-morphisms`), and the equations between the steps, the legs
and the morphisms from `𝓐` (`lem:vertical-legs`), with the two equations of operations `eq:vertical-ops` that follow
from them.

Throughout, `Θ` is a globular completion, `𝓐` is a presented extension over `Θ` whose generators have the dimension
property (`hA`), `χ` is an admissible contraction of `𝓐`, `P` is a presentation of a morphism of globular extensions
`λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` assigns a globular sum structure to the arity of
every generator of `P`, and `𝓜` is the presented extension of `(P, s)`. The first stage is
`(𝓝₀(𝓜), ϖ⁰_{0,∞}, (ϖ⁰_{0,∞})_!Φ^𝓐, V_0)`: `𝓐` extended by `𝓜`, its leg `ϖ⁰_{0,∞} : 𝓐 → 𝓝₀(𝓜)`, the filler set `Φ^𝓐`
of `𝓐` read along `ϖ⁰_{0,∞}`, and the assignment `V_0` of vertical fillers that is defined at no marked generator. The
stage `(𝓝_{r+1}, υ_{r+1}, Φ_{r+1}, V_{r+1})` is the next stage of the stage `(𝓝_r, υ_r, Φ_r, V_r)`, and the step
`ϖ_r : 𝓝_r → 𝓝_{r+1}` is the cellular morphism of the next stage. The vertical extension `𝓝(𝓜)` is the chosen colimit
of the chain of the stages `𝓝_r` and the steps `ϖ_r`, with legs `ϖ_{r,∞} : 𝓝_r → 𝓝(𝓜)`. Its morphism from `𝓐` is
`υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞} : 𝓐 → 𝓝(𝓜)`, and its inclusion of `𝓜` is `ῑ = ϖ_{0,∞} ∘ i : 𝓜 → 𝓝(𝓜)`.

The formalization follows the blueprint, with the conventions of `rem:vertical-stages-records`. The stages are the
iterates of the next stage `Stage.next`, by recursion on `r`, written with the recursor of `Nat`. The composite
`ϖ_{r,r+k} : 𝓝_r → 𝓝_{r+k}` of the steps is indexed by the pair `(r, k)`, so that its target is the stage `r + k`
itself. The two equations `eq:vertical-ops` are the separate theorems `stageHom_ops` and `stageLeg_ops`. The
injectivity of the legs `ϖ_{r,∞}` on generators (`stageLeg_gen_injective`, part of `thm:presented-colimit` (b)) is a
field of every morphism of presented extensions. The theorems `stage_zero`, `stage_succ`, `stageHom_zero`,
`stageHom_succ`, `stage_fromCoherator_succ`, `stage_zero_ext`, `stage_zero_fromCoherator` and
`stage_zero_verticalFiller` are unfolding equations with no blueprint node of their own.

The main declarations are `stage`, `stageStep`, `stageHom`, `extension`, `stageLeg`,
`fromCoherator` and `inclusion`, the three parts `stage_fromCoherator_add`, `stageLeg_comp_stageHom`
and `stageLeg_comp_fromCoherator` of `lem:vertical-legs`, the equations of operations
`stageHom_ops` and `stageLeg_ops`, and the statements `stageLeg_gen_succ`, `stageLeg_map_succ`,
`stageLeg_gen_injective` and `exists_stageLeg_gen` about the legs.

## Background

The variables are recalled from the blueprint: `hΘ : IsCompletion Θ` says that `Θ` is a globular
completion (`def:completion`), `P : RelCellular base` is a presentation of `λ = base` as a relative
cellular morphism (`def:rel-cellular`), `s r` is a globular sum structure on the arity of the
generator `r` of `P` (`def:globular-sum-structure`), and `PresentedExt.ofRelCellular base P s` is the
presented extension `𝓜` of `(P, s)` (`def:presented-of-relcellular`).

A morphism of presented extensions `σ : E → E'` (`PresentedExt.Hom`,
`PresentedComplexes/PresentedHom.lean`, `def:presented-hom`) consists of a morphism of globular
extensions `σ.map` compatible with the bases and an injective map of generators `σ.gen` compatible
with the outputs; `PresentedExt.Hom.comp τ σ` is the composite `τ ∘ σ`. A cellular morphism
(`PresentedExt.CellularHom`, `def:presented-cellular-hom`) is one whose new generators present its
morphism of globular extensions; `σ.toHom` is its underlying morphism of presented extensions. The
chosen colimit `PresentedExt.chosenColim E σ` of a chain of cellular morphisms
`ϖ_n : E_n → E_{n+1}` (the argument `σ`; `PresentedComplexes/AdjoinPairs.lean`, `def:chosen-chain-colimit`) is the
presented colimit formed along a colimit cocone chosen once, and `PresentedExt.chosenColimLeg E σ n`
is its leg `E_n → E_∞`.

For a presented extension `𝓐` over `Θ`, an admissible contraction `χ` of `𝓐` (`def:admissible-contraction`) and a
morphism of presented extensions `υ : 𝓐 → E`, `AraCoherator.extensionOps χ υ` is the operations `𝒪^υ = υ_♯O(χ)` of `E`
along `υ` (`AraCoherator/FormalOps.lean`, `def:extension-ops`), and `O.image σ.map` is the image `σ_♯O` of composition
operations `O` along `σ.map`. A stage for vertical fillers (`Stage χ`, `VerticalExtension/Stage.lean`,
`def:vertical-stage`) is a quadruple `(E, υ, Φ, V)` of a presented extension `E` (`ext`), a morphism of presented
extensions `υ : 𝓐 → E` (`fromCoherator`), a filler set `Φ` on `E` for `𝒪^υ` (`fillers`), and an assignment `V`
(`verticalFiller`) of a generator `V(X, S)` of arity table `U_S` and dimension `n + 1` to some of the marked
generators `(X, S)` with `X` of dimension `n`; the value `none` encodes that `V` is not defined at `(X, S)`. Its next
stage `Stage.next` adjoins fillers of the vertical pairs of the marked generators due for a vertical filler, and
`Stage.nextHom` is the step, a cellular morphism from `E` to the extension of the next stage (`def:vertical-step`).

The presented extension `𝓐` extended by `𝓜` (`extendedCoherator 𝓐 P s`, `VerticalExtension/ExtendedCoherator.lean`,
`def:extended-coherator`) is the chosen colimit `𝓝₀(𝓜)` of the chain of the stages `𝓝_{0,n}` of `def:extended-stages`,
whose stage `0` is `𝓐`; `extendedLeg 𝓐 P s n` is its leg `ϖ⁰_{n,∞} : 𝓝_{0,n} → 𝓝₀(𝓜)`, and `extendedInclusion 𝓐 P s`
is the inclusion `i : 𝓜 → 𝓝₀(𝓜)`. The filler set `Φ^𝓐` of `𝓐` (`AraCoherator.coheratorFillerSet hΘ hA χ`,
`def:coherator-filler-set`) is defined at every marked generator of `𝓐`, for the operations `𝒪^id` of `𝓐` along its
identity. The reading `Φ.read σ hO` (`RelativeCylinder/FillerSets.lean`, `def:filler-set-read`) is the filler set
`σ_!Φ` on `E'`, defined at `(σX, S)` exactly when `Φ` is defined at `(X, S)`, with the value of `Φ` carried along `σ`;
the argument `hO` is the equation `σ_♯O = O'` between the operations of the two filler sets. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The first stage of the vertical extension** (blueprint `def:vertical-stages` (1)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, and `s` an
assignment of a globular sum structure to the arity of every generator of `P`. The first stage is the stage for
vertical fillers `(𝓝₀(𝓜), ϖ⁰_{0,∞}, (ϖ⁰_{0,∞})_!Φ^𝓐, V_0)`: `𝓐` extended by `𝓜`, its leg `ϖ⁰_{0,∞} : 𝓐 → 𝓝₀(𝓜)`, the
filler set `Φ^𝓐` of `𝓐` read along `ϖ⁰_{0,∞}`, and the assignment `V_0` of vertical fillers that is defined at no
marked generator. The reading is formed with the equation `(ϖ⁰_{0,∞})_♯𝒪^id = 𝒪^{ϖ⁰_{0,∞}}` of operations, which is
`AraCoherator.coheratorOps_image`. -/
noncomputable def start : Stage χ where
  ext := extendedCoherator 𝓐 P s
  fromCoherator := extendedLeg 𝓐 P s 0
  fillers := (AraCoherator.coheratorFillerSet hΘ hA χ).read (extendedLeg 𝓐 P s 0)
    (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0))
  verticalFiller := fun _ _ => none

/-- **The stages of the vertical extension** (blueprint `def:vertical-stages` (2)). For `Θ`, `𝓐`, `χ`, `P` and
`s` as in `start`, the stages `(𝓝_r, υ_r, Φ_r, V_r)`, for `r ≥ 0`, are defined by recursion on `r`: stage `0` is the
first stage `start`, and stage `r + 1` is the next stage of stage `r`. -/
noncomputable def stage (r : Nat) : Stage χ :=
  Nat.rec (motive := fun _ => Stage χ) (start hΘ hA χ P s) (fun _ st => st.next hΘ hA) r

/-- The stage `0` is the first stage; an unfolding equation. -/
theorem stage_zero : stage hΘ hA χ P s 0 = start hΘ hA χ P s := rfl

/-- The stage `r + 1` is the next stage of the stage `r`; an unfolding equation. -/
theorem stage_succ (r : Nat) : stage hΘ hA χ P s (r + 1) = (stage hΘ hA χ P s r).next hΘ hA := rfl

/-- The step `ϖ_r : 𝓝_r → 𝓝_{r+1}` of `def:vertical-stages` (2), the cellular morphism of
presented extensions of the next stage. The vertical extension is the colimit of the chain of these
steps. -/
noncomputable def stageStep (r : Nat) :
    PresentedExt.CellularHom (stage hΘ hA χ P s r).ext (stage hΘ hA χ P s (r + 1)).ext :=
  (stage hΘ hA χ P s r).nextHom hΘ hA

/-- **The composites of the steps** (blueprint `def:vertical-step-composites`). For `Θ`, `𝓐`, `χ`, `P` and `s` as in
`start` and natural numbers `r` and `k`, the morphism of presented extensions `ϖ_{r,r+k} : 𝓝_r → 𝓝_{r+k}` is defined
by recursion on `k`: `ϖ_{r,r} = id` and `ϖ_{r,r+k+1} = ϖ_{r+k} ∘ ϖ_{r,r+k}`. -/
noncomputable def stageHom (r k : Nat) : PresentedExt.Hom (stage hΘ hA χ P s r).ext (stage hΘ hA χ P s (r + k)).ext :=
  Nat.rec (motive := fun k => PresentedExt.Hom (stage hΘ hA χ P s r).ext (stage hΘ hA χ P s (r + k)).ext)
    (PresentedExt.Hom.id _) (fun k h => PresentedExt.Hom.comp (stageStep hΘ hA χ P s (r + k)).toHom h) k

/-- The equation `ϖ_{r,r} = id`; an unfolding equation. -/
theorem stageHom_zero (r : Nat) : stageHom hΘ hA χ P s r 0 = PresentedExt.Hom.id _ := rfl

/-- The equation `ϖ_{r,r+k+1} = ϖ_{r+k} ∘ ϖ_{r,r+k}`; an unfolding equation. -/
theorem stageHom_succ (r k : Nat) :
    stageHom hΘ hA χ P s r (k + 1) = PresentedExt.Hom.comp (stageStep hΘ hA χ P s (r + k)).toHom (stageHom hΘ hA χ P s
        r k) := rfl

/-- **The vertical extension** (blueprint `def:vertical-extension`). For `Θ`, `𝓐`, `χ`, `P` and `s` as in
`start`, the vertical extension `𝓝(𝓜)` of `𝓜` is the chosen colimit of the chain of the stages `𝓝_r` and the steps
`ϖ_r`, a presented extension over `Θ`. -/
noncomputable def extension : PresentedExt Θ :=
  PresentedExt.chosenColim (fun r => (stage hΘ hA χ P s r).ext) (stageStep hΘ hA χ P s)

/-- The leg `ϖ_{r,∞} : 𝓝_r → 𝓝(𝓜)` of the chosen colimit, a morphism of presented extensions
(`def:vertical-extension`). -/
noncomputable def stageLeg (r : Nat) : PresentedExt.Hom (stage hΘ hA χ P s r).ext (extension hΘ hA χ P s) :=
  PresentedExt.chosenColimLeg (fun r => (stage hΘ hA χ P s r).ext) (stageStep hΘ hA χ P s) r

/-- **The morphism from `𝓐`** (blueprint `def:vertical-extension-morphisms` (1)). For `Θ`, `𝓐`, `χ`, `P` and `s` as in
`start`, it is the morphism of presented extensions `υ_∞ = ϖ_{0,∞} ∘ υ_0 = ϖ_{0,∞} ∘ ϖ⁰_{0,∞} : 𝓐 → 𝓝(𝓜)`. -/
noncomputable def fromCoherator : PresentedExt.Hom 𝓐 (extension hΘ hA χ P s) :=
  PresentedExt.Hom.comp (stageLeg hΘ hA χ P s 0) (start hΘ hA χ P s).fromCoherator

/-- **The inclusion of `𝓜` into the vertical extension** (blueprint `def:vertical-extension-morphisms` (2)). For `Θ`,
`𝓐`, `χ`, `P` and `s` as in `start`, it is the morphism of presented extensions `ῑ = ϖ_{0,∞} ∘ i : 𝓜 → 𝓝(𝓜)`, where
`𝓜` is the presented extension of `(P, s)` and `i` is the inclusion of `𝓜` into `𝓐` extended by `𝓜`. -/
noncomputable def inclusion : PresentedExt.Hom (PresentedExt.ofRelCellular base P s) (extension hΘ hA χ P s) :=
  PresentedExt.Hom.comp (stageLeg hΘ hA χ P s 0) (extendedInclusion 𝓐 P s)

/-- The equation `υ_{r+1} = ϖ_r ∘ υ_r` of `def:vertical-stages` (2); an unfolding equation. -/
theorem stage_fromCoherator_succ (r : Nat) :
    (stage hΘ hA χ P s (r + 1)).fromCoherator
      = PresentedExt.Hom.comp (stageStep hΘ hA χ P s r).toHom (stage hΘ hA χ P s r).fromCoherator := rfl

/-- The equation `𝓝_0 = 𝓝₀(𝓜)`: the extension of the stage `0` is `𝓐` extended by `𝓜`; an unfolding equation. -/
theorem stage_zero_ext : (stage hΘ hA χ P s 0).ext = extendedCoherator 𝓐 P s := rfl

/-- The equation `υ_0 = ϖ⁰_{0,∞}`; an unfolding equation. -/
theorem stage_zero_fromCoherator : (stage hΘ hA χ P s 0).fromCoherator = extendedLeg 𝓐 P s 0 := rfl

/-- The assignment `V_0` of vertical fillers of the stage `0` is defined at no marked generator
`(X, S)`; an unfolding equation. -/
theorem stage_zero_verticalFiller {T : Table} {n : Nat} (X : (stage hΘ hA χ P s 0).ext.Gen T n) (S : T.Marking) :
    (stage hΘ hA χ P s 0).verticalFiller X S = none := rfl

/-- **The morphisms from `𝓐` along the composites of the steps** (blueprint `lem:vertical-legs` (a)). For `Θ`,
`𝓐`, `χ`, `P` and `s` as in `start` and natural numbers `r` and `k`, `υ_{r+k} = ϖ_{r,r+k} ∘ υ_r`. The proof is by
induction on `k`. -/
theorem stage_fromCoherator_add (r : Nat) : ∀ k : Nat,
    (stage hΘ hA χ P s (r + k)).fromCoherator
      = PresentedExt.Hom.comp (stageHom hΘ hA χ P s r k) (stage hΘ hA χ P s r).fromCoherator
  | 0 => rfl
  | k + 1 => Eq.trans (stage_fromCoherator_succ hΘ hA χ P s (r + k))
    (congrArg (PresentedExt.Hom.comp (stageStep hΘ hA χ P s (r + k)).toHom) (stage_fromCoherator_add r k))

/-- The first equation of `eq:vertical-ops`: for natural numbers `r` and `k`, the operations of
`𝓝_{r+k}` along `υ_{r+k}` are the image of those of `𝓝_r` along `υ_r`,
`(ϖ_{r,r+k})_♯𝒪^{υ_r} = 𝒪^{υ_{r+k}}`. Filler sets are read and extended along `ϖ_{r,r+k}` with this
equation. -/
theorem stageHom_ops (r k : Nat) :
    (AraCoherator.extensionOps χ (stage hΘ hA χ P s r).fromCoherator).image (stageHom hΘ hA χ P s r k).map
      = AraCoherator.extensionOps χ (stage hΘ hA χ P s (r + k)).fromCoherator := by
  -- `lem:vertical-legs` (a), then `lem:extension-ops-functorial` (b).
  rw [stage_fromCoherator_add hΘ hA χ P s r k]
  exact (AraCoherator.extensionOps_comp χ _ _).symm

/-- The equation `ϖ_{r+1,∞}(ϖ_r X) = ϖ_{r,∞}(X)` of the maps of generators of the legs, for every
generator `X` of `𝓝_r` (`lem:presented-colimit-steps`, first equation). -/
theorem stageLeg_gen_succ (r : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n) :
    (stageLeg hΘ hA χ P s (r + 1)).gen ((stageStep hΘ hA χ P s r).gen X) = (stageLeg hΘ hA χ P s r).gen X :=
  PresentedExt.colimLeg_gen_succ (fun r => (stage hΘ hA χ P s r).ext) (stageStep hΘ hA χ P s) _ _ r X

/-- The equation `ϖ_{r+1,∞} ∘ ϖ_r = ϖ_{r,∞}` of the morphisms of globular extensions of the legs
(`lem:presented-colimit-steps`, second equation). -/
theorem stageLeg_map_succ (r : Nat) :
    GlobularFunctor.comp (stageLeg hΘ hA χ P s (r + 1)).map (stageStep hΘ hA χ P s r).map = (stageLeg hΘ hA χ P s
        r).map :=
  PresentedExt.colimLeg_map_succ (fun r => (stage hΘ hA χ P s r).ext) (stageStep hΘ hA χ P s) _ _ r

/-- The equation `ϖ_{r+1,∞} ∘ ϖ_r = ϖ_{r,∞}` of morphisms of presented extensions, which combines the
two equations of `lem:presented-colimit-steps`. It is the induction step of `lem:vertical-legs` (b)
and (c). -/
theorem stageLeg_comp_stageStep (r : Nat) :
    PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + 1)) (stageStep hΘ hA χ P s r).toHom = stageLeg hΘ hA χ P s r :=
  PresentedExt.Hom.ext (stageLeg_map_succ hΘ hA χ P s r)
    (fun _ _ X => stageLeg_gen_succ hΘ hA χ P s r X)

/-- **The legs along the composites of the steps** (blueprint `lem:vertical-legs` (b)). For `Θ`, `𝓐`, `χ`, `P`
and `s` as in `start` and natural numbers `r` and `k`, `ϖ_{r+k,∞} ∘ ϖ_{r,r+k} = ϖ_{r,∞}`. The proof is by induction on
`k`. -/
theorem stageLeg_comp_stageHom (r : Nat) : ∀ k : Nat,
    PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + k)) (stageHom hΘ hA χ P s r k) = stageLeg hΘ hA χ P s r
  | 0 => rfl
  | k + 1 => by
    -- Induction step: regroup as `(ϖ_{r+k+1,∞} ∘ ϖ_{r+k}) ∘ ϖ_{r,r+k}`, apply
    -- `lem:presented-colimit-steps`, and conclude by the induction hypothesis.
    show PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + k + 1))
        (PresentedExt.Hom.comp (stageStep hΘ hA χ P s (r + k)).toHom (stageHom hΘ hA χ P s r k)) = _
    have h : PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + k + 1))
          (PresentedExt.Hom.comp (stageStep hΘ hA χ P s (r + k)).toHom (stageHom hΘ hA χ P s r k))
        = PresentedExt.Hom.comp (PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + k + 1))
          (stageStep hΘ hA χ P s (r + k)).toHom) (stageHom hΘ hA χ P s r k) := rfl
    rw [h, stageLeg_comp_stageStep hΘ hA χ P s (r + k)]
    exact stageLeg_comp_stageHom r k

/-- **The morphism from `𝓐` through the stages** (blueprint `lem:vertical-legs` (c)). For `Θ`, `𝓐`, `χ`, `P`
and `s` as in `start` and every natural number `r`, `υ_∞ = ϖ_{r,∞} ∘ υ_r`. The proof is by induction on `r`; the case
`r = 0` is the definition of `υ_∞`. -/
theorem stageLeg_comp_fromCoherator : ∀ r : Nat,
    PresentedExt.Hom.comp (stageLeg hΘ hA χ P s r) (stage hΘ hA χ P s r).fromCoherator = fromCoherator hΘ hA χ P s
  | 0 => rfl
  | r + 1 => by
    -- Induction step: `υ_{r+1} = ϖ_r ∘ υ_r`, then `lem:presented-colimit-steps` and the induction
    -- hypothesis.
    have h : PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + 1)) (stage hΘ hA χ P s (r + 1)).fromCoherator
        = PresentedExt.Hom.comp (PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (r + 1)) (stageStep hΘ hA χ P s r).toHom)
          (stage hΘ hA χ P s r).fromCoherator := rfl
    rw [h, stageLeg_comp_stageStep hΘ hA χ P s r]
    exact stageLeg_comp_fromCoherator r

/-- The second equation of `eq:vertical-ops`: for every natural number `r`, the operations of `𝓝(𝓜)`
along `υ_∞` are the image of those of `𝓝_r` along `υ_r`, `(ϖ_{r,∞})_♯𝒪^{υ_r} = 𝒪^{υ_∞}`. Filler sets
are read and extended along `ϖ_{r,∞}` with this equation. -/
theorem stageLeg_ops (r : Nat) :
    (AraCoherator.extensionOps χ (stage hΘ hA χ P s r).fromCoherator).image (stageLeg hΘ hA χ P s r).map
      = AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s) := by
  -- `lem:vertical-legs` (c), then `lem:extension-ops-functorial` (b).
  rw [← stageLeg_comp_fromCoherator hΘ hA χ P s r]
  exact (AraCoherator.extensionOps_comp χ _ _).symm

/-- The legs `ϖ_{r,∞}` are injective on generators (`thm:presented-colimit` (b)); in Lean this is
the injectivity field of the morphism of presented extensions `ϖ_{r,∞}`. -/
theorem stageLeg_gen_injective (r : Nat) {T : Table} {n : Nat} :
    Function.Injective (@PresentedExt.Hom.gen Θ _ _ (stageLeg hΘ hA χ P s r) T n) :=
  (stageLeg hΘ hA χ P s r).gen_injective

/-- Every generator `W` of `𝓝(𝓜)` is `ϖ_{r,∞}(X)` for some natural number `r` and some generator `X`
of `𝓝_r` of the same arity table and dimension (`thm:presented-colimit` (c)). -/
theorem exists_stageLeg_gen {T : Table} {n : Nat} (W : (extension hΘ hA χ P s).Gen T n) :
    ∃ (r : Nat) (X : (stage hΘ hA χ P s r).ext.Gen T n), (stageLeg hΘ hA χ P s r).gen X = W :=
  PresentedExt.colimLeg_gen_surjective _ _ _ _ W

end VerticalExt

end HomotopyHypothesis.Globular
