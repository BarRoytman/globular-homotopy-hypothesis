import HomotopyHypothesis.VerticalExtension.UnionFillers

/-!
# The vertical extension is well defined

This file proves the theorem that the vertical extension is well defined (blueprint `thm:vertical-extension`,
in the section `sec:verticalext-extension`) and the theorem that it is cellular (`thm:vertical-extension-cellular`).
Throughout, `Θ` is a globular completion, `𝓐` is a presented extension over `Θ` whose generators have the dimension
property (`hA`), `χ` is an admissible contraction of `𝓐`, `P` is a presentation of a morphism of globular extensions
`λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` assigns a globular sum structure to the arity of
every generator of `P`, and `𝓜` is the presented extension of `(P, s)`. The first theorem has two parts: (a) every
stage `(𝓝_r, υ_r, Φ_r, V_r)` is sound; (b) the filler set `Φ_∞` of the vertical extension is consistent, and it
extends the filler set `Φ^𝓐` of `𝓐` along `υ_∞ : 𝓐 → 𝓝(𝓜)`. The second says that the globular extension underlying the
vertical extension `𝓝(𝓜)` is cellular over `Θ`, and that the inclusion `ῑ : 𝓜 → 𝓝(𝓜)` and the morphism from `𝓐` `υ_∞`
are morphisms of presented extensions.

The formalization departs from the blueprint in two places. Of `thm:vertical-extension-cellular`, only
the cellularity is a theorem, `isCellularOver_extension`; that `𝓝(𝓜)` is a presented extension over `Θ`
and that `ῑ` and `υ_∞` are morphisms of presented extensions are part of the data of `extension`,
`inclusion` and `fromCoherator` (`rem:vertical-extension`). The case `r = 0` of part (a) of
`thm:vertical-extension`, the soundness of the first stage, is the separate theorem `start_isSound`. In
the second half of part (b), the composite `ϖ_{0,∞} ∘ ϖ⁰_{0,∞}` is `υ_∞` by definition
(`def:vertical-extension-morphisms` (1)).

The main results are `stage_isSound` (part (a)), `isConsistent_fillers` and
`fillers_extends_coherator` (the two halves of part (b)) and `isCellularOver_extension`
(`thm:vertical-extension-cellular`). The theorem `fromCoherator_ops` is the equation of operations with
which part (b) is stated.

## Background

The variables are those of the blueprint: `hΘ : IsCompletion Θ` says that `Θ` is a globular
completion (`def:completion`), `P : RelCellular base` is a presentation of `λ = base` as a relative
cellular morphism (`def:rel-cellular`), and `s r` is a globular sum structure on the arity of the
generator `r` of `P` (`def:globular-sum-structure`).

The construction is recalled from `VerticalExtension/Stages.lean` (`def:vertical-stages`, `def:vertical-extension`,
`def:vertical-extension-morphisms`).
The stage `stage hΘ hA χ P s r` is the stage for vertical fillers `(𝓝_r, υ_r, Φ_r, V_r)`: a presented extension `𝓝_r`
over `Θ`, a morphism of presented extensions `υ_r : 𝓐 → 𝓝_r`, a filler set `Φ_r` on `𝓝_r` for the operations
`𝒪^{υ_r}`, and an assignment `V_r` of vertical fillers. Stage `0` is the first stage `start hΘ hA χ P s`, the
quadruple `(𝓝₀(𝓜), ϖ⁰_{0,∞}, (ϖ⁰_{0,∞})_!Φ^𝓐, V_0)` of `𝓐` extended by `𝓜`, its leg `ϖ⁰_{0,∞} : 𝓐 → 𝓝₀(𝓜)`, the filler
set `Φ^𝓐` of `𝓐` read along `ϖ⁰_{0,∞}`, and the assignment `V_0` that is defined at no marked generator. Stage `r + 1`
is the next stage of stage `r`. The vertical extension `extension hΘ hA χ P s` is the chosen colimit `𝓝(𝓜)` of the
stages along the steps, `stageLeg hΘ hA χ P s r` is its leg `ϖ_{r,∞} : 𝓝_r → 𝓝(𝓜)`, and `fromCoherator hΘ hA χ P s` is
`υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞}`. The filler set `fillers hΘ hA χ P s` (`VerticalExtension/UnionFillers.lean`,
`def:vertical-fillers`) is `Φ_∞`, on `𝓝(𝓜)` for `𝒪^{υ_∞}`: it is defined at a marked generator `(Y, S)` exactly when
some stage `r` has a generator `X` with `ϖ_{r,∞} X = Y` at which `Φ_r` is defined, and its value there is
`ζ̄^{ϖ_{r,∞}}_S(Φ_r(X, S))`.

For a morphism of presented extensions `υ : 𝓐 → E`, `AraCoherator.extensionOps χ υ` is the operations `𝒪^υ = υ_♯O(χ)` of
`E` along `υ` (`AraCoherator/FormalOps.lean`, `def:extension-ops`), and `O.image σ.map` is the image `σ_♯O` of
composition operations `O` along `σ`. The operations `AraCoherator.coheratorOps χ` are `𝒪^id` on `𝓐`
(`def:coherator-ops`), and `AraCoherator.coheratorFillerSet hΘ hA χ` is the filler set `Φ^𝓐` on `𝓐` for `𝒪^id`
(`CoheratorFillers/Recursion.lean`, `def:coherator-filler-set`).

A filler set `Φ` is consistent (`FillerSet.IsConsistent`, `RelativeCylinder/Fillers.lean`,
`def:consistent-filler-set`) if every value `Φ(X, S)` is a filler of `(X, S)` relative to `Φ`
(`def:filler-relative`). A filler set `Φ'` on `E'` extends a filler set `Φ` on `E` along a morphism
of presented extensions `σ : E → E'` (`FillerSet.Extends σ hO Φ Φ'`,
`RelativeCylinder/FillerSets.lean`, `def:filler-set-read` (2)) if, at every marked generator
`(X, S)` of `E` at which `Φ` is defined, the filler set `Φ'` is defined at `(σX, S)` with the value
`ζ̄^σ_S(Φ(X, S))`; the argument `hO` is the equation `σ_♯O = O'` between the operations of the two
filler sets. A stage for vertical fillers `(E, υ, Φ, V)` is sound (`Stage.IsSound`,
`VerticalExtension/StepSound.lean`, `def:sound-stage`) if (i) `Φ` is consistent, (ii) `Φ` is defined
at every marked formal coherence `(υX₀, S)`, and (iii) at every marked generator `(X, S)` at which
`V` is defined, the datum of `J_S` is compatible at the faces of `φ_X` relative to `Φ` and the
output of `V(X, S)` fills the vertical pair of `(X, S)` relative to `Φ`. A globular extension `C` is
cellular over `Θ` (`IsCellularOver Θ C`, `Cellular/Tower.lean`, `def:cellular-over`) if `Θ` is a
globular completion and some morphism of globular extensions `Θ → C` is relative cellular.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- The equation `(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}` of operations on `𝓝(𝓜)`: the case of `AraCoherator.coheratorOps_image`
for the morphism `υ_∞`. Part (b) of `thm:vertical-extension` (`fillers_extends_coherator`) is stated with this
equation, since `Φ^𝓐` is a filler set for `𝒪^id` and `Φ_∞` is one for `𝒪^{υ_∞}`. -/
theorem fromCoherator_ops :
    (AraCoherator.coheratorOps χ).image (fromCoherator hΘ hA χ P s).map
      = AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s) :=
  AraCoherator.coheratorOps_image χ (fromCoherator hΘ hA χ P s)

/-- The first stage `(𝓝₀(𝓜), ϖ⁰_{0,∞}, (ϖ⁰_{0,∞})_!Φ^𝓐, V_0)` is sound. This is the case `r = 0` of part (a) of
`thm:vertical-extension`, the base of the induction in `stage_isSound`. -/
theorem start_isSound : ((start hΘ hA χ P s).IsSound hΘ hA) where
  -- Condition (i): `Φ^𝓐` is consistent (`thm:coherator-filler-set` (c)), hence so is its reading
  -- along `ϖ⁰_{0,∞}` (`lem:persist-fillers` (b)).
  consistent := FillerSet.isConsistent_read hΘ (extendedLeg 𝓐 P s 0)
    (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0)) (AraCoherator.isConsistent_coheratorFillerSet hΘ hA χ)
  -- Condition (ii): `Φ^𝓐` is defined at `(X₀, S)` (`thm:coherator-filler-set` (a)), and its reading
  -- extends it along `ϖ⁰_{0,∞}` (`lem:filler-set-read-extends`), so the reading is defined at `(ϖ⁰_{0,∞} X₀, S)`.
  formal := by
    intro T n X₀ S
    obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome (AraCoherator.coheratorFillerSet_isSome hΘ hA χ X₀ S)
    exact CategoryTheory.isSome_of_eq_some
      (FillerSet.read_extends _ (extendedLeg 𝓐 P s 0) (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0))
        X₀ S x hx)
  -- Condition (iii) holds because `V_0` is defined at no marked generator.
  vertical := by
    intro T n X S V hV
    exact absurd hV.symm (Option.some_ne_none V)

/-- **The stages of the vertical extension are sound** (blueprint `thm:vertical-extension` (a)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `P` a presentation of a morphism of globular extensions `λ : Θ → M` as a relative
cellular morphism by a cellular tower, and `s` an assignment of a globular sum structure to the arity of every
generator of `P`. For every natural number `r`, the stage `(𝓝_r, υ_r, Φ_r, V_r)` is sound. The proof is by induction
on `r`: the first stage is sound by `start_isSound`, and the next stage of a sound stage is sound by
`prop:vertical-step-sound` (`Stage.IsSound.next`). -/
theorem stage_isSound : ∀ r : Nat, ((stage hΘ hA χ P s r).IsSound hΘ hA)
  | 0 => start_isSound hΘ hA χ P s
  | r + 1 => ((stage_isSound r).next hΘ hA)

/-- **The filler set of the vertical extension is consistent** (blueprint `thm:vertical-extension` (b), first
half). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of globular extensions `λ : Θ → M` as
a relative cellular morphism by a cellular tower, and `s` an assignment of a globular sum structure to the arity of
every generator of `P`. Then the filler set `Φ_∞` on `𝓝(𝓜)` is consistent: at every marked generator `(Y, S)` of
`𝓝(𝓜)` at which `Φ_∞` is defined, the value `Φ_∞(Y, S)` is a filler of `(Y, S)` relative to `Φ_∞`. -/
theorem isConsistent_fillers : FillerSet.IsConsistent hΘ (fillers hΘ hA χ P s) := by
  intro T n X' S x hx
  -- By `def:vertical-fillers`, the value `x` is `ζ̄^{ϖ_{r,∞}}_S(Φ_r(X, S))` for a stage `r` and a
  -- generator `X` of `𝓝_r` with `ϖ_{r,∞} X = X'`. The value `Φ_r(X, S)` is a filler relative to `Φ_r`
  -- by part (b), and its image is a filler relative to `Φ_∞` by `lem:persist-fillers` (a), since `Φ_∞`
  -- extends `Φ_r` along `ϖ_{r,∞}` (`lem:vertical-fillers` (b)).
  obtain ⟨w, hw⟩ := exists_witness_of_fillers hΘ hA χ P s hx
  have hf := FillerSet.IsFiller.compare hΘ (stageLeg hΘ hA χ P s w.stageIdx) (stageLeg_ops hΘ hA χ P s w.stageIdx)
    (fillers_extends hΘ hA χ P s w.stageIdx) ((stage_isSound hΘ hA χ P s w.stageIdx).consistent w.gen S w.value
        w.fillers_eq)
  have hl := w.leg_gen
  rw [← hw]
  rw [hl] at hf
  exact hf

/-- **The filler set of the vertical extension extends the filler set `Φ^𝓐` of `𝓐`** (blueprint
`thm:vertical-extension` (b), second half). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of
globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower, and `s` an assignment of a
globular sum structure to the arity of every generator of `P`. Then `Φ_∞` extends `Φ^𝓐` along `υ_∞`, for the
operations `𝒪^id` on `𝓐` and `𝒪^{υ_∞}` on `𝓝(𝓜)`: at every marked generator `(X₀, S)` of `𝓐` at which `Φ^𝓐` is
defined, the filler set `Φ_∞` is defined at `(υ_∞X₀, S)` with the value `ζ̄^{υ_∞}_S(Φ^𝓐(X₀, S))`. The argument
`fromCoherator_ops` is the equation `(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}`. -/
theorem fillers_extends_coherator :
    FillerSet.Extends (fromCoherator hΘ hA χ P s) (fromCoherator_ops hΘ hA χ P s) (AraCoherator.coheratorFillerSet hΘ
        hA χ)
      (fillers hΘ hA χ P s) :=
  -- `Φ_0 = (ϖ⁰_{0,∞})_!Φ^𝓐` extends `Φ^𝓐` along `ϖ⁰_{0,∞}` (`lem:filler-set-read-extends`), `Φ_∞` extends `Φ_0`
  -- along `ϖ_{0,∞}` (`lem:vertical-fillers` (b)), and `lem:filler-set-extends-compose` composes the two;
  -- the composite `ϖ_{0,∞} ∘ ϖ⁰_{0,∞}` is `υ_∞` by definition.
  FillerSet.Extends.comp (extendedLeg 𝓐 P s 0) (stageLeg hΘ hA χ P s 0)
    (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0)) (stageLeg_ops hΘ hA χ P s 0)
    (FillerSet.read_extends _ (extendedLeg 𝓐 P s 0) (AraCoherator.coheratorOps_image χ (extendedLeg 𝓐 P s 0)))
    (fillers_extends hΘ hA χ P s 0)

/-- **The vertical extension is cellular** (blueprint `thm:vertical-extension-cellular`): for `Θ`, `𝓐`, `χ`,
`P` and `s` as in `stage_isSound`, the globular extension underlying the vertical extension `𝓝(𝓜)` is cellular over
`Θ`. It is `lem:presented-cellular` (2) for the presented extension `𝓝(𝓜)`. -/
theorem isCellularOver_extension : IsCellularOver Θ (extension hΘ hA χ P s).ext :=
  (extension hΘ hA χ P s).isCellularOver hΘ

end VerticalExt

end HomotopyHypothesis.Globular
