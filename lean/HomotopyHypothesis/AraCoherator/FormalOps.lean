import HomotopyHypothesis.AraCoherator.Generators
import HomotopyHypothesis.AraCoherator.ImageComposites

/-!
# The formal operations and the operations of an extension

This file formalizes the section "The formal operations and the operations of an extension"
of the chapter "Ara coherators" (blueprint `sec:aracoherators-formalops`), except its last
subsection, whose lemmas on occurrences are in `ImageOccurrences.lean`.

Let `Θ` be a globular completion and `𝓕` the standard Ara coherator over `Θ`. The formal contraction
`χ_𝓕` of `𝓕` (`def:formal-contraction`, `formalContraction`) is the admissible contraction whose
value at an admissible pair `(y, y')` of `D^U_𝓕` is the output of the formal coherence
`coh_U(y, y')`. The formal operations `O_𝓕 = O(χ_𝓕)` (`def:formal-ops`, `formalOps`) are the
composition operations it generates.

Let `𝒜` be a presented extension over `Θ`, `χ` an admissible contraction of `𝒜` and
`(υ, γ) : 𝒜 → E` a morphism of presented extensions. The operations of `E` along `(υ, γ)` are the
image `O^υ = υ_♯O(χ)` (`def:extension-ops`, `extensionOps`); `lem:extension-ops-functorial` is
`extensionOps_id` and `extensionOps_comp`. In a model `Y` of `E`, the composites, reversals and
identity cells computed with `O^υ` are the images `⟨m, x⟩(υ(w))` of the operation cells `w` of
`O(χ)` under the morphisms of models named by the cells (`lem:extension-ops-images`:
`extensionOps_whiskerL_eq_image`, `extensionOps_whiskerR_eq_image`,
`extensionOps_reversal_identity_eq_image`).

The proofs follow the blueprint. The morphism of presented extensions is the argument of
`extensionOps`, although the operations depend on `υ` only (`rem:extension-ops`). Part (c) of
`lem:extension-ops-images` is one theorem whose conclusion is the conjunction of the equations for
reversals and for identity cells. The unfolding equations `formalContraction_cell`, `formalOps_def`
and `extensionOps_def` restate the displayed defining equations of the definitions they unfold and
have no blueprint node of their own.

## Background

`IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`), and `standard Θ` is the
standard Ara coherator `𝓕` (`Stages.lean`, `def:std-ara-coherator`). A presented extension
`E : PresentedExt Θ` has generators `X ∈ E.Gen T n` of arity table `T` and dimension `n`, with
outputs `φ_X = E.output X`, `(n+1)`-cells of the representable `D^T_E = tableRep E.ext T`. A
morphism `(υ, γ) : 𝒜 → E` of presented extensions (`PresentedExt.Hom`, `def:presented-hom`) is the
argument named `ι` in the Lean statements: `ι.map` is the morphism of globular extensions `υ` and
`ι.gen` is the map of generators `γ`. That argument is distinct from the inclusion `ι` of the
globes, which appears in the docstrings as `ι(D_n)` and `ι(σ_{j,j+1})`. For a cell `z` of `D^U_𝒜`,
`υ(z) = repCompareCell υ U z` is a cell of `D^U_E` (`PresentedComplexes/RepCellImage.lean`, `def:repcell-image`).

For a table `U` and `m ≥ 0`, a pair `(y, y')` of `m`-cells of `D^U_𝓕` is admissible
(`IsAdmissiblePair`, `def:admissible-pair`) when the cells are parallel and `dim U ≤ m + 1`; the
formal coherence `coh_U(y, y') = formalCoherence hΘ U y y' h` is a generator of `𝓕` of arity table
`U` and dimension `m` whose output has source `y` and target `y'` (`Generators.lean`,
`def:formal-coherence`). An admissible contraction `χ` of a globular extension
(`AdmissibleContraction`, `def:admissible-contraction`) assigns a filler `χ_U(y, y')` to every
admissible pair, and `χ.compositionOps` is `O(χ)`, the composition operations it generates
(`GeneratedOps.lean`, `def:ops-of-contraction`). The image `σ_♯O` of composition operations `O`
along a morphism of globular extensions `σ` (`CompositionOps.image`, `Images.lean`,
`def:ops-image`) has the operations `σ(w)` for the operations `w` of `O`.

Composites, reversals and identity cells in a model `Y` (`CompositionOps.whiskerL`,
`CompositionOps.whiskerR`, `CompositionOps.reversal` in `Composites.lean`, and
`CompositionOps.identity` in `IdentityCells.lean`; `def:ops-composites`,
`def:ops-identity-cells`) are restrictions along the operations: `m ∗_j x` restricts the element
`⟨m, x⟩` along `w^L_{j,b}`, `m⁻¹` restricts `m` along `r_j`, and `1_y` restricts `y` along `e_j`.
The face `cellFace Y.val h ε x` of a `b`-cell `x` in dimension `a < b` is the restriction
`ε_{a,b}^* x`, for `ε = σ` or `ε = τ` (`def:iterated-face`). For cells `u`, `v` of `Y` of dimensions
`p`, `q > j` with `σ_{j,p}^* u = τ_{j,q}^* v`, `pairMap Y hp hq u v hc` is the morphism of models
`⟨u, v⟩ : D^{T^{p,q}_j}_E → Y` named by `u` and `v` (`Images.lean`, `def:pair-morphism`), and
for an `n`-cell `x`, `globeMap Y x` is the morphism `⟨x⟩ : D^{⟨n⟩}_E → Y` named by `x`
(`PresentedComplexes/Representables.lean`, `def:family-morphism`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace AraCoherator

/-! ### The formal contraction and the formal operations -/

/-- **The formal contraction** (blueprint `def:formal-contraction`). Let `Θ` be a globular
completion and `𝓕` the standard Ara coherator over `Θ`. The formal contraction `χ_𝓕` is the
admissible contraction of `𝓕` whose value at an admissible pair `(y, y')` of `m`-cells of `D^U_𝓕`,
for a table `U` and `m ≥ 0`, is `(χ_𝓕)_U(y, y') = φ_{coh_U(y, y')}`, the output of the formal
coherence of the pair; it fills the pair by `formalCoherence_spec`. -/
noncomputable def formalContraction (hΘ : IsCompletion Θ) : AdmissibleContraction (standard Θ).ext :=
  fun U _ y y' h =>
    ⟨(standard Θ).output (formalCoherence hΘ U y y' h), formalCoherence_spec hΘ U y y' h⟩

/-- The value of the formal contraction at an admissible pair `(y, y')` is
`(χ_𝓕)_U(y, y') = φ_{coh_U(y, y')}` (blueprint `def:formal-contraction`). The equation holds by
definition. -/
theorem formalContraction_cell (hΘ : IsCompletion Θ) (U : Table) (m : Nat)
    (y y' : (tableRep (standard Θ).ext U).val.Cell m)
    (h : IsAdmissiblePair (standard Θ).ext U y y') :
    (formalContraction hΘ U m y y' h).cell = (standard Θ).output (formalCoherence hΘ U y y' h) :=
  rfl

/-- **The formal operations** (blueprint `def:formal-ops`). Let `Θ` be a globular completion
and `𝓕` the standard Ara coherator over `Θ`. The formal operations of `𝓕` are the composition
operations `O_𝓕 = O(χ_𝓕)` generated by the formal contraction. -/
noncomputable def formalOps (hΘ : IsCompletion Θ) : CompositionOps (standard Θ).ext :=
  (formalContraction hΘ).compositionOps

/-- The unfolding equation `O_𝓕 = O(χ_𝓕)` of the formal operations (blueprint
`def:formal-ops`). -/
theorem formalOps_def (hΘ : IsCompletion Θ) :
    formalOps hΘ = (formalContraction hΘ).compositionOps := rfl

/-! ### The operations of an extension -/

/-- **The operations of an extension** (blueprint `def:extension-ops`). Let `𝒜` be a
presented extension over `Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented extension over
`Θ` and `(υ, γ) : 𝒜 → E` a morphism of presented extensions. The operations of `E` along `(υ, γ)`
are the composition operations `O^υ = υ_♯O(χ)` on `E`, the image of the operations generated by
`χ` along `υ = ι.map`. They do not depend on the map of generators `γ = ι.gen`
(`rem:extension-ops`). -/
noncomputable def extensionOps {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) : CompositionOps E.ext :=
  χ.compositionOps.image ι.map

/-- The unfolding equation `O^υ = υ_♯O(χ)` of the operations of an extension (blueprint
`def:extension-ops`). -/
theorem extensionOps_def {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) : extensionOps χ ι = χ.compositionOps.image ι.map := rfl

/-- **Operations along identities** (blueprint `lem:extension-ops-functorial` (a)). Let `𝒜`
be a presented extension over `Θ` and `χ` an admissible contraction of `𝒜`. The operations of `𝒜`
along its identity morphism of presented extensions are the operations generated by `χ`:
`O^{id} = O(χ)`. -/
theorem extensionOps_id {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) :
    extensionOps χ (PresentedExt.Hom.id 𝓐) = χ.compositionOps :=
  χ.compositionOps.image_id

/-- **Operations along composites** (blueprint `lem:extension-ops-functorial` (b)). Let `𝒜`,
`E` and `E'` be presented extensions over `Θ`, `χ` an admissible contraction of `𝒜`, and
`(υ, γ) : 𝒜 → E` and `(σ, γ') : E → E'` morphisms of presented extensions. The operations of `E'`
along the composite `(σ ∘ υ, γ' ∘ γ)` are the image along `σ` of the operations of `E` along
`(υ, γ)`: `O^{σ∘υ} = σ_♯O^υ`. -/
theorem extensionOps_comp {𝓐 E E' : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') :
    extensionOps χ (PresentedExt.Hom.comp σ ι) = (extensionOps χ ι).image σ.map :=
  χ.compositionOps.image_comp ι.map σ.map

/-! ### Composites as images -/

/-- **Left composites are images of the operations** (blueprint `lem:extension-ops-images` (a)). Let
`𝒜` be a presented extension over `Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ`, `(υ, γ) : 𝒜 → E` a morphism of presented extensions, `Y` a model of `E` and
`j ≤ b`. Let `m` be a `(j+1)`-cell and `x` a `(b+1)`-cell of `Y` with `s(m) = τ_{j,b+1}^* x`. Then
the composite computed with `O^υ` is `m ∗_j x = ⟨m, x⟩(υ(w^L_{j,b+1}))`, where `w^L_{j,b+1}` is the
left whiskering operation of `O(χ)`, a cell of `D^{T^{j+1,b+1}_j}_𝒜`. -/
theorem extensionOps_whiskerL_eq_image {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {j b : Nat} (h : j < b + 1)
    (m : Y.val.Cell (j + 1)) (x : Y.val.Cell (b + 1))
    (hc : cellFace Y.val (Nat.lt_succ_self j) Globe.Face.sigma m = cellFace Y.val h Globe.Face.tau x) :
    (extensionOps χ ι).whiskerL Y h m x
      = (pairMap Y (Nat.lt_succ_self j) h m x hc).app _
          (repCompareCell ι.map _ (χ.compositionOps.whiskerOpL j (b + 1) h)) :=
  -- The composite is the restriction of `⟨m, x⟩` along `υ(w^L_{j,b+1})`, which is `⟨m, x⟩`
  -- applied to that cell (`lem:pair-element-family` (a)).
  Eq.trans ((extensionOps χ ι).whiskerL_of_comp Y h m x hc)
    (restrict_pairElt Y (Nat.lt_succ_self j) h m x hc ((extensionOps χ ι).whiskerOpL j (b + 1) h))

/-- **Right composites are images of the operations** (blueprint `lem:extension-ops-images`
(b)). Let `𝒜`, `χ`, `E`, `(υ, γ)` and `Y` be as in `extensionOps_whiskerL_eq_image`, and `j ≤ b`.
Let `x` be a `(b+1)`-cell and `m` a `(j+1)`-cell of `Y` with `σ_{j,b+1}^* x = t(m)`. Then the
composite computed with `O^υ` is `x ∗_j m = ⟨x, m⟩(υ(w^R_{j,b+1}))`, where `w^R_{j,b+1}` is the
right whiskering operation of `O(χ)`. -/
theorem extensionOps_whiskerR_eq_image {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {j b : Nat} (h : j < b + 1)
    (x : Y.val.Cell (b + 1)) (m : Y.val.Cell (j + 1))
    (hc : cellFace Y.val h Globe.Face.sigma x = cellFace Y.val (Nat.lt_succ_self j) Globe.Face.tau m) :
    (extensionOps χ ι).whiskerR Y h x m
      = (pairMap Y h (Nat.lt_succ_self j) x m hc).app _
          (repCompareCell ι.map _ (χ.compositionOps.whiskerOpR j (b + 1) h)) :=
  Eq.trans ((extensionOps χ ι).whiskerR_of_comp Y h x m hc)
    (restrict_pairElt Y h (Nat.lt_succ_self j) x m hc ((extensionOps χ ι).whiskerOpR j (b + 1) h))

/-- **Reversals and identity cells are images of the operations** (blueprint
`lem:extension-ops-images` (c)). Let `𝒜`, `χ`, `E`, `(υ, γ)` and `Y` be as in
`extensionOps_whiskerL_eq_image`, and `j ≥ 0`. Let `m` be a `(j+1)`-cell and `y` a `j`-cell of `Y`.
Then the reversal and the identity cell computed with `O^υ` are `m⁻¹ = ⟨m⟩(υ(r_j))` and
`1_y = ⟨y⟩(υ(e_j))`, where `r_j` and `e_j` are the reversal and identity operations of `O(χ)`. -/
theorem extensionOps_reversal_identity_eq_image {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {j : Nat}
    (m : Y.val.Cell (j + 1)) (y : Y.val.Cell j) :
    (extensionOps χ ι).reversal Y m
        = (globeMap Y m).app _ (repCompareCell ι.map _ (χ.compositionOps.reversalOp j)) ∧
      (extensionOps χ ι).identity Y y
        = (globeMap Y y).app _ (repCompareCell ι.map _ (χ.compositionOps.identityOp j)) :=
  -- Restricting a cell `z` along a cell `w` at a globe is `⟨z⟩(w)` (`restrict_globeMap`).
  ⟨restrict_globeMap Y m _, restrict_globeMap Y y _⟩

end AraCoherator

end HomotopyHypothesis.Globular
