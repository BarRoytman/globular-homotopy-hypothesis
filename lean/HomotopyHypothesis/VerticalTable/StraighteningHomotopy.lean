import HomotopyHypothesis.VerticalTable.Expansion
import HomotopyHypothesis.VerticalTable.VerticalHomotopy
import HomotopyHypothesis.Supports.Submodel

/-!
# The straightening homotopy

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, `Φ` a
filler set on `E` for the composition operations `O^υ`, `T` a table and `S` a marking of `T` with
`d = ℓ(S)`. This file constructs the straightening homotopy `Ω` of `S` (blueprint
`def:straightening`), a cylinder datum for the pair `(J_S, E^L_S)` in the relative cylinder `J_S`
with bottom the vertical homotopy `Ψ` and top the identity, and computes its value at the middle
cell of a lowest mark `u`: `cancel(μ_u, G_u)` (`lem:straightening-components` (a)). Its values at
the other attached cells outside the partial ends are computed in Straightening.lean, and its
compatibility is proved in StraighteningCompatible.lean.

The main declarations are `straighteningStep` (the datum `D⁺` of `def:straightening-components`),
`straighteningHomotopyUpTo` (the iterates `Ω_r`), `straighteningHomotopy` and `straighteningHomotopy_value_lowest`.

## Background

The relative cylinder `J_S` (`relCyl`, RelativeCylinder/MarkingCylinderExists.lean) is the chosen one
over `E` and `O^υ = AraCoherator.extensionOps χ ι`, with datum `(β, θ, μ)`: for a mark `v` of
dimension `k`, `datum.mid v hv` is the middle cell `μ_v`, and
`datum.top.app _ ((tableGen E.ext T).app k v)` is `θ(v)`, the image under the top of the generating cell
of `v`; `cx.model.val.src` is the source map `s` of `J_S`. Its attached cells are indexed
by the cylinder cells `β e`, `θ v`, `μ_v` (`CylinderCell`) through the bijection `c ↦ ⌊c⌋`
(`RelCylinder.cellIdx`, RelativeCylinder/Ends.lean). The partial ends `E^L_S`
(`RelCylinder.partialEndsIdx`, RelativeCylinder/PartialEnds.lean) are the indices of the cells `β e` and of `θ(u)` for
the lowest marks `u`, and `partialEndsPair` is the pair of complexes `(J_S, E^L_S)`; the argument
`E.isCellular hΘ` is the cellularity of `E` that forming the pair requires. A cylinder datum
`D = (f₀, f₁, x)` for this pair in `J_S` (`PairCylDatum`, RelativeCylinder/PairDatum.lean) consists of
morphisms `f₀, f₁ : J_S → J_S`, the bottom and the top, that agree at the attached cells of `E^L_S`, and
of a component `x_a` at every index `a ∉ E^L_S`. Its value at a cell `z` relative to `Φ` (`value`,
RelativeCylinder/Values.lean) is `some D̂(z)` where it is defined and `none` elsewhere, and
`conjByValues D _ z y j _` is the conjugate of `y` along `z` by the values of `D` below `j`, with the
identity cell `1_{f₀(z')}` in place of an undefined value at a face `z'`. The vertical homotopy
`Ψ = λ ∘ Γ` (`verticalHomotopy`, Datum.lean) is the unfolding map followed by the folding map `λ`
(`fold`, Folding.lean), and `Ĝ_u` (`returnPath`, ReturnPaths.lean) is the return path of a lowest mark
`u`. The cancellation cell `cancel(c, g)` (`cancellationCell`, Cancellation.lean) runs from
`(c ∗_n g) ∗_n g⁻¹` to `c`. The fourth side `side(c, b, a) = (c ∗_n b) ∗_n a⁻¹`
(`CompositionOps.fourthSide`) and the cancellation cell `cancel_□(c, b, a)` of a square
(`squareCancellationCell`), both in Squares.lean, take the side `b` as an optional cell, `none` when it
is absent. Finally, `conjugateUpTo O W A Y _ w x h j _` (RelativeCylinder/ConjugateDefs.lean) is the
partial conjugate `x^{h,w}_{<j}` of `x` along a cell `w` of a globular set `W` by a family `h` of middle
cells at the faces of `w` outside a sub-presheaf `A` (`def:conjugate-along`), and `submodelOn G` is the
submodel on a set `G` of indices.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model VerticalTable

variable {Θ : GlobularExtension}

/-- The vertical homotopy `Ψ` and the identity of `J_S` agree at the attached cell of every index of
`E^L_S`, as a cylinder datum for `(J_S, E^L_S)` with bottom `Ψ` and top the identity requires
(`def:pair-cylinder-datum` (1)). It is `lem:vertical-homotopy` (c) at attached cells, and it is the
proof of `def:straightening-components`. -/
theorem verticalHomotopy_agree_partialEnds (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking)
    (a : (relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.Idx)
    (ha : (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx a) :
    (verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf a).2
      = ((modelCat E.ext).id _).app _
          ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf a).2 :=
  verticalHomotopy_of_mem_partialEnds hΘ hA χ ι S _
    ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf_mem_submodelOn ha)

/-- **The return path of a lowest mark in the relative cylinder** (blueprint
`def:straightening-components`). For a `k`-cell `v` of `[T]` with `k = d`, the return path `G_v = λ(Ĝ_v)` in
`J_S`, read as a `(k + 1)`-cell; the blueprint uses it for the lowest marks `v`, and the definition does not use
that `v` is a mark. The return path is defined at the reading `lowestPoint v` of `v` as a `d`-cell, and is
restricted along `σ^=_{k+1,d+1}`, which is the identity of the globe of dimension `k + 1`; this gives the
component at `μ_v` its type when `k = d` holds only by a proof (`rem:straightening-encoding`). -/
noncomputable def lowestReturn {E' : GlobularExtension} (O : CompositionOps E') {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (h : k = S.leastDim) : (relCyl O S).cx.model.val.Cell (k + 1) :=
  (globCells (relCyl O S).cx.model.val).restrict (Globe.sourceOrId _ _ (Nat.succ_le_succ (Nat.le_of_eq h)))
    ((fold O S).app _ (returnPath O S (S.lowestPoint v h)))

/-- For a `d`-cell `u`, `lowestReturn` is the return path `G_u = λ(Ĝ_u)` itself. -/
theorem lowestReturn_self {E' : GlobularExtension} (O : CompositionOps E') {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) :
    lowestReturn O S u rfl = (fold O S).app _ (returnPath O S u) := by
  have key : ∀ (u' : T.Cells S.leastDim), u' = u →
      (fold O S).app _ (returnPath O S u') = (fold O S).app _ (returnPath O S u) := by
    intro u' he
    subst he
    rfl
  rw [lowestReturn]
  rw [Globe.sourceOrId_self]
  exact Eq.trans ((globCells (relCyl O S).cx.model.val).restrict_id _ _) (key _ (S.lowestPoint_self u))

/-- **The components of the datum `D⁺`** (blueprint `def:straightening-components`), as a function on
all cylinder cells of `S`;
at `μ_v` for a mark `v` of dimension `d` the return path is read through `lowestReturn`. At the cells
`β e` and at `θ(u)` for a lowest mark `u`, whose indices lie in `E^L_S`, it returns identity cells, which
are never components (`rem:straightening-encoding`). -/
noncomputable def straighteningComponent (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)
    (D : PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model) :
    (c : CylinderCell S) →
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell
        (((relCyl (AraCoherator.extensionOps χ ι) S).datum.cellOf c).1 + 1)
  | CylinderCell.bot e => (AraCoherator.extensionOps χ ι).identity _
      ((relCyl (AraCoherator.extensionOps χ ι) S).datum.bot.app _ ((tableGen E.ext T).app _ e))
  | CylinderCell.top (k := k) v hv => @dite _ (S.leastDim < k) (Classical.propDecidable _)
      (fun _ => (AraCoherator.extensionOps χ ι).fourthSide _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
        (value hΘ Φ D ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)))
        (conjByValues hΘ Φ D (Nat.le_refl _) ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
          ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
          k (Nat.le_succ k)))
      (fun _ => (AraCoherator.extensionOps χ ι).identity _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ ((tableGen E.ext T).app _ v)))
  | CylinderCell.mid (k := k) v hv => @dite _ (k = S.leastDim) (Classical.propDecidable _)
      (fun h => VerticalTable.cancellationCell χ ι _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
        (lowestReturn (AraCoherator.extensionOps χ ι) S v h))
      (fun _ => VerticalTable.squareCancellationCell χ ι _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
        (value hΘ Φ D ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)))
        (conjByValues hΘ Φ D (Nat.le_refl _) ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
          ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv))
          k (Nat.le_succ k)))

/-- **The datum `D⁺`** (blueprint `def:straightening-components`). Let `Θ` be a globular completion,
`𝒜` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented
extensions, with morphism of globular extensions `υ`, `Φ` a filler set on `E` for `O^υ`, `T` a
table, `S` a marking of `T` with `d = ℓ(S)`, and `D` a cylinder datum for `(J_S, E^L_S)` in `J_S`;
values are relative to `Φ`. For a mark `v` of dimension `k > d`, let `x_v(D)`, the conjugated
vertical cell, be the conjugate of `Ψ(μ_v)` along `μ_v` by the values of `D` below `k`, and `M_v(D)`,
the correction, the value of `D` at `s(μ_v)`, absent when undefined. The cylinder datum `D⁺` for `(J_S, E^L_S)` in `J_S` has bottom `Ψ`, top the
identity of `J_S`, and the components `cancel(μ_u, G_u)` at `μ_u` for every lowest mark `u`, and
`side(μ_v, M_v(D), x_v(D))` at `θ(v)` and `cancel_□(μ_v, M_v(D), x_v(D))` at `μ_v` for every mark
`v` of dimension greater than `d`.

The component at an index `a ∉ E^L_S` is `straighteningComponent` at the cylinder cell of `a`, obtained
through the inverse of `c ↦ ⌊c⌋`; the `cast` transports it along the equation between the dimension of
the attached cell of `a` and that of the cell of `J_S` at its cylinder cell. -/
noncomputable def straighteningStep (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)
    (D : PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model) :
    PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model where
  bot := verticalHomotopy hΘ hA χ ι S
  top := (modelCat E.ext).id _
  comp a _ := cast (congrArg (fun s : Σ k : Nat, (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell k =>
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell (s.1 + 1))
      ((Classical.choose_spec (relCyl (AraCoherator.extensionOps χ ι) S).attaches).2.2 a).1)
    (straighteningComponent hΘ hA χ ι Φ S D
      (Classical.choose (relCyl (AraCoherator.extensionOps χ ι) S).attaches a))
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree a ha := verticalHomotopy_agree_partialEnds hΘ hA χ ι S a ha

/-- The iterate `Ω_0` of `def:straightening` (1): the cylinder datum for `(J_S, E^L_S)` in `J_S` with
bottom `Ψ`, top the identity of `J_S`, and the identity cell `1_{Ψ(z_a)}` as its component at every index
`a ∉ E^L_S` with attached cell `z_a`. -/
noncomputable def straighteningBase (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model where
  bot := verticalHomotopy hΘ hA χ ι S
  top := (modelCat E.ext).id _
  comp a _ := (AraCoherator.extensionOps χ ι).identity _
    ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf a).2)
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree a ha := verticalHomotopy_agree_partialEnds hΘ hA χ ι S a ha

/-- **The iterates** (blueprint `def:straightening` (1)). Let `Θ`, `𝒜`, `χ`, `E`, `ι`, `υ`, `Φ`, `T` and
`S` be as in `straighteningStep`. The iterates are the cylinder data `Ω_r`, `r ≥ 0`, for `(J_S, E^L_S)` in `J_S`
defined by recursion on `r`: `Ω_0` is `straighteningBase`, and `Ω_{r+1} = (Ω_r)⁺`. The argument `e` is
the index `r`. By `value_straighteningHomotopyUpTo_congr`, the iterates of indices at least `m` have the
same values on the submodel on the indices below `m`. -/
noncomputable def straighteningHomotopyUpTo (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) (e : Nat) :
    PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model :=
  Nat.rec (motive := fun _ => PairCylDatum
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model)
    (straighteningBase hΘ hA χ ι S) (fun _ D => straighteningStep hΘ hA χ ι Φ S D) e

/-- **The straightening homotopy** (blueprint `def:straightening` (2)). Let `Θ` be a globular
completion, `𝒜` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of
presented extensions, with morphism of globular extensions `υ`, `Φ` a filler set on `E` for `O^υ`,
`T` a table and `S` a marking of `T`. The straightening homotopy of `S` is the iterate
`Ω = Ω_{dim T + 1}`, a cylinder datum for `(J_S, E^L_S)` in `J_S` with bottom `Ψ` and top the
identity. It is defined for every filler set (`rem:straightening-encoding`); its compatibility for a
consistent `Φ` is `prop:straightening`. -/
noncomputable def straighteningHomotopy (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) :
    PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model :=
  straighteningHomotopyUpTo hΘ hA χ ι Φ S (T.dim + 1)

/-- The equation `Ω = (Ω_{dim T})⁺`, which holds by definition; the proofs of
`lem:straightening-components` start from it. -/
theorem straighteningHomotopy_eq_step (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) :
    straighteningHomotopy hΘ hA χ ι Φ S
      = straighteningStep hΘ hA χ ι Φ S (straighteningHomotopyUpTo hΘ hA χ ι Φ S T.dim) := rfl

/-- The bottom of the straightening homotopy `Ω` is the vertical homotopy `Ψ`, by definition. -/
theorem straighteningHomotopy_bot (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) :
    (straighteningHomotopy hΘ hA χ ι Φ S).bot = verticalHomotopy hΘ hA χ ι S := rfl

/-- The top of the straightening homotopy `Ω` is the identity of `J_S`, by definition. -/
theorem straighteningHomotopy_top (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking) :
    (straighteningHomotopy hΘ hA χ ι Φ S).top = (modelCat E.ext).id _ := rfl

/-- For a cylinder datum `D` for `(J_S, E^L_S)` in `J_S` and a cylinder cell `c` of `S` whose index lies
outside `E^L_S`, the value of `D⁺` at the cell of `J_S` at `c` is defined and is the component that
`straighteningComponent` gives at `c`. It is `lem:pair-values-unfold` (b) read through the bijection
`c ↦ ⌊c⌋` (`lem:relative-cylinder-cells`), and it is the first paragraph of the proof of
`lem:straightening-components`. -/
theorem value_straighteningStep (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)
    (D : PairCylDatum ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model)
    (c : CylinderCell S)
    (hc : ¬ (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx
      ((relCyl (AraCoherator.extensionOps χ ι) S).cellIdx c)) :
    value hΘ Φ (straighteningStep hΘ hA χ ι Φ S D) ((relCyl (AraCoherator.extensionOps χ ι) S).datum.cellOf c).2
      = some (straighteningComponent hΘ hA χ ι Φ S D c) := by
  have hv := value_cellOf hΘ Φ (straighteningStep hΘ hA χ ι Φ S D) _ hc
  have hv' := value_eq_of_sigma_eq hΘ Φ _ ((relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx c) hv
  refine Eq.trans hv' (congrArg some ?_)
  have key : ∀ (c' : CylinderCell S), c' = c →
      ∀ (H : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell
          (((relCyl (AraCoherator.extensionOps χ ι) S).datum.cellOf c').1 + 1)
        = (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell
          (((relCyl (AraCoherator.extensionOps χ ι) S).datum.cellOf c).1 + 1)),
      cast H (straighteningComponent hΘ hA χ ι Φ S D c') = straighteningComponent hΘ hA χ ι Φ S D c := by
    intro c' he H
    subst he
    exact cast_eq H _
  exact Eq.trans (cast_cast _ _ _) (key _ ((relCyl (AraCoherator.extensionOps χ ι) S).choose_cellIdx c) _)

/-- **The components of the straightening homotopy**, part (a) (blueprint
`lem:straightening-components`). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a
presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of
globular extensions `υ`, `Φ` a filler set on `E` for `O^υ`, `T` a table and `S` a marking of `T`
with `d = ℓ(S)`. For every lowest mark `u` of `S`, given as a mark of dimension `d`, the value of
`Ω` at `μ_u` relative to `Φ` is defined and `Ω̂(μ_u) = cancel(μ_u, G_u)`, where `G_u = λ(Ĝ_u)` is
the image of the return path of `u` under the folding map. -/
theorem straighteningHomotopy_value_lowest (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)
      = some (VerticalTable.cancellationCell χ ι _
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)
          ((fold (AraCoherator.extensionOps χ ι) S).app _
            (returnPath (AraCoherator.extensionOps χ ι) S u))) := by
  have hnot := ((relCyl (AraCoherator.extensionOps χ ι) S).not_partialEndsIdx_cellIdx_iff
    (CylinderCell.mid u hu)).2 (Or.inr ⟨_, u, hu, rfl⟩)
  refine Eq.trans (value_straighteningStep hΘ hA χ ι Φ S _ (CylinderCell.mid u hu) hnot) (congrArg some ?_)
  refine Eq.trans (dite_eq_left rfl) (congrArg (VerticalTable.cancellationCell χ ι _ _) ?_)
  exact lowestReturn_self _ S u

end HomotopyHypothesis.Globular.FillerSet
