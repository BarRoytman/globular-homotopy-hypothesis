import HomotopyHypothesis.VerticalTable.Datum
import HomotopyHypothesis.RelativeCylinder.PartialEndsCells

/-!
# The vertical homotopy

This file formalizes the subsection "The vertical homotopy" of the section "The unfolding map
and the vertical homotopy" of the chapter "Fillers through the vertical table" (blueprint
`sec:verticaltable-vertical`). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, and `S` a marking of a table
`T`, with least mark dimension `d = ℓ(S)`. Let `J_S` be the relative cylinder of `S` over `E` and
the operations `O^υ`, with datum `(β, θ, μ)`, let `λ : D^{U_S} → J_S` be the folding map,
`Γ : J_S → D^{U_S}` the unfolding map and `Ψ = λ ∘ Γ : J_S → J_S` the vertical homotopy. The file
proves the two lemmas of the blueprint on `Ψ`. First, `Ψ ∘ β = β`, `Ψ ∘ θ = λ ∘ θ_U`, and `Ψ` fixes
every cell of `J_S` that lies in the partial ends (`lem:vertical-homotopy`). Second,
`Ψ(μ_v) = λ(γ_v)` for every mark `v` of `S`, and `Ψ(μ_u) = (μ_u ∗_d G_u) ∗_d G_u⁻¹` for every lowest
mark `u`, where `G_u = λ(Ĝ_u)` is the image of the return path of `u`
(`lem:vertical-homotopy-lowest`). Every proof starts from the three equations `Γ ∘ β = β_U`,
`Γ ∘ θ = θ_U` and `Γ(μ_v) = γ_v` by which the unfolding map carries the datum of `J_S` to the
vertical datum (`lem:marking-relative-cylinder` (1), `RelCylinder.lift_carries`).

The main declarations are `verticalHomotopy_comp_bot`, `verticalHomotopy_comp_top` and
`verticalHomotopy_of_mem_partialEnds`, the parts (a), (b) and (c) of `lem:vertical-homotopy`, and
`verticalHomotopy_mid` and `verticalHomotopy_mid_lowest`, the parts (a) and (b) of
`lem:vertical-homotopy-lowest`.

The proofs follow the blueprint, with three differences. The step of the proof of
`lem:vertical-homotopy` (c) at a lowest mark `u`, the equation `Ψ(θ(u)) = θ(u)`, is the separate
lemma `verticalHomotopy_top_lowest`, which has no blueprint label. The statement
`verticalHomotopy_mid_lowest` of `lem:vertical-homotopy-lowest` (b) asserts only the equation; the
composite operation is total, so the equation has a meaning without composability, which
`rem:vertical-homotopy-lowest` records, and its proof uses only that `û` and `Ĝ_u⁻¹` are
composable. Finally, the blueprint identifies a cell of `[T]` with its generating cell in `D^T`,
and the statements here apply the morphism of generating cells `tableGen` explicitly.

Throughout, `D^T` is the representable `tableRep E.ext T` of `T` over the globular extension
`E.ext` of `E`, and the blueprint writes `υ` for the morphism of globular extensions underlying `ι`.
The composite `f ∘ g` of morphisms of models is `(modelCat E.ext).comp f g`, and the image of a
cell `z` under a morphism `f` is `f.app _ z`.

## Background

The operations `O^υ` are `AraCoherator.extensionOps χ ι` (AraCoherator/FormalOps.lean,
`def:extension-ops`), the image along `υ` of the operations `O(χ)` of an admissible contraction `χ`
of `𝒜`. The relative cylinder
`J_S` is `relCyl O S` for these operations (RelativeCylinder/MarkingCylinderExists.lean,
`def:chosen-relative-cylinder`); its model is `(relCyl O S).cx.model`, and its datum
`(relCyl O S).datum` consists of the bottom `β = datum.bot` and the top `θ = datum.top`, morphisms
of models `D^T → J_S`, and of the middle cells `μ_v = datum.mid v hv` at the marks `v` of `S`
(`def:marking-cylinder-datum`). A mark of `S` is a cell of `[T]` outside `S`
(`Table.Marking.IsMark`), and a lowest mark is a mark of dimension `d` (`def:marking-least-dim`);
in the statements a lowest mark is a cell `u : T.Cells S.leastDim` with the proof `hu` that it is a
mark.

The unfolding map `Γ = unfold hΘ hA χ ι S` is the lift of the vertical datum `(β_U, θ_U, γ)`, and the
vertical homotopy is `verticalHomotopy hΘ hA χ ι S = λ ∘ Γ` (VerticalTable/Datum.lean,
`def:vertical-datum`). Here `θ_U = top hΘ hA χ ι S` is the top of the vertical table
(VerticalTable/TopMap.lean, `def:vertical-top`), and the middle cell `γ_v = midCell hΘ hA χ ι S v hv`
of the vertical datum is `û ∗_d Ĝ_u⁻¹` at a lowest mark `u` and a chosen filler at a higher mark
(VerticalTable/MiddleCells.lean, `def:vertical-middle-cells`). The folding map `λ` is
`fold O S` (VerticalTable/Folding.lean, `def:folding-map`), and the return path `Ĝ_u`, a cell of
`D^{U_S}` from the source of the vertical disk `û` to `β_U(u)`, is `returnPath O S u`
(VerticalTable/ReturnPaths.lean, `def:return-path`).

The composite `m ∗_j x` of a `(j + 1)`-cell `m` after a cell `x` is `O.whiskerL Y h m x`, and the
reversal `m⁻¹` of `m` is `O.reversal _ m` (Coherator/Composites.lean, `def:ops-composites`);
the composite is a total operation, with the value `x` when `m` and `x` are not composable.

The partial ends `E^L_S` of `J_S` are the closed set of the indices of the attached cells `β(e)`,
for the cells `e` of `[T]`, and `θ(u)`, for the lowest marks `u`; the pair of partial ends
`(J_S, E^L_S)` is `(relCyl O S).partialEndsPair hE` (RelativeCylinder/PartialEnds.lean,
`def:partial-ends`), where `hE` is the proof that the globular extension is cellular, here
`E.isCellular hΘ` (`lem:presented-cellular` (3)). A cell `z` lies in the partial ends,
`((relCyl O S).partialEndsPair hE).Mem z`, if it lies in the submodel of `J_S` on `E^L_S`
(PresentedComplexes/Pairs.lean, `def:complex-pair`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {Θ : GlobularExtension}

/-- **The vertical homotopy fixes the bottom** (blueprint `lem:vertical-homotopy` (a)). Let
`Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, and `S` a marking of a table `T`. Let `β` be the bottom of the
relative cylinder `J_S` of `S` over `E` and `O^υ`, and `Ψ` the vertical homotopy. Then
`Ψ ∘ β = β : D^T → J_S`. -/
theorem verticalHomotopy_comp_bot (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    (modelCat E.ext).comp (verticalHomotopy hΘ hA χ ι S) (relCyl (AraCoherator.extensionOps χ ι) S).datum.bot
      = (relCyl (AraCoherator.extensionOps χ ι) S).datum.bot := by
  -- `Ψ ∘ β = λ ∘ (Γ ∘ β)` and `Γ ∘ β = β_U` (`lem:marking-relative-cylinder` (1)); then
  -- `λ ∘ β_U = β` (`lem:folding-map` (a)).
  have h := ((relCyl (AraCoherator.extensionOps χ ι) S).lift_carries (datum hΘ hA χ ι S)).1
  show (modelCat E.ext).comp (fold (AraCoherator.extensionOps χ ι) S)
      ((modelCat E.ext).comp (unfold hΘ hA χ ι S) (relCyl (AraCoherator.extensionOps χ ι) S).datum.bot)
    = _
  rw [unfold_def, h]
  exact fold_comp_bottom (AraCoherator.extensionOps χ ι) S

/-- **The vertical homotopy on the top** (blueprint `lem:vertical-homotopy` (b)). Let `Θ` be
a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, and `S` a marking of a table `T`. Let `θ` be the top of the
relative cylinder `J_S` of `S` over `E` and `O^υ`, `λ` the folding map, `θ_U` the top of the
vertical table and `Ψ` the vertical homotopy. Then `Ψ ∘ θ = λ ∘ θ_U : D^T → J_S`. -/
theorem verticalHomotopy_comp_top (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    (modelCat E.ext).comp (verticalHomotopy hΘ hA χ ι S) (relCyl (AraCoherator.extensionOps χ ι) S).datum.top
      = (modelCat E.ext).comp (fold (AraCoherator.extensionOps χ ι) S) (top hΘ hA χ ι S) := by
  have h := ((relCyl (AraCoherator.extensionOps χ ι) S).lift_carries (datum hΘ hA χ ι S)).2.1
  show (modelCat E.ext).comp (fold (AraCoherator.extensionOps χ ι) S)
      ((modelCat E.ext).comp (unfold hΘ hA χ ι S) (relCyl (AraCoherator.extensionOps χ ι) S).datum.top)
    = _
  rw [unfold_def, h]
  rfl

/-- The step of the proof of `lem:vertical-homotopy` (c) at the lowest marks: for every lowest mark
`u` of `S`, the vertical homotopy fixes the top copy, `Ψ(θ(u)) = θ(u)`. By part (b),
`Ψ(θ(u)) = λ(θ_U(u))`, and this is `λ(t(û)) = θ(u)` by `lem:vertical-top` (b) and
`lem:folding-map` (c), where `λ` is the folding map and `û` the vertical disk of `u`. -/
theorem verticalHomotopy_top_lowest (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    (verticalHomotopy hΘ hA χ ι S).app _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ ((tableGen E.ext T).app _ u))
      = (relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ ((tableGen E.ext T).app _ u) := by
  refine Eq.trans (PresheafHom.congr_app (verticalHomotopy_comp_top hΘ hA χ ι S) _ _) ?_
  refine Eq.trans (congrArg ((fold (AraCoherator.extensionOps χ ι) S).app _)
    (top_tableGen_of_lowest hΘ hA χ ι S u hu)) ?_
  exact fold_target_verticalDisk _ S u hu

/-- **The vertical homotopy fixes the partial ends** (blueprint `lem:vertical-homotopy` (c)).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, and `S` a marking of a table `T`. Let `J_S` be the
relative cylinder of `S` over `E` and `O^υ`, and `Ψ` the vertical homotopy. For every `k ≥ 0` and
every `k`-cell `z` of `J_S` that lies in the partial ends, `Ψ(z) = z`. -/
theorem verticalHomotopy_of_mem_partialEnds (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (z : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell k)
    (hz : ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem z) :
    (verticalHomotopy hΘ hA χ ι S).app _ z = z := by
  -- Apply `cor:complex-agree-on-submodel-on` to `Ψ` and the identity of `J_S`: it remains to show
  -- that `Ψ` fixes the attached cell of every index in `E^L_S`.
  refine CellComplex.app_eq_of_mem_submodelOn (relCyl (AraCoherator.extensionOps χ ι) S).cx
    (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx (verticalHomotopy hΘ hA χ ι S)
    ((modelCat E.ext).id _) (fun a ha => ?_) hz
  have hsig : ∀ {s t : Σ j : Nat, (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell j},
      s = t → (verticalHomotopy hΘ hA χ ι S).app _ t.2 = t.2 → (verticalHomotopy hΘ hA χ ι S).app _ s.2 = s.2 := by
    intro s t hst ht
    subst hst
    exact ht
  -- The index is that of a cylinder cell `c` that is a partial end, and its attached cell is the
  -- cell `β(e)`, `θ(v)` or `μ_v` that `c` names (`lem:relative-cylinder-cells` (1)). Split on `c`.
  refine Exists.elim ha (fun c hc => ?_)
  have hcell := (relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx c
  rw [← hc.right]
  refine hsig hcell ?_
  cases c with
  | bot e =>
    exact PresheafHom.congr_app (verticalHomotopy_comp_bot hΘ hA χ ι S) _ _
  | top v hv =>
    -- A top cell `θ(v)` is a partial end only if `v` is a lowest mark, of dimension `d`.
    have hk := hc.left.right
    subst hk
    exact verticalHomotopy_top_lowest hΘ hA χ ι S v hv
  -- No middle cell is a partial end.
  | mid v hv => exact False.elim hc.left

/-- **The vertical homotopy at the middle cells** (blueprint `lem:vertical-homotopy-lowest`
(a)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, and `S` a marking of a table `T`. Let `μ` be the
middle cells of the relative cylinder `J_S` of `S` over `E` and `O^υ`, `λ` the folding map, `γ` the
middle cells of the vertical datum and `Ψ` the vertical homotopy. For every `k ≥ 0` and every mark
`v` of `S` of dimension `k`, `Ψ(μ_v) = λ(γ_v)`. -/
theorem verticalHomotopy_mid (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) :
    (verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid v hv)
      = (fold (AraCoherator.extensionOps χ ι) S).app _ (midCell hΘ hA χ ι S v hv) := by
  have h := ((relCyl (AraCoherator.extensionOps χ ι) S).lift_carries (datum hΘ hA χ ι S)).2.2 v hv
  exact congrArg ((fold (AraCoherator.extensionOps χ ι) S).app _) h

/-- **The vertical homotopy at the middle cells of the lowest marks** (blueprint
`lem:vertical-homotopy-lowest` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension
over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a
presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, and `S` a marking of a
table `T`, with `d = ℓ(S)`. Let `μ` be the middle cells of the relative cylinder `J_S` of `S` over
`E` and `O^υ`, `λ` the folding map and `Ψ` the vertical homotopy. For every lowest mark `u` of `S`,
`Ψ(μ_u) = (μ_u ∗_d G_u) ∗_d G_u⁻¹`, where `G_u = λ(Ĝ_u)` is the image of the return path of `u`.
Unlike the blueprint statement, this one does not assert that the two composites are composable. -/
theorem verticalHomotopy_mid_lowest (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    (verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)
      = (AraCoherator.extensionOps χ ι).whiskerL _ (Nat.lt_succ_self _)
          ((AraCoherator.extensionOps χ ι).whiskerL _ (Nat.lt_succ_self _)
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)
            ((fold (AraCoherator.extensionOps χ ι) S).app _
              (returnPath (AraCoherator.extensionOps χ ι) S u)))
          ((AraCoherator.extensionOps χ ι).reversal _
            ((fold (AraCoherator.extensionOps χ ι) S).app _
              (returnPath (AraCoherator.extensionOps χ ι) S u))) := by
  -- By part (a) and `def:vertical-middle-cells` (1), `Ψ(μ_u) = λ(û ∗_d Ĝ_u⁻¹)`.
  rw [verticalHomotopy_mid, midCell_lowest]
  -- The composite `û ∗_d Ĝ_u⁻¹` is composable: the source of `û` is that of `Ĝ_u`
  -- (`lem:return-path` (c)), which is the target of `Ĝ_u⁻¹` (`lem:ops-reversal-faces` (1)).
  have hrp := returnPath_src_tgt (AraCoherator.extensionOps χ ι) S u hu
  have hcomposable : (tableRep E.ext S.verticalTable).val.src
        ((tableGen E.ext S.verticalTable).app _ (S.verticalDisk u hu))
      = cellFace (tableRep E.ext S.verticalTable).val (Nat.lt_succ_self _) Globe.Face.tau
          ((AraCoherator.extensionOps χ ι).reversal _
            (returnPath (AraCoherator.extensionOps χ ι) S u)) := by
    refine Eq.trans (tableGen_src _ _) ?_
    refine Eq.trans hrp.left.symm ?_
    exact ((AraCoherator.extensionOps χ ι).reversal_tgt _ _).symm
  -- `λ` preserves this composite and the reversal (`lem:ops-composites-natural`), and
  -- `λ(û) = μ_u ∗_d G_u` (`lem:folding-map` (b)).
  rw [(AraCoherator.extensionOps χ ι).whiskerL_map _ _ _ _ hcomposable,
    (AraCoherator.extensionOps χ ι).reversal_map, fold_verticalDisk]

end VerticalTable

end HomotopyHypothesis.Globular
