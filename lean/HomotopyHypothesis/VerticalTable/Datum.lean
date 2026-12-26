import HomotopyHypothesis.VerticalTable.MiddleCellsFormal

/-!
# The vertical datum, the unfolding map and the vertical homotopy

This file completes the first subsection of the section "The unfolding map and the vertical
homotopy" of the chapter "Fillers through the vertical table" (blueprint
`sec:verticaltable-vertical`). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular
extensions `υ`. Composites, reversals and identity cells are those of the operations `O^υ`. Let `S`
be a marking of a table `T`, `d = ℓ(S)` its least mark dimension, `U_S` its vertical table, and
`J_S` the relative cylinder of `S` over `E` and `O^υ`.

The middle cells `γ_v` are defined in `VerticalTable/MiddleCells.lean`, and
`VerticalTable/MiddleCellsFormal.lean` proves that every `γ_v` is over the formal coherences
(`isOverFormal_midCell`, `lem:vertical-datum` (b)). This file proves part (a) of
`lem:vertical-datum`: the family `γ` is compatible at every mark with the bottom `β_U` and the top
`θ_U` (`isCompatibleAt_midCell`, by strong induction on the dimension of the mark). It then defines the vertical datum `(β_U, θ_U, γ)`, a cylinder datum for
`S` in `D^{U_S}_E`; its lift, the unfolding map `Γ : J_S → D^{U_S}_E`; and the vertical homotopy
`Ψ = λ ∘ Γ : J_S → J_S` (`def:vertical-datum`). The main declarations are `isCompatibleAt_midCell`,
`datum`, `unfold` and `verticalHomotopy`.

## Background

The notation for representables, the vertical table `U_S`, the bottom `β_U`, the top `θ_U`, the
return paths, the folding map `λ`, the chosen fillers and the conjugates is recalled in the module
docstring of `VerticalTable/MiddleCells.lean`. A family `h` sending each mark `v` of dimension `k` to
a `(k + 1)`-cell of a model `Y` is compatible at `v` with graded maps `f₀`, `f₁` (`IsCompatibleAt`,
`def:compatible-at`) if `s(h(v)) = (f₀(v))^h` and `t(h(v)) = f₁(v)`; for a morphism `f` out of
`D^T_E`, `(tableCellMap f).app` is the graded map `e ↦ f(e)`. A cylinder datum for `S` in a model `Y`
(`MarkingCylDatum`, RelativeCylinder/MarkingDatum.lean, `def:marking-cylinder-datum`) consists of a
bottom and a top `D^T_E → Y` that agree on the cells of `S`, and of middle cells compatible with them
at every mark. The relative cylinder `J_S` is `relCyl O S`, with model `(relCyl O S).cx.model`
(`def:chosen-relative-cylinder`), and `RelCylinder.lift` gives the lift `J_S → Y` of a cylinder datum
in `Y` (`def:relative-cylinder-lift`).

-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {Θ : GlobularExtension}

/-- **The vertical datum is a cylinder datum**, compatibility (blueprint `lem:vertical-datum`
(a)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, and `S` a
marking of a table `T` with `d = ℓ(S)`. For every mark `v` of `S` of dimension `k`, the family `γ`
of the middle cells is compatible at `v` with the bottom `β_U` and the top `θ_U`, for the operations
`O^υ`: `s(γ_v) = (β_U(v))^γ` and `t(γ_v) = θ_U(v)`. The proof is a strong induction on `k`. -/
theorem isCompatibleAt_midCell (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) :
    IsCompatibleAt (AraCoherator.extensionOps χ ι) T.cellSet S.cells
      (Y := tableRep E.ext S.verticalTable) (tableCellMap (bottom E.ext S)).app (tableCellMap (top hΘ hA χ ι S)).app
      (fun _ v hv => midCell hΘ hA χ ι S v hv) v hv := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases Classical.em (k = S.leastDim) with
    | inl h =>
      subst h
      -- Case `k = d`. The reversal `(Ĝ_u)⁻¹` runs from `β_U(u)` to `s(û)` (`lem:return-path`,
      -- `lem:ops-reversal-faces` (1)), so `û ∗_d (Ĝ_u)⁻¹` is composable.
      have hr := returnPath_src_tgt (AraCoherator.extensionOps χ ι) S v hv
      have hcomposable : (tableRep E.ext S.verticalTable).val.src
            ((tableGen E.ext S.verticalTable).app _ (S.verticalDisk v hv))
          = (tableRep E.ext S.verticalTable).val.tgt ((AraCoherator.extensionOps χ ι).reversal _
            (returnPath (AraCoherator.extensionOps χ ι) S v)) := by
        rw [CompositionOps.reversal_tgt]
        exact Eq.trans ((tableGen E.ext S.verticalTable).naturality _ _).symm hr.left.symm
      refine ⟨?_, ?_⟩
      · refine Eq.trans (congrArg (fun z => (tableRep E.ext S.verticalTable).val.src z)
          (midCell_lowest hΘ hA χ ι S v hv)) ?_
        refine Eq.trans (CompositionOps.whiskerL_src_base _ _ _ _ hcomposable) ?_
        rw [CompositionOps.reversal_src]
        -- Source: the conjugate of `β_U(u)` along `u` is `β_U(u)`, since every proper face of `u`
        -- lies in `S` (`lem:marking-enlarged-faces`, `lem:conjugate-faces-in-sub`).
        exact Eq.trans hr.right (conjugateUpTo_of_faces_mem _ T.cellSet S.cells _ (Nat.le_refl _)
          (Nat.le_refl _)
          (fun j hj _ ε => S.mem_restrict_of_isLowest ⟨hv, rfl⟩ (Globe.face j _ hj ε) hj) _ _).symm
      -- Target: `t(û) = θ_U(u)` (`lem:vertical-top` (b)).
      · refine Eq.trans (congrArg (fun z => (tableRep E.ext S.verticalTable).val.tgt z)
          (midCell_lowest hΘ hA χ ι S v hv)) ?_
        refine Eq.trans (CompositionOps.whiskerL_tgt_base _ _ _ _ hcomposable) ?_
        exact Eq.trans ((tableGen E.ext S.verticalTable).naturality _ _).symm
          (top_tableGen_of_lowest hΘ hA χ ι S v hv).symm
    | inr h =>
      have hlt : S.leastDim < k :=
        Nat.lt_of_le_of_ne (S.leastDim_le_of_isMark hv) (fun he => h he.symm)
      cases k with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ m =>
        -- Case `k > d`. By the induction hypothesis at the proper faces of `v`, the conjugate
        -- `(β_U(v))^γ` is parallel to `θ_U(v)` (`cor:conjugate-parallel` (2)).
        have hpar := conjugate_parallel (O := AraCoherator.extensionOps χ ι)
          (W := T.cellSet) (A := S.cells) (Y := tableRep E.ext S.verticalTable)
          (f₀ := tableCellMap (bottom E.ext S)) (f₁ := tableCellMap (top hΘ hA χ ι S))
          (h := fun _ v hv => midCell hΘ hA χ ι S v hv)
          (fun _ c hc => (top_tableGen_of_mem hΘ hA χ ι S c hc).symm) v
          (fun k' hk' _ hv' => ih k' hk' _ hv')
        -- Both are over the formal coherences (part (b)), so their chosen filler `γ_v` runs from
        -- the conjugate to `θ_U(v)` (`lem:chosen-filler` (a)).
        have hc : AraCoherator.IsOverFormal ι ⟨m + 1, conjugate (AraCoherator.extensionOps χ ι)
            T.cellSet S.cells (tableRep E.ext S.verticalTable) v
            ((bottom E.ext S).app _ ((tableGen E.ext T).app (m + 1) v))
            (fun _ _ v' hv' => midCell hΘ hA χ ι S v' hv')⟩ :=
          isOverFormal_conjugateUpTo hΘ χ ι T.cellSet S.cells S.verticalTable (Nat.le_refl _) v _ _
            (isOverFormal_bottom_tableGen hΘ ι S v)
            (fun k' _ v' hv' => isOverFormal_midCell hΘ hA χ ι S v' hv') _ (Nat.le_refl _)
        have ht : AraCoherator.IsOverFormal ι
            ⟨m + 1, (top hΘ hA χ ι S).app _ ((tableGen E.ext T).app (m + 1) v)⟩ :=
          Eq.subst (motive := fun t => AraCoherator.IsOverFormal ι ⟨m + 1, t⟩)
            (top_tableGen hΘ hA χ ι S v).symm (isOverFormal_topCell hΘ hA χ ι S (m + 1) v)
        have hmid := midCell_higher hΘ hA χ ι S v hv hlt
        exact ⟨Eq.trans (congrArg (fun z => (tableRep E.ext S.verticalTable).val.src z) hmid)
            (AraCoherator.chosenFiller_src hΘ hA χ ι _ _ _ hpar hc ht),
          Eq.trans (congrArg (fun z => (tableRep E.ext S.verticalTable).val.tgt z) hmid)
            (AraCoherator.chosenFiller_tgt hΘ hA χ ι _ _ _ hpar hc ht)⟩

/-- **The vertical datum** (blueprint `def:vertical-datum` (1)). Let `Θ` be a globular
completion, `𝒜` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of
presented extensions, with morphism of globular extensions `υ`, and `S` a marking of a table `T`
with `d = ℓ(S)`. The vertical datum is the cylinder datum `(β_U, θ_U, γ)` for `S` in `D^{U_S}_E`,
for the operations `O^υ`. The bottom and the top agree on the cells of `S` by `lem:vertical-top` (b)
(`top_tableGen_of_mem`), and `γ` is compatible at every mark by `lem:vertical-datum` (a). -/
noncomputable def datum (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    MarkingCylDatum (AraCoherator.extensionOps χ ι) S (tableRep E.ext S.verticalTable) where
  bot := bottom E.ext S
  top := top hΘ hA χ ι S
  mid v hv := midCell hΘ hA χ ι S v hv
  agree e he := (top_tableGen_of_mem hΘ hA χ ι S e he).symm
  compatible v hv := isCompatibleAt_midCell hΘ hA χ ι S v hv

/-- The bottom of the vertical datum is `β_U`, stated for rewriting. -/
theorem datum_bot (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    (datum hΘ hA χ ι S).bot = bottom E.ext S := rfl

/-- The top of the vertical datum is `θ_U`, stated for rewriting. -/
theorem datum_top (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    (datum hΘ hA χ ι S).top = top hΘ hA χ ι S := rfl

/-- The middle cell of the vertical datum at a mark `v` is `γ_v`, stated for rewriting. -/
theorem datum_mid (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) : (datum hΘ hA χ ι S).mid v hv = midCell hΘ hA χ ι S v hv := rfl

/-- **The unfolding map** (blueprint `def:vertical-datum` (2)). Let `Θ` be a globular
completion, `𝒜` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of
presented extensions, with morphism of globular extensions `υ`, and `S` a marking of a table `T`
with `d = ℓ(S)`. The unfolding map `Γ : J_S → D^{U_S}_E` is the lift of the vertical datum
`(β_U, θ_U, γ)` out of the relative cylinder `J_S` of `S` over `E` and `O^υ`. By
`lem:marking-relative-cylinder` (1) (`RelCylinder.lift_carries`) it carries the datum `(β, θ, μ)` of
`J_S` to the vertical datum: `Γ ∘ β = β_U`, `Γ ∘ θ = θ_U` and `Γ(μ_v) = γ_v` for every mark `v` of
`S`. -/
noncomputable def unfold (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    (modelCat E.ext).Hom (relCyl (AraCoherator.extensionOps χ ι) S).cx.model
      (tableRep E.ext S.verticalTable) :=
  (relCyl (AraCoherator.extensionOps χ ι) S).lift (datum hΘ hA χ ι S)

/-- The defining equation of the unfolding map, stated for rewriting. -/
theorem unfold_def (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    unfold hΘ hA χ ι S = (relCyl (AraCoherator.extensionOps χ ι) S).lift (datum hΘ hA χ ι S) := rfl

/-- **The vertical homotopy** (blueprint `def:vertical-datum` (3)). Let `Θ` be a globular
completion, `𝒜` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of
presented extensions, with morphism of globular extensions `υ`, and `S` a marking of a table `T`
with `d = ℓ(S)`. The vertical homotopy is the composite `Ψ = λ ∘ Γ : J_S → J_S` of the unfolding map
`Γ` and the folding map `λ`. -/
noncomputable def verticalHomotopy (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    (modelCat E.ext).Hom (relCyl (AraCoherator.extensionOps χ ι) S).cx.model
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model :=
  (modelCat E.ext).comp (fold (AraCoherator.extensionOps χ ι) S) (unfold hΘ hA χ ι S)

/-- The defining equation of the vertical homotopy, stated for rewriting. -/
theorem verticalHomotopy_def (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    verticalHomotopy hΘ hA χ ι S
      = (modelCat E.ext).comp (fold (AraCoherator.extensionOps χ ι) S) (unfold hΘ hA χ ι S) := rfl

end VerticalTable

end HomotopyHypothesis.Globular
