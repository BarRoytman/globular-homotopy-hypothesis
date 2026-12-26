import HomotopyHypothesis.VerticalTable.StraighteningIndexSets

/-!
# The straightening homotopy is compatible

This file proves `prop:straightening` (`isCompatible_straighteningHomotopy`), the last result
of the blueprint section `sec:verticaltable-straightening`. Let `Θ` be a globular completion, `𝒜` a
presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented
extensions, with morphism of globular extensions `υ`, and `Φ` a consistent filler set on `E` for the
operations `O^υ`. Let `S` be a marking of a table `T`, with `d = ℓ(S)`, such that `Φ` is defined at
the faces of the pair of partial ends `(J_S, E^L_S)`. Then the straightening homotopy `Ω` of `S` is
compatible relative to `Φ`. The other declarations of the file have no blueprint node and serve only
this proof.

The proof is an induction on `m` over the closed sets `I'_m = I_m ∪ E^L_S` of indices of `J_S`
(`belowOrPartialEndsIdx`, `isClosedSet_belowOrPartialEndsIdx`, in `StraighteningIndexSets.lean`): `Ω` is compatible
at `z_a` and its faces for every index `a ∈ I'_m` outside `E^L_S`, and `I'_{dim T + 1}` contains every index. The
blueprint proof describes it; three points are of note. First, as in the blueprint, the induction runs over every
`m ≥ 0`; for `m ≤ d` the set `I'_m` is `E^L_S`, and the middle cells `μ_u` of the lowest marks are treated in the
step from `d` to `d + 1` (`isCompatibleAtFaces_mid_lowest`). Second, the Lean form of
`lem:vertical-homotopy-lowest` (b) does not assert that its composites are composable, so the equation
`s(μ_u) = t(G_u)` is computed from `lem:middle-cell-lowest`, `lem:folding-map` (a) and `lem:return-path` (c).
Third, Steps 1 and 2 of the blueprint proof of `lem:straightening-components`, the closedness of `I'_m` and the
membership of `s(μ_v)` in the submodel on `I'_k`, are proved here for every `m` and every mark `v`
(`isClosedSet_belowOrPartialEndsIdx`, `src_mid_mem_belowOrPartialEndsIdx`). As elsewhere in the chapter, a lowest
mark is passed as an `ℓ(S)`-cell `u` of `[T]` with a proof `hu` that it is a mark.

## Background

A relative cylinder `R` of `S` (`RelCylinder O S`, RelativeCylinder/MarkingCylinder.lean,
`def:marking-relative-cylinder`) is a complex `R.cx` with a cylinder datum `R.datum = (β, θ, μ)` for `S`. Its
cylinder cells (`CylinderCell S`, `def:marking-cylinder-cells`) are the symbols `β e` (`.bot e`), for the cells `e`
of `[T]`, and `θ v` (`.top v hv`) and `μ_v` (`.mid v hv`), for the marks `v`; `R.datum.cellOf c` is the cell of the
datum at `c` with its dimension. The index `⌊c⌋ = R.cellIdx c` (RelativeCylinder/Ends.lean,
`def:relative-cylinder-cells`) has that cell as attached cell, and `c ↦ ⌊c⌋` is a bijection onto the indices of
`R.cx.pres` (`lem:relative-cylinder-cells`). For a set `J` of indices, `R.cx.pres.submodelOn J` is the submodel
`R_J` on `J` (`def:submodel-on`), and `R.cx.pres.IsClosedSet J` says that `J` is closed (`def:closed-index-set`). A
pair of complexes `P` (`ComplexPair _ (emptyModel _)`, PresentedComplexes/Pairs.lean, `def:complex-pair`, the pairs
relative to the empty model) is a complex `Z` with a closed set `A` of indices, and `P.Mem z` says that `z` lies in
the submodel `Z_A`. The partial ends
`E^L_S = R.partialEndsIdx` (RelativeCylinder/PartialEnds.lean, `def:partial-ends`) are the indices `⌊β e⌋` and `⌊θ u⌋`,
for the cells `e` of `[T]` and the lowest marks `u`, and `R.partialEndsPair hE` is the pair `(R, E^L_S)`.

In RelativeCylinder/Values.lean, a cylinder datum `D` for `(Z, A)` (`def:pair-cylinder-datum`) is compatible
relative to `Φ` at a cell and its faces (`IsCompatibleAtFaces`) if its value is compatible at each of them that
lies outside `Z_A`, and compatible (`IsCompatible`) if this holds at `z_a` for every index `a ∉ A`
(`def:pair-compatible`). The filler set `Φ` is consistent (`IsConsistent`, `def:consistent-filler-set`) if its cell
at every marked generator where it is defined is a filler there, and defined at the faces of `(Z, A)`
(`DefinedAtFaces`, `def:defined-at-faces`) if it is defined at `(W, u^{-1}Z_A)` for every generated cell `W[u]`
outside `Z_A` that is a subterm of a proper face of `z_a`, `a ∉ A`. The straightening homotopy
`Ω = straighteningHomotopy hΘ hA χ ι Φ S` (VerticalTable/StraighteningHomotopy.lean, `def:straightening`) is a cylinder datum
for `(J_S, E^L_S)` in the chosen relative cylinder `J_S = relCyl O^υ S`, where
`O^υ = AraCoherator.extensionOps χ ι` (`def:extension-ops`), with bottom the vertical homotopy `Ψ` and top the
identity; at the middle cell `μ_u` of a lowest mark its component is `cancel(μ_u, G_u)`, with `G_u = λ(Ĝ_u)` the
image of the return path of `u` under the folding map.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model VerticalTable

variable {Θ : GlobularExtension}

/-- **The straightening homotopy at the middle cells of the lowest marks**, the case
`c = μ_u` of the inductive step from `ℓ(S)` to `ℓ(S) + 1` in the blueprint proof of
`prop:straightening`. Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, `Φ` a filler set on `E` for
`O^υ`, `S` a marking of a table `T`, and `u` a lowest mark of `S`. Then `Ω` is compatible relative
to `Φ` at the middle cell `μ_u` of `J_S` and at its faces. No hypothesis on `Φ` is needed, since the
value of `Ω` at `μ_u` is `cancel(μ_u, G_u)` for every filler set. -/
theorem isCompatibleAtFaces_mid_lowest (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
      ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu) := by
  -- Step 1: `μ_u : β(u) ⇒ θ(u)` (`lem:middle-cell-lowest`), and `β(u)`, `θ(u)` lie in the partial ends
  -- (`lem:partial-ends-attached` (2)); so does every proper face of `μ_u`, where compatibility is vacuous.
  have hst := (relCyl (AraCoherator.extensionOps χ ι) S).mid_lowest_src_tgt u hu
  have hends := (relCyl (AraCoherator.extensionOps χ ι) S).mem_partialEnds_mid_lowest
    (E.isCellular hΘ) u hu
  have hs : ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
      ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)) := by
    rw [hst.1]
    exact hends.1
  have ht : ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
      ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)) := by
    rw [hst.2]
    exact hends.2
  have hfaces := cellFace_mem_of_src_tgt_mem
    (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).cx.pres.submodelOn
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).sub) _ hs ht
  refine ⟨fun hz => ?_, fun i hi ε hy => absurd (hfaces i hi ε) hy⟩
  -- Step 2: `s(μ_u) = β(u) = λ(β_U(u)) = λ(t(Ĝ_u)) = t(G_u)` (`lem:folding-map` (a), `lem:return-path` (c)).
  have hrp := returnPath_src_tgt (AraCoherator.extensionOps χ ι) S u hu
  have hcomposable : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu)
      = (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
        ((fold (AraCoherator.extensionOps χ ι) S).app _
          (returnPath (AraCoherator.extensionOps χ ι) S u)) := by
    refine Eq.trans hst.1 ?_
    refine Eq.trans (congrArg (fun f : (modelCat E.ext).Hom (tableRep E.ext T)
        (relCyl (AraCoherator.extensionOps χ ι) S).cx.model => f.app _ ((tableGen E.ext T).app _ u))
      (fold_comp_bottom (AraCoherator.extensionOps χ ι) S)).symm ?_
    refine Eq.trans (congrArg ((fold (AraCoherator.extensionOps χ ι) S).app _) hrp.2).symm ?_
    exact cellFace_map (fold (AraCoherator.extensionOps χ ι) S) (Nat.lt_succ_self _) Globe.Face.tau _
  have hcan := VerticalTable.cancellationCell_src_tgt hΘ hA χ ι _ _ _ hcomposable
  -- Step 3: every proper face of `μ_u` lies in the partial ends, so the conjugate of `Ψ(μ_u)` along `μ_u` by
  -- the values of `Ω` is `Ψ(μ_u)` (`lem:conjugate-faces-in-sub`).
  have hconj := conjugateUpTo_of_faces_mem (AraCoherator.extensionOps χ ι)
    (globCells (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val)
    (globSub ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.submodelOn
      (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx))
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model (Nat.le_refl _) (Nat.le_refl _)
    (fun j hj _ ε => hfaces j hj ε)
    ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.mid u hu))
  -- Step 4: the value `Ω̂(μ_u) = cancel(μ_u, G_u)` (`lem:straightening-components` (a)) runs from
  -- `(μ_u ∗_d G_u) ∗_d G_u⁻¹ = Ψ(μ_u)` (`lem:cancellation-cells` (a), `lem:vertical-homotopy-lowest` (b)) to
  -- `μ_u`, the image of `μ_u` under the top of `Ω`, the identity.
  have hval := straighteningHomotopy_value_lowest hΘ hA χ ι Φ S u hu
  refine ⟨_, hval, ?_, ?_⟩
  · exact Eq.trans (congrArg (fun t => (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
        (Option.getD t _)) hval)
      (Eq.trans hcan.1 (Eq.trans (verticalHomotopy_mid_lowest hΘ hA χ ι S u hu).symm (hconj _).symm))
  · exact Eq.trans (congrArg (fun t => (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
        (Option.getD t _)) hval) hcan.2

/-- Let `Θ`, `E`, `ι`, `Φ` and `S` be as in `isCompatibleAtFaces_mid_lowest`, and `c` a cylinder cell of `S`. If
`Ω` is compatible relative to `Φ` at the cell of the datum of `J_S` at `c` and its faces, then so it is at the
attached cell of `⌊c⌋`. The two cells are equal with their dimensions (`lem:relative-cylinder-cells` (1)); the
lemma transports compatibility along this equation between pairs of a dimension and a cell. -/
theorem isCompatibleAtFaces_cellOf_cellIdx (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} (S : T.Marking)
    (c : CylinderCell S)
    (h : IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
      ((relCyl (AraCoherator.extensionOps χ ι) S).datum.cellOf c).2) :
    IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
      ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf
        ((relCyl (AraCoherator.extensionOps χ ι) S).cellIdx c)).2 := by
  have key : ∀ (s t : Σ k : Nat, (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell k),
      s = t →
      IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) t.2 →
      IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) s.2 := by
    intro s t hst ht
    subst hst
    exact ht
  exact key _ _ ((relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx c) h

/-- **The inductive step** of the proof of `prop:straightening`. Let `Θ` be a globular
completion, `𝒜` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of
presented extensions, and `Φ` a consistent filler set on `E` for `O^υ`. Let `S` be a marking of a
table `T` such that `Φ` is defined at the faces of `(J_S, E^L_S)`, and let `k ≥ 0`. Suppose that `Ω`
is compatible relative to `Φ` at `z_a` and its faces for every index `a ∈ I'_k` outside `E^L_S`.
Then `Ω` is compatible at `z_a` and its faces for every index `a ∈ I'_{k+1}` outside `E^L_S`.

The indices of `I'_{k+1}` outside `I'_k` and outside `E^L_S` are those of `θ(v)` and `μ_v` for the marks `v` of
dimension `k`, except the cells `θ(u)` of the lowest marks. For `k = ℓ(S)` they are the cells `μ_u`
(`isCompatibleAtFaces_mid_lowest`); for `k > ℓ(S)`, `lem:expansion` applies with the closed set `I'_k`,
`e₀ = θ(v)` and `e₁ = μ_v`; for `k < ℓ(S)` there are none. -/
theorem isCompatibleAtFaces_belowOrPartialEndsIdx_succ (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ) {T : Table}
    (S : T.Marking)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)))
    (k : Nat)
    (ih : ∀ a, belowOrPartialEndsIdx (relCyl (AraCoherator.extensionOps χ ι) S) k a →
      ¬ (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx a →
      IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
        ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf a).2)
    (a : (relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.Idx)
    (ha : belowOrPartialEndsIdx (relCyl (AraCoherator.extensionOps χ ι) S) (k + 1) a)
    (hn : ¬ (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx a) :
    IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
      ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf a).2 := by
  refine Exists.elim ha (fun c hc => ?_)
  have hca := hc.2
  subst hca
  have hI := hc.1
  -- Case analysis on the cylinder cell `c` with `⌊c⌋ = a`; a symbol `β e` is a partial end.
  cases c with
  | bot e =>
    exact absurd (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx_cellIdx_iff
      (CylinderCell.bot e)).2 True.intro) hn
  | @top j v hv =>
    have hnl : ¬ j = S.leastDim := fun hl =>
      hn (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx_cellIdx_iff
        (CylinderCell.top v hv)).2 ⟨hv, hl⟩)
    have hlt : j < k + 1 := Or.elim hI id (fun hl => absurd hl hnl)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hjk =>
      -- Case `θ v` with `v` of dimension `j < k`: the induction hypothesis.
      exact ih _ ⟨CylinderCell.top v hv, Or.inl hjk, rfl⟩ hn
    | inr hjk =>
      -- Case `θ v` with `v` of dimension `k`, not lowest since `⌊θ v⌋ ∉ E^L_S`, so `k > ℓ(S)`: `lem:expansion`
      -- (a) with `G = I'_k`, `e₀ = θ(v)`, `e₁ = μ_v`. Here `t(μ_v) = θ(v)` (`def:marking-cylinder-datum`),
      -- `s(μ_v)` lies in the submodel on `I'_k`, `⌊θ v⌋ ∉ I'_k`, and the value at `θ(v)` is the fourth side of
      -- the square (`lem:straightening-components` (b)).
      subst hjk
      have hk : S.leastDim < j :=
        Nat.lt_of_le_of_ne (S.leastDim_le_of_isMark hv) (fun he => hnl he.symm)
      have hcl := isClosedSet_belowOrPartialEndsIdx (E.isCellular hΘ) (relCyl (AraCoherator.extensionOps χ ι) S) j
      refine isCompatibleAtFaces_cellOf_cellIdx hΘ hA χ ι Φ S (CylinderCell.top v hv) ?_
      exact isCompatibleAtFaces_freeFace hΘ χ ι Φ hΦ hdef (straighteningHomotopy hΘ hA χ ι Φ S) hcl
        (belowOrPartialEndsIdx_of_partialEndsIdx _ j) ih (not_belowOrPartialEndsIdx_top _ v hv hk)
        ((relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx (CylinderCell.top v hv))
        ((relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx (CylinderCell.mid v hv))
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.compatible v hv).2
        (src_mid_mem_belowOrPartialEndsIdx _ v hv) (straighteningHomotopy_value_top hΘ hA χ ι Φ S v hv hk)
  | @mid j v hv =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hI) with
    | inl hjk =>
      -- Case `μ_v` with `v` of dimension `j < k`: the induction hypothesis.
      exact ih _ ⟨CylinderCell.mid v hv, hjk, rfl⟩ hn
    | inr hjk =>
      subst hjk
      refine isCompatibleAtFaces_cellOf_cellIdx hΘ hA χ ι Φ S (CylinderCell.mid v hv) ?_
      cases Nat.lt_or_eq_of_le (S.leastDim_le_of_isMark hv) with
      | inr hl =>
        -- Case `μ_u` with `u` a lowest mark, of dimension `k = ℓ(S)`.
        subst hl
        exact isCompatibleAtFaces_mid_lowest hΘ hA χ ι Φ S v hv
      | inl hk =>
        -- Case `μ_v` with `v` of dimension `k > ℓ(S)`: `lem:expansion` (b) with the same data; the value at
        -- `μ_v` is the cancellation cell of the square (`lem:straightening-components` (b)).
        have hcl := isClosedSet_belowOrPartialEndsIdx (E.isCellular hΘ) (relCyl (AraCoherator.extensionOps χ ι) S) j
        exact isCompatibleAtFaces_expandingCell hΘ hA χ ι Φ hΦ hdef (straighteningHomotopy hΘ hA χ ι Φ S) hcl
          (belowOrPartialEndsIdx_of_partialEndsIdx _ j) ih (not_belowOrPartialEndsIdx_top _ v hv hk)
          ((relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx (CylinderCell.top v hv))
          ((relCyl (AraCoherator.extensionOps χ ι) S).cellOf_cellIdx (CylinderCell.mid v hv))
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.compatible v hv).2
          (src_mid_mem_belowOrPartialEndsIdx _ v hv) (straighteningHomotopy_value_top hΘ hA χ ι Φ S v hv hk)
          (straighteningHomotopy_value_mid hΘ hA χ ι Φ S v hv hk)

/-- **The straightening homotopy is compatible** (blueprint `prop:straightening`). Let `Θ` be
a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, and `Φ` a consistent filler set on `E` for the operations `O^υ`.
Let `S` be a marking of a table `T` such that `Φ` is defined at the faces of the pair of partial
ends `(J_S, E^L_S)` (`def:defined-at-faces`). Then the straightening homotopy `Ω` of `S` is
compatible relative to `Φ` (`def:pair-compatible`): for every index `a ∉ E^L_S` of the presentation
of `J_S`, it is compatible at the attached cell `z_a` and at its faces. The pair of partial ends is
formed with the proof `E.isCellular hΘ` that the globular extension of `E` is cellular
(`lem:presented-cellular` (3)). -/
theorem isCompatible_straighteningHomotopy (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ) {T : Table}
    (S : T.Marking)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))) :
    IsCompatible hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) := by
  -- Step 1: by induction on `m`, `Ω` is compatible at `z_a` and its faces for every `a ∈ I'_m` outside `E^L_S`;
  -- for `m = 0` there is no such index, since `I'_0 = E^L_S`, and the step is
  -- `isCompatibleAtFaces_belowOrPartialEndsIdx_succ`.
  have hbelow : ∀ (m : Nat) (a : (relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.Idx),
      belowOrPartialEndsIdx (relCyl (AraCoherator.extensionOps χ ι) S) m a →
      ¬ (relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx a →
      IsCompatibleAtFaces hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
        ((relCyl (AraCoherator.extensionOps χ ι) S).cx.pres.cellOf a).2 := by
    intro m
    induction m with
    | zero =>
      intro a ha hn
      refine Exists.elim ha (fun c hc => ?_)
      have hca := hc.2
      subst hca
      have hI := hc.1
      cases c with
      | bot e =>
        exact absurd (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx_cellIdx_iff
          (CylinderCell.bot e)).2 True.intro) hn
      | top v hv =>
        cases hI with
        | inl hlt => exact absurd hlt (Nat.not_lt_zero _)
        | inr hl =>
          exact absurd (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsIdx_cellIdx_iff
            (CylinderCell.top v hv)).2 ⟨hv, hl⟩) hn
      | mid v hv => exact absurd hI (Nat.not_lt_zero _)
    | succ k ih => exact isCompatibleAtFaces_belowOrPartialEndsIdx_succ hΘ hA χ ι Φ hΦ S hdef k ih
  -- Step 2: every index lies in `I'_{dim T + 1}`.
  intro a ha
  exact hbelow (T.dim + 1) a (belowOrPartialEndsIdx_dim_succ _ a) ha

end HomotopyHypothesis.Globular.FillerSet
