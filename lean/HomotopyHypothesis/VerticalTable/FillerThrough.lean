import HomotopyHypothesis.VerticalTable.FillerThroughSides

/-!
# The filler through the vertical table is a filler

This file proves `prop:filler-through` (`isFiller_fillerThrough`), the last result of the
section "The vertical pair and the filler through the vertical table" (`sec:verticaltable-filler`).
With `ξ = ξ_S(φ_X)`, and `A` and `P` the conjugates of `Ψ(ξ)` and of `Ψ(θ(φ_X))` along `φ_X`, the
sides of the filler `F_Φ(X, S; w) = side(c, b, a)` satisfy `a : A ⇒ ξ` and `c : P ⇒ θ(φ_X)`
(`fillerThrough_bottom_src_tgt`, `fillerThrough_outer_src_tgt`, in `FillerThroughSides.lean`), and
`b = w` runs from `A` to `P` when `w` fills the vertical pair; `lem:square` (a) concludes.

## Background

The filler `F_Φ(X, S; w)` is `fillerThrough hΘ hA χ ι Φ X S w` (`FillerThroughSides.lean`,
`def:filler-through`); `IsFiller hΘ Φ X S x` says that `x` is a filler of `(X, S)` relative to `Φ`
(`def:filler-relative`); `FillsVerticalPair hΘ hA χ ι Φ X S w` says that `w : Γ(ξ) ⇒ Γ(θ(φ_X))`
(`def:vertical-pair`); `DefinedAtFaces` and `DefinedAtOccurrences` are `def:defined-at-faces` and
`def:defined-at-occurrences`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model VerticalTable

variable {Θ : GlobularExtension}

/-- **The filler through the vertical table is a filler** (blueprint `prop:filler-through`).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, `Φ` a consistent filler set on `E` for `O^υ`,
`X ∈ Gen_{T,n}`, `S` a marking of `T`, `ξ = ξ_S(φ_X)`, and `w` an `(n+2)`-cell of `D^{U_S}`. Suppose
that (i) `Φ` is defined at the faces of `(J_S, E^L_S)` (`hdef`); (ii) for every `i ≤ n`, `δ_{J_S}`
is compatible at each of `s_i(φ_X)`, `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its faces (`hc`);
(iii) if `ξ` lies outside the partial ends, `Φ` is defined at the occurrences of `ξ` (`hξ`); (iv) if
`S` has a higher mark, `Φ` is defined at `(X, B_S)` (`hB`); (v) `w` fills the vertical pair of
`(X, S)` (`hw`). Then `F_Φ(X, S; w)` is a filler of `(X, S)` relative to `Φ`; in particular
`F_Φ(X, S; w) : ξ ⇒ θ(φ_X)`. -/
theorem isFiller_fillerThrough (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ) {T : Table}
    {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)))
    (hc : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) →
        IsCompatibleAtFaces hΘ Φ (relCyl (AraCoherator.extensionOps χ ι) S).pairDatum
          (cellFace _ hi ε (E.output X)))
    (hξ : ¬ ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
        (canonicalConj hΘ Φ S (E.output X)) →
      DefinedAtOccurrences hΘ Φ
        ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
        (canonicalConj hΘ Φ S (E.output X)))
    (hB : ∀ h : S.HasHigherMark, (Φ.val X (S.enlargedMarking h)).isSome)
    (w : (tableRep E.ext S.verticalTable).val.Cell (n + 2)) (hw : FillsVerticalPair hΘ hA χ ι Φ X S w) :
    IsFiller hΘ Φ X S (fillerThrough hΘ hA χ ι Φ X S w) := by
  -- Step 1: the side `b`. By (v) and `Ψ = λ ∘ Γ`, `λ(w) : Ψ(ξ) ⇒ Ψ(θ(φ_X))`, so `b : A ⇒ P`
  -- (`lem:conjugate-faces-above`).
  have hs : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
      ((fold (AraCoherator.extensionOps χ ι) S).app _ w)
        = (verticalHomotopy hΘ hA χ ι S).app _ (canonicalConj hΘ Φ S (E.output X)) :=
    Eq.trans (Presheaf.map_src (fold (AraCoherator.extensionOps χ ι) S) w).symm
      (congrArg ((fold (AraCoherator.extensionOps χ ι) S).app _) hw.1)
  have ht : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
      ((fold (AraCoherator.extensionOps χ ι) S).app _ w)
        = (verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X)) :=
    Eq.trans (Presheaf.map_tgt (fold (AraCoherator.extensionOps χ ι) S) w).symm
      (congrArg ((fold (AraCoherator.extensionOps χ ι) S).app _) hw.2)
  have hb₁ : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
      (throughConj hΘ hA χ ι Φ X S (Nat.le_succ (n + 1)) ((fold (AraCoherator.extensionOps χ ι) S).app _ w))
        = throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1)) ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
          ((fold (AraCoherator.extensionOps χ ι) S).app _ w)) :=
    cellFace_conjugateUpTo_above _ _ _ _ _ (Nat.le_refl (n + 1)) (Nat.lt_succ_self (n + 1)) Globe.Face.sigma _ _
  have hb₂ : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
      (throughConj hΘ hA χ ι Φ X S (Nat.le_succ (n + 1)) ((fold (AraCoherator.extensionOps χ ι) S).app _ w))
        = throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1)) ((relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
          ((fold (AraCoherator.extensionOps χ ι) S).app _ w)) :=
    cellFace_conjugateUpTo_above _ _ _ _ _ (Nat.le_refl (n + 1)) (Nat.lt_succ_self (n + 1)) Globe.Face.tau _ _
  -- Step 2: the sides `a : A ⇒ ξ` and `c : P ⇒ θ(φ_X)`.
  have ha := fillerThrough_bottom_src_tgt hΘ hA χ ι Φ X S hΦ hdef hc hξ
  have hcc := fillerThrough_outer_src_tgt hΘ hA χ ι Φ X S hΦ hdef hB
  -- Step 3: by `lem:square` (a) the fourth side runs from `t(a) = ξ` to `t(c) = θ(φ_X)`; clause (i) of
  -- `def:filler-relative` is hypothesis (ii).
  have hsq := fourthSide_some_src_tgt (AraCoherator.extensionOps χ ι) _
    (Eq.trans hb₁ (Eq.trans (congrArg (throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1))) hs) ha.1.symm))
    (Eq.trans hb₂ (Eq.trans (congrArg (throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1))) ht) hcc.1.symm))
  exact ⟨hc, Eq.trans hsq.1 ha.2, Eq.trans hsq.2 hcc.2⟩

end HomotopyHypothesis.Globular.FillerSet
