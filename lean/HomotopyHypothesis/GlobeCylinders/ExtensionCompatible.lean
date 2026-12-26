import HomotopyHypothesis.GlobeCylinders.Extension

/-!
# Compatibility of the cylinder data of a globe

This file proves `lem:globe-extension-datum` (section "Homotopy extension and gluing",
`sec:globecylinders-extension`). Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses,
`p, t : D^n → Y`, `K : Cyl(∂D^n, ∅) → Y` and `m` an `(n+1)`-cell of `Y`. (a) At the image `b_n(z_a)`
of an attached cell `z_a` of `∂D^n`, the datum `Ξ̄_{p,t}(K, m)` has the value of `K` at `z_a`
(`value_extensionDatum_bdryIncl`). (b) If (i) `K ∘ β = p ∘ b_n` and `K ∘ θ = t ∘ b_n`, and (ii) `m` runs
from `(p(γ_n))^K` to `t(γ_n)`, then `Ξ̄_{p,t}(K, m)` is compatible (`isCompatible_extensionDatum`): at
the proper faces of `γ_n` by `lem:values-pair-morphism` (b) along `b_n` from the compatible datum
`K_* d` of `Cyl(∂D^n, ∅)` (`isCompatibleAtFaces_extensionDatum_face`), and at `γ_n` by (ii), the
conjugate of `p(γ_n)` by the values at the proper faces being `(p(γ_n))^K`
(`isCompatibleAtFaces_extensionDatum_top`).

The notation is that of Extension.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Compatibility of the cylinder data of a globe**, the values on the boundary (blueprint
`lem:globe-extension-datum` (a)). Under the hypotheses of `extensionDatum`, for every attached cell
`z_a` of `∂D^n`, the value of `Ξ̄_{p,t}(K, m)` at `b_n(z_a)` is defined if and only if the value of `K`
at `z_a` is, and then the two are equal; in Lean one equation between optional cells. The attached
cell is `c^k_{ε,n}` for the position `(k, ε)` of `a`. -/
theorem value_extensionDatum_bdryIncl (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (a : (bdryComplex E.ext n).pres.Idx) :
    value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)
        (((boundaryInclusionFamily E.ext).map n).app _ ((bdryComplex E.ext n).pres.cellOf a).2)
      = value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) ((bdryComplex E.ext n).pres.cellOf a).2 := by
  have key : ∀ s : Σ k : Nat, (bdryModel E.ext n).val.Cell k,
      s = ⟨(bdryComplexLabel E.ext n a).1.val, bdryGlobCell E.ext n _
        (bdryComplexLabel E.ext n a).1.isLt (bdryComplexLabel E.ext n a).2⟩ →
      value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)
          (((boundaryInclusionFamily E.ext).map n).app _ s.2)
        = value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) s.2 := by
    intro s hs
    subst hs
    exact value_extensionDatum_bdry hΘ Φ hΦ htot p t K m _ _ _
  exact key _ (bdryComplex_cellOf n a)

/-- **Compatibility of the cylinder data of a globe**, at the proper faces of `γ_n` (a step of the
proof of `lem:globe-extension-datum` (b); no node of its own). Under the hypotheses of
`extensionDatum`, if `K ∘ β = p ∘ b_n` and `K ∘ θ = t ∘ b_n`, then `Ξ̄_{p,t}(K, m)` is compatible at
`ε_{k,n}^* γ_n = b_n(c^k_{ε,n})` and its faces: `b_n` is a morphism of pairs, the datum has the bottom
`p` and the top `t`, and at `b_n(z_a)` the value of `K` at `z_a` (part (a)); the datum `K_* d` is
compatible (`cor:compatible-image`), and `lem:values-pair-morphism` (b) applies. -/
theorem isCompatibleAtFaces_extensionDatum_face (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp t ((boundaryInclusionFamily E.ext).map n))
    (k : Nat) (hk : k < n) (ε : Globe.Face) :
    IsCompatibleAtFaces hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)
      (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) := by
  refine Exists.elim (exists_bdryComplex_cellOf (D := E.ext) n k hk ε) (fun c hc => ?_)
  have hcomp := isCompatibleAtFaces_of_sigma_eq hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K)
    hc.symm (isCompatible_map hΘ Φ _ K (bdryCyl hΘ Φ hΦ htot n).compatible c (fun h => h))
  have hmor := (isCompatibleAtFaces_pairMorphism_iff hΘ Φ (P := (bdryComplex E.ext n).emptyPair)
    (P' := (tableRepComplex E.ext (Table.point n)).emptyPair) ((boundaryInclusionFamily E.ext).map n)
    (RelComplex.mem_emptyPair_iff (Z := bdryComplex E.ext n)
      (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
    ((bdryCyl hΘ Φ hΦ htot n).datum.map K) (extensionDatum hΘ Φ hΦ htot p t K m) hb.symm ht.symm
    (fun a ha => Eq.trans (value_extensionDatum_bdryIncl hΘ Φ hΦ htot p t K m a)
      (value_cellOf hΘ Φ _ a ha)) (bdryGlobCell E.ext n k hk ε)).mp hcomp
  exact Eq.subst (motive := fun y => IsCompatibleAtFaces hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) y)
    (bdryIncl_bdryGlobCell n k hk ε) hmor

/-- **Compatibility of the cylinder data of a globe**, at the generic cell (a step of the proof of
`lem:globe-extension-datum` (b); no node of its own). Under the hypotheses of
`isCompatibleAtFaces_extensionDatum_face`, if moreover `m` runs from `(p(γ_n))^K` to `t(γ_n)`, then
`Ξ̄_{p,t}(K, m)` is compatible at `γ_n` and its faces: its value at `γ_n` is `m`, and the conjugate of
`p(γ_n)` by the values at the proper faces, the cells `λ_K(v)`, is `(p(γ_n))^K`
(`lem:conjugate-congr`). -/
theorem isCompatibleAtFaces_extensionDatum_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp t ((boundaryInclusionFamily E.ext).map n))
    (hms : Y.val.src m = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n)))
    (hmt : Y.val.tgt m = t.app _ (globeCell E.ext n)) :
    IsCompatibleAtFaces hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) (globeCell E.ext n) := by
  have hval := value_extensionDatum_globeCell hΘ Φ hΦ htot p t K m
  refine ⟨fun hn => ⟨_, hval, ?_⟩, fun i hi ε hy =>
    (isCompatibleAtFaces_extensionDatum_face hΘ Φ hΦ htot p t K m hb ht i hi ε).1 hy⟩
  refine (Model.isCompatibleAt_def O _ _ _ _ _ _ _).mpr ⟨?_, ?_⟩
  · refine Eq.trans (congrArg (fun o => Y.val.src (Option.getD o _)) hval) (Eq.trans hms ?_)
    exact conjugateUpTo_congr (O := O) (A := globeSub E.ext n) Y (Nat.le_refl n) (globeCell E.ext n)
      (p.app _ (globeCell E.ext n))
      (h := bdryConjFamily hΘ Φ hΦ htot K)
      (h' := fun _ _ v _ => (value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) v).getD
        (O.identity Y (p.app _ v)))
      (fun k hk ε _ => (congrArg (fun o => Option.getD o _)
        (value_extensionDatum_face hΘ Φ hΦ htot p t K m k hk ε)).symm) n (Nat.le_refl n)
  · exact Eq.trans (congrArg (fun o => Y.val.tgt (Option.getD o _)) hval) hmt

/-- **Compatibility of the cylinder data of a globe** (blueprint `lem:globe-extension-datum` (b)).
Under the hypotheses of `extensionDatum`, suppose that (i) `K ∘ β = p ∘ b_n` and `K ∘ θ = t ∘ b_n` for
the bottom `β` and the top `θ` of `Cyl(∂D^n, ∅)`, and (ii) `m` runs from `(p(γ_n))^K` to `t(γ_n)`. Then
`Ξ̄_{p,t}(K, m)` is compatible relative to `Φ`: the attached cells of `D^n` are `γ_n` and its proper
faces (`lem:globe-complex-cells`). -/
theorem isCompatible_extensionDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp t ((boundaryInclusionFamily E.ext).map n))
    (hms : Y.val.src m = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n)))
    (hmt : Y.val.tgt m = t.app _ (globeCell E.ext n)) :
    IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) := by
  intro a _
  cases globeComplex_cellOf n a with
  | inl h =>
    exact isCompatibleAtFaces_of_sigma_eq hΘ Φ _ h
      (isCompatibleAtFaces_extensionDatum_top hΘ Φ hΦ htot p t K m hb ht hms hmt)
  | inr h =>
    exact Exists.elim h (fun k hk => Exists.elim hk (fun hk' hε => Exists.elim hε
      (fun ε he => isCompatibleAtFaces_of_sigma_eq hΘ Φ _ he
        (isCompatibleAtFaces_extensionDatum_face hΘ Φ hΦ htot p t K m hb ht k hk' ε))))

end HomotopyHypothesis.GlobeCylinders
