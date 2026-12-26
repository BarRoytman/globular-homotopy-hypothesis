import HomotopyHypothesis.GlobeCylinders.ExtensionMorphisms

/-!
# Homotopy extension for the cylinders of the globes

This file completes the subsection "Homotopy extension" of the section "Homotopy extension and gluing"
(`sec:globecylinders-extension`). Under the standing hypotheses, for `p : D^n → Y` and
`K : Cyl(∂D^n, ∅) → Y` with `K ∘ β = p ∘ b_n`, let `y = (p(γ_n))^K`. The *extension*
`Ξ_{p,K} : Cyl(D^n, ∅) → Y` is the lift of the extension datum `Ξ̄_{p, g_y}(K, 1_y)` (`globeExtension`,
blueprint `def:globe-extension`), which is compatible by `lem:globe-extension-datum` (b): its
hypothesis (i) on the top is `lem:boundary-conjugate` (a), and (ii) holds because `1_y` runs from `y`
to `y`. It satisfies `Ξ_{p,K} ∘ β = p`, `Ξ_{p,K} ∘ θ = g_y` and `Ξ_{p,K} ∘ (b_n)_♯ = K`
(`globeExtension_comp_bot`, `globeExtension_comp_top`, `globeExtension_comp_bdry`,
`lem:globe-homotopy-extension`), the instance of `lem:globe-datum-of-homotopy`.

The notation is that of Extension.lean and ExtensionMorphisms.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The extension datum `Ξ̄_{p, g_y}(K, 1_y)` is compatible (`lem:globe-extension-datum` (b)): the top
`g_y` of `y = (p(γ_n))^K` agrees with `K ∘ θ` on `∂D^n` (`lem:boundary-conjugate` (a)), and `1_y` runs
from `y` to `y = g_y(γ_n)` (`lem:ops-identity-faces`). The proof in `def:globe-extension`; no node of
its own. -/
theorem isCompatible_globeExtensionDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n)) :
    IsCompatible hΘ Φ (globeExtensionDatum hΘ Φ hΦ htot p K) :=
  isCompatible_extensionDatum hΘ Φ hΦ htot _ _ _ _ hK
    (bdryConj_bdry hΘ Φ hΦ htot K _ (comp_bot_homOfCell K _ p hK)).symm
    (O.identity_src_tgt Y _).1
    (Eq.trans (O.identity_src_tgt Y _).2 (homOfCell_globeCell _).symm)

/-- **The homotopy extension** (blueprint `def:globe-extension`). Let `Θ` be a globular completion,
`E` a presented extension over `Θ` with composition operations `O` on its globular extension, `Φ` a
consistent filler set on `E` defined at every marked generator, `n ≥ 0`, `Y` a model, `p : D^n → Y`
and `K : Cyl(∂D^n, ∅) → Y` with `K ∘ β = p ∘ b_n` for the bottom `β` of `Cyl(∂D^n, ∅)`. With
`y = (p(γ_n))^K`, the extension `Ξ_{p,K} : Cyl(D^n, ∅) → Y` is the lift of the extension datum
`Ξ̄_{p, g_y}(K, 1_y)`, which is compatible (`isCompatible_globeExtensionDatum`). -/
noncomputable def globeExtension (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y :=
  (globeCyl hΘ Φ hΦ htot n).lift (globeExtensionDatum hΘ Φ hΦ htot p K)
    (isCompatible_globeExtensionDatum hΘ Φ hΦ htot p K hK)

/-- **Homotopy extension**, the bottom (blueprint `lem:globe-homotopy-extension`). Under the
hypotheses of `globeExtension`, `Ξ_{p,K} ∘ β = p` for the bottom `β` of `Cyl(D^n, ∅)`
(`lem:globe-datum-of-homotopy`). -/
theorem globeExtension_comp_bot (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp (globeExtension hΘ Φ hΦ htot p K hK) (globeCyl hΘ Φ hΦ htot n).datum.bot
      = p :=
  (extensionLift_comp_bot_top hΘ Φ hΦ htot _ _ _ _ _).1

/-- **Homotopy extension**, the top (blueprint `lem:globe-homotopy-extension`). Under the hypotheses
of `globeExtension`, `Ξ_{p,K} ∘ θ = g_y` for the top `θ` of `Cyl(D^n, ∅)`, where `y = (p(γ_n))^K` is
the conjugate of `p(γ_n)` by `K` (`lem:globe-datum-of-homotopy`). -/
theorem globeExtension_comp_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp (globeExtension hΘ Φ hΦ htot p K hK) (globeCyl hΘ Φ hΦ htot n).datum.top
      = homOfCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n))) :=
  (extensionLift_comp_bot_top hΘ Φ hΦ htot _ _ _ _ _).2

/-- **Homotopy extension**, the boundary (blueprint `lem:globe-homotopy-extension`). Under the
hypotheses of `globeExtension`, `Ξ_{p,K} ∘ K_C = K`, where `K_C = (b_n)_♯ : Cyl(∂D^n, ∅) → Cyl(D^n, ∅)`
is the map of cylinders along the boundary inclusion (`lem:globe-datum-of-homotopy`). -/
theorem globeExtension_comp_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp (globeExtension hΘ Φ hΦ htot p K hK) (bdryCylIncl hΘ Φ hΦ htot n) = K :=
  extensionLift_comp_bdry hΘ Φ hΦ htot _ _ _ _ hK
    (bdryConj_bdry hΘ Φ hΦ htot K _ (comp_bot_homOfCell K _ p hK)).symm _

end HomotopyHypothesis.GlobeCylinders
