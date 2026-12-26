import HomotopyHypothesis.GlobeCylinders.ExtensionEquations

/-!
# Gluing two cylinders of a globe along the boundary: the datum

This file prepares the proof of `lem:sphere-cylinder-pushout` (section "Homotopy extension and
gluing", `sec:globecylinders-extension`). Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses,
`n ≥ 0`, `Z` a model and `G^σ, G^τ : Cyl(D^n, ∅) → Z` with `G^σ ∘ (b_n)_♯ = G^τ ∘ (b_n)_♯`. The *glued
datum* (`glueDatum`) is the cylinder datum for `(∂D^{n+1}, ∅)` in `Z` with given bottom `f₀` and top
`f₁` and, at the attached cell `c^k_{ε,n+1}`, the component the value of `G^σ` at the face
`ε_{k,n}^* γ_n` if `k < n` and the value of `G^ε` at `γ_n` if `k = n` (`glueComp`). The attached cells of
`∂D^{n+1}` are the images of the attached cells of `D^n` under the two hemispheres
(`lem:hemisphere-cells`), and at `h^ε(w)` the glued datum has the value of `G^ε` at `w`
(`value_glueDatum_bdryHemi`): at a proper face `w` of `γ_n` the values of `G^σ` and `G^τ` agree, since
the canonical cell there is the image under `(b_n)_♯` of a canonical cell of `Cyl(∂D^n, ∅)`
(`value_map_cellFace_agree`).

None of these declarations has a blueprint node of its own; they are steps of the proof of
`lem:sphere-cylinder-pushout`. The notation is that of Extension.lean; `bdryHemi E n ε` is the
hemisphere `h^ε_n : D^n → ∂D^{n+1}` (`def:hemispheres-by-label`), and `bdryCellLabel` reads the label
`ε` of a cell `c^k_{ε,n}` (ExtensionLabels.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-- The morphism with label `ε` of a pair `(g^σ, g^τ)`: `g^σ` for `σ` and `g^τ` for `τ`. No node of its
own. -/
def byLabel {D : GlobularExtension} {X Y : Mod D} (gσ gτ : (modelCat D).Hom X Y) :
    Globe.Face → (modelCat D).Hom X Y
  | Globe.Face.sigma => gσ
  | Globe.Face.tau => gτ

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The component of the glued datum at a `k`-cell `z` of `∂D^{n+1}`: for `k = n`, the value of
`G^ε` at `γ_n`, with `ε` the label of `z`; for `k < n`, the value of `G^σ` at the face of `γ_n` with
the label of `z` in dimension `k`; identity cells where nothing is defined. No node of its own. -/
noncomputable def glueComp (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (f₀ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z) (k : Nat)
    (z : (bdryModel E.ext (n + 1)).val.Cell k) : Z.val.Cell (k + 1) :=
  if hkn : k = n then
    Eq.mpr (congrArg (fun j => Z.val.Cell (j + 1)) hkn)
      ((value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ (bdryCellLabel (n + 1) k z)))
        (globeCell E.ext n)).getD
          (O.identity Z (Gσ.app _ ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)))))
  else if hk : k < n then
    (value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map Gσ)
      (cellFace (globeModel E.ext n).val hk (bdryCellLabel (n + 1) k z) (globeCell E.ext n))).getD
        (O.identity Z (f₀.app _ z))
  else O.identity Z (f₀.app _ z)

/-- The glued datum: the cylinder datum for `(∂D^{n+1}, ∅)` in `Z` with bottom `f₀`, top `f₁` and the
components of `glueComp`. No node of its own. -/
noncomputable def glueDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (f₀ f₁ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z) :
    PairCylDatum (bdryComplex E.ext (n + 1)).emptyPair Z where
  bot := f₀
  top := f₁
  comp a _ := glueComp hΘ Φ hΦ htot Gσ Gτ f₀ _ ((bdryComplex E.ext (n + 1)).pres.cellOf a).2
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree _ ha := False.elim ha

/-- The value of the glued datum at an attached cell `c^k_{ε,n+1}` is its component. No node of its
own. -/
theorem value_glueDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (f₀ f₁ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z) (k : Nat) (hk : k < n + 1)
    (ε : Globe.Face) :
    value hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) (bdryGlobCell E.ext (n + 1) k hk ε)
      = some (glueComp hΘ Φ hΦ htot Gσ Gτ f₀ k (bdryGlobCell E.ext (n + 1) k hk ε)) := by
  refine Exists.elim (exists_bdryComplex_cellOf (D := E.ext) (n + 1) k hk ε) (fun c hc => ?_)
  have key : ∀ s : Σ k : Nat, (bdryModel E.ext (n + 1)).val.Cell k,
      s = (bdryComplex E.ext (n + 1)).pres.cellOf c →
      value hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) s.2
        = some (glueComp hΘ Φ hΦ htot Gσ Gτ f₀ s.1 s.2) := by
    intro s hs
    subst hs
    exact value_cellOf hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) c (fun h => h)
  exact key _ hc.symm

/-- If `G^σ ∘ (b_n)_♯ = G^τ ∘ (b_n)_♯`, then `G^σ` and `G^τ` have the same value at every proper face
`ε_{k,n}^* γ_n = b_n(c^k_{ε,n})` of `γ_n`: the canonical cell of `Cyl(D^n, ∅)` there is the image under
`(b_n)_♯` of the canonical cell of `Cyl(∂D^n, ∅)` at `c^k_{ε,n}` (`lem:complex-cylinder-maps` (b)), and
the value of `G` is its image (`lem:pair-cylinder-homotopy-values`). No node of its own. -/
theorem value_map_cellFace_agree (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (hG : (modelCat E.ext).comp Gσ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
      = (modelCat E.ext).comp Gτ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)))
    (k : Nat) (hk : k < n) (ε : Globe.Face) :
    value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map Gσ)
        (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
      = value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map Gτ)
        (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) := by
  refine Exists.elim (exists_value_bdryGlobCell hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum k hk ε)
    (fun y hy => ?_)
  have hv := value_complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
    (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n) hy
  rw [bdryIncl_bdryGlobCell n k hk ε] at hv
  exact Eq.trans (value_map hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum Gσ hv)
    (Eq.trans (congrArg some (PresheafHom.congr_app hG _ y))
      (value_map hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum Gτ hv).symm)

/-- At the image `h^ε(w)` of an attached cell `w` of `D^n` under a hemisphere, the glued datum has the
value of `G^ε` at `w`, if `G^σ ∘ (b_n)_♯ = G^τ ∘ (b_n)_♯`. At `w = γ_n` the image is `c^n_{ε,n+1}`, with
the component the value of `G^ε` at `γ_n`; at `w = ε'_{k,n}^* γ_n` it is `c^k_{ε',n+1}`, with the value
of `G^σ` at `w`, which is that of `G^τ` (`value_map_cellFace_agree`). No node of its own. -/
theorem value_glueDatum_bdryHemi (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (hG : (modelCat E.ext).comp Gσ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
      = (modelCat E.ext).comp Gτ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)))
    (f₀ f₁ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z) (ε : Globe.Face)
    (a : (tableRepComplex E.ext (Table.point n)).pres.Idx) :
    value hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁)
        ((bdryHemi E.ext n ε).app _ ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2)
      = value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ ε))
        ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2 := by
  have key : ∀ s : Σ k : Nat, (globeModel E.ext n).val.Cell k,
      (s = ⟨n, globeCell E.ext n⟩ ∨ ∃ (k : Nat) (hk : k < n) (ε' : Globe.Face),
        s = ⟨k, cellFace (globeModel E.ext n).val hk ε' (globeCell E.ext n)⟩) →
      value hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) ((bdryHemi E.ext n ε).app _ s.2)
        = value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ ε)) s.2 := by
    intro s hs
    cases hs with
    | inl he =>
      subst he
      refine Exists.elim ((globeComplex_attached (E := E.ext) n).1) (fun c hc => ?_)
      refine Exists.elim (exists_value_of_cellOf hΘ Φ
        ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ ε)) c (fun h => h) hc) (fun y hy => ?_)
      rw [bdryHemi_globeCell n ε, value_glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁ n _ ε, hy]
      refine congrArg some (Eq.trans (dite_eq_left_of_eq_true (eq_true rfl)) ?_)
      show (value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ
        (bdryCellLabel (n + 1) n (bdryGlobCell E.ext (n + 1) n (Nat.lt_succ_self n) ε))))
          (globeCell E.ext n)).getD _ = y
      rw [bdryCellLabel_bdryGlobCell hΘ (Nat.lt_succ_self n) ε, hy]
      rfl
    | inr he =>
      refine Exists.elim he (fun k hk => Exists.elim hk (fun hk' hε => Exists.elim hε
        (fun ε' hs' => ?_)))
      subst hs'
      refine Exists.elim ((globeComplex_attached (E := E.ext) n).2 k hk' ε') (fun c hc => ?_)
      refine Exists.elim (exists_value_of_cellOf hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map Gσ) c
        (fun h => h) hc) (fun y hy => ?_)
      have hag : value hΘ Φ ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ ε))
          (cellFace (globeModel E.ext n).val hk' ε' (globeCell E.ext n)) = some y := by
        cases ε with
        | sigma => exact hy
        | tau => exact Eq.trans (value_map_cellFace_agree hΘ Φ hΦ htot Gσ Gτ hG k hk' ε').symm hy
      rw [bdryHemi_cellFace n k hk' ε ε', value_glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁ k _ ε', hag]
      refine congrArg some (Eq.trans (dite_eq_right_of_eq_false (eq_false (Nat.ne_of_lt hk'))) ?_)
      refine Eq.trans (dite_eq_left_of_eq_true (eq_true hk')) ?_
      rw [bdryCellLabel_bdryGlobCell hΘ _ ε', hy]
      rfl
  exact key _ (globeComplex_cellOf n a)

end HomotopyHypothesis.GlobeCylinders
