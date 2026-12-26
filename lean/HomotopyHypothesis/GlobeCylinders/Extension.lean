import HomotopyHypothesis.GlobeCylinders.BoundaryConjugateFaces

/-!
# Cylinder data of a globe over a boundary homotopy

This file formalizes `def:globe-extension-datum` (subsection "Cylinder data of a globe" of the section
"Homotopy extension and gluing", `sec:globecylinders-extension`). Let `Θ` be a globular completion,
`E` a presented extension over `Θ` with composition operations `O` on its globular extension, `Φ` a
consistent filler set on `E` defined at every marked generator, `n ≥ 0`, `Y` a model,
`p, t : D^n → Y`, `K : Cyl(∂D^n, ∅) → Y` and `m` an `(n+1)`-cell of `Y`. The datum
`Ξ̄_{p,t}(K, m)` is the cylinder datum for `(D^n, ∅)` in `Y` with bottom `p`, top `t`, component
`λ_K(z)` at a proper face `z` of `γ_n` and `m` at `γ_n` (`extensionComp`, `extensionDatum`). The
extension datum of `def:globe-extension-datum` (2) is the case `t = g_y`, `m = 1_y` for the conjugate
`y = (p(γ_n))^K` (`globeExtensionDatum`); the homotopy extension of `def:globe-extension`
(ExtensionEquations.lean) is its lift.

The file also computes the values of the datum at the attached cells (`lem:pair-values-unfold` (b))
and the image of a component under a morphism of models, which the later files use.

## Background

`extendFamily O W A f₀ h` is the extension of a family `h` below a bound by identity cells
(`def:family-extension`), here of `λ_K` (`bdryConjFamily`, `def:boundary-conjugate`) for the bottom
`p`. The other notation is that of BoundaryConjugate.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### The datum -/

/-- **Cylinder data of a globe over a boundary homotopy** (blueprint `def:globe-extension-datum`
(1)), the components. Under the standing hypotheses, for `p : D^n → Y`, `K : Cyl(∂D^n, ∅) → Y` and an
`(n+1)`-cell `m` of `Y`, the cell at a `k`-cell `z` of `D^n`: `m` if `k = n`, and otherwise the cell
of the extension of `λ_K` by identity cells for the bottom `p` (`def:family-extension`), which is
`λ_K(z)` if `k < n`. -/
noncomputable def extensionComp (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (k : Nat) (z : (globeModel E.ext n).val.Cell k) : Y.val.Cell (k + 1) :=
  if h : k = n then h ▸ m
  else extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n) (fun _ z => p.app _ z)
    (bdryConjFamily hΘ Φ hΦ htot K) k z ((tableRepComplex E.ext (Table.point n)).not_mem_emptyPair z)

/-- **Cylinder data of a globe over a boundary homotopy** (blueprint `def:globe-extension-datum`
(1)). Under the standing hypotheses, for `p, t : D^n → Y`, `K : Cyl(∂D^n, ∅) → Y` and an `(n+1)`-cell
`m` of `Y`, the cylinder datum `Ξ̄_{p,t}(K, m) = (p, t, x)` for `(D^n, ∅)` in `Y` whose component at an
index with attached cell `z_a` is `extensionComp p K m _ z_a`: `λ_K(z_a)` at a proper face of `γ_n`
and `m` at `γ_n` (`lem:globe-complex-cells`). -/
noncomputable def extensionDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1)) :
    PairCylDatum (tableRepComplex E.ext (Table.point n)).emptyPair Y where
  bot := p
  top := t
  comp a _ := extensionComp hΘ Φ hΦ htot p K m _ ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree _ ha := False.elim ha

/-- **Cylinder data of a globe over a boundary homotopy** (blueprint `def:globe-extension-datum`
(2)), the extension datum. Under the hypotheses of `extensionDatum`, for `p : D^n → Y` and `K :
Cyl(∂D^n, ∅) → Y`, with `y = (p(γ_n))^K`, the extension datum `Ξ̄_{p,K} = Ξ̄_{p, g_y}(K, 1_y)`: its
top names the conjugate `y` and its middle cell is the identity cell of `y`. -/
noncomputable def globeExtensionDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) :
    PairCylDatum (tableRepComplex E.ext (Table.point n)).emptyPair Y :=
  extensionDatum hΘ Φ hΦ htot p
    (homOfCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n)))) K
    (O.identity Y (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n))))

/-! ### The components -/

/-- The component at a cell of dimension `n` is `m`. No node of its own. -/
theorem extensionComp_self (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (z : (globeModel E.ext n).val.Cell n) : extensionComp hΘ Φ hΦ htot p K m n z = m :=
  dite_eq_left_of_eq_true (eq_true rfl)

/-- The component at a cell of dimension `k < n` is `λ_K` there. No node of its own. -/
theorem extensionComp_lt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1)) {k : Nat}
    (hk : k < n) (z : (globeModel E.ext n).val.Cell k) :
    extensionComp hΘ Φ hΦ htot p K m k z = bdryConjFamily hΘ Φ hΦ htot K k hk z
      ((tableRepComplex E.ext (Table.point n)).not_mem_emptyPair z) :=
  Eq.trans (dite_eq_right_of_eq_false (eq_false (Nat.ne_of_lt hk)))
    (extendFamily_of_lt O _ _ _ _ hk _ _)

/-- A morphism of models `g : Y → Y'` carries the component of `Ξ̄_{p,t}(K, m)` at a cell `z` to the
component of `Ξ̄_{g ∘ p, g ∘ t}(g ∘ K, g(m))` there: `λ_{g ∘ K}(z) = g(λ_K(z))` by definition, and
`g(1_{p(z)}) = 1_{g(p(z))}` (`lem:ops-identity-faces`). No node of its own. -/
theorem map_extensionComp (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y Y' : Mod E.ext}
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (g : (modelCat E.ext).Hom Y Y') (k : Nat) (z : (globeModel E.ext n).val.Cell k) :
    g.app _ (extensionComp hΘ Φ hΦ htot p K m k z)
      = extensionComp hΘ Φ hΦ htot ((modelCat E.ext).comp g p) ((modelCat E.ext).comp g K)
          (g.app _ m) k z := by
  cases Nat.lt_or_ge k n with
  | inl hk =>
    rw [extensionComp_lt hΘ Φ hΦ htot p K m hk z,
      extensionComp_lt hΘ Φ hΦ htot ((modelCat E.ext).comp g p) ((modelCat E.ext).comp g K)
        (g.app _ m) hk z]
    rfl
  | inr hk =>
    cases Nat.lt_or_eq_of_le hk with
    | inl hlt =>
      have hne : k ≠ n := Nat.ne_of_gt hlt
      have hnk : ¬ k < n := Nat.not_lt_of_ge hk
      refine Eq.trans (congrArg (g.app _) (Eq.trans (dite_eq_right_of_eq_false (eq_false hne))
        (dite_eq_right_of_eq_false (eq_false hnk)))) ?_
      refine Eq.trans (O.identity_map g _) ?_
      exact (Eq.trans (dite_eq_right_of_eq_false (eq_false hne))
        (dite_eq_right_of_eq_false (eq_false hnk))).symm
    | inr heq =>
      subst heq
      exact Eq.trans (congrArg (g.app _) (extensionComp_self hΘ Φ hΦ htot p K m z))
        (extensionComp_self hΘ Φ hΦ htot _ _ _ z).symm

/-! ### Values -/

/-- The value of `Ξ̄_{p,t}(K, m)` at an attached cell `x = z_c` is its component
(`lem:pair-values-unfold` (b)). No node of its own. -/
theorem value_extensionDatum_of_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (c : (tableRepComplex E.ext (Table.point n)).pres.Idx) {k : Nat}
    {x : (globeModel E.ext n).val.Cell k}
    (hc : (tableRepComplex E.ext (Table.point n)).pres.cellOf c = ⟨k, x⟩) :
    value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) x
      = some (extensionComp hΘ Φ hΦ htot p K m k x) := by
  have key : ∀ s : Σ k : Nat, (globeModel E.ext n).val.Cell k,
      s = (tableRepComplex E.ext (Table.point n)).pres.cellOf c →
      value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) s.2
        = some (extensionComp hΘ Φ hΦ htot p K m s.1 s.2) := by
    intro s hs
    subst hs
    exact value_cellOf hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) c (fun h => h)
  exact key ⟨k, x⟩ hc.symm

/-- The value of `Ξ̄_{p,t}(K, m)` at `γ_n` is `m`. No node of its own. -/
theorem value_extensionDatum_globeCell (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1)) :
    value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m) (globeCell E.ext n) = some m :=
  Exists.elim (globeComplex_attached (E := E.ext) n).1 (fun c hc =>
    Eq.trans (value_extensionDatum_of_cellOf hΘ Φ hΦ htot p t K m c hc)
      (congrArg some (extensionComp_self hΘ Φ hΦ htot p K m _)))

/-- The values of `Ξ̄_{p,t}(K, m)` at the proper faces of `γ_n` are the cells `λ_K(v)`. No node of its
own. -/
theorem value_extensionDatum_face (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (k : Nat) (hk : k < n) (ε : Globe.Face) :
    value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)
        (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
      = some (bdryConjFamily hΘ Φ hΦ htot K k hk
          (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
          ((tableRepComplex E.ext (Table.point n)).not_mem_emptyPair _)) :=
  Exists.elim ((globeComplex_attached (E := E.ext) n).2 k hk ε) (fun c hc =>
    Eq.trans (value_extensionDatum_of_cellOf hΘ Φ hΦ htot p t K m c hc)
      (congrArg some (extensionComp_lt hΘ Φ hΦ htot p K m hk _)))

/-- At the image `b_n(c^k_{ε,n}) = ε_{k,n}^* γ_n` of an attached cell of `∂D^n`, the value of
`Ξ̄_{p,t}(K, m)` is the value of `K` at `c^k_{ε,n}`. No node of its own. -/
theorem value_extensionDatum_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (k : Nat) (hk : k < n) (ε : Globe.Face) :
    value hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)
        (((boundaryInclusionFamily E.ext).map n).app _ (bdryGlobCell E.ext n k hk ε))
      = value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) (bdryGlobCell E.ext n k hk ε) := by
  rw [bdryIncl_bdryGlobCell n k hk ε]
  exact Eq.trans (value_extensionDatum_face hΘ Φ hΦ htot p t K m k hk ε)
    (bdryConjFamily_value hΘ Φ hΦ htot K hk ε _)

end HomotopyHypothesis.GlobeCylinders
