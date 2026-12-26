import HomotopyHypothesis.GlobeCylinders.ExtensionLabels

/-!
# Conjugation by a boundary homotopy

This file formalizes the subsection "Conjugation by a boundary homotopy" of the section "Homotopy
extension and gluing" (`sec:globecylinders-extension`). Let `Θ` be a globular completion, `E` a
presented extension over `Θ` with composition operations `O` on its globular extension, `Φ` a
consistent filler set on `E` defined at every marked generator, `n ≥ 0`, `Y` a model and
`K : Cyl(∂D^n, ∅) → Y` a boundary homotopy. The family `λ_K` assigns to a cell `v` of `D^n` of
dimension `k < n` the image under `K` of the canonical cell of `Cyl(∂D^n, ∅)` at the boundary lift
`b_n^♭(v)` (`bdryConjFamily`), and the conjugate `x^K` of a cell `x` of `Y` of dimension at least `n`
is its conjugate along the generic cell `γ_n` by `λ_K` (`bdryConj`, blueprint `def:boundary-conjugate`).
The canonical boundary homotopy `K_C = (b_n)_♯` of `Cyl(D^n, ∅)` is `bdryCylIncl`, and its generic
middle cell `ν_{γ_n}` is `globeMid` (`def:globe-cylinder-generic`).

The first part of `lem:boundary-conjugate` is proved here: if `K ∘ β = p ∘ b_n`, the family `λ_K`,
extended by identity cells, is compatible at the proper faces of `γ_n` with `p` and the graded map
`v ↦ (K ∘ θ)(b_n^♭ v)` (`isCompatibleAt_bdryConjFamily`, part (o)): the datum `K_* d` of
`Cyl(∂D^n, ∅)` is compatible at `c^k_{ε,n}` (`cor:compatible-image`), and `lem:compatible-transport`
along `b_n` carries this compatibility to `ε_{k,n}^* γ_n`. The other parts are in
BoundaryConjugateFaces.lean.

## Background

`value hΘ Φ d z` is the value of a datum `d` at a cell `z` (`def:pair-values`), an optional cell, and
`d.map K` the image `K_* d` (`def:pair-cylinder-datum`); for `d` the datum of a cylinder the value of
`K_* d` at `z` is the image under `K` of the canonical cell at `z`
(`lem:pair-cylinder-homotopy-values`, `PairCylinder.value_lift`). `Model.conjugateUpTo` is the
partial conjugate (`def:conjugate-along`), `Model.IsCompatibleAt` compatibility at a cell
(`def:compatible-at`) and `extendFamily` the extension of a family by identity cells
(`def:family-extension`); here the globular set is that of the cells of `D^n` and the sub-presheaf
that of the subcomplex of `(D^n, ∅)`, which has no cell (`globeSub`). `bdryCyl`, `globeCyl` are the
cylinders of `def:globe-cylinders`, `bdryLift` the boundary lift `b_n^♭` (`def:boundary-lift`),
`bdryGlobCell n k hk ε` the attached cell `c^k_{ε,n}` of the boundary complex, and `homOfCell x` the
morphism `g_x` naming a cell `x`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-! ### The definitions -/

/-- **Conjugation by a boundary homotopy** (blueprint `def:boundary-conjugate`), the sub-presheaf.
For a globular extension `D` and `n ≥ 0`, the sub-presheaf of the cells of `D^n` formed by the cells
of the subcomplex of the pair `(D^n, ∅)`; it has no cell (`RelComplex.not_mem_emptyPair`). -/
noncomputable abbrev globeSub (D : GlobularExtension) (n : Nat) :
    SubPresheaf (globCells (globeModel D n).val) :=
  globSub ((tableRepComplex D (Table.point n)).emptyPair.cx.pres.submodelOn
    (tableRepComplex D (Table.point n)).emptyPair.sub)

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The canonical boundary homotopy and the generic middle cell** (blueprint
`def:globe-cylinder-generic`), the canonical boundary homotopy. Let `Θ` be a globular completion,
`E` a presented extension over `Θ` with composition operations `O` on its globular extension, `Φ` a
consistent filler set on `E` defined at every marked generator, and `n ≥ 0`. The canonical boundary
homotopy `K_C = (b_n)_♯` of `Cyl(D^n, ∅)` is the map of cylinders `Cyl(∂D^n, ∅) → Cyl(D^n, ∅)` along
the boundary inclusion `b_n` (`def:complex-cylinders` (2)). -/
noncomputable def bdryCylIncl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model (globeCyl hΘ Φ hΦ htot n).cx.model :=
  complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n) (Z' := tableRepComplex E.ext (Table.point n))
    ((boundaryInclusionFamily E.ext).map n)

/-- **The canonical boundary homotopy and the generic middle cell** (blueprint
`def:globe-cylinder-generic`), the generic middle cell. Under the hypotheses of `bdryCylIncl`, the
`(n+1)`-cell `ν_{γ_n}` of `Cyl(D^n, ∅)`: its canonical cell at the generic cell `γ_n`, which is
defined since `γ_n` is an attached cell
(`lem:pair-values-unfold` (b)); the identity cell of `β(γ_n)` stands where the value would be
undefined, which does not happen. -/
noncomputable def globeMid (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) : (globeCyl hΘ Φ hΦ htot n).cx.model.val.Cell (n + 1) :=
  (value hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum (globeCell E.ext n)).getD
    (O.identity _ ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)))

/-- **Conjugation by a boundary homotopy** (blueprint `def:boundary-conjugate` (1)), the family
`λ_K`. Under the hypotheses of `bdryCylIncl`, for a model `Y` and a boundary homotopy
`K : Cyl(∂D^n, ∅) → Y`, the family of middle cells below `n` on the cells of `D^n` that assigns to a
`k`-cell `v`, `k < n`, the image under `K` of the canonical cell of `Cyl(∂D^n, ∅)` at the attached
cell `b_n^♭(v)` (defined by `lem:pair-values-unfold` (b); the identity cell stands where it would be
undefined, which does not happen). -/
noncomputable def bdryConjFamily (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) :
    MiddleCellsBelow (globCells (globeModel E.ext n).val) (globeSub E.ext n) Y n :=
  fun k hk v _ => K.app _ ((value hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum (bdryLift n k hk v)).getD
    (O.identity _ ((bdryCyl hΘ Φ hΦ htot n).datum.bot.app _ (bdryLift n k hk v))))

/-- **Conjugation by a boundary homotopy** (blueprint `def:boundary-conjugate` (2)). Under the
hypotheses of `bdryConjFamily`, for `n ≤ ℓ` and an `ℓ`-cell `x` of `Y`, the conjugate `x^K` of `x` by
`K`: the conjugate of `x` along the generic cell `γ_n` by `λ_K` below `n` (`def:conjugate-along`). -/
noncomputable def bdryConj (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n b : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (hnb : n ≤ b)
    (x : Y.val.Cell b) : Y.val.Cell b :=
  Model.conjugateUpTo O (globCells (globeModel E.ext n).val) (globeSub E.ext n) Y hnb
    (globeCell E.ext n) x (bdryConjFamily hΘ Φ hΦ htot K) n (Nat.le_refl n)

/-! ### Values at the attached cells -/

/-- A datum for a pair has a value at every attached cell `x = z_c` with `c` outside the closed set,
its component (`lem:pair-values-unfold` (b)). No node of its own. -/
theorem exists_value_of_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (c : P.cx.pres.Idx)
    (hsub : ¬ P.sub c) {k : Nat} {x : P.cx.model.val.Cell k} (hc : P.cx.pres.cellOf c = ⟨k, x⟩) :
    ∃ y, value hΘ Φ d x = some y := by
  have key : ∀ s : Σ k : Nat, P.cx.model.val.Cell k,
      s = P.cx.pres.cellOf c → ∃ y, value hΘ Φ d s.2 = some y := by
    intro s hs
    subst hs
    exact ⟨_, value_cellOf hΘ Φ d c hsub⟩
  exact key ⟨k, x⟩ hc.symm

/-- Every datum for `(∂D^n, ∅)` has a value at each attached cell `c^k_{ε,n}`. No node of its own. -/
theorem exists_value_bdryGlobCell (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {n : Nat}
    {Y : Mod E.ext} (d : PairCylDatum (bdryComplex E.ext n).emptyPair Y) (k : Nat) (hk : k < n)
    (ε : Globe.Face) : ∃ y, value hΘ Φ d (bdryGlobCell E.ext n k hk ε) = some y :=
  Exists.elim (exists_bdryComplex_cellOf (D := E.ext) n k hk ε)
    (fun c hc => exists_value_of_cellOf hΘ Φ d c (fun h => h) hc)

/-- At a proper face `v = ε_{k,n}^* γ_n`, `λ_K(v)` is `K(ν)` for the canonical cell `ν` of
`Cyl(∂D^n, ∅)` at `c^k_{ε,n} = b_n^♭(v)` (`lem:boundary-lift`). No node of its own. -/
theorem bdryConjFamily_cellFace (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) {k : Nat} (hk : k < n)
    (ε : Globe.Face) {ν : (bdryCyl hΘ Φ hΦ htot n).cx.model.val.Cell (k + 1)}
    (hν : value hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum (bdryGlobCell E.ext n k hk ε) = some ν)
    (hv : ¬ (globeSub E.ext n).mem k (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))) :
    bdryConjFamily hΘ Φ hΦ htot K k hk (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) hv
      = K.app _ ν := by
  show K.app _ ((value hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum
      (bdryLift n k hk (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)))).getD _) = _
  rw [bdryLift_cellFace hΘ hk ε, hν]
  rfl

/-- At a proper face `v = ε_{k,n}^* γ_n`, `λ_K(v)` is the value of `K` at `c^k_{ε,n}`, the value of the
image `K_* d` of the datum of `Cyl(∂D^n, ∅)` (`lem:pair-cylinder-homotopy-values`). No node of its
own. -/
theorem bdryConjFamily_value (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) {k : Nat} (hk : k < n)
    (ε : Globe.Face)
    (hv : ¬ (globeSub E.ext n).mem k (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))) :
    some (bdryConjFamily hΘ Φ hΦ htot K k hk
        (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) hv)
      = value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) (bdryGlobCell E.ext n k hk ε) :=
  Exists.elim (exists_value_bdryGlobCell hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum k hk ε)
    (fun _ hν => Eq.trans (congrArg some (bdryConjFamily_cellFace hΘ Φ hΦ htot K hk ε hν hv))
      ((bdryCyl hΘ Φ hΦ htot n).value_lift K hν).symm)

/-! ### Compatibility of the family at the proper faces -/

/-- **Conjugates by a boundary homotopy**, part (o) (blueprint `lem:boundary-conjugate` (o)). Under
the hypotheses of `bdryConjFamily`, let `p : D^n → Y` with `K ∘ β = p ∘ b_n` for the bottom `β` of
`Cyl(∂D^n, ∅)`. Then at every proper face `v = ε_{k,n}^* γ_n` of `γ_n` the extension of `λ_K` by
identity cells (for the bottom `p`) is compatible with the graded maps `p` and `f₁`, where
`f₁(v') = (K ∘ θ)(b_n^♭(v'))` for a cell `v'` of dimension less than `n` and `f₁(v') = p(v')`
otherwise. Let `u = c^k_{ε,n} = b_n^♭(v)`, so that `b_n(u) = v` (`lem:boundary-lift`,
`lem:boundary-complex-cells` (2)). The datum `K_* d` of `Cyl(∂D^n, ∅)` is compatible at `u`
(`cor:compatible-image`), with bottom `K ∘ β = p ∘ b_n` and top `K ∘ θ`, and `λ_K(b_n(u'))` is the
value of `K` at `u'` for `u' = u` and for every proper face `u'` of `u`, a cell `c^j_{ε',n}`
(`lem:boundary-complex-cells` (1)). So `lem:compatible-transport` along `b_n` carries the
compatibility of `K_* d` at `u` to the family at `v`. -/
theorem isCompatibleAt_bdryConjFamily (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (k : Nat) (hk : k < n) (ε : Globe.Face)
    (hv : ¬ (globeSub E.ext n).mem k
      (gsFace (globCells (globeModel E.ext n).val) hk ε (globeCell E.ext n))) :
    Model.IsCompatibleAt O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
      (fun _ z => p.app _ z)
      (fun j z => if hj : j < n then
        ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top).app _ (bdryLift n j hj z)
        else p.app _ z)
      (extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n) (fun _ z => p.app _ z)
        (bdryConjFamily hΘ Φ hΦ htot K))
      (gsFace (globCells (globeModel E.ext n).val) hk ε (globeCell E.ext n)) hv := by
  -- The compatibility of `K_* d` at `u = c^k_{ε,n}`.
  refine Exists.elim (exists_bdryComplex_cellOf (D := E.ext) n k hk ε) (fun c hc => ?_)
  have hcomp := isCompatibleAtFaces_of_sigma_eq hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K)
    hc.symm (isCompatible_map hΘ Φ _ K (bdryCyl hΘ Φ hΦ htot n).compatible c (fun h => h))
  refine Exists.elim (hcomp.1 ((bdryComplex E.ext n).not_mem_emptyPair _)) (fun x hx => ?_)
  -- The extended family at the proper faces of `γ_n` is the family of the values of `K`.
  have hfval : ∀ (j : Nat) (hj : j < n) (ε' : Globe.Face) (hv' : ¬ (globeSub E.ext n).mem j
        (cellFace (globeModel E.ext n).val hj ε' (globeCell E.ext n))),
      some (extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
          (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) j
          (cellFace (globeModel E.ext n).val hj ε' (globeCell E.ext n)) hv')
        = value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) (bdryGlobCell E.ext n j hj ε') :=
    fun j hj ε' hv' => Eq.trans (congrArg some (extendFamily_of_lt O _ _ _ _ hj _ hv'))
      (bdryConjFamily_value hΘ Φ hΦ htot K hj ε' hv')
  have hcell : extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
      (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) k
      (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) hv = x :=
    Option.some.inj (Eq.trans (hfval k hk ε hv) hx.1)
  have hgx : (value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) (bdryGlobCell E.ext n k hk ε)).getD
      (O.identity Y (((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _ (bdryGlobCell E.ext n k hk ε)))
      = x := congrArg (fun o => Option.getD o _) hx.1
  -- The family read along `b_n` agrees with the values of `K` at the proper faces of `u`.
  have hfam : ∀ (j : Nat) (hj : j < k) (ε' : Globe.Face) (hv' : ¬ (globeSub E.ext n).mem j
        (((boundaryInclusionFamily E.ext).map n).app _
          (cellFace (bdryModel E.ext n).val hj ε' (bdryGlobCell E.ext n k hk ε)))),
      extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n) (fun _ z => p.app _ z)
          (bdryConjFamily hΘ Φ hΦ htot K) j (((boundaryInclusionFamily E.ext).map n).app _
            (cellFace (bdryModel E.ext n).val hj ε' (bdryGlobCell E.ext n k hk ε))) hv'
        = (value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K)
            (cellFace (bdryModel E.ext n).val hj ε' (bdryGlobCell E.ext n k hk ε))).getD
          (O.identity Y (((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _
            (cellFace (bdryModel E.ext n).val hj ε' (bdryGlobCell E.ext n k hk ε)))) := by
    intro j hj ε' hv'
    have key : ∀ (w : (bdryModel E.ext n).val.Cell j)
        (hw : w = bdryGlobCell E.ext n j (Nat.lt_trans hj hk) ε')
        (hv'' : ¬ (globeSub E.ext n).mem j (((boundaryInclusionFamily E.ext).map n).app _ w)),
        extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
            (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) j
            (((boundaryInclusionFamily E.ext).map n).app _ w) hv''
          = (value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) w).getD
            (O.identity Y (((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _ w)) := by
      intro w hw hv''
      subst hw
      have hb := bdryIncl_bdryGlobCell (E := E.ext) n j (Nat.lt_trans hj hk) ε'
      have key' : ∀ (z : (globeModel E.ext n).val.Cell j)
          (hz : z = cellFace (globeModel E.ext n).val (Nat.lt_trans hj hk) ε' (globeCell E.ext n))
          (hz' : ¬ (globeSub E.ext n).mem j z),
          extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
              (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) j z hz'
            = (value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K)
                (bdryGlobCell E.ext n j (Nat.lt_trans hj hk) ε')).getD
              (O.identity Y (((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _
                (bdryGlobCell E.ext n j (Nat.lt_trans hj hk) ε'))) := by
        intro z hz hz'
        subst hz
        rw [← hfval j (Nat.lt_trans hj hk) ε' hz']
        rfl
      exact key' _ hb hv''
    exact key _ (cellFace_bdryGlobCell n k hk j hj ε ε') hv'
  -- Along `b_n`, the bottom `p` and the top `v ↦ (K ∘ θ)(b_n^♭(v))` are those of `K_* d` (`hK`,
  -- `lem:boundary-lift`), and the family is the family of the values of `K` (`hcell`, `hfam`).
  have h₀ : ((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _ (bdryGlobCell E.ext n k hk ε)
      = p.app _ (((boundaryInclusionFamily E.ext).map n).app _ (bdryGlobCell E.ext n k hk ε)) :=
    PresheafHom.congr_app hK _ _
  have h₁ : ((bdryCyl hΘ Φ hΦ htot n).datum.map K).top.app _ (bdryGlobCell E.ext n k hk ε)
      = (if hj : k < n then ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top).app _
          (bdryLift n k hj (((boundaryInclusionFamily E.ext).map n).app _ (bdryGlobCell E.ext n k hk ε)))
        else p.app _ (((boundaryInclusionFamily E.ext).map n).app _ (bdryGlobCell E.ext n k hk ε))) := by
    refine Eq.trans ?_ (dite_eq_left hk).symm
    rw [bdryIncl_bdryGlobCell n k hk ε, bdryLift_cellFace hΘ hk ε]
    rfl
  -- `lem:compatible-transport` along `b_n` read as a morphism of globular sets (neither pair has a cell
  -- in its subcomplex) carries the compatibility of `K_* d` at `u` to `b_n(u) = v`.
  have key : ∀ (w : (globeModel E.ext n).val.Cell k)
      (hw : ((boundaryInclusionFamily E.ext).map n).app _ (bdryGlobCell E.ext n k hk ε) = w)
      (hv' : ¬ (globeSub E.ext n).mem k w),
      Model.IsCompatibleAt O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
        (fun _ z => p.app _ z)
        (fun j z => if hj : j < n then
          ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top).app _ (bdryLift n j hj z)
          else p.app _ z)
        (extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
          (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K)) w hv' := by
    intro w hw hv'
    subst hw
    have hmid : (value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) (bdryGlobCell E.ext n k hk ε)).getD
          (O.identity Y (((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _
            (bdryGlobCell E.ext n k hk ε)))
        = extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
          (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) k
          (((boundaryInclusionFamily E.ext).map n).app _ (bdryGlobCell E.ext n k hk ε)) hv' := by
      refine Eq.trans hgx (Eq.trans hcell.symm ?_)
      have key' : ∀ (z : (globeModel E.ext n).val.Cell k)
          (hz : cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n) = z)
          (hz' : ¬ (globeSub E.ext n).mem k z),
          extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
              (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) k
              (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) hv
            = extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
              (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K) k z hz' := by
        intro z hz _
        subst hz
        rfl
      exact key' _ (bdryIncl_bdryGlobCell n k hk ε).symm hv'
    exact (Model.isCompatibleAt_transport_iff (O := O)
      (PresheafHom.restrictAlong E.ext.incl ((boundaryInclusionFamily E.ext).map n))
      (fun _ w => RelComplex.mem_emptyPair_iff (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n) w)
      (f₀ := fun _ z => p.app _ z)
      (f₁ := fun j z => if hj : j < n then
        ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top).app _ (bdryLift n j hj z)
        else p.app _ z)
      (h := extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
        (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K))
      (f'₀ := fun _ z => ((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _ z)
      (f'₁ := fun _ z => ((bdryCyl hΘ Φ hΦ htot n).datum.map K).top.app _ z)
      (h' := fun _ z _ => (value hΘ Φ ((bdryCyl hΘ Φ hΦ htot n).datum.map K) z).getD
        (O.identity Y (((bdryCyl hΘ Φ hΦ htot n).datum.map K).bot.app _ z)))
      (bdryGlobCell E.ext n k hk ε) ((bdryComplex E.ext n).not_mem_emptyPair _) h₀ h₁ hmid
      (fun j hj ε' hv'' => (hfam j hj ε' _).symm)).mp hx.2
  exact key _ (bdryIncl_bdryGlobCell n k hk ε) hv

end HomotopyHypothesis.GlobeCylinders
