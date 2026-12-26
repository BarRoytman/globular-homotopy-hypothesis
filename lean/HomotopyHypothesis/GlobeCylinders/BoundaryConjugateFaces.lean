import HomotopyHypothesis.GlobeCylinders.BoundaryConjugate

/-!
# Conjugates by a boundary homotopy: faces, naturality and the generic middle cell

This file completes `lem:boundary-conjugate`, parts (a) and (b) (section "Homotopy extension and
gluing", `sec:globecylinders-extension`). Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses,
`n ≥ 0`, `Y` a model and `K : Cyl(∂D^n, ∅) → Y`.
- (a) If an `n`-cell `x` satisfies `K ∘ β = g_x ∘ b_n`, then the morphism naming `x^K` agrees with
  `K ∘ θ` on `∂D^n` (`bdryConj_bdry`): by `lem:conjugate-faces` (a), whose hypothesis is part (o), the
  faces of `x^K` are the cells `(K ∘ θ)(c^m_{ε,m+1})`, and a morphism out of a boundary model is
  determined at its boundary datum.
- (b) For an `(n+1)`-cell `h`, `s(h^K) = (s h)^K` and `t(h^K) = (t h)^K` (`bdryConj_src_tgt`, by
  `lem:conjugate-faces-above`).
It also proves `lem:boundary-conjugate-natural`: a morphism of models `g : Y → Y'` carries `x^K` to
`(g x)^{g ∘ K}` and `h^K` to `(g h)^{g ∘ K}` (`map_bdryConj`, `map_bdryConj_succ`, by
`lem:conjugate-natural`), and `lem:generic-middle-cell`: the generic middle cell `ν_{γ_n}` of
`Cyl(D^n, ∅)` runs from `(β(γ_n))^{K_C}` to `θ(γ_n)` (`globeMid_src`, `globeMid_tgt`), by the
compatibility of the datum of the cylinder at `γ_n`, whose values at the proper faces are the cells
`λ_{K_C}(v)` (`lem:complex-cylinder-maps` (b)).

The notation is that of BoundaryConjugate.lean; `bdryModel_hom_ext` is the uniqueness clause of
`thm:boundary-model-exists`, `cellFace_conjugateUpTo_below` is `lem:conjugate-faces` (a),
`cellFace_conjugateUpTo_above` is `lem:conjugate-faces-above`, `map_conjugateUpTo` is
`lem:conjugate-natural` and `conjugateUpTo_extendFamily` is `lem:conjugate-family-extension`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The conjugate by the extension of `λ_K` by identity cells is the conjugate by `λ_K`
(`lem:conjugate-family-extension`). No node of its own. -/
theorem conjugateUpTo_extend_bdryConjFamily (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n b : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (f₀ : GradedMap (globCells (globeModel E.ext n).val) Y) (hnb : n ≤ b) (x : Y.val.Cell b) :
    Model.conjugateUpTo O (globCells (globeModel E.ext n).val) (globeSub E.ext n) Y hnb
        (globeCell E.ext n) x
        (fun k _ => extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n) f₀
          (bdryConjFamily hΘ Φ hΦ htot K) k) n (Nat.le_refl n)
      = bdryConj hΘ Φ hΦ htot K hnb x :=
  conjugateUpTo_extendFamily (O := O) Y f₀ (bdryConjFamily hΘ Φ hΦ htot K) (Nat.le_refl n) hnb
    (globeCell E.ext n) x n (Nat.le_refl n)

/-- The faces of an `n`-cell `x` are the images under `g_x` of the faces of `γ_n`
(`lem:globe-model-represents`, `lem:iterated-face-face`). No node of its own. -/
theorem cellFace_eq_homOfCell {Y : Mod E.ext} {n : Nat} (x : Y.val.Cell n) {i : Nat} (hi : i < n)
    (ε : Globe.Face) :
    cellFace Y.val hi ε x
      = (homOfCell x).app _ (gsFace (globCells (globeModel E.ext n).val) hi ε (globeCell E.ext n)) :=
  Eq.trans (congrArg (cellFace Y.val hi ε) (homOfCell_globeCell x)).symm
    (cellFace_map (homOfCell x) hi ε (globeCell E.ext n)).symm

/-! ### The boundary of the conjugate -/

/-- **Conjugates by a boundary homotopy**, part (a) (blueprint `lem:boundary-conjugate` (a)). Under
the hypotheses of `bdryConjFamily`, let `x` be an `n`-cell of `Y` with `K ∘ β = g_x ∘ b_n` for the
bottom `β` of `Cyl(∂D^n, ∅)`. Then `g_{x^K} ∘ b_n = K ∘ θ` for its top `θ`: the boundary of `x^K` is
the top of `K`. For `n = 0` both are morphisms out of the empty model. For `n = m + 1` it suffices to
compare them at the members `c^m_{ε,m+1}` of `u_{m+1}`; `g_{x^K}` sends
`b_n(c^m_{ε,m+1}) = ε_{m,m+1}^* γ_{m+1}` to the face of `x^K` with label `ε`, which is
`(K ∘ θ)(c^m_{ε,m+1})` by `lem:conjugate-faces` (a), whose hypothesis is part (o). -/
theorem bdryConj_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (x : Y.val.Cell n)
    (hx : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp (homOfCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) x))
        ((boundaryInclusionFamily E.ext).map n)
      = (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top := by
  cases n with
  | zero => exact bdryModel_hom_ext _ _ rfl
  | succ m =>
    -- The faces of `x^K` (lem:conjugate-faces (a)).
    have hface : ∀ ε : Globe.Face, cellFace Y.val (Nat.lt_succ_self m) ε
        (bdryConj hΘ Φ hΦ htot K (Nat.le_refl (m + 1)) x)
          = ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot (m + 1)).datum.top).app _
            (bdryGlobCell E.ext (m + 1) m (Nat.lt_succ_self m) ε) := by
      intro ε
      have h := cellFace_conjugateUpTo_below (O := O) Y
        (W := globCells (globeModel E.ext (m + 1)).val) (A := globeSub E.ext (m + 1))
        (f₀ := fun _ z => (homOfCell x).app _ z)
        (f₁ := fun j z => if hj : j < m + 1 then
          ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot (m + 1)).datum.top).app _
            (bdryLift (m + 1) j hj z)
          else (homOfCell x).app _ z)
        (h := extendFamily O (globCells (globeModel E.ext (m + 1)).val) (globeSub E.ext (m + 1))
          (fun _ z => (homOfCell x).app _ z) (bdryConjFamily hΘ Φ hΦ htot K))
        (fun _ v hm => absurd hm ((tableRepComplex E.ext (Table.point (m + 1))).not_mem_emptyPair v))
        (Nat.le_refl (m + 1)) (Nat.le_refl (m + 1)) (globeCell E.ext (m + 1))
        (fun k hk ε' hv => isCompatibleAt_bdryConjFamily hΘ Φ hΦ htot K (homOfCell x) hx k hk ε' hv)
        x (fun i hi ε' => cellFace_eq_homOfCell x hi ε')
        (Nat.le_refl (m + 1)) (Nat.lt_succ_self m) ε
      refine Eq.trans (congrArg (cellFace Y.val (Nat.lt_succ_self m) ε)
        (conjugateUpTo_extend_bdryConjFamily hΘ Φ hΦ htot K (fun _ z => (homOfCell x).app _ z)
          (Nat.le_refl (m + 1)) x)).symm ?_
      refine Eq.trans h ?_
      refine Eq.trans (dite_eq_left (Nat.lt_succ_self m)) ?_
      exact congrArg (((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot (m + 1)).datum.top).app _)
        (bdryLift_cellFace hΘ (Nat.lt_succ_self m) ε)
    -- The two morphisms agree at the members of `u_{m+1}`.
    have hgen : ∀ ε : Globe.Face,
        ((modelCat E.ext).comp (homOfCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl (m + 1)) x))
          ((boundaryInclusionFamily E.ext).map (m + 1))).app _
            ((bdryModelBdry E.ext (m + 1) : (bdryModel E.ext (m + 1)).val.PairOf m).face ε)
          = ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot (m + 1)).datum.top).app _
            ((bdryModelBdry E.ext (m + 1) : (bdryModel E.ext (m + 1)).val.PairOf m).face ε) := by
      intro ε
      rw [bdryModelBdry_face m ε]
      refine Eq.trans (congrArg ((homOfCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl (m + 1)) x)).app _)
        (bdryIncl_bdryGlobCell (m + 1) m (Nat.lt_succ_self m) ε)) ?_
      refine Eq.trans (cellFace_map _ (Nat.lt_succ_self m) ε _) ?_
      refine Eq.trans (congrArg (cellFace Y.val (Nat.lt_succ_self m) ε)
        (homOfCell_globeCell (bdryConj hΘ Φ hΦ htot K (Nat.le_refl (m + 1)) x))) ?_
      exact hface ε
    exact bdryModel_hom_ext _ _ (Presheaf.PairOf.ext (hgen Globe.Face.sigma) (hgen Globe.Face.tau))

/-! ### The faces of conjugates of higher cells -/

/-- **Conjugates by a boundary homotopy**, part (b) (blueprint `lem:boundary-conjugate` (b)). Under the
hypotheses of `bdryConjFamily`, for every `(n+1)`-cell `h` of `Y`, `s(h^K) = (s h)^K` and
`t(h^K) = (t h)^K`: `lem:conjugate-faces-above` with `i = n < n + 1`, which has no hypothesis. -/
theorem bdryConj_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (h : Y.val.Cell (n + 1)) :
    Y.val.src (bdryConj hΘ Φ hΦ htot K (Nat.le_succ n) h)
        = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (Y.val.src h) ∧
      Y.val.tgt (bdryConj hΘ Φ hΦ htot K (Nat.le_succ n) h)
        = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (Y.val.tgt h) := by
  have e₁ := cellFace_conjugateUpTo_above (O := O) (W := globCells (globeModel E.ext n).val)
    (A := globeSub E.ext n) Y (Nat.le_succ n) (globeCell E.ext n) h
    (bdryConjFamily hΘ Φ hΦ htot K) (Nat.le_refl n) (Nat.lt_succ_self n) Globe.Face.sigma n
    (Nat.le_refl n)
  have e₂ := cellFace_conjugateUpTo_above (O := O) (W := globCells (globeModel E.ext n).val)
    (A := globeSub E.ext n) Y (Nat.le_succ n) (globeCell E.ext n) h
    (bdryConjFamily hΘ Φ hΦ htot K) (Nat.le_refl n) (Nat.lt_succ_self n) Globe.Face.tau n
    (Nat.le_refl n)
  exact ⟨e₁, e₂⟩

/-! ### Naturality -/

/-- A morphism of models `g` carries `x^K` to `(g x)^{g ∘ K}` for every cell `x` of dimension
`ℓ ≥ n` whose faces below `n` are those of `p(γ_n)`, when `K ∘ β = p ∘ b_n`: `lem:conjugate-natural`
for `g`, whose hypothesis (i) is part (o), (ii) the faces of `x`, and (iii) holds because
`λ_{g ∘ K}(v) = g(λ_K(v))`. The common step of the two parts of `lem:boundary-conjugate-natural`; no
node of its own. -/
theorem map_bdryConj_of_faces (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n b : Nat} {Y Y' : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y)
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (hK : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (g : (modelCat E.ext).Hom Y Y') (hnb : n ≤ b) (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face), cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x
      = p.app _ (gsFace (globCells (globeModel E.ext n).val) hi ε (globeCell E.ext n))) :
    g.app _ (bdryConj hΘ Φ hΦ htot K hnb x)
      = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp g K) hnb (g.app _ x) := by
  refine Eq.trans (congrArg (g.app _) (conjugateUpTo_extend_bdryConjFamily hΘ Φ hΦ htot K
    (fun _ z => p.app _ z) hnb x)).symm ?_
  exact map_conjugateUpTo (O := O) (W := globCells (globeModel E.ext n).val) (A := globeSub E.ext n)
    g (f₀ := fun _ z => p.app _ z)
    (f₁ := fun j z => if hj : j < n then
      ((modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top).app _ (bdryLift n j hj z)
      else p.app _ z)
    (fun _ v hm => absurd hm ((tableRepComplex E.ext (Table.point n)).not_mem_emptyPair v))
    (h := extendFamily O (globCells (globeModel E.ext n).val) (globeSub E.ext n)
      (fun _ z => p.app _ z) (bdryConjFamily hΘ Φ hΦ htot K)) hnb (Nat.le_refl n) (globeCell E.ext n)
    (fun k hk ε hv => isCompatibleAt_bdryConjFamily hΘ Φ hΦ htot K p hK k hk ε hv) x hx
    (h' := bdryConjFamily hΘ Φ hΦ htot ((modelCat E.ext).comp g K))
    (fun k hk _ hv => congrArg (g.app _) (extendFamily_of_lt O (globCells (globeModel E.ext n).val)
      (globeSub E.ext n) (fun (j : Nat) (z : (globCells (globeModel E.ext n).val).obj j) => p.app _ z)
      (bdryConjFamily hΘ Φ hΦ htot K) hk _ hv).symm) n
    (Nat.le_refl n)

/-- **Naturality of conjugates by a boundary homotopy**, cells of dimension `n` (blueprint
`lem:boundary-conjugate-natural`). Under the hypotheses of `bdryConjFamily`, let `g : Y → Y'` be a
morphism of models and `x` an `n`-cell of `Y` with `K ∘ β = g_x ∘ b_n`. Then
`g(x^K) = (g x)^{g ∘ K}`. -/
theorem map_bdryConj (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y Y' : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (g : (modelCat E.ext).Hom Y Y')
    (x : Y.val.Cell n)
    (hx : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell x) ((boundaryInclusionFamily E.ext).map n)) :
    g.app _ (bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) x)
      = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp g K) (Nat.le_refl n) (g.app _ x) :=
  map_bdryConj_of_faces hΘ Φ hΦ htot K (homOfCell x) hx g (Nat.le_refl n) x
    (fun _ hi ε => cellFace_eq_homOfCell x hi ε)

/-- **Naturality of conjugates by a boundary homotopy**, cells of dimension `n + 1` (blueprint
`lem:boundary-conjugate-natural`). Under the hypotheses of `bdryConjFamily`, let `g : Y → Y'` be a
morphism of models and `h` an `(n+1)`-cell of `Y` with `K ∘ β = g_{s h} ∘ b_n`. Then
`g(h^K) = (g h)^{g ∘ K}`: the faces of `h` below `n` are those of its source
(`lem:iterated-face-face`). -/
theorem map_bdryConj_succ (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y Y' : Mod E.ext}
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (g : (modelCat E.ext).Hom Y Y')
    (h : Y.val.Cell (n + 1))
    (hh : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp (homOfCell (Y.val.src h)) ((boundaryInclusionFamily E.ext).map n)) :
    g.app _ (bdryConj hΘ Φ hΦ htot K (Nat.le_succ n) h)
      = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp g K) (Nat.le_succ n) (g.app _ h) :=
  map_bdryConj_of_faces hΘ Φ hΦ htot K (homOfCell (Y.val.src h)) hh g (Nat.le_succ n) h
    (fun _ hi ε => Eq.trans
      (cellFace_cellFace Y.val hi (Nat.lt_succ_self n) ε Globe.Face.sigma h).symm
      (cellFace_eq_homOfCell (Y.val.src h) hi ε))

/-! ### The generic middle cell -/

/-- The datum of `Cyl(D^n, ∅)` is compatible at `γ_n`, and its values at the proper faces of `γ_n`
are the cells `λ_{K_C}(v)`: the canonical cell of `Cyl(D^n, ∅)` at `b_n(c^k_{ε,n}) = ε_{k,n}^* γ_n` is
the image under `K_C = (b_n)_♯` of the canonical cell of `Cyl(∂D^n, ∅)` at `c^k_{ε,n}`
(`lem:complex-cylinder-maps` (b)). The proof of `lem:generic-middle-cell`; no node of its own. -/
theorem globeMid_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.src (globeMid hΘ Φ hΦ htot n)
        = bdryConj hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) (Nat.le_refl n)
          ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)) ∧
      (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (globeMid hΘ Φ hΦ htot n)
        = (globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n) := by
  refine Exists.elim (globeComplex_attached (E := E.ext) n).1 (fun a ha => ?_)
  have hcomp := isCompatibleAtFaces_of_sigma_eq hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum ha.symm
    ((globeCyl hΘ Φ hΦ htot n).compatible a (fun h => h))
  refine Exists.elim (hcomp.1 ((tableRepComplex E.ext (Table.point n)).not_mem_emptyPair _))
    (fun _ hv => ?_)
  -- The values at the proper faces are the cells `λ_{K_C}(v)`.
  have hfaces : ∀ (k : Nat) (hk : k < n) (ε : Globe.Face)
      (hw : ¬ (globeSub E.ext n).mem k
        (gsFace (globCells (globeModel E.ext n).val) hk ε (globeCell E.ext n))),
      (value hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum
          (gsFace (globCells (globeModel E.ext n).val) hk ε (globeCell E.ext n))).getD
        (O.identity _ ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _
          (gsFace (globCells (globeModel E.ext n).val) hk ε (globeCell E.ext n))))
        = bdryConjFamily hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) k hk
          (gsFace (globCells (globeModel E.ext n).val) hk ε (globeCell E.ext n)) hw := by
    intro k hk ε hw
    refine Exists.elim (exists_value_bdryGlobCell hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum k hk ε)
      (fun ν hν => ?_)
    have hval := value_complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
      (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n) hν
    rw [bdryIncl_bdryGlobCell n k hk ε] at hval
    refine Eq.trans (congrArg (fun o => Option.getD o _) hval) ?_
    exact (bdryConjFamily_cellFace hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) hk ε hν hw).symm
  refine ⟨Eq.trans hv.2.1 ?_, hv.2.2⟩
  exact conjugateUpTo_congr (O := O) (A := globeSub E.ext n) _ (Nat.le_refl n) (globeCell E.ext n)
    _ hfaces n (Nat.le_refl n)

/-- **The generic middle cell**, the source (blueprint `lem:generic-middle-cell`). Under the
hypotheses of `bdryCylIncl`, the generic middle cell `ν_{γ_n}` of `Cyl(D^n, ∅)` starts at the
conjugate `(β(γ_n))^{K_C}` of the bottom of `γ_n` by the canonical boundary homotopy. -/
theorem globeMid_src (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.src (globeMid hΘ Φ hΦ htot n)
      = bdryConj hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) (Nat.le_refl n)
        ((globeCyl hΘ Φ hΦ htot n).datum.bot.app _ (globeCell E.ext n)) :=
  (globeMid_src_tgt hΘ Φ hΦ htot n).1

/-- **The generic middle cell**, the target (blueprint `lem:generic-middle-cell`). Under the
hypotheses of `bdryCylIncl`, the generic middle cell `ν_{γ_n}` of `Cyl(D^n, ∅)` ends at the top
`θ(γ_n)` of `γ_n`. -/
theorem globeMid_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    (globeCyl hΘ Φ hΦ htot n).cx.model.val.tgt (globeMid hΘ Φ hΦ htot n)
      = (globeCyl hΘ Φ hΦ htot n).datum.top.app _ (globeCell E.ext n) :=
  (globeMid_src_tgt hΘ Φ hΦ htot n).2

end HomotopyHypothesis.GlobeCylinders
