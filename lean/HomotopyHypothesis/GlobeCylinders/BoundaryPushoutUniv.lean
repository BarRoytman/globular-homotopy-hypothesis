import HomotopyHypothesis.GlobeCylinders.BoundaryPushout

/-!
# The cylinder of a boundary is a pushout of two cylinders of a globe

This file proves `lem:sphere-cylinder-pushout` (section "Homotopy extension and gluing",
`sec:globecylinders-extension`): under the standing hypotheses, `(h^σ_n)_♯ ∘ (b_n)_♯ = (h^τ_n)_♯ ∘ (b_n)_♯`, and `Cyl(∂D^{n+1}, ∅)` with `(h^σ_n)_♯` and
`(h^τ_n)_♯` is a pushout of `(b_n)_♯` and `(b_n)_♯` (`isPushout_bdryCyl`). Given
`G^σ, G^τ : Cyl(D^n, ∅) → Z` agreeing after `(b_n)_♯`, the bottom `f₀` and the top `f₁` of the glued
datum are the morphisms out of `∂D^{n+1}` glued from `G^ε ∘ β` and from `G^ε ∘ θ`
(`lem:boundary-model-pushout`); the glued datum is compatible (`isCompatible_glueDatum`), because every
attached cell of `∂D^{n+1}` is `h^ε(w)` for an attached cell `w` of `D^n`, and the compatibility of
`G^ε_* d` at `w` moves along the morphism of pairs `h^ε` (`lem:values-pair-morphism` (b)). Its lift `L`
satisfies `L ∘ (h^ε_n)_♯ = G^ε` (`glueLift_comp_hemi`, through `lem:pair-cylinder-map-lift`), and every
such morphism agrees with `L` on the bottom, the top and the canonical cells at the attached cells,
which are images under `(h^ε_n)_♯` (`lem:complex-cylinder-maps` (b), `lem:pair-cylinder-values` (c)).

The notation is that of BoundaryPushout.lean; `IsPushout` is `def:pushout` and `isPushout_bdryHemi` is
`lem:boundary-model-pushout`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The glued datum is compatible at the image `h^ε(w)` of every attached cell `w` of `D^n` and its
faces, if its bottom and top restrict to `G^ε ∘ β` and `G^ε ∘ θ` along `h^ε` and
`G^σ ∘ (b_n)_♯ = G^τ ∘ (b_n)_♯`: `lem:values-pair-morphism` (b) along `h^ε`, from the compatible datum
`G^ε_* d` (`cor:compatible-image`). No node of its own. -/
theorem isCompatibleAtFaces_glueDatum_hemi (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (hG : (modelCat E.ext).comp Gσ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
      = (modelCat E.ext).comp Gτ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)))
    (f₀ f₁ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z)
    (hf₀ : ∀ ε : Globe.Face, (modelCat E.ext).comp f₀ (bdryHemi E.ext n ε)
      = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.bot)
    (hf₁ : ∀ ε : Globe.Face, (modelCat E.ext).comp f₁ (bdryHemi E.ext n ε)
      = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.top)
    (ε : Globe.Face) (s : Σ k : Nat, (globeModel E.ext n).val.Cell k)
    (hs : ∃ a, (tableRepComplex E.ext (Table.point n)).pres.cellOf a = s) :
    IsCompatibleAtFaces hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) ((bdryHemi E.ext n ε).app _ s.2) := by
  refine Exists.elim hs (fun a ha => ?_)
  subst ha
  exact (isCompatibleAtFaces_pairMorphism_iff hΘ Φ
    (P := (tableRepComplex E.ext (Table.point n)).emptyPair) (P' := (bdryComplex E.ext (n + 1)).emptyPair)
    (bdryHemi E.ext n ε) (RelComplex.mem_emptyPair_iff (Z := tableRepComplex E.ext (Table.point n))
      (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n ε))
    ((globeCyl hΘ Φ hΦ htot n).datum.map (byLabel Gσ Gτ ε)) (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁)
    (hf₀ ε) (hf₁ ε)
    (fun a' ha' => Eq.trans (value_glueDatum_bdryHemi hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ ε a')
      (value_cellOf hΘ Φ _ a' ha')) _).mp
    (isCompatible_map hΘ Φ _ (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).compatible a (fun h => h))

/-- Every attached cell `c^k_{ε',n+1}` of `∂D^{n+1}` is the image of an attached cell of `D^n` under a
hemisphere: of `γ_n` under `h^{ε'}_n` if `k = n` (`lem:hemisphere-cells`), of `ε'_{k,n}^* γ_n` under
`h^σ_n` if `k < n`. No node of its own. -/
theorem exists_bdryHemi_cellOf (n k : Nat) (hk : k < n + 1) (ε' : Globe.Face) :
    ∃ (ε : Globe.Face) (s : Σ j : Nat, (globeModel E.ext n).val.Cell j)
      (_ : ∃ a, (tableRepComplex E.ext (Table.point n)).pres.cellOf a = s)
      (hs : s.1 = k),
      (bdryHemi E.ext n ε).app _ s.2 = Eq.mpr (congrArg (fun j => (bdryModel E.ext (n + 1)).val.Cell j) hs)
        (bdryGlobCell E.ext (n + 1) k hk ε') := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
  | inl hlt =>
    refine Exists.elim ((globeComplex_attached (E := E.ext) n).2 k hlt ε') (fun a ha => ?_)
    exact ⟨Globe.Face.sigma, _, ⟨a, ha⟩, rfl, bdryHemi_cellFace n k hlt Globe.Face.sigma ε'⟩
  | inr heq =>
    subst heq
    refine Exists.elim ((globeComplex_attached (E := E.ext) k).1) (fun a ha => ?_)
    exact ⟨ε', _, ⟨a, ha⟩, rfl, bdryHemi_globeCell k ε'⟩

/-- The glued datum is compatible (a step of the proof of `lem:sphere-cylinder-pushout`; no node of
its own), under the hypotheses of `isCompatibleAtFaces_glueDatum_hemi`: every attached cell of
`∂D^{n+1}` is the image of an attached cell of `D^n` under a hemisphere. -/
theorem isCompatible_glueDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (hG : (modelCat E.ext).comp Gσ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
      = (modelCat E.ext).comp Gτ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)))
    (f₀ f₁ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z)
    (hf₀ : ∀ ε : Globe.Face, (modelCat E.ext).comp f₀ (bdryHemi E.ext n ε)
      = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.bot)
    (hf₁ : ∀ ε : Globe.Face, (modelCat E.ext).comp f₁ (bdryHemi E.ext n ε)
      = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.top) :
    IsCompatible hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) := by
  have key : ∀ (k : Nat) (hk : k < n + 1) (ε' : Globe.Face),
      IsCompatibleAtFaces hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) (bdryGlobCell E.ext (n + 1) k hk ε') := by
    intro k hk ε'
    refine Exists.elim (exists_bdryHemi_cellOf (E := E) n k hk ε') (fun ε h => Exists.elim h
      (fun s h' => Exists.elim h' (fun hsa h'' => Exists.elim h'' (fun hs he => ?_))))
    have hc := isCompatibleAtFaces_glueDatum_hemi hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀ hf₁ ε s hsa
    revert he hc
    cases s with
    | mk j w =>
      intro he hc
      have hj : j = k := hs
      subst hj
      exact Eq.subst (motive := fun y => IsCompatibleAtFaces hΘ Φ (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) y)
        he hc
  intro c _
  exact isCompatibleAtFaces_of_sigma_eq hΘ Φ _ (bdryComplex_cellOf (n + 1) c) (key _ _ _)

/-- The lift `L` of the glued datum satisfies `L ∘ (h^ε_n)_♯ = G^ε` for both labels (a step of the
proof of `lem:sphere-cylinder-pushout`; no node of its own), under the hypotheses of
`isCompatible_glueDatum`: `L ∘ (h^ε_n)_♯` is the lift of the glued datum pulled back along `h^ε_n`
(`lem:pair-cylinder-map-lift`), and `G^ε` carries the datum of `Cyl(D^n, ∅)` to it: on the bottoms and
the tops by the hypotheses on `f₀`, `f₁`, and at the component of an index `a` of `D^n` because the
value of the glued datum at `h^ε(z_a)` is the value of `G^ε` at `z_a` (`value_glueDatum_bdryHemi`). -/
theorem glueLift_comp_hemi (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Z : Mod E.ext}
    (Gσ Gτ : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z)
    (hG : (modelCat E.ext).comp Gσ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n))
      = (modelCat E.ext).comp Gτ (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
        (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)))
    (f₀ f₁ : (modelCat E.ext).Hom (bdryModel E.ext (n + 1)) Z)
    (hf₀ : ∀ ε : Globe.Face, (modelCat E.ext).comp f₀ (bdryHemi E.ext n ε)
      = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.bot)
    (hf₁ : ∀ ε : Globe.Face, (modelCat E.ext).comp f₁ (bdryHemi E.ext n ε)
      = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.top)
    (ε : Globe.Face) :
    (modelCat E.ext).comp ((bdryCyl hΘ Φ hΦ htot (n + 1)).lift (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁)
        (isCompatible_glueDatum hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀ hf₁))
        (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
          (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n ε))
      = byLabel Gσ Gτ ε := by
  -- `L ∘ (h^ε_n)_♯` is the lift of the glued datum pulled back along `h^ε_n`
  -- (`lem:pair-cylinder-map-lift`), and `G^ε` carries the datum of `Cyl(D^n, ∅)` to it.
  refine Eq.trans ((complexCyl hΘ Φ hΦ htot (tableRepComplex E.ext (Table.point n))).lift_comp_mapAlong
    (complexCyl hΘ Φ hΦ htot (bdryComplex E.ext (n + 1))) (bdryHemi E.ext n ε)
    (RelComplex.isMorphismUnder_emptyPair _) (complexCyl_compatible hΘ Φ hΦ htot _)
    (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁) (isCompatible_glueDatum hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀ hf₁)) ?_
  refine ((globeCyl hΘ Φ hΦ htot n).lift_unique _ _ (byLabel Gσ Gτ ε)
    ⟨?_, ?_, fun a ha => ?_⟩).symm
  · exact (hf₀ ε).symm
  · exact (hf₁ ε).symm
  · -- The components: the value of the glued datum at `h^ε(z_a)` is that of `G^ε` at `z_a`.
    exact (congrArg (fun o => Option.getD o (O.identity Z (f₀.app _ ((bdryHemi E.ext n ε).app _
      ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2))))
      (Eq.trans (value_glueDatum_bdryHemi hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ ε a)
        (value_cellOf hΘ Φ _ a ha))).symm

/-- **The cylinder of a boundary is a pushout** (blueprint `lem:sphere-cylinder-pushout`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a consistent filler set on `E` defined at every marked generator, and `n ≥ 0`.
Then `(h^σ_n)_♯ ∘ (b_n)_♯ = (h^τ_n)_♯ ∘ (b_n)_♯`, and `Cyl(∂D^{n+1}, ∅)` with the maps of cylinders
`(h^σ_n)_♯` and `(h^τ_n)_♯` along the hemispheres is a pushout of `(b_n)_♯` and `(b_n)_♯`, the map of
cylinders along the boundary inclusion `b_n : ∂D^n → D^n`. -/
theorem isPushout_bdryCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (n : Nat) :
    IsPushout
      (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n) (Z' := tableRepComplex E.ext (Table.point n))
        ((boundaryInclusionFamily E.ext).map n))
      (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n) (Z' := tableRepComplex E.ext (Table.point n))
        ((boundaryInclusionFamily E.ext).map n))
      (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
        (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n Globe.Face.sigma))
      (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
        (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n Globe.Face.tau)) := by
  have hpo := isPushout_bdryHemi (isBoundaryModel_bdryModel E.ext (n + 1))
    (isBoundaryModel_bdryModel E.ext n)
  refine ⟨?_, fun Z Gσ Gτ hG => ?_⟩
  · -- Commutativity: `h^σ_n ∘ b_n = h^τ_n ∘ b_n` (`lem:boundary-model-pushout`) and functoriality.
    refine Eq.trans (complexCylMap_comp hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
      (Z' := tableRepComplex E.ext (Table.point n)) (Z'' := bdryComplex E.ext (n + 1))
      ((boundaryInclusionFamily E.ext).map n) (bdryHemi E.ext n Globe.Face.sigma)).symm ?_
    refine Eq.trans (congrArg (complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
      (Z' := bdryComplex E.ext (n + 1))) hpo.1) ?_
    exact complexCylMap_comp hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
      (Z' := tableRepComplex E.ext (Table.point n)) (Z'' := bdryComplex E.ext (n + 1))
      ((boundaryInclusionFamily E.ext).map n) (bdryHemi E.ext n Globe.Face.tau)
  · -- The bottoms and the tops of `G^σ` and `G^τ` agree after `b_n`.
    have hend : ∀ (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Z),
        (modelCat E.ext).comp ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot)
            ((boundaryInclusionFamily E.ext).map n)
          = (modelCat E.ext).comp ((modelCat E.ext).comp G (complexCylMap hΘ Φ hΦ htot
              (Z := bdryComplex E.ext n) (Z' := tableRepComplex E.ext (Table.point n))
              ((boundaryInclusionFamily E.ext).map n))) (bdryCyl hΘ Φ hΦ htot n).datum.bot ∧
        (modelCat E.ext).comp ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top)
            ((boundaryInclusionFamily E.ext).map n)
          = (modelCat E.ext).comp ((modelCat E.ext).comp G (complexCylMap hΘ Φ hΦ htot
              (Z := bdryComplex E.ext n) (Z' := tableRepComplex E.ext (Table.point n))
              ((boundaryInclusionFamily E.ext).map n))) (bdryCyl hΘ Φ hΦ htot n).datum.top :=
      fun G => ⟨Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp G)
          (complexCylMap_comp_bot hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
            (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)).symm)
          ((modelCat E.ext).assoc _ _ _).symm),
        Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp G)
          (complexCylMap_comp_top hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
            (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n)).symm)
          ((modelCat E.ext).assoc _ _ _).symm)⟩
    have hbot := Eq.trans (hend Gσ).1 (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t
      (bdryCyl hΘ Φ hΦ htot n).datum.bot) hG) (hend Gτ).1.symm)
    have htop := Eq.trans (hend Gσ).2 (Eq.trans (congrArg (fun t => (modelCat E.ext).comp t
      (bdryCyl hΘ Φ hΦ htot n).datum.top) hG) (hend Gτ).2.symm)
    -- The bottom `f₀` and the top `f₁` of the glued datum (`lem:boundary-model-pushout`).
    refine Exists.elim (hpo.2 Z _ _ hbot) (fun f₀ hf₀ => Exists.elim (hpo.2 Z _ _ htop)
      (fun f₁ hf₁ => ?_))
    have hf₀' : ∀ ε : Globe.Face, (modelCat E.ext).comp f₀ (bdryHemi E.ext n ε)
        = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.bot := by
      intro ε
      cases ε with
      | sigma => exact hf₀.1.1
      | tau => exact hf₀.1.2
    have hf₁' : ∀ ε : Globe.Face, (modelCat E.ext).comp f₁ (bdryHemi E.ext n ε)
        = (modelCat E.ext).comp (byLabel Gσ Gτ ε) (globeCyl hΘ Φ hΦ htot n).datum.top := by
      intro ε
      cases ε with
      | sigma => exact hf₁.1.1
      | tau => exact hf₁.1.2
    have hcar := (bdryCyl hΘ Φ hΦ htot (n + 1)).lift_carries (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁)
      (isCompatible_glueDatum hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀' hf₁')
    refine ⟨_, ⟨glueLift_comp_hemi hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀' hf₁' Globe.Face.sigma,
      glueLift_comp_hemi hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀' hf₁' Globe.Face.tau⟩, fun m' h₁ h₂ => ?_⟩
    -- Uniqueness: `m'` agrees with the lift on the bottom, the top and the components.
    have hm' : ∀ ε : Globe.Face, (modelCat E.ext).comp m' (complexCylMap hΘ Φ hΦ htot
        (Z := tableRepComplex E.ext (Table.point n)) (Z' := bdryComplex E.ext (n + 1))
        (bdryHemi E.ext n ε)) = byLabel Gσ Gτ ε := by
      intro ε
      cases ε with
      | sigma => exact h₁
      | tau => exact h₂
    have hres : ∀ (ε : Globe.Face) (f : (modelCat E.ext).Hom (globeModel E.ext n)
        (globeCyl hΘ Φ hΦ htot n).cx.model) (f' : (modelCat E.ext).Hom (bdryModel E.ext (n + 1))
          (bdryCyl hΘ Φ hΦ htot (n + 1)).cx.model),
        (modelCat E.ext).comp (complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
          (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n ε)) f
          = (modelCat E.ext).comp f' (bdryHemi E.ext n ε) →
        (modelCat E.ext).comp ((modelCat E.ext).comp m' f') (bdryHemi E.ext n ε)
          = (modelCat E.ext).comp (byLabel Gσ Gτ ε) f :=
      fun ε f f' hff => Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans
        (congrArg ((modelCat E.ext).comp m') hff.symm) (Eq.trans ((modelCat E.ext).assoc _ _ _).symm
          (congrArg (fun t => (modelCat E.ext).comp t f) (hm' ε))))
    have hcb : ∀ ε : Globe.Face, (modelCat E.ext).comp (complexCylMap hΘ Φ hΦ htot
        (Z := tableRepComplex E.ext (Table.point n)) (Z' := bdryComplex E.ext (n + 1))
        (bdryHemi E.ext n ε)) (globeCyl hΘ Φ hΦ htot n).datum.bot
        = (modelCat E.ext).comp (bdryCyl hΘ Φ hΦ htot (n + 1)).datum.bot (bdryHemi E.ext n ε) :=
      fun ε => complexCylMap_comp_bot hΘ Φ hΦ htot _
    have hct : ∀ ε : Globe.Face, (modelCat E.ext).comp (complexCylMap hΘ Φ hΦ htot
        (Z := tableRepComplex E.ext (Table.point n)) (Z' := bdryComplex E.ext (n + 1))
        (bdryHemi E.ext n ε)) (globeCyl hΘ Φ hΦ htot n).datum.top
        = (modelCat E.ext).comp (bdryCyl hΘ Φ hΦ htot (n + 1)).datum.top (bdryHemi E.ext n ε) :=
      fun ε => complexCylMap_comp_top hΘ Φ hΦ htot _
    -- At the attached cell `c^k_{ε',n+1} = h^ε(w)`, the canonical cell is `(h^ε_n)_♯` of the
    -- canonical cell of `Cyl(D^n, ∅)` at `w` (`lem:complex-cylinder-maps` (b)).
    have hcell : ∀ (k : Nat) (hk : k < n + 1) (ε' : Globe.Face)
        (x : (bdryCyl hΘ Φ hΦ htot (n + 1)).cx.model.val.Cell (k + 1)),
        value hΘ Φ (bdryCyl hΘ Φ hΦ htot (n + 1)).datum (bdryGlobCell E.ext (n + 1) k hk ε')
          = some x →
        m'.app _ x = ((bdryCyl hΘ Φ hΦ htot (n + 1)).lift (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁)
          (isCompatible_glueDatum hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀' hf₁')).app _ x := by
      intro k hk ε' x hx
      refine Exists.elim (exists_bdryHemi_cellOf (E := E) n k hk ε') (fun ε h => Exists.elim h
        (fun s h' => Exists.elim h' (fun hsa h'' => Exists.elim h'' (fun hs he => ?_))))
      revert he hsa
      cases s with
      | mk j w =>
        intro hsa he
        have hj : j = k := hs
        subst hj
        refine Exists.elim hsa (fun a ha => ?_)
        refine Exists.elim (exists_value_of_cellOf hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum a (fun h => h) ha)
          (fun ν hν => ?_)
        have hv := value_complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
          (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n ε) hν
        have he' : (bdryHemi E.ext n ε).app _ w = bdryGlobCell E.ext (n + 1) j hk ε' := he
        rw [he'] at hv
        have hxν := Option.some.inj (Eq.trans hx.symm hv)
        rw [hxν]
        exact Eq.trans (PresheafHom.congr_app (hm' ε) _ ν)
          (PresheafHom.congr_app (glueLift_comp_hemi hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀' hf₁' ε) _ ν).symm
    refine (bdryCyl hΘ Φ hΦ htot (n + 1)).hom_ext ?_ ?_ (fun c hc => ?_)
    · exact Eq.trans (hf₀.2 _ (hres Globe.Face.sigma _ _ (hcb Globe.Face.sigma))
        (hres Globe.Face.tau _ _ (hcb Globe.Face.tau))) hcar.1.symm
    · exact Eq.trans (hf₁.2 _ (hres Globe.Face.sigma _ _ (hct Globe.Face.sigma))
        (hres Globe.Face.tau _ _ (hct Globe.Face.tau))) hcar.2.1.symm
    · have key : ∀ (s : Σ k : Nat, (bdryModel E.ext (n + 1)).val.Cell k)
          (x : (bdryCyl hΘ Φ hΦ htot (n + 1)).cx.model.val.Cell (s.1 + 1)),
          s = ⟨(bdryComplexLabel E.ext (n + 1) c).1.val, bdryGlobCell E.ext (n + 1) _
            (bdryComplexLabel E.ext (n + 1) c).1.isLt (bdryComplexLabel E.ext (n + 1) c).2⟩ →
          value hΘ Φ (bdryCyl hΘ Φ hΦ htot (n + 1)).datum s.2 = some x →
          m'.app _ x = ((bdryCyl hΘ Φ hΦ htot (n + 1)).lift (glueDatum hΘ Φ hΦ htot Gσ Gτ f₀ f₁)
            (isCompatible_glueDatum hΘ Φ hΦ htot Gσ Gτ hG f₀ f₁ hf₀' hf₁')).app _ x := by
        intro s x hs hx
        subst hs
        exact hcell _ _ _ x hx
      exact key _ _ (bdryComplex_cellOf (n + 1) c) (value_cellOf hΘ Φ _ c hc)

end HomotopyHypothesis.GlobeCylinders
