import HomotopyHypothesis.GlobeCylinders.ExtensionCompatible

/-!
# Morphisms out of the cylinder of a globe

This file proves `lem:globe-datum-of-homotopy`, `lem:globe-datum-of-morphism` and
`lem:globe-datum-natural` (section "Homotopy extension and gluing", `sec:globecylinders-extension`).
Let `Θ`, `E`, `O`, `Φ` be as in the standing hypotheses and `n ≥ 0`. A morphism of models
`G : Cyl(D^n, ∅) → Y` is the same as a bottom `p`, a top `t`, a boundary homotopy `K` and a middle cell
`m` with (i) `K ∘ β = p ∘ b_n`, `K ∘ θ = t ∘ b_n` and (ii) `m : (p(γ_n))^K ⇒ t(γ_n)`:
- the lift `G` of `Ξ̄_{p,t}(K, m)` satisfies `G ∘ β = p`, `G ∘ θ = t`, `G ∘ K_C = K` and
  `G(ν_{γ_n}) = m` (`extensionLift_comp_bot_top`, `extensionLift_comp_bdry`, `extensionLift_globeMid`,
  `lem:globe-datum-of-homotopy`);
- every `G` is the lift of `Ξ̄_{G ∘ β, G ∘ θ}(G ∘ K_C, G(ν_{γ_n}))`, whose data satisfy (i) and (ii)
  (`comp_bdryCylIncl`, `globeMid_map`, `eq_lift_extensionDatum`, `lem:globe-datum-of-morphism`);
- a morphism of models `g : Y → Y'` carries the lift of `Ξ̄_{p,t}(K, m)` to the lift of
  `Ξ̄_{g ∘ p, g ∘ t}(g ∘ K, g(m))` (`isCompatible_extensionDatum_map`, `comp_lift_extensionDatum`,
  `lem:globe-datum-natural`).

The notation is that of Extension.lean; `PairCylinder.lift_carries` and `PairCylinder.lift_unique`
are `lem:pair-cylinder-values` (a) and (b), and `PairCylinder.lift_comp_mapAlong` is
`lem:pair-cylinder-map-lift` (b).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The cell `p(γ_n)` names `p` (`lem:globe-model-represents`); so `K ∘ β = p ∘ b_n` is the
hypothesis `K ∘ β = g_{p(γ_n)} ∘ b_n` of `lem:boundary-conjugate`. No node of its own. -/
theorem comp_bot_homOfCell {n : Nat} {Y : Mod E.ext} {B : Mod E.ext}
    (K : (modelCat E.ext).Hom B Y) (β : (modelCat E.ext).Hom (bdryModel E.ext n) B)
    (p : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (hK : (modelCat E.ext).comp K β = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n)) :
    (modelCat E.ext).comp K β
      = (modelCat E.ext).comp (homOfCell (p.app _ (globeCell E.ext n)))
          ((boundaryInclusionFamily E.ext).map n) :=
  Eq.trans hK (congrArg (fun q => (modelCat E.ext).comp q ((boundaryInclusionFamily E.ext).map n))
    (homOfCell_cellOfHom p).symm)

/-! ### The lift -/

/-- **Morphisms out of the cylinder of a globe**, the bottom and the top (blueprint
`lem:globe-datum-of-homotopy`). Under the hypotheses of `extensionDatum`, if `Ξ̄_{p,t}(K, m)` is
compatible, its lift `G` satisfies `G ∘ β = p` and `G ∘ θ = t` for the bottom `β` and the top `θ` of
`Cyl(D^n, ∅)` (`lem:pair-cylinder-values` (a)). -/
theorem extensionLift_comp_bot_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hd : IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)) :
    (modelCat E.ext).comp ((globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot p t K m) hd)
        (globeCyl hΘ Φ hΦ htot n).datum.bot = p ∧
      (modelCat E.ext).comp ((globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot p t K m) hd)
        (globeCyl hΘ Φ hΦ htot n).datum.top = t :=
  ⟨((globeCyl hΘ Φ hΦ htot n).lift_carries _ hd).1, ((globeCyl hΘ Φ hΦ htot n).lift_carries _ hd).2.1⟩

/-- **Morphisms out of the cylinder of a globe**, the boundary (blueprint
`lem:globe-datum-of-homotopy`). If `K ∘ β = p ∘ b_n` and `K ∘ θ = t ∘ b_n`, the lift `G` of
`Ξ̄_{p,t}(K, m)` satisfies `G ∘ K_C = K`: `G ∘ (b_n)_♯` is the lift of the datum pulled back along
`b_n` (`lem:pair-cylinder-map-lift` (b)), and `K` carries the datum of `Cyl(∂D^n, ∅)` to it: on the
bottom and the top by the hypotheses, and at a component by `lem:globe-extension-datum` (a). -/
theorem extensionLift_comp_bdry (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp t ((boundaryInclusionFamily E.ext).map n))
    (hd : IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)) :
    (modelCat E.ext).comp ((globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot p t K m) hd)
      (bdryCylIncl hΘ Φ hΦ htot n) = K := by
  refine Eq.trans ((complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)).lift_comp_mapAlong
    (complexCyl hΘ Φ hΦ htot (tableRepComplex E.ext (Table.point n)))
    ((boundaryInclusionFamily E.ext).map n) (RelComplex.isMorphismUnder_emptyPair _)
    (complexCyl_compatible hΘ Φ hΦ htot _) (extensionDatum hΘ Φ hΦ htot p t K m) hd) ?_
  refine ((complexCyl hΘ Φ hΦ htot (bdryComplex E.ext n)).lift_unique _ _ K
    ⟨?_, ?_, fun c hc => ?_⟩).symm
  · exact hb
  · exact ht
  -- The components: the value of the datum at `b_n(z_c)` is that of `K` at `z_c`.
  exact (congrArg (fun o => Option.getD o (O.identity Y (p.app _ (((boundaryInclusionFamily E.ext).map
    n).app _ ((bdryComplex E.ext n).pres.cellOf c).2))))
    (Eq.trans (value_extensionDatum_bdryIncl hΘ Φ hΦ htot p t K m c) (value_cellOf hΘ Φ _ c hc))).symm

/-- The value at an attached cell `z_a` of a datum carried from the datum `d_C` of `Cyl(D^n, ∅)` by
a morphism `G`: the image of the canonical cell at `z_a` under `G` is the component of the datum at
`a`. No node of its own. -/
theorem map_value_of_carries (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (d : PairCylDatum (tableRepComplex E.ext (Table.point n)).emptyPair Y)
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y)
    (hG : (globeCyl hΘ Φ hΦ htot n).datum.Carries d G)
    (a : (tableRepComplex E.ext (Table.point n)).pres.Idx) :
    ∀ (s : Σ k : Nat, (globeModel E.ext n).val.Cell k)
      (_ : s = (tableRepComplex E.ext (Table.point n)).pres.cellOf a)
      (c : (globeCyl hΘ Φ hΦ htot n).cx.model.val.Cell (s.1 + 1)),
      value hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum s.2 = some c → value hΘ Φ d s.2 = some (G.app _ c) := by
  intro s hs c hc
  subst hs
  have hv : value hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum
      ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2
        = some ((globeCyl hΘ Φ hΦ htot n).datum.comp a (fun h => h)) :=
    value_cellOf hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum a (fun h => h)
  have hcv : c = (globeCyl hΘ Φ hΦ htot n).datum.comp a (fun h => h) :=
    Option.some.inj (Eq.trans hc.symm hv)
  subst hcv
  exact Eq.trans (value_cellOf hΘ Φ d a (fun h => h)) (congrArg some (hG.2.2 a (fun h => h)).symm)

/-- **Morphisms out of the cylinder of a globe**, the middle cell (blueprint
`lem:globe-datum-of-homotopy`). The lift `G` of `Ξ̄_{p,t}(K, m)` sends the generic middle cell
`ν_{γ_n}` to `m`: it carries the datum of the cylinder to `Ξ̄_{p,t}(K, m)`, whose value at `γ_n` is
`m`. -/
theorem extensionLift_globeMid (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext} (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hd : IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot p t K m)) :
    ((globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot p t K m) hd).app _
      (globeMid hΘ Φ hΦ htot n) = m := by
  refine Exists.elim (globeComplex_attached (E := E.ext) n).1 (fun a ha => ?_)
  refine Exists.elim (exists_value_of_cellOf hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum a (fun h => h) ha)
    (fun v hv => ?_)
  have hmid : globeMid hΘ Φ hΦ htot n = v := congrArg (fun o => Option.getD o _) hv
  have h := map_value_of_carries hΘ Φ hΦ htot _ _ ((globeCyl hΘ Φ hΦ htot n).lift_carries _ hd) a
    ⟨n, globeCell E.ext n⟩ ha.symm v hv
  rw [value_extensionDatum_globeCell] at h
  rw [hmid]
  exact (Option.some.inj h).symm

/-! ### Every morphism is a lift -/

/-- **Every morphism out of the cylinder of a globe is a lift**, hypothesis (i) (blueprint
`lem:globe-datum-of-morphism`). For every morphism `G : Cyl(D^n, ∅) → Y`,
`(G ∘ K_C) ∘ β = (G ∘ β) ∘ b_n` and `(G ∘ K_C) ∘ θ = (G ∘ θ) ∘ b_n`: `K_C ∘ β = β ∘ b_n` and
`K_C ∘ θ = θ ∘ b_n` (`lem:complex-cylinder-maps` (a)). -/
theorem comp_bdryCylIncl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y) :
    (modelCat E.ext).comp ((modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n))
        (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot)
          ((boundaryInclusionFamily E.ext).map n) ∧
    (modelCat E.ext).comp ((modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n))
        (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top)
          ((boundaryInclusionFamily E.ext).map n) :=
  ⟨Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp G)
    (complexCylMap_comp_bot hΘ Φ hΦ htot _)) ((modelCat E.ext).assoc _ _ _).symm),
   Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp G)
    (complexCylMap_comp_top hΘ Φ hΦ htot _)) ((modelCat E.ext).assoc _ _ _).symm)⟩

/-- **Every morphism out of the cylinder of a globe is a lift**, hypothesis (ii) (blueprint
`lem:globe-datum-of-morphism`). For every morphism `G : Cyl(D^n, ∅) → Y`, `G(ν_{γ_n})` runs from
`((G ∘ β)(γ_n))^{G ∘ K_C}` to `(G ∘ θ)(γ_n)`: apply `G` to `lem:generic-middle-cell` and use
`lem:boundary-conjugate-natural`. -/
theorem globeMid_map (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y) :
    Y.val.src (G.app _ (globeMid hΘ Φ hΦ htot n))
        = bdryConj hΘ Φ hΦ htot ((modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n)) (Nat.le_refl n)
          (((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot).app _ (globeCell E.ext n)) ∧
      Y.val.tgt (G.app _ (globeMid hΘ Φ hΦ htot n))
        = ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top).app _ (globeCell E.ext n) :=
  ⟨Eq.trans (Presheaf.map_src G _).symm (Eq.trans (congrArg (G.app _) (globeMid_src hΘ Φ hΦ htot n))
    (map_bdryConj hΘ Φ hΦ htot (bdryCylIncl hΘ Φ hΦ htot n) G _
      (comp_bot_homOfCell _ _ _ (complexCylMap_comp_bot hΘ Φ hΦ htot _)))),
   Eq.trans (Presheaf.map_tgt G _).symm (congrArg (G.app _) (globeMid_tgt hΘ Φ hΦ htot n))⟩

/-- `G` carries the canonical cell of `Cyl(D^n, ∅)` at an attached cell `z` to the component of
`Ξ̄_{G ∘ β, G ∘ θ}(G ∘ K_C, G(ν_{γ_n}))` at `z`: at `γ_n` the canonical cell is `ν_{γ_n}`, and at a
proper face `ε_{k,n}^* γ_n = b_n(c^k_{ε,n})` it is the image under `K_C` of the canonical cell of
`Cyl(∂D^n, ∅)` at `c^k_{ε,n}` (`lem:complex-cylinder-maps` (b)), which `G` sends to `λ_{G ∘ K_C}` there.
A step of the proof of `lem:globe-datum-of-morphism`; no node of its own. -/
theorem map_value_globeCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y)
    (s : Σ k : Nat, (globeModel E.ext n).val.Cell k)
    (hs : s = ⟨n, globeCell E.ext n⟩ ∨ ∃ (k : Nat) (hk : k < n) (ε : Globe.Face),
      s = ⟨k, cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)⟩)
    (c : (globeCyl hΘ Φ hΦ htot n).cx.model.val.Cell (s.1 + 1))
    (hc : value hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum s.2 = some c) :
    G.app _ c = extensionComp hΘ Φ hΦ htot ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot)
      ((modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n)) (G.app _ (globeMid hΘ Φ hΦ htot n))
      s.1 s.2 := by
  cases hs with
  | inl h =>
    subst h
    have hmid : globeMid hΘ Φ hΦ htot n = c := congrArg (fun o => Option.getD o _) hc
    exact Eq.trans (congrArg (G.app _) hmid.symm) (extensionComp_self hΘ Φ hΦ htot _ _ _ _).symm
  | inr h =>
    refine Exists.elim h (fun k hk => Exists.elim hk (fun hk' hε => Exists.elim hε (fun ε he => ?_)))
    subst he
    refine Exists.elim (exists_value_bdryGlobCell hΘ Φ (bdryCyl hΘ Φ hΦ htot n).datum k hk' ε)
      (fun ν hν => ?_)
    have hval := value_complexCylMap hΘ Φ hΦ htot (Z := bdryComplex E.ext n)
      (Z' := tableRepComplex E.ext (Table.point n)) ((boundaryInclusionFamily E.ext).map n) hν
    rw [bdryIncl_bdryGlobCell n k hk' ε] at hval
    have hcv : c = (bdryCylIncl hΘ Φ hΦ htot n).app _ ν := Option.some.inj (Eq.trans hc.symm hval)
    exact Eq.trans (congrArg (G.app _) hcv) (Eq.trans
      (bdryConjFamily_cellFace hΘ Φ hΦ htot ((modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n))
        hk' ε hν ((tableRepComplex E.ext (Table.point n)).not_mem_emptyPair _)).symm
      (extensionComp_lt hΘ Φ hΦ htot _ _ _ hk' _).symm)

/-- **Every morphism out of the cylinder of a globe is a lift** (blueprint
`lem:globe-datum-of-morphism`). Every morphism of models `G : Cyl(D^n, ∅) → Y` is the lift of
`Ξ̄_{p,t}(K, m)` for its own data `p = G ∘ β`, `t = G ∘ θ`, `K = G ∘ K_C` and `m = G(ν_{γ_n})`,
which satisfy (i) and (ii) (`comp_bdryCylIncl`, `globeMid_map`): `G` carries the datum of the
cylinder to that datum (`map_value_globeCyl`), and `lem:pair-cylinder-values` (b) concludes. -/
theorem eq_lift_extensionDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {n : Nat} {Y : Mod E.ext}
    (G : (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model Y) :
    G = (globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot
        ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.bot)
        ((modelCat E.ext).comp G (globeCyl hΘ Φ hΦ htot n).datum.top)
        ((modelCat E.ext).comp G (bdryCylIncl hΘ Φ hΦ htot n)) (G.app _ (globeMid hΘ Φ hΦ htot n)))
      (isCompatible_extensionDatum hΘ Φ hΦ htot _ _ _ _ (comp_bdryCylIncl hΘ Φ hΦ htot G).1
        (comp_bdryCylIncl hΘ Φ hΦ htot G).2 (globeMid_map hΘ Φ hΦ htot G).1
        (globeMid_map hΘ Φ hΦ htot G).2) := by
  refine (globeCyl hΘ Φ hΦ htot n).lift_unique _ _ G ⟨rfl, rfl, fun a ha => ?_⟩
  have hv : value hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum
      ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2
        = some ((globeCyl hΘ Φ hΦ htot n).datum.comp a ha) :=
    value_cellOf hΘ Φ (globeCyl hΘ Φ hΦ htot n).datum a ha
  exact map_value_globeCyl hΘ Φ hΦ htot G _ (globeComplex_cellOf n a) _ hv

/-! ### Naturality -/

/-- **Naturality of the lifts of cylinder data of a globe**, the image datum is compatible (blueprint
`lem:globe-datum-natural`). Under the hypotheses of `isCompatible_extensionDatum`, for a
morphism of models `g : Y → Y'` the data `g ∘ p`, `g ∘ t`, `g ∘ K` and `g(m)` satisfy (i) and (ii), so
`Ξ̄_{g ∘ p, g ∘ t}(g ∘ K, g(m))` is compatible: (ii) by `lem:boundary-conjugate-natural`. -/
theorem isCompatible_extensionDatum_map (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y Y' : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp t ((boundaryInclusionFamily E.ext).map n))
    (hms : Y.val.src m = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n)))
    (hmt : Y.val.tgt m = t.app _ (globeCell E.ext n)) (g : (modelCat E.ext).Hom Y Y') :
    IsCompatible hΘ Φ (extensionDatum hΘ Φ hΦ htot ((modelCat E.ext).comp g p)
      ((modelCat E.ext).comp g t) ((modelCat E.ext).comp g K) (g.app _ m)) :=
  isCompatible_extensionDatum hΘ Φ hΦ htot _ _ _ _
    (Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp g) hb)
      ((modelCat E.ext).assoc _ _ _).symm))
    (Eq.trans ((modelCat E.ext).assoc _ _ _) (Eq.trans (congrArg ((modelCat E.ext).comp g) ht)
      ((modelCat E.ext).assoc _ _ _).symm))
    (Eq.trans (Presheaf.map_src g m).symm (Eq.trans (congrArg (g.app _) hms)
      (map_bdryConj hΘ Φ hΦ htot K g _ (comp_bot_homOfCell K _ p hb))))
    (Eq.trans (Presheaf.map_tgt g m).symm (congrArg (g.app _) hmt))

/-- **Naturality of the lifts of cylinder data of a globe** (blueprint `lem:globe-datum-natural`).
Under the hypotheses of `isCompatible_extensionDatum_map`, `g ∘ lift(Ξ̄_{p,t}(K, m))` is the lift of
`Ξ̄_{g ∘ p, g ∘ t}(g ∘ K, g(m))`: it carries the datum of the cylinder there, on the components by
`map_extensionComp`. -/
theorem comp_lift_extensionDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) {n : Nat} {Y Y' : Mod E.ext}
    (p t : (modelCat E.ext).Hom (globeModel E.ext n) Y)
    (K : (modelCat E.ext).Hom (bdryCyl hΘ Φ hΦ htot n).cx.model Y) (m : Y.val.Cell (n + 1))
    (hb : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.bot
      = (modelCat E.ext).comp p ((boundaryInclusionFamily E.ext).map n))
    (ht : (modelCat E.ext).comp K (bdryCyl hΘ Φ hΦ htot n).datum.top
      = (modelCat E.ext).comp t ((boundaryInclusionFamily E.ext).map n))
    (hms : Y.val.src m = bdryConj hΘ Φ hΦ htot K (Nat.le_refl n) (p.app _ (globeCell E.ext n)))
    (hmt : Y.val.tgt m = t.app _ (globeCell E.ext n)) (g : (modelCat E.ext).Hom Y Y') :
    (modelCat E.ext).comp g ((globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot p t K m)
        (isCompatible_extensionDatum hΘ Φ hΦ htot p t K m hb ht hms hmt))
      = (globeCyl hΘ Φ hΦ htot n).lift (extensionDatum hΘ Φ hΦ htot ((modelCat E.ext).comp g p)
          ((modelCat E.ext).comp g t) ((modelCat E.ext).comp g K) (g.app _ m))
        (isCompatible_extensionDatum_map hΘ Φ hΦ htot p t K m hb ht hms hmt g) := by
  refine (globeCyl hΘ Φ hΦ htot n).lift_unique _ _ _ ⟨?_, ?_, fun a ha => ?_⟩
  · exact Eq.trans ((modelCat E.ext).assoc _ _ _)
      (congrArg ((modelCat E.ext).comp g) (extensionLift_comp_bot_top hΘ Φ hΦ htot p t K m _).1)
  · exact Eq.trans ((modelCat E.ext).assoc _ _ _)
      (congrArg ((modelCat E.ext).comp g) (extensionLift_comp_bot_top hΘ Φ hΦ htot p t K m _).2)
  · exact Eq.trans (congrArg (g.app _) (((globeCyl hΘ Φ hΦ htot n).lift_carries _ _).2.2 a ha))
      (map_extensionComp hΘ Φ hΦ htot p K m g _ _)

end HomotopyHypothesis.GlobeCylinders
