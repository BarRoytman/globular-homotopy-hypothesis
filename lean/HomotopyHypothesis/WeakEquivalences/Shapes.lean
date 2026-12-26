import HomotopyHypothesis.BallLifting.Operations
import HomotopyHypothesis.SourceAttachments.Pushout
import HomotopyHypothesis.SourceAttachments.Retraction

/-!
# The ball shapes of models

This file formalizes the section "Ball shapes of models" (`sec:weakequiv-shapes`) of the blueprint
chapter "Weak equivalences" (`ch:weakequiv`). For a globular extension `E` it defines the target
inclusions `k_n : D^n → D^{n+1}` and their family `J_τ` (`targetInclusion`, `targetInclusionFamily`,
`def:target-inclusion`) and the hemispheres
`h^σ, h^τ : D^n → S` of a boundary model `(S, u)` of dimension `n + 1` (`bdryHemiSrc`,
`bdryHemiTgt`, `def:hemisphere-maps`); proves that a boundary model of dimension `0` is initial
(`isInitial_of_isBoundaryModel_zero`, `lem:boundary-model-initial`), that the boundary inclusion
after the hemispheres is the source and the target inclusion (`bdryIncl_comp_bdryHemiSrc`,
`bdryIncl_comp_bdryHemiTgt`, `lem:hemisphere-boundary-inclusion`), and that a boundary model of
dimension `n + 1` with its hemispheres is a pushout of the boundary inclusion of dimension `n`
along itself (`isPushout_bdryHemi`, `lem:boundary-model-pushout`); and assembles the ball shapes of
`Mod(E)` (`modelBallShapes`, `def:model-ball-shapes`), reads their cells as cells of models
(`isCellFromTo_modelBallShapes_iff`, `lem:model-ball-cell`), and gives them operations from
composition operations (`modelBallOps`, `def:model-ball-operations`).

The formalization follows the blueprint. The lemmas are stated for arbitrary boundary models; the
ball shapes use the constructed boundary models `∂D^n` of `def:boundary-model-construction`. The
lemmas `IsBoundaryModel.hom_ext`, `bdryMap_comp_bdryIncl`, `comp_sourceInclusion`,
`comp_targetInclusion` and `homOfCell_eq_iff` have no blueprint node: they read
`lem:globe-model-represents` and `def:boundary-model` at a morphism.

## Background

For an `n`-cell `x` of a presheaf, `homOfCell x : D^n → X` is the morphism `x̃` naming `x`, and
`cellOfHom g = g(γ_n)` is the cell named by `g : D^n → X` (`Models/Boundary.lean`,
`def:globe-model-maps`); the two are inverse (`lem:globe-model-represents`), and
`g ∘ x̃ = (g x)~` (`comp_homOfCell`, `Lifting/Models.lean`). `IsBoundaryModel S n u` says that
every boundary datum `β` of dimension `n` of a model `Y` is `g(u)` for exactly one morphism of
models `g : S → Y` (`def:boundary-model`); `bdryIncl h : S → D^n` is its boundary inclusion, with
`(bdryIncl h)(u) = ∂γ_n` (`def:boundary-inclusion`, `bdryIncl_bdry`). `bdryModel E n` with
`bdryModelBdry E n` is the constructed boundary model `(∂D^n, u_n)`
(`def:boundary-model-construction`). `sourceInclusion E n = (src γ_{n+1})~` is the source inclusion
`j_n` (`SourceAttachments/Attach.lean`, `def:source-inclusion`), which attaches `γ_{n+1}` along
`γ_n` (`attachesAlongSources_sourceInclusion`); for composition operations `O`,
`AttachesAlongSources.retraction O` is the canonical retraction of an attachment along sources
(`SourceAttachments/Retraction.lean`, `def:canonical-retraction`). Ball shapes, cells and
operations are those of the chapter "Homotopy lifting for balls" (`BallLifting/Shapes.lean`,
`BallLifting/Operations.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The target inclusion** (blueprint `def:target-inclusion`). For `n ≥ 0`, the morphism of
models `k_n : D^n → D^{n+1}` naming the target of the generic `(n+1)`-cell of `D^{n+1}`. -/
def targetInclusion (E : GlobularExtension) (n : Nat) :
    (modelCat E).Hom (globeModel E n) (globeModel E (n + 1)) :=
  homOfCell ((globeModel E (n + 1)).val.tgt (globeCell E (n + 1)))

/-- **The family `J_τ` of the target inclusions** (blueprint `def:target-inclusion`, second
declaration): the family of morphisms of models indexed by the natural numbers whose member at `n`
is the target inclusion `k_n : D^n → D^{n+1}`. -/
def targetInclusionFamily (E : GlobularExtension) : MorphismFamily (modelCat E) where
  Index := Nat
  src := globeModel E
  tgt n := globeModel E (n + 1)
  map := targetInclusion E

/-- **The hemispheres of a boundary model** (blueprint `def:hemisphere-maps`, the source
hemisphere). For a model `S` and a boundary datum `u = (c, c')` of `S` of dimension `n + 1`, the
morphism `h^σ = c̃ : D^n → S` naming `c`. -/
def bdryHemiSrc {S : Mod E} {n : Nat} (u : S.val.Bdry (n + 1)) :
    (modelCat E).Hom (globeModel E n) S :=
  homOfCell (Presheaf.PairOf.src (show S.val.PairOf n from u))

/-- **The hemispheres of a boundary model** (blueprint `def:hemisphere-maps`, the target
hemisphere). For a model `S` and a boundary datum `u = (c, c')` of `S` of dimension `n + 1`, the
morphism `h^τ = c̃' : D^n → S` naming `c'`. -/
def bdryHemiTgt {S : Mod E} {n : Nat} (u : S.val.Bdry (n + 1)) :
    (modelCat E).Hom (globeModel E n) S :=
  homOfCell (Presheaf.PairOf.tgt (show S.val.PairOf n from u))

/-- Two morphisms of models out of a boundary model `(S, u)` with the same value at `u` are equal
(no blueprint node; the uniqueness clause of `def:boundary-model`). -/
theorem IsBoundaryModel.hom_ext {S Y : Mod E} {n : Nat} {u : S.val.Bdry n}
    (h : IsBoundaryModel S n u) (g₁ g₂ : (modelCat E).Hom S Y)
    (he : Presheaf.Bdry.map g₁ n u = Presheaf.Bdry.map g₂ n u) : g₁ = g₂ :=
  Exists.elim (h.universal Y (Presheaf.Bdry.map g₂ n u))
    (fun _ hg => Eq.trans (hg.right g₁ he) (hg.right g₂ rfl).symm)

/-- `(z̃ ∘ j)(u) = ∂z` for the boundary inclusion `j` of a boundary model `(S, u)` of dimension `n`
and an `n`-cell `z` of a model (no blueprint node; `def:boundary-inclusion` read at `u`). -/
theorem bdryMap_comp_bdryIncl {S Y : Mod E} {n : Nat} {u : S.val.Bdry n}
    (h : IsBoundaryModel S n u) (z : Y.val.Cell n) :
    Presheaf.Bdry.map ((modelCat E).comp (homOfCell z) (bdryIncl h)) n u = Y.val.bdryOf n z := by
  refine Eq.trans (Presheaf.Bdry.map_comp (homOfCell z) (bdryIncl h) n u) ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (homOfCell z) n) (bdryIncl_bdry h)) ?_
  refine Eq.trans (Presheaf.bdryOf_map (homOfCell z) n (globeCell E n)) ?_
  exact congrArg (Y.val.bdryOf n) (homOfCell_globeCell z)

/-- **Boundary models of dimension `0` are initial** (blueprint `lem:boundary-model-initial`): if
`(S, u)` is a boundary model of dimension `0`, then `S` is an initial object of `Mod(E)`. A
boundary datum of dimension `0` is the point, so every morphism `S → Y` carries `u` to it. -/
theorem isInitial_of_isBoundaryModel_zero {S : Mod E} {u : S.val.Bdry 0}
    (h : IsBoundaryModel S 0 u) : IsInitial (modelCat E) S := by
  intro Y
  obtain ⟨g, _, hg⟩ := h.universal Y ()
  exact ⟨g, fun g' => hg g' rfl⟩

/-- **The boundary inclusion after the hemispheres** (blueprint
`lem:hemisphere-boundary-inclusion`, source): for a boundary model `(S, u)` of dimension `n + 1`
with boundary inclusion `j`, `j ∘ h^σ = j_n`. Both name `src(γ_{n+1})`, since `j(u) = ∂γ_{n+1}`. -/
theorem bdryIncl_comp_bdryHemiSrc {S : Mod E} {n : Nat} {u : S.val.Bdry (n + 1)}
    (h : IsBoundaryModel S (n + 1) u) :
    (modelCat E).comp (bdryIncl h) (bdryHemiSrc u) = sourceInclusion E n :=
  Eq.trans (comp_homOfCell (bdryIncl h) _)
    (congrArg (fun p : (globeModel E (n + 1)).val.PairOf n => homOfCell p.src) (bdryIncl_bdry h))

/-- **The boundary inclusion after the hemispheres** (blueprint
`lem:hemisphere-boundary-inclusion`, target): for a boundary model `(S, u)` of dimension `n + 1`
with boundary inclusion `j`, `j ∘ h^τ = k_n`. Both name `tgt(γ_{n+1})`. -/
theorem bdryIncl_comp_bdryHemiTgt {S : Mod E} {n : Nat} {u : S.val.Bdry (n + 1)}
    (h : IsBoundaryModel S (n + 1) u) :
    (modelCat E).comp (bdryIncl h) (bdryHemiTgt u) = targetInclusion E n :=
  Eq.trans (comp_homOfCell (bdryIncl h) _)
    (congrArg (fun p : (globeModel E (n + 1)).val.PairOf n => homOfCell p.tgt) (bdryIncl_bdry h))

/-- **A boundary model is a pushout of two globes** (blueprint `lem:boundary-model-pushout`): for
a boundary model `(S, u)` of dimension `n + 1` and a boundary model `(S', u')` of dimension `n`
with boundary inclusion `j : S' → D^n`, the hemispheres `h^σ, h^τ : D^n → S` make `S` a pushout of
`j` along `j`.

Proof. Commutativity: `h^σ ∘ j` and `h^τ ∘ j` carry `u'` to the boundaries of the two members of
`u`, which are equal since the members are parallel. Universal property: for `a₁, a₂ : D^n → Z`
with `a₁ ∘ j = a₂ ∘ j`, the cells `a₁(γ_n)` and `a₂(γ_n)` have the same boundary, so they form a
boundary datum `β` of dimension `n + 1`; the morphism `m : S → Z` with `m(u) = β` satisfies
`m ∘ h^σ = a₁` and `m ∘ h^τ = a₂`, and any such morphism carries `u` to `β`. -/
theorem isPushout_bdryHemi {S S' : Mod E} {n : Nat} {u : S.val.Bdry (n + 1)} {u' : S'.val.Bdry n}
    (hS : IsBoundaryModel S (n + 1) u) (hS' : IsBoundaryModel S' n u') :
    IsPushout (bdryIncl hS') (bdryIncl hS') (bdryHemiSrc u) (bdryHemiTgt u) := by
  refine ⟨hS'.hom_ext _ _ ?_, fun Z a₁ a₂ ha => ?_⟩
  · -- Commutativity: both sides carry `u'` to the common boundary of the members of `u`.
    refine Eq.trans (bdryMap_comp_bdryIncl hS' _) ?_
    refine Eq.trans ?_ (bdryMap_comp_bdryIncl hS' _).symm
    exact Presheaf.bdryOf_eq_of_parallel n _ _ (show S.val.PairOf n from u).parallel
  · -- The parallel pair `(a₁(γ_n), a₂(γ_n))`.
    have hbd : ∀ a : (modelCat E).Hom (globeModel E n) Z,
        Z.val.bdryOf n (cellOfHom a)
          = Presheaf.Bdry.map ((modelCat E).comp a (bdryIncl hS')) n u' :=
      fun a => Eq.trans (bdryMap_comp_bdryIncl hS' (cellOfHom a)).symm
        (congrArg (fun t => Presheaf.Bdry.map ((modelCat E).comp t (bdryIncl hS')) n u')
          (homOfCell_cellOfHom a))
    have hpar : Z.val.Parallel n (cellOfHom a₁) (cellOfHom a₂) :=
      Presheaf.parallel_of_bdryOf_eq n _ _
        (Eq.trans (hbd a₁) (Eq.trans (congrArg (fun t => Presheaf.Bdry.map t n u') ha)
          (hbd a₂).symm))
    obtain ⟨m, hm, hmu⟩ := hS.universal Z (⟨cellOfHom a₁, cellOfHom a₂, hpar⟩ : Z.val.PairOf n)
    refine ⟨m, ⟨?_, ?_⟩, fun m' h₁ h₂ => hmu m' ?_⟩
    · -- `m ∘ h^σ = (m(c))~ = (a₁(γ_n))~ = a₁`.
      refine Eq.trans (comp_homOfCell m _) ?_
      exact Eq.trans (congrArg (fun p : Z.val.PairOf n => homOfCell p.src) hm)
        (homOfCell_cellOfHom a₁)
    · -- `m ∘ h^τ = (m(c'))~ = (a₂(γ_n))~ = a₂`.
      refine Eq.trans (comp_homOfCell m _) ?_
      exact Eq.trans (congrArg (fun p : Z.val.PairOf n => homOfCell p.tgt) hm)
        (homOfCell_cellOfHom a₂)
    · -- A morphism `m'` with these composites carries `u` to `(a₁(γ_n), a₂(γ_n))`.
      refine Presheaf.PairOf.ext ?_ ?_
      · refine Eq.trans (homOfCell_globeCell (m'.app _ _)).symm ?_
        exact congrArg cellOfHom (Eq.trans (comp_homOfCell m' _).symm h₁)
      · refine Eq.trans (homOfCell_globeCell (m'.app _ _)).symm ?_
        exact congrArg cellOfHom (Eq.trans (comp_homOfCell m' _).symm h₂)

/-- **The ball shapes of models** (blueprint `def:model-ball-shapes`): for a globular extension
`E`, the ball shapes on `Mod(E)` with spheres the boundary models `∂D^n`, balls the globe models
`D^n`, boundary inclusions `b_n`, source inclusions `j_n`, target inclusions `k_n`, and hemispheres
those of `(∂D^{n+1}, u_{n+1})`. -/
noncomputable def modelBallShapes (E : GlobularExtension) : BallShapes (modelCat E) where
  sphere := bdryModel E
  ball := globeModel E
  bdry n := (boundaryInclusionFamily E).map n
  src := sourceInclusion E
  tgt := targetInclusion E
  hemiSrc n := bdryHemiSrc (bdryModelBdry E (n + 1))
  hemiTgt n := bdryHemiTgt (bdryModelBdry E (n + 1))
  bdry_comp_hemiSrc n := bdryIncl_comp_bdryHemiSrc (isBoundaryModel_bdryModel E (n + 1))
  bdry_comp_hemiTgt n := bdryIncl_comp_bdryHemiTgt (isBoundaryModel_bdryModel E (n + 1))
  sphere_initial := isInitial_of_isBoundaryModel_zero (isBoundaryModel_bdryModel E 0)
  isPushout n :=
    isPushout_bdryHemi (isBoundaryModel_bdryModel E (n + 1)) (isBoundaryModel_bdryModel E n)

/-- `H ∘ j_n` names the source of the cell named by `H : D^{n+1} → Z` (no blueprint node;
`lem:globe-model-represents` at the source inclusion). -/
theorem comp_sourceInclusion {Z : Mod E} {n : Nat} (H : (modelCat E).Hom (globeModel E (n + 1)) Z) :
    (modelCat E).comp H (sourceInclusion E n) = homOfCell (Z.val.src (cellOfHom H)) :=
  Eq.trans (congrArg (fun t => (modelCat E).comp t (sourceInclusion E n))
    (homOfCell_cellOfHom H).symm) (homOfCell_comp_sourceInclusion (cellOfHom H))

/-- `H ∘ k_n` names the target of the cell named by `H : D^{n+1} → Z` (no blueprint node;
`lem:globe-model-represents` at the target inclusion). -/
theorem comp_targetInclusion {Z : Mod E} {n : Nat} (H : (modelCat E).Hom (globeModel E (n + 1)) Z) :
    (modelCat E).comp H (targetInclusion E n) = homOfCell (Z.val.tgt (cellOfHom H)) := by
  refine Eq.trans (congrArg (fun t => (modelCat E).comp t (targetInclusion E n))
    (homOfCell_cellOfHom H).symm) ?_
  refine Eq.trans (comp_homOfCell (homOfCell (cellOfHom H)) _) (congrArg homOfCell ?_)
  -- `(Hγ)~(tgt γ_{n+1}) = tgt((Hγ)~(γ_{n+1})) = tgt(Hγ)`.
  refine Eq.trans (Presheaf.map_tgt (homOfCell (cellOfHom H)) (globeCell E (n + 1))) ?_
  exact congrArg Z.val.tgt (homOfCell_globeCell (cellOfHom H))

/-- `x̃ = c` exactly when `x = c(γ_n)` (no blueprint node; `lem:globe-model-represents`). -/
theorem homOfCell_eq_iff {Z : Mod E} {n : Nat} (x : Z.val.Cell n)
    (c : (modelCat E).Hom (globeModel E n) Z) : homOfCell x = c ↔ x = cellOfHom c :=
  ⟨fun h => Eq.trans (cellOfHom_homOfCell x).symm (congrArg cellOfHom h),
    fun h => Eq.trans (congrArg homOfCell h) (homOfCell_cellOfHom c)⟩

/-- **Cells of the ball shapes of models** (blueprint `lem:model-ball-cell`): for a model `Z`,
`H : D^{n+1} → Z` and `c, c' : D^n → Z`, `H` is a cell from `c` to `c'` for the ball shapes of
models exactly when the `(n+1)`-cell `H(γ_{n+1})` runs from `c(γ_n)` to `c'(γ_n)`. -/
theorem isCellFromTo_modelBallShapes_iff {Z : Mod E} {n : Nat}
    (H : (modelCat E).Hom (globeModel E (n + 1)) Z) (c c' : (modelCat E).Hom (globeModel E n) Z) :
    (modelBallShapes E).IsCellFromTo H c c' ↔
      Z.val.src (cellOfHom H) = cellOfHom c ∧ Z.val.tgt (cellOfHom H) = cellOfHom c' := by
  have e₁ : (modelCat E).comp H (sourceInclusion E n) = c ↔ Z.val.src (cellOfHom H) = cellOfHom c :=
    Eq.mpr (congrArg (fun t => (t = c ↔ _)) (comp_sourceInclusion H)) (homOfCell_eq_iff _ c)
  have e₂ : (modelCat E).comp H (targetInclusion E n) = c' ↔
      Z.val.tgt (cellOfHom H) = cellOfHom c' :=
    Eq.mpr (congrArg (fun t => (t = c' ↔ _)) (comp_targetInclusion H)) (homOfCell_eq_iff _ c')
  exact ⟨fun h => ⟨e₁.mp h.left, e₂.mp h.right⟩, fun h => ⟨e₁.mpr h.left, e₂.mpr h.right⟩⟩

/-- **The operations of models** (blueprint `def:model-ball-operations`): for composition
operations `O` on `E`, the operations on the ball shapes of models with degeneracies the canonical
retractions `r_{j_n} : D^{n+1} → D^n` of the source inclusions, concatenation by the composite
`h₂ ∗_n h₁` of two `(n+1)`-cells and reversal by the reversal of a cell, both computed with `O`. -/
noncomputable def modelBallOps (O : CompositionOps E) : BallOperations (modelBallShapes E) where
  degen n := (attachesAlongSources_sourceInclusion E n).retraction O
  degen_comp_src n := (attachesAlongSources_sourceInclusion E n).retraction_comp O
  degen_comp_tgt n := by
    -- `r(k_n(γ_n)) = r(tgt γ_{n+1}) = γ_n`, the source of the attached cell.
    refine Eq.trans (comp_homOfCell _ _) ?_
    refine Eq.trans (congrArg homOfCell
      ((attachesAlongSources_sourceInclusion E n).retraction_tgt O ())) ?_
    exact homOfCell_cellOfHom ((modelCat E).id (globeModel E n))
  concat := by
    intro Z n c c' c'' H₁ H₂ h₁ h₂
    have k₁ := (isCellFromTo_modelBallShapes_iff H₁ c c').mp h₁
    have k₂ := (isCellFromTo_modelBallShapes_iff H₂ c' c'').mp h₂
    -- The composite `h₂ ∗_n h₁` of the two cells, defined since `src h₂ = c' γ = tgt h₁`.
    have hc : Z.val.src (cellOfHom H₂) = Z.val.tgt (cellOfHom H₁) := Eq.trans k₂.left k₁.right.symm
    refine ⟨homOfCell (O.whiskerL Z (Nat.lt_succ_self n) (cellOfHom H₂) (cellOfHom H₁)),
      (isCellFromTo_modelBallShapes_iff _ c c'').mpr ⟨?_, ?_⟩⟩
    · refine Eq.trans (congrArg Z.val.src (cellOfHom_homOfCell _)) ?_
      exact Eq.trans (O.whiskerL_src_base Z _ _ hc) k₁.left
    · refine Eq.trans (congrArg Z.val.tgt (cellOfHom_homOfCell _)) ?_
      exact Eq.trans (O.whiskerL_tgt_base Z _ _ hc) k₂.right
  reverse := by
    intro Z n c c' H h
    have k := (isCellFromTo_modelBallShapes_iff H c c').mp h
    refine ⟨homOfCell (O.reversal Z (cellOfHom H)),
      (isCellFromTo_modelBallShapes_iff _ c' c).mpr ⟨?_, ?_⟩⟩
    · refine Eq.trans (congrArg Z.val.src (cellOfHom_homOfCell _)) ?_
      exact Eq.trans (O.reversal_src Z _) k.right
    · refine Eq.trans (congrArg Z.val.tgt (cellOfHom_homOfCell _)) ?_
      exact Eq.trans (O.reversal_tgt Z _) k.left

end HomotopyHypothesis.Model
