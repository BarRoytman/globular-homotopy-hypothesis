import HomotopyHypothesis.WeakEquivalences.Shapes

/-!
# Weak equivalences of models

This file formalizes the section "The lifting criterion" (`sec:weakequiv-definition`) of the
blueprint chapter "Weak equivalences" (`ch:weakequiv`). It defines weak equivalences of models of a
globular extension by the lifting criterion (`IsWeakEquivalence`, `def:weak-equivalence`), proves
that they are the morphisms with homotopy lifting for balls for the ball shapes of models
(`isWeakEquivalence_iff_hasBallLifting`, `lem:weq-is-ball-lifting`), and derives from the general
lemmas of the chapter "Homotopy lifting for balls", over composition operations: either half of the
criterion implies the other (`isWeakEquivalence_of_cells_to_image` and
`isWeakEquivalence_of_cells_from_image`, `lem:weq-one-side`), identities are weak equivalences
(`isWeakEquivalence_id`, `lem:weq-identity`), composites of weak equivalences are weak equivalences
(`isWeakEquivalence_comp`, `lem:weq-comp`), and if `g ∘ f` and `g` are weak equivalences, so is `f`
(`isWeakEquivalence_cancel_left`, `lem:weq-cancel-left`). The results on identities and composites
are restated in `Main.lean`, and the blueprint tags of `lem:weq-identity` and `lem:weq-comp` name
the restatements.

The formalization follows the blueprint. The phrase "a cell from `c` to `c'`", which the blueprint
defines in the section's opening paragraph and not as a definition node, is written out as the two
equations `src u = c` and `tgt u = c'`. A lifting problem and the two halves of a solution are
translated between cells and morphisms once, by `bdryOf_cellOfHom_of_comp_eq`
(`Lifting/Models.lean`), `isCellFromTo_homOfCell_to_image` and `isCellFromTo_homOfCell_from_image`,
which have no blueprint node.

## Background

A model `X : Mod E` of a globular extension `E` is a presheaf `X.val` on the category of `E` with
the extension property of `def:model`; a morphism of models `X → Y` is a member of
`(modelCat E).Hom X Y`, a morphism of the underlying presheaves (`Models/Model.lean`,
`def:model-cat`), and `f.app _ x` is the image `f(x)` of a cell. The cells of a presheaf and their
sources and targets are `Presheaf.Cell`, `Presheaf.src` and `Presheaf.tgt`
(`Globular/PresheafCell.lean`, `def:presheaf-cell`). A boundary datum of dimension `n`
(`Presheaf.Bdry X n`, `def:presheaf-bdry`) is the point for `n = 0` and a parallel pair of
`m`-cells for `n = m + 1`; the boundary of an `n`-cell (`Presheaf.bdryOf`, `def:presheaf-bdry-of`)
is the point, or the pair of its source and target; `Presheaf.Bdry.map f n β` is the image `f(β)`
of a boundary datum (`def:presheaf-bdry-map`). Composition operations `O : CompositionOps E`
(`Coherator/CompositionOps.lean`, `def:composition-operations`) choose cells of `E` that compute
composites, reversals and identity cells in every model. `modelBallShapes E` are the ball shapes of
`Mod(E)` (spheres `∂D^n`, balls `D^n`, boundary inclusions `b_n`, source and target inclusions)
and `modelBallOps O` their operations (`Shapes.lean`, `def:model-ball-shapes`,
`def:model-ball-operations`); `S.HasBallLifting f` is homotopy lifting for balls
(`BallLifting/Shapes.lean`, `def:ball-lifting`). For an `n`-cell `x`, `homOfCell x : D^n → X` names
`x`, and `cellOfHom g = g(γ_n)` is the cell named by `g : D^n → X` (`def:globe-model-maps`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **Weak equivalences**, by the lifting criterion (blueprint `def:weak-equivalence`). A morphism
of models `f : X → Y` of a globular extension `E` is a weak equivalence if for every `n ≥ 0`, every
boundary datum `β` of `X` of dimension `n` and every `n`-cell `b` of `Y` with `∂b = f(β)`, there are
an `n`-cell `a` of `X` with `∂a = β`, an `(n+1)`-cell `u` of `Y` with `src u = b` and
`tgt u = f(a)`, and an `(n+1)`-cell `v` of `Y` with `src v = f(a)` and `tgt v = b`. -/
def IsWeakEquivalence {X Y : Mod E} (f : (modelCat E).Hom X Y) : Prop :=
  ∀ (n : Nat) (β : X.val.Bdry n) (b : Y.val.Cell n),
    Y.val.bdryOf n b = Presheaf.Bdry.map f n β →
      ∃ a : X.val.Cell n, X.val.bdryOf n a = β ∧
        (∃ u : Y.val.Cell (n + 1), Y.val.src u = b ∧ Y.val.tgt u = f.app _ a) ∧
        (∃ v : Y.val.Cell (n + 1), Y.val.src v = f.app _ a ∧ Y.val.tgt v = b)

/-- The defining condition of `IsWeakEquivalence`, as an equivalence for rewriting. It has no
blueprint node of its own. -/
theorem isWeakEquivalence_def {X Y : Mod E} (f : (modelCat E).Hom X Y) :
    IsWeakEquivalence f ↔ ∀ (n : Nat) (β : X.val.Bdry n) (b : Y.val.Cell n),
      Y.val.bdryOf n b = Presheaf.Bdry.map f n β →
        ∃ a : X.val.Cell n, X.val.bdryOf n a = β ∧
          (∃ u : Y.val.Cell (n + 1), Y.val.src u = b ∧ Y.val.tgt u = f.app _ a) ∧
          (∃ v : Y.val.Cell (n + 1), Y.val.src v = f.app _ a ∧ Y.val.tgt v = b) :=
  Iff.rfl

/-- `ã ∘ b_n = u` exactly when `∂a = u(u_n)`, for an `n`-cell `a` of a model `X` and a morphism
`u : ∂D^n → X` (no blueprint node; `lem:boundary-inclusion-square` with the identity of `X`). -/
theorem homOfCell_comp_bdry_eq_iff {X : Mod E} {n : Nat} (a : X.val.Cell n)
    (u : (modelCat E).Hom (bdryModel E n) X) :
    (modelCat E).comp (homOfCell a) ((modelBallShapes E).bdry n) = u ↔
      X.val.bdryOf n a = Presheaf.Bdry.map u n (bdryModelBdry E n) :=
  ⟨fun h => Eq.trans (bdryMap_homOfCell_comp_bdryIncl a).symm
      (congrArg (fun t => Presheaf.Bdry.map t n (bdryModelBdry E n)) h),
    fun h => bdryModel_hom_ext _ _ (Eq.trans (bdryMap_homOfCell_comp_bdryIncl a) h)⟩

/-- An `(n+1)`-cell `v` of `Y` from `b(γ_n)` to `f(a)` names a cell, for the ball shapes of models,
from `b` to `f ∘ ã` (no blueprint node; `lem:model-ball-cell`). It translates the half of the
lifting criterion with cells towards the image. -/
theorem isCellFromTo_homOfCell_to_image {X Y : Mod E} (f : (modelCat E).Hom X Y) {n : Nat}
    (b : (modelCat E).Hom (globeModel E n) Y) (a : X.val.Cell n) {v : Y.val.Cell (n + 1)}
    (hv : Y.val.src v = cellOfHom b ∧ Y.val.tgt v = f.app _ a) :
    (modelBallShapes E).IsCellFromTo (homOfCell v) b ((modelCat E).comp f (homOfCell a)) :=
  (isCellFromTo_modelBallShapes_iff _ _ _).mpr
    ⟨Eq.trans (congrArg Y.val.src (cellOfHom_homOfCell v)) hv.left,
      Eq.trans (congrArg Y.val.tgt (cellOfHom_homOfCell v))
        (Eq.trans hv.right (congrArg (f.app _) (homOfCell_globeCell a)).symm)⟩

/-- An `(n+1)`-cell `v` of `Y` from `f(a)` to `b(γ_n)` names a cell, for the ball shapes of models,
from `f ∘ ã` to `b` (no blueprint node; `lem:model-ball-cell`). It translates the half of the
lifting criterion with cells from the image. -/
theorem isCellFromTo_homOfCell_from_image {X Y : Mod E} (f : (modelCat E).Hom X Y) {n : Nat}
    (b : (modelCat E).Hom (globeModel E n) Y) (a : X.val.Cell n) {v : Y.val.Cell (n + 1)}
    (hv : Y.val.src v = f.app _ a ∧ Y.val.tgt v = cellOfHom b) :
    (modelBallShapes E).IsCellFromTo (homOfCell v) ((modelCat E).comp f (homOfCell a)) b :=
  (isCellFromTo_modelBallShapes_iff _ _ _).mpr
    ⟨Eq.trans (congrArg Y.val.src (cellOfHom_homOfCell v))
        (Eq.trans hv.left (congrArg (f.app _) (homOfCell_globeCell a)).symm),
      Eq.trans (congrArg Y.val.tgt (cellOfHom_homOfCell v)) hv.right⟩

/-- **Weak equivalences are the morphisms with homotopy lifting for balls** (blueprint
`lem:weq-is-ball-lifting`): a morphism of models `f : X → Y` is a weak equivalence exactly when it
has homotopy lifting for balls for the ball shapes of models.

Proof. A morphism `u : ∂D^n → X` is the boundary datum `β = u(u_n)` (`def:boundary-model`), a
morphism `b : D^n → Y` is the cell `b(γ_n)` (`lem:globe-model-represents`), and
`b ∘ b_n = f ∘ u` says `∂(b(γ_n)) = f(β)` (`lem:boundary-inclusion-square`). A morphism
`a : D^n → X` with `a ∘ b_n = u` is a cell with boundary `β`, and a cell from `b` to `f ∘ a` is an
`(n+1)`-cell from `b(γ_n)` to `f(a(γ_n))` (`lem:model-ball-cell`). Each direction translates the
data along these bijections. -/
theorem isWeakEquivalence_iff_hasBallLifting {X Y : Mod E} (f : (modelCat E).Hom X Y) :
    IsWeakEquivalence f ↔ (modelBallShapes E).HasBallLifting f := by
  refine ⟨fun hf n u b hb => ?_, fun hW n β b hb => ?_⟩
  · -- "Only if": the boundary datum `u(u_n)` and the cell `b(γ_n)`.
    obtain ⟨a, ha, ⟨v, hv⟩, ⟨w, hw⟩⟩ := hf n _ _ (bdryOf_cellOfHom_of_comp_eq f u b hb)
    exact ⟨homOfCell a, (homOfCell_comp_bdry_eq_iff a u).mpr ha,
      ⟨_, isCellFromTo_homOfCell_to_image f b a hv⟩,
      ⟨_, isCellFromTo_homOfCell_from_image f b a hw⟩⟩
  · -- "If": the morphism `u : ∂D^n → X` with `u(u_n) = β` and the morphism `b̃`.
    obtain ⟨u, hu, _⟩ := (isBoundaryModel_bdryModel E n).universal X β
    have hb' : (modelCat E).comp (homOfCell b) ((modelBallShapes E).bdry n)
        = (modelCat E).comp f u :=
      (homOfCell_comp_bdryIncl_eq_iff b f u).mpr
        (Eq.trans hb (congrArg (Presheaf.Bdry.map f n) hu.symm))
    obtain ⟨a, ha, ⟨H, hH⟩, ⟨H', hH'⟩⟩ := hW n u (homOfCell b) hb'
    have k := (isCellFromTo_modelBallShapes_iff _ _ _).mp hH
    have k' := (isCellFromTo_modelBallShapes_iff _ _ _).mp hH'
    have hba : cellOfHom (homOfCell b) = b := cellOfHom_homOfCell b
    refine ⟨cellOfHom a, ?_, ⟨cellOfHom H, Eq.trans k.left hba, k.right⟩,
      ⟨cellOfHom H', k'.left, Eq.trans k'.right hba⟩⟩
    -- `∂(a(γ_n)) = u(u_n) = β`.
    refine Eq.trans ((homOfCell_comp_bdry_eq_iff (cellOfHom a) u).mp ?_) hu
    exact Eq.trans (congrArg (fun t => (modelCat E).comp t ((modelBallShapes E).bdry n))
      (homOfCell_cellOfHom a)) ha

/-- **Either half of the lifting criterion suffices**, first half (blueprint `lem:weq-one-side`
(1)). Let `O` be composition operations on `E` and `f : X → Y` a morphism of models. Suppose that
for every `n ≥ 0`, every boundary datum `β` of `X` of dimension `n` and every `n`-cell `b` of `Y`
with `∂b = f(β)` there are an `n`-cell `a` of `X` with `∂a = β` and an `(n+1)`-cell `u` of `Y` with
`src u = b` and `tgt u = f(a)`. Then `f` is a weak equivalence. It is `lem:ball-lifting-one-side`
(1) for the ball shapes of models with the operations of `O`, read through
`lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_of_cells_to_image (O : CompositionOps E) {X Y : Mod E}
    (f : (modelCat E).Hom X Y)
    (h : ∀ (n : Nat) (β : X.val.Bdry n) (b : Y.val.Cell n),
      Y.val.bdryOf n b = Presheaf.Bdry.map f n β →
        ∃ a : X.val.Cell n, X.val.bdryOf n a = β ∧
          ∃ u : Y.val.Cell (n + 1), Y.val.src u = b ∧ Y.val.tgt u = f.app _ a) :
    IsWeakEquivalence f := by
  refine (isWeakEquivalence_iff_hasBallLifting f).mpr
    ((modelBallShapes E).hasBallLifting_of_cells_to_image (modelBallOps O).reverse f
      (fun n u b hb => ?_))
  -- The data of the hypothesis at `u(u_n)` and `b(γ_n)`, translated as in
  -- `lem:weq-is-ball-lifting`.
  obtain ⟨a, ha, v, hv⟩ := h n _ _ (bdryOf_cellOfHom_of_comp_eq f u b hb)
  exact ⟨homOfCell a, (homOfCell_comp_bdry_eq_iff a u).mpr ha, _,
    isCellFromTo_homOfCell_to_image f b a hv⟩

/-- **Either half of the lifting criterion suffices**, second half (blueprint `lem:weq-one-side`
(2)). Let `O` be composition operations on `E` and `f : X → Y` a morphism of models. Suppose that
for every `n ≥ 0`, every boundary datum `β` of `X` of dimension `n` and every `n`-cell `b` of `Y`
with `∂b = f(β)` there are an `n`-cell `a` of `X` with `∂a = β` and an `(n+1)`-cell `v` of `Y` with
`src v = f(a)` and `tgt v = b`. Then `f` is a weak equivalence. It is `lem:ball-lifting-one-side`
(2) for the ball shapes of models, read through `lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_of_cells_from_image (O : CompositionOps E) {X Y : Mod E}
    (f : (modelCat E).Hom X Y)
    (h : ∀ (n : Nat) (β : X.val.Bdry n) (b : Y.val.Cell n),
      Y.val.bdryOf n b = Presheaf.Bdry.map f n β →
        ∃ a : X.val.Cell n, X.val.bdryOf n a = β ∧
          ∃ v : Y.val.Cell (n + 1), Y.val.src v = f.app _ a ∧ Y.val.tgt v = b) :
    IsWeakEquivalence f := by
  refine (isWeakEquivalence_iff_hasBallLifting f).mpr
    ((modelBallShapes E).hasBallLifting_of_cells_from_image (modelBallOps O).reverse f
      (fun n u b hb => ?_))
  obtain ⟨a, ha, v, hv⟩ := h n _ _ (bdryOf_cellOfHom_of_comp_eq f u b hb)
  exact ⟨homOfCell a, (homOfCell_comp_bdry_eq_iff a u).mpr ha, _,
    isCellFromTo_homOfCell_from_image f b a hv⟩

/-- **Identities are weak equivalences** (blueprint `lem:weq-identity`). Let `O` be composition
operations on `E`. For every model `X` of `E`, the identity `id_X` is a weak equivalence: it is
`lem:ball-lifting-identity` for the ball shapes of models, through `lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_id (O : CompositionOps E) (X : Mod E) :
    IsWeakEquivalence ((modelCat E).id X) :=
  (isWeakEquivalence_iff_hasBallLifting _).mpr
    ((modelBallOps O).toBallDegeneracies.hasBallLifting_id X)

/-- **Composites of weak equivalences** (blueprint `lem:weq-comp`). Let `O` be composition
operations on `E`. If `f : X → Y` and `g : Y → Z` are weak equivalences of models of `E`, then
`g ∘ f` is a weak equivalence: it is `lem:ball-lifting-comp` for the ball shapes of models, through
`lem:weq-is-ball-lifting`. In Lean, `(modelCat E).comp g f` is the composite `g ∘ f`. -/
theorem isWeakEquivalence_comp (O : CompositionOps E) {X Y Z : Mod E}
    {f : (modelCat E).Hom X Y} {g : (modelCat E).Hom Y Z} (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence ((modelCat E).comp g f) :=
  (isWeakEquivalence_iff_hasBallLifting _).mpr
    ((modelBallShapes E).hasBallLifting_comp (modelBallOps O).concat
      ((isWeakEquivalence_iff_hasBallLifting f).mp hf)
      ((isWeakEquivalence_iff_hasBallLifting g).mp hg))

/-- **Cancellation on the left** (blueprint `lem:weq-cancel-left`). Let `O` be composition
operations on `E`, and `f : X → Y`, `g : Y → Z` morphisms of models. If `g ∘ f` and `g` are weak
equivalences, so is `f`: it is `lem:ball-lifting-cancel-left` for the ball shapes of models,
through `lem:weq-is-ball-lifting`. -/
theorem isWeakEquivalence_cancel_left (O : CompositionOps E) {X Y Z : Mod E}
    {f : (modelCat E).Hom X Y} {g : (modelCat E).Hom Y Z}
    (hgf : IsWeakEquivalence ((modelCat E).comp g f)) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence f :=
  (isWeakEquivalence_iff_hasBallLifting f).mpr
    ((modelBallShapes E).hasBallLifting_cancel_left (modelBallOps O).reverse
      ((isWeakEquivalence_iff_hasBallLifting _).mp hgf)
      ((isWeakEquivalence_iff_hasBallLifting g).mp hg))

end HomotopyHypothesis.Model
