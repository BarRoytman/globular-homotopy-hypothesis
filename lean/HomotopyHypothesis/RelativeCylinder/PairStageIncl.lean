import HomotopyHypothesis.RelativeCylinder.PairCylinderStages
import HomotopyHypothesis.RelativeCylinder.ValuesAlong
import HomotopyHypothesis.Prerequisites.ChainSteps

/-!
# Consecutive stages of the construction of cylinders of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B` whose presentation has the set of indices `I`. For `i ≥ 0` let
`G_i = A ∪ {a ∈ I : step(a) < i}` (`lem:pair-stage-closed`), and let `(Z_{G_i}, A|_{G_i})` be the
sub-pair on `G_i`, with inclusion `j_{G_i} : Z_{G_i} → Z`. This file, in the subsection "Existence"
of `sec:relcylinders-paircylinders`, compares consecutive stages.

Since `G_i ⊆ G_{i+1}` (`stageSet_succ_of`), the model `Z_{G_i}` is contained in `Z_{G_{i+1}}`; the
inclusion `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` (`stagePairIncl`) satisfies
`j_{G_{i+1}} ∘ j_{i,i+1} = j_{G_i}` (`subPairIncl_comp_stagePairIncl`). An index `t` of `Z_{G_i}` is
an index `(n, a)` of `Z` in `G_i`, and `t̄` (`stagePairIdx`) is the same pair read as an index of
`Z_{G_{i+1}}`; then `j_{i,i+1}(z_t) = z_{t̄}` (`cellOf_stagePairIdx`), and `j_{i,i+1}` preserves and
reflects the subcomplexes of the sub-pairs (`mem_stagePairIncl_iff`). These make up blueprint
`def:stage-inclusion` (1), (2). The restriction of a cylinder datum `d = (f₀, f₁, x)` for the
sub-pair on `G_{i+1}` is `d|_{G_i} = (f₀ ∘ j_{i,i+1}, f₁ ∘ j_{i,i+1}, (x_{t̄})_t)`
(`PairCylDatum.stageRestrict`, `def:stage-inclusion` (3)). By `lem:values-pair-morphism` for
`j_{i,i+1}`, `d|_{G_i}` has at each cell `z` the value of `d` at `j_{i,i+1}(z)`
(`value_stageRestrict`), is compatible at `z` and its faces exactly when `d` is at `j_{i,i+1}(z)`
(`isCompatibleAtFaces_stageRestrict_iff`), and is compatible when `d` is
(`isCompatible_stageRestrict`); these are `cor:stage-restriction` (a), (b), (c). Restricting from
`Z` to `G_{i+1}` and then to `G_i` is restricting from `Z` to `G_i` (`stageRestrict_restrict`), and
restriction commutes with images under morphisms of models (`stageRestrict_map`). Finally, `Z` is
the union of the `Z_{G_i}`: the inclusions `j_{G_i}` are a colimit cocone of the chain of the
`j_{i,i+1}` (`isChainColimit_stagePairIncl`, `lem:pair-stage-union`).

The inclusion `j_{i,i+1}` is defined as the corestriction of `j_{G_i}` to the submodel on `G_{i+1}`,
the form in which `thm:attach-to-submodel` presents it (PairStageCells.lean). The index `t_a` of an
index `a ∈ G_i` read in the stage is `stagePairIdxOf` (`def:pair-stage` (2)). The lemmas
`stageSet_succ_of`, `stageSet_succ_step` (`rem:pair-stage-sets`), `stagePairIncl_app`,
`subPairIncl_comp_stagePairIncl`, `cellOf_stagePairIdx`, `mem_stagePairIncl_iff`,
`stageRestrict_restrict` and `stageRestrict_map` have no blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is `g ∘ f` and `g.app _ y` is `g(y)`. For a pair
`P : ComplexPair E.ext B` over `E` relative to a model `B` (`PresentedComplexes/Pairs.lean`,
`def:complex-pair`), `P.cx` is `Z`, `P.cx.pres` its presentation `Q`, with indices `P.cx.pres.Idx`
(pairs of a step and an index at that step) and attached cells `P.cx.pres.cellOf a = ⟨k, z_a⟩`,
`P.sub` is `A`, and `P.Mem z` says that `z` lies in `Z_A`. For a set `S` of indices,
`P.cx.pres.submodelOn S` is the submodel `Z_S` (`def:submodel-on`), and
`P.cx.pres.submodelOnLift S v h` reads a morphism of models `v` with values in `Z_S` as a morphism
into the model `Z_S`. From PairCylinderStages.lean: `stageSet P i` is `G_i`, written as a union
indexed by the truth values (`rem:pair-stage-sets`), and `stagePair hΘ P i` is the sub-pair on
`G_i`; from PairDatum.lean: `P.subPairIncl hE G hG` is `j_G` and `d.restrict hE G hG` is `d|_G`
(`def:sub-pair`). The model of the sub-pair on `G` is the submodel `Z_G`, whose elements are the
elements of `Z` in `Z_G` together with that proof; an index of its presentation is a pair of a step
`n` and an index `a` at step `n` of `Q` together with the proof that `(n, a) ∈ G`
(`def:subcomplex-presentation`). Values and compatibility (`value`, `IsCompatibleAtFaces`,
`IsCompatible`) are those of `RelativeCylinder/Values.lean` (`def:pair-values`,
`def:pair-compatible`). `IsChainColimit obj step ℓ` (`Prerequisites/ChainSteps.lean`,
`def:chain-colimit-unbundled`) says that the legs `ℓ` are a colimit cocone of the chain with stages
`obj` and steps `step`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-! ### The inclusion of consecutive stages -/

/-- The sets of the stages increase: for a pair `(Z, A)` over a presented extension, relative to a
model `B`, `i ≥ 0` and an index `a ∈ G_i`, also `a ∈ G_{i+1}`. -/
theorem stageSet_succ_of (P : ComplexPair E.ext B) {i : Nat} {a : P.cx.pres.Idx}
    (h : stageSet P i a) : stageSet P (i + 1) a := by
  cases h with
  | intro b hb =>
    cases b with
    | true => exact ⟨true, hb⟩
    | false => exact ⟨false, Nat.lt_succ_of_lt hb⟩

/-- Every index `a` of the presentation of `Z` lies in the set `G_{step(a)+1}`, since its step is
less than `step(a) + 1` (`rem:pair-stage-sets`). It is meant for the proof of
`lem:cylinder-of-stages`, where the component at `a` of the datum on the colimit is taken from the
stage at `step(a) + 1`. -/
theorem stageSet_succ_step (P : ComplexPair E.ext B) (a : P.cx.pres.Idx) : stageSet P (a.1 + 1) a :=
  ⟨false, Nat.lt_succ_self a.1⟩

/-- An index `a ∈ G_i` of `Z`, read in the stage at `i` (blueprint `def:pair-stage` (2)): the index
`t_a` of the presentation of `Z_{G_i}` with the same step and index at that step, with the proof
`h` that `a ∈ G_i`. The index map of the sub-pair sends it back to `a`. -/
def stagePairIdxOf (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) {i : Nat} (a : P.cx.pres.Idx)
    (h : stageSet P i a) : (stagePair hΘ P i).cx.pres.Idx :=
  ⟨a.1, ⟨a.2, h⟩⟩

/-- **The inclusion of consecutive stages** (blueprint `def:stage-inclusion` (1)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `(Z, A)` a pair over `E` relative to a
model `B` and `i ≥ 0`. Since `G_i ⊆ G_{i+1}`, the submodel `Z_{G_i}` is contained in `Z_{G_{i+1}}`,
and `j_{i,i+1} : Z_{G_i} → Z_{G_{i+1}}` is the inclusion: the corestriction of `j_{G_i}` to
`Z_{G_{i+1}}`. -/
noncomputable def stagePairIncl (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) :
    (modelCat E.ext).Hom (stagePair hΘ P i).cx.model (stagePair hΘ P (i + 1)).cx.model :=
  P.cx.pres.submodelOnLift (stageSet P (i + 1))
    (P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i))
    (fun b x => P.cx.pres.submodelOn_mono (fun _ h => stageSet_succ_of P h) b _ x.property)

/-- The inclusion `j_{i,i+1}` sends an element of `Z_{G_i}` to the same element of `Z`, read in
`Z_{G_{i+1}}`. An unfolding equation of `stagePairIncl`. -/
theorem stagePairIncl_app (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat)
    {b : E.ext.cat.Obj} (z : (stagePair hΘ P i).cx.model.val.obj b) :
    ((stagePairIncl hΘ P i).app b z).val = z.val :=
  rfl

/-- The inclusions of consecutive stages commute with the inclusions into `Z`: for a pair `(Z, A)`
and `i ≥ 0`, `j_{G_{i+1}} ∘ j_{i,i+1} = j_{G_i}`. -/
theorem subPairIncl_comp_stagePairIncl (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) :
    (modelCat E.ext).comp
        (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)))
        (stagePairIncl hΘ P i)
      = P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i) :=
  PresheafHom.ext fun _ _ => rfl

/-- **The inclusion on indices** (blueprint `def:stage-inclusion` (2)). For a pair `(Z, A)` and
`i ≥ 0`, an index `t` of the presentation of `Z_{G_i}` is an index `(n, a)` of `Z` in `G_i`, and
`t̄` is the same pair read as an index of the presentation of `Z_{G_{i+1}}`. -/
def stagePairIdx (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat)
    (t : (stagePair hΘ P i).cx.pres.Idx) : (stagePair hΘ P (i + 1)).cx.pres.Idx :=
  ⟨t.1, ⟨t.2.val, stageSet_succ_of P t.2.property⟩⟩

/-- The inclusion keeps attached cells: for a pair `(Z, A)`, `i ≥ 0` and an index `t` of the
presentation of `Z_{G_i}`, the attached cell of `t̄` (the index `t` read in `Z_{G_{i+1}}`) is
`j_{i,i+1}(z_t)`, of the same dimension. Both sides are pairs of a dimension and a cell, and they
are equal by definition. -/
theorem cellOf_stagePairIdx (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat)
    (t : (stagePair hΘ P i).cx.pres.Idx) :
    (stagePair hΘ P (i + 1)).cx.pres.cellOf (stagePairIdx hΘ P i t)
      = ⟨((stagePair hΘ P i).cx.pres.cellOf t).1,
          (stagePairIncl hΘ P i).app _ ((stagePair hΘ P i).cx.pres.cellOf t).2⟩ :=
  rfl

/-- The inclusion preserves and reflects the subcomplexes: for a pair `(Z, A)`, `i ≥ 0` and a cell
`z` of `Z_{G_i}`, the cell `z` lies in the subcomplex of the sub-pair on `G_i` if and only if
`j_{i,i+1}(z)` lies in the subcomplex of the sub-pair on `G_{i+1}`. Both say that `z` lies in `Z_A`
(`lem:complex-subcomplex-closed` (2), since `A ⊆ G_i ⊆ G_{i+1}`). -/
theorem mem_stagePairIncl_iff (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) {k : Nat}
    (z : (stagePair hΘ P i).cx.model.val.Cell k) :
    (stagePair hΘ P i).Mem z ↔ (stagePair hΘ P (i + 1)).Mem ((stagePairIncl hΘ P i).app _ z) :=
  Iff.trans
    (ComplexPair.mem_subcomplexSet_iff (E.isCellular hΘ)
      ⟨P.cx, stageSet P i, isClosedSet_stageSet P i⟩ (S' := P.sub) (sub_stageSet P i) z)
    (ComplexPair.mem_subcomplexSet_iff (E.isCellular hΘ)
      ⟨P.cx, stageSet P (i + 1), isClosedSet_stageSet P (i + 1)⟩ (S' := P.sub)
      (sub_stageSet P (i + 1)) ((stagePairIncl hΘ P i).app _ z)).symm

/-! ### Restriction of data to the previous stage -/

/-- **The restriction to the previous stage** (blueprint `def:stage-inclusion` (3)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `(Z, A)` a pair over `E` relative to a
model `B`, `i ≥ 0`, `Y` a model of `E` and `d = (f₀, f₁, x)` a cylinder datum for the sub-pair on
`G_{i+1}` in `Y`. Its restriction is the cylinder datum
`d|_{G_i} = (f₀ ∘ j_{i,i+1}, f₁ ∘ j_{i,i+1}, (x_{t̄})_t)` for the sub-pair on `G_i` in `Y`, `t`
ranging over the indices of `Z_{G_i}` outside `A|_{G_i}`. -/
noncomputable def _root_.HomotopyHypothesis.Model.PairCylDatum.stageRestrict
    (hΘ : IsCompletion Θ) {P : ComplexPair E.ext B} {i : Nat} {Y : Mod E.ext}
    (d : PairCylDatum (stagePair hΘ P (i + 1)) Y) : PairCylDatum (stagePair hΘ P i) Y where
  bot := (modelCat E.ext).comp d.bot (stagePairIncl hΘ P i)
  top := (modelCat E.ext).comp d.top (stagePairIncl hΘ P i)
  comp t ht := d.comp (stagePairIdx hΘ P i t) ht
  agree_base := d.agree_base
  agree t ht := d.agree (stagePairIdx hΘ P i t) ht

/-- **Values of the restriction to the previous stage**, part (a) (blueprint
`cor:stage-restriction`). Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O`
composition operations on its globular extension, `Φ` a filler set on `E` for `O`, `(Z, A)` a pair
over `E` relative to a model `B`, `i ≥ 0`, `Y` a model of `E` and `d` a cylinder datum for the
sub-pair on `G_{i+1}` in `Y`. For every cell `z` of `Z_{G_i}`, the value of `d|_{G_i}` at `z`
relative to `Φ` is defined if and only if the value of `d` at `j_{i,i+1}(z)` is, and then the two
are equal. -/
theorem value_stageRestrict (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {P : ComplexPair E.ext B}
    {i : Nat} {Y : Mod E.ext} (d : PairCylDatum (stagePair hΘ P (i + 1)) Y) {k : Nat}
    (z : (stagePair hΘ P i).cx.model.val.Cell k) :
    value hΘ Φ (d.stageRestrict hΘ) z = value hΘ Φ d ((stagePairIncl hΘ P i).app _ z) :=
  -- lem:values-pair-morphism (a) for `j_{i,i+1}`; the component `x_{t̄}` is the value of `d` at
  -- `z_{t̄} = j_{i,i+1}(z_t)` (lem:pair-values-unfold (b)).
  value_pairMorphism hΘ Φ (stagePairIncl hΘ P i) (mem_stagePairIncl_iff hΘ P i)
    (d.stageRestrict hΘ) d rfl rfl (fun t ht => value_cellOf hΘ Φ d (stagePairIdx hΘ P i t) ht) z

/-- **Values of the restriction to the previous stage**, part (b) (blueprint
`cor:stage-restriction`). Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O`
composition operations on its globular extension, `Φ` a filler set on `E` for `O`, `(Z, A)` a pair
over `E` relative to a model `B`, `i ≥ 0`, `Y` a model of `E` and `d` a cylinder datum for the
sub-pair on `G_{i+1}` in `Y`. For every cell `z` of `Z_{G_i}`, the datum `d|_{G_i}` is compatible at
`z` and its faces relative to `Φ` if and only if `d` is compatible at `j_{i,i+1}(z)` and its
faces. -/
theorem isCompatibleAtFaces_stageRestrict_iff (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    {P : ComplexPair E.ext B} {i : Nat} {Y : Mod E.ext}
    (d : PairCylDatum (stagePair hΘ P (i + 1)) Y)
    {k : Nat} (z : (stagePair hΘ P i).cx.model.val.Cell k) :
    IsCompatibleAtFaces hΘ Φ (d.stageRestrict hΘ) z ↔
      IsCompatibleAtFaces hΘ Φ d ((stagePairIncl hΘ P i).app _ z) :=
  isCompatibleAtFaces_pairMorphism_iff hΘ Φ (stagePairIncl hΘ P i) (mem_stagePairIncl_iff hΘ P i)
    (d.stageRestrict hΘ) d rfl rfl (fun t ht => value_cellOf hΘ Φ d (stagePairIdx hΘ P i t) ht) z

/-- **Values of the restriction to the previous stage**, part (c) (blueprint
`cor:stage-restriction`). Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O`
composition operations on its globular extension, `Φ` a filler set on `E` for `O`, `(Z, A)` a pair
over `E` relative to a model `B`, `i ≥ 0`, `Y` a model of `E` and `d` a cylinder datum for the
sub-pair on `G_{i+1}` in `Y` that is compatible relative to `Φ`. Then `d|_{G_i}` is compatible
relative to `Φ`. -/
theorem isCompatible_stageRestrict (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {P : ComplexPair E.ext B}
    {i : Nat} {Y : Mod E.ext} (d : PairCylDatum (stagePair hΘ P (i + 1)) Y)
    (hd : IsCompatible hΘ Φ d) : IsCompatible hΘ Φ (d.stageRestrict hΘ) :=
  -- At an index `t` of `Z_{G_i}` outside `A|_{G_i}`: part (b) at `z_t`, and the compatibility of `d`
  -- at `z_{t̄} = j_{i,i+1}(z_t)`.
  fun t ht => (isCompatibleAtFaces_stageRestrict_iff hΘ Φ d _).mpr (hd (stagePairIdx hΘ P i t) ht)

/-- Restricting in two steps: for a pair `(Z, A)`, `i ≥ 0`, a model `Y` and a cylinder datum `d` for
`(Z, A)` in `Y`, restricting `d` to the sub-pair on `G_{i+1}` and then to `G_i` gives the
restriction of `d` to the sub-pair on `G_i`: `(d|_{G_{i+1}})|_{G_i} = d|_{G_i}`. It holds by
definition. -/
theorem stageRestrict_restrict (hΘ : IsCompletion Θ) {P : ComplexPair E.ext B} {i : Nat}
    {Y : Mod E.ext} (d : PairCylDatum P Y) :
    PairCylDatum.stageRestrict hΘ (P := P) (i := i)
        (d.restrict (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)))
      = d.restrict (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i) :=
  rfl

/-- Restriction to the previous stage commutes with images: for a pair `(Z, A)`, `i ≥ 0`, a cylinder
datum `d` for the sub-pair on `G_{i+1}` in a model `Y` and a morphism of models `g : Y → Y'`,
`g_*(d|_{G_i}) = (g_* d)|_{G_i}`. It holds by definition. -/
theorem stageRestrict_map (hΘ : IsCompletion Θ) {P : ComplexPair E.ext B} {i : Nat}
    {Y Y' : Mod E.ext} (d : PairCylDatum (stagePair hΘ P (i + 1)) Y)
    (g : (modelCat E.ext).Hom Y Y') :
    (d.stageRestrict hΘ).map g = (d.map g).stageRestrict hΘ :=
  rfl

/-! ### `Z` is the union of the stages -/

/-- **`Z` is the union of the `Z_{G_i}`** (blueprint `lem:pair-stage-union`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` and `(Z, A)` a pair over `E` relative to a model `B`.
The inclusions `j_{G_i} : Z_{G_i} → Z` form a colimit cocone of the chain `Z_{G_0} → Z_{G_1} → ⋯`
with steps `j_{i,i+1}`. -/
theorem isChainColimit_stagePairIncl (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) :
    IsChainColimit (C := modelCat E.ext) (fun i => (stagePair hΘ P i).cx.model)
      (stagePairIncl hΘ P)
      (fun i => P.subPairIncl (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)) := by
  -- Step 1: `G_n ⊆ G_m` for `n ≤ m`.
  have hset : ∀ {n m : Nat}, n ≤ m → ∀ a, stageSet P n a → stageSet P m a := by
    intro n m hnm a h
    cases h with
    | intro b hb =>
      cases b with
      | true => exact ⟨true, hb⟩
      | false => exact ⟨false, Nat.lt_of_lt_of_le hb hnm⟩
  -- Step 2: every element of `Z` lies in some `Z_{G_n}`: it lies in a stage `n` of the presentation
  -- (lem:model-chain-elt), hence in the submodel on the indices of step less than `n`
  -- (lem:stages-submodels (1)), which is contained in `Z_{G_n}` (lem:submodel-on-least).
  have hex : ∀ (b : E.ext.cat.Obj) (z : P.cx.model.val.obj b),
      ∃ n : Nat, (P.cx.pres.submodelOn (stageSet P n)).mem b z := by
    intro b z
    refine Exists.elim (P.cx.pres.exists_inStage z) (fun n hn => ⟨n, ?_⟩)
    exact P.cx.pres.submodelOn_mono (fun _ ha => ⟨false, ha⟩) b z
      (P.cx.pres.mem_submodelOn_stepsBelow_of_inStage n hn)
  refine IsChainColimit.of_desc (fun i => subPairIncl_comp_stagePairIncl hΘ P i)
    (fun W e he => ?_) (fun W m m' h => ?_)
  · -- Step 3: for a cocone `e`, the value `e_n(z)` does not depend on the stage `n` containing `z`:
    -- first for `n` and `n + k`, by the cocone equations, then for any two stages.
    have hstab : ∀ {b : E.ext.cat.Obj} (z : P.cx.model.val.obj b) (n k : Nat)
        (h : (P.cx.pres.submodelOn (stageSet P n)).mem b z)
        (h' : (P.cx.pres.submodelOn (stageSet P (n + k))).mem b z),
        (e (n + k)).app b ⟨z, h'⟩ = (e n).app b ⟨z, h⟩ := by
      intro b z n k
      induction k with
      | zero =>
        intro h h'
        rfl
      | succ k ih =>
        intro h h'
        have h'' : (P.cx.pres.submodelOn (stageSet P (n + k))).mem b z :=
          P.cx.pres.submodelOn_mono (hset (Nat.le_add_right n k)) b z h
        exact Eq.trans (PresheafHom.congr_app (he (n + k)) b ⟨z, h''⟩) (ih h h'')
    have hidx : ∀ {b : E.ext.cat.Obj} (z : P.cx.model.val.obj b) (p q : Nat), p = q →
        ∀ (hp : (P.cx.pres.submodelOn (stageSet P p)).mem b z)
          (hq : (P.cx.pres.submodelOn (stageSet P q)).mem b z),
          (e p).app b ⟨z, hp⟩ = (e q).app b ⟨z, hq⟩ := by
      intro b z p q hpq
      subst hpq
      intro hp hq
      rfl
    have hwd : ∀ {b : E.ext.cat.Obj} (z : P.cx.model.val.obj b) (n n' : Nat)
        (h : (P.cx.pres.submodelOn (stageSet P n)).mem b z)
        (h' : (P.cx.pres.submodelOn (stageSet P n')).mem b z),
        (e n).app b ⟨z, h⟩ = (e n').app b ⟨z, h'⟩ := by
      intro b z n n' h h'
      have h₁ : (P.cx.pres.submodelOn (stageSet P (n + n'))).mem b z :=
        P.cx.pres.submodelOn_mono (hset (Nat.le_add_right n n')) b z h
      have h₂ : (P.cx.pres.submodelOn (stageSet P (n' + n))).mem b z :=
        P.cx.pres.submodelOn_mono (hset (Nat.le_add_right n' n)) b z h'
      exact Eq.trans (hstab z n n' h h₁).symm
        (Eq.trans (hidx z _ _ (Nat.add_comm n n') h₁ h₂) (hstab z n' n h' h₂))
    -- Step 4: the mediating morphism sends `z` to `e_n(z)` for a chosen stage `n` containing `z`.
    refine ⟨{ app := fun b z => (e (Classical.choose (hex b z))).app b
                ⟨z, Classical.choose_spec (hex b z)⟩
              naturality := fun {a b} f z => ?_ }, fun i => ?_⟩
    · exact Eq.trans
        (hwd (P.cx.model.val.restrict f z) _ _ (Classical.choose_spec (hex a _))
          ((P.cx.pres.submodelOn (stageSet P (Classical.choose (hex b z)))).restrict_mem f
            (Classical.choose_spec (hex b z))))
        ((e (Classical.choose (hex b z))).naturality f ⟨z, Classical.choose_spec (hex b z)⟩)
    · exact PresheafHom.ext fun b x =>
        hwd x.val _ i (Classical.choose_spec (hex b x.val)) x.property
  · -- Step 5: morphisms out of `Z` agreeing on every `Z_{G_n}` agree, every element lying in one.
    exact PresheafHom.ext fun b z =>
      Exists.elim (hex b z) (fun n hn => PresheafHom.congr_app (h n) b ⟨z, hn⟩)

end HomotopyHypothesis.Globular.FillerSet
