import HomotopyHypothesis.RelativeCylinder.PairCylinder
import HomotopyHypothesis.Supports.AttachSubmodel
import HomotopyHypothesis.Models.Attach

/-!
# The first stages of the construction of cylinders of pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
`E`, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a model `B` whose
presentation has the set of indices `I`. This file contains the condition of the existence theorem
for cylinders of pairs and the first lemma of its proof, in the subsection "Existence" of the
section "Cylinders of pairs" (`sec:relcylinders-paircylinders`).

The filler set `Φ` is *defined at the faces* of `(Z, A)` (`DefinedAtFaces`, blueprint
`def:defined-at-faces`) if it is defined at the marked generator `(W, u^{-1}Z_A)` for every index
`a ∉ A` and every occurrence `(W, u)` of a proper face of `z_a` with `W[u]` outside `Z_A`. For every
`i ≥ 0` the set

  `G_i = A ∪ {a ∈ I : step(a) < i}`

is closed and contains `A` (`isClosedSet_stageSet` and `sub_stageSet`, `lem:pair-stage-closed`). The
construction produces, for every `i`, a stage at `i` (`def:cylinder-stage`): a model with a morphism
from `Z` and a datum for the sub-pair on `G_i` whose bottom is that morphism on `Z_{G_i}`. The later
files of the subsection carry out the rest: the inclusion of the sub-pair on `G_i` into the sub-pair
on `G_{i+1}` and the cells of step `i` (`PairStageIncl.lean`, `PairStageCells.lean`); stages, the
first stage `Z` and steps between stages (`PairCylStage.lean`); one step of the construction, which,
for `Φ` consistent and defined at the faces of `(Z, A)`, gives the next stage together with a step
to it (`PairCylStage.exists_next`, `lem:cylinder-stage-step`, in `PairCylStageStepCells.lean`,
`PairCylStageStepFaces.lean`, `PairCylStageStep.lean` and `PairCylStageStepUniv.lean`); the chain of
stages (`PairCylStageChain.lean`); its colimit (`PairCylStageChain.nonempty_pairCylinder`,
`lem:cylinder-of-stages`, in `PairCylStageColimit.lean`, `PairCylStageColimitUniv.lean` and
`PairCylStageColimitPres.lean`); and the existence theorem `thm:pair-cylinder-exists`
(`PairCylinderExists.lean`).

The formalization departs from the blueprint in two places. The set `G_i` is written as the union
of a family of two sets indexed by the truth values (`stageSet`), so that
`lem:closed-union-truncation` (1), which is stated for families, applies directly
(`rem:pair-stage-sets`). The fact that every cell of a relative cell complex lies in a stage of its
presentation is `RelCellComplex.exists_inStage`, a restatement of `lem:model-chain-elt` without a
blueprint node.

The main declarations are `DefinedAtFaces` and `isClosedSet_stageSet`. The set `stageSet` of the
stage `i` is `def:pair-stage-set`, and the stage `stagePair`, the sub-pair on `G_i`, is
`def:pair-stage`. The lemmas `stagePair_zero_sub`, `stagePair_zero_mem` and
`stagePair_zero_bot_eq_top` serve the proof of `def:cylinder-stage-zero` (`PairCylStage.zero`):
every index of the sub-pair on `G_0` lies in `A`, so a datum for it has no components and its bottom
and top are equal.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`, and `g.app _ y`
is the cell `g(y)`. The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion
(`def:completion`). A presented extension over a globular completion is cellular
(`E.isCellular hΘ`, `lem:presented-cellular`), which is what the sub-pairs below need.

A pair `(Z, A)` over `E` relative to a model `B` (`ComplexPair E.ext B`, in
`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is a complex `Z` relative to `B` (`P.cx`, with
base map `i_Z : B → Z`, `P.cx.base`) with a closed set `A` (`P.sub`) of indices of its presentation
`Q` (`P.cx.pres`) of `i`. An index `a` of `Q` is a pair of a step `step(a)`, written `a.1`,
and an index at that step; its attached cell `z_a`, with its dimension, is `P.cx.pres.cellOf a`.
For a set `S` of indices, the submodel `Z_S` on `S` (`P.cx.pres.submodelOn S`, `def:submodel-on`)
is the least sub-presheaf of `Z` closed under amalgamation that contains `i_Z(B)` and the cells
`z_a`, `a ∈ S`;
a cell `z` lies in `Z_A` when `P.Mem z`. A set `S` of indices is closed (`IsClosedSet`, in
`Supports/Closed.lean`, `def:closed-index-set`) if for every `a ∈ S` the source and the target of
`z_a` lie in the submodel on the members of `S` of step less than `step(a)`; the set `stepsBelow n`
is the set of the indices of step less than `n` (`def:index-truncation`). For a closed set `G`, the
sub-pair on `G` (`P.subPair hE G hG`, in `RelativeCylinder/PairDatum.lean`, `def:sub-pair`) is the
pair `(Z_G, A|_G)` of the subcomplex `Z_G` of the pair `(Z, G)`, regarded as a complex relative to
`B` with base map `i_G : B → Z_G`, and the set `A` read in it.

A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)` in a model `Y` (`PairCylDatum P Y`, in
`RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) consists of two morphisms of models
`f₀, f₁ : Z → Y`, the bottom and the top, with `f₀ ∘ i_Z = f₁ ∘ i_Z` and `f₀(z_a) = f₁(z_a)` for
every `a ∈ A`, and of a
component `x_a` (`d.comp a ha`) for every `a ∉ A`. A filler set `Φ` on `E` for `O` (`FillerSet E O`,
in `RelativeCylinder/FillerSets.lean`, `def:filler-set`) assigns to some marked generators `(W, S)`,
with `W ∈ Gen_{T,n}` and `S` a marking of `T`, an `(n+2)`-cell `Φ(W, S)` of the chosen relative
cylinder `J_{T,S}`. The value `Φ.val W S` is `none` where `Φ` is undefined and `some` of the cell
otherwise, so `(Φ.val W S).isSome` says that `Φ` is defined at `(W, S)`. The filler set is
consistent (`IsConsistent`, in `RelativeCylinder/Fillers.lean`, `def:consistent-filler-set`) if
each of its values `Φ(W, S)` is a filler of `(W, S)` relative to `Φ`. A cylinder of `(Z, A)`
relative to `Φ` (`PairCylinder hΘ Φ P`, in `RelativeCylinder/PairCylinder.lean`,
`def:pair-cylinder`) is a complex `C` relative to `B` (`cx`) with a cylinder datum
`d_C = (β', θ', ν)` for `(Z, A)` in `C` (`datum`) such that the base map of `C` is `β' ∘ i_Z`
(`base_eq`) and `d_C` is compatible relative to `Φ`, such that every compatible cylinder datum for
`(Z, A)` is carried to by exactly one morphism of models out of `C`, and such that the presentation
of `C` attaches exactly the cells `β'(z_a)` for `a ∈ I` and `θ'(z_a)` and `ν_a` for `a ∉ A`. These
cells are indexed by the type `PairCell P`, with one constructor for each of the three kinds.

The statement of `DefinedAtFaces` uses two further notions. The cell `cellFace _ hi ε z` is the face
of `z` with label `ε` in dimension `i`, that is `s_i(z)` or `t_i(z)` (`def:iterated-face`). The
proposition `DefinedAtOccurrences hΘ Φ P y`, in `RelativeCylinder/ValuesDefined.lean`, says that `Φ`
is defined at the occurrences of the cell `y` (`def:defined-at-occurrences`): for every generator
`W ∈ Gen_{T,n}` and every morphism of models `u : D^T → Z` such that `W[u]` is a subterm of `y` and
lies outside `Z_A`, the filler set `Φ` is defined at the marked generator `(W, u^{-1}Z_A)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-- **Filler sets defined at the faces of a pair** (blueprint `def:defined-at-faces`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O`, `Φ` a
filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a model `B`. The filler set `Φ`
is defined at the faces of `(Z, A)` if, for every index `a ∉ A`, with `z_a` of dimension `k`, every
`i < k` and every face `y` of `z_a` in dimension `i`, source or target, the filler set `Φ` is defined
at the occurrences of `y` (`def:defined-at-occurrences`). This is the condition of the existence
theorem `thm:pair-cylinder-exists`. -/
def DefinedAtFaces (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (P : ComplexPair E.ext B) : Prop :=
  ∀ (a : P.cx.pres.Idx), ¬ P.sub a → ∀ (i : Nat) (hi : i < (P.cx.pres.cellOf a).1)
    (ε : Globe.Face),
    DefinedAtOccurrences hΘ Φ P (cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2)

/-- **The sets of the stages** (blueprint `def:pair-stage-set`). For a pair `(Z, A)` relative to a
model `B` and `i ≥ 0`, the set `G_i = A ∪ A_{<i}` of indices, where `A_{<i}` is the set of indices
of step less than `i` (`RelCellComplex.stepsBelow`, `def:index-truncation`). It is written as the
union of the two sets `A` and `A_{<i}` indexed by the truth values (`rem:pair-stage-sets`). -/
def stageSet (P : ComplexPair E.ext B) (i : Nat) : P.cx.pres.Idx → Prop :=
  fun a => ∃ b : Bool, cond b (P.sub a) (P.cx.pres.stepsBelow i a)

/-- **The sets of the stages are closed** (blueprint `lem:pair-stage-closed`, first half). Let `Θ`
be a globular extension, `E` a presented extension over `Θ`, `(Z, A)` a pair over `E` relative to a
model `B` and `i ≥ 0`. Then the set `G_i = A ∪ {a : step(a) < i}` is closed. The set `A` is closed
because `(Z, A)` is a pair, the set of indices of step less than `i` is closed by
`lem:stages-submodels` (2), and a union of closed sets is closed by `lem:closed-union-truncation`
(1). -/
theorem isClosedSet_stageSet (P : ComplexPair E.ext B) (i : Nat) :
    P.cx.pres.IsClosedSet (stageSet P i) :=
  P.cx.pres.isClosedSet_iUnion (fun b a => cond b (P.sub a) (P.cx.pres.stepsBelow i a))
    (fun b => by
    cases b with
    | true => exact P.closed
    | false => exact P.cx.pres.isClosedSet_stepsBelow i)

/-- The sets of the stages contain `A` (blueprint `lem:pair-stage-closed`, second half): for a pair
`(Z, A)` relative to a model `B` over a presented extension and every `i ≥ 0`, every index `a ∈ A`
lies in `G_i`. -/
theorem sub_stageSet (P : ComplexPair E.ext B) (i : Nat) (a : P.cx.pres.Idx) (ha : P.sub a) :
    stageSet P i a :=
  ⟨true, ha⟩

/-- **The stages of a pair** (blueprint `def:pair-stage`). For a globular completion `Θ`, a
presented extension `E` over `Θ`, a pair `(Z, A)` over `E` relative to a model `B` and `i ≥ 0`, the
stage of `(Z, A)` at `i` is the sub-pair `(Z_{G_i}, A|_{G_i})` on the set `G_i` (`def:sub-pair`),
which is closed (`isClosedSet_stageSet`). The hypothesis that `Θ` is a globular completion makes `E`
cellular, which the sub-pair requires. -/
noncomputable def stagePair (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) (i : Nat) :
    ComplexPair E.ext B :=
  P.subPair (E.isCellular hΘ) (stageSet P i) (isClosedSet_stageSet P i)

/-- Every index `t` of the presentation of `Z_{G_0}` lies in `A|_{G_0}`. Its image `k_{G_0}(t)`
under the index map lies in `G_0` (`lem:complex-subcomplex-indices` (1)), and no index has step
less than `0`, so `k_{G_0}(t) ∈ A`. Hence a cylinder datum for the sub-pair on `G_0` has no
components. -/
theorem stagePair_zero_sub (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B)
    (t : (stagePair hΘ P 0).cx.pres.Idx) : (stagePair hΘ P 0).sub t := by
  have ht : stageSet P 0 (ComplexPair.subcomplexIdx (E.isCellular hΘ)
      ⟨P.cx, stageSet P 0, isClosedSet_stageSet P 0⟩ t) :=
    ComplexPair.subcomplexIdx_mem (E.isCellular hΘ) ⟨P.cx, stageSet P 0, isClosedSet_stageSet P 0⟩ t
  cases ht with
  | intro b hb =>
    cases b with
    | true => exact hb
    | false => exact absurd hb (Nat.not_lt_zero _)

/-- Every element `y` of `Z_{G_0}` lies in the submodel of `Z_{G_0}` on `A|_{G_0}`. The element `y`
lies in some stage `n` of the presentation of `Z_{G_0}` (`RelCellComplex.exists_inStage`, a form of
`lem:model-chain-elt`), hence in the submodel on the indices of step less than `n`
(`lem:stages-submodels` (1)). That submodel is contained in the submodel on `A|_{G_0}`
(`lem:submodel-on-least` (2)), because every index lies in `A|_{G_0}` (`stagePair_zero_sub`). -/
theorem stagePair_zero_mem (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) {b : E.ext.cat.Obj}
    (y : (stagePair hΘ P 0).cx.model.val.obj b) :
    ((stagePair hΘ P 0).cx.pres.submodelOn (stagePair hΘ P 0).sub).mem b y := by
  cases (stagePair hΘ P 0).cx.pres.exists_inStage y with
  | intro n hn =>
    have h₁ : ((stagePair hΘ P 0).cx.pres.submodelOn
        ((stagePair hΘ P 0).cx.pres.stepsBelow n)).mem b y :=
      (stagePair hΘ P 0).cx.pres.mem_submodelOn_stepsBelow_of_inStage n hn
    exact (stagePair hΘ P 0).cx.pres.submodelOn_mono (fun a _ => stagePair_zero_sub hΘ P a) b y h₁

/-- For every model `Y` and every cylinder datum `d = (f₀, f₁, ∅)` for the sub-pair on `G_0` in `Y`,
the bottom and the top are equal, `f₀ = f₁`. They agree at the attached cells of the indices in
`A|_{G_0}` and on the base, hence on the submodel on `A|_{G_0}` (`lem:agree-on-submodel-on`), which
is all of `Z_{G_0}` (`stagePair_zero_mem`). -/
theorem stagePair_zero_bot_eq_top (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B) {Y : Mod E.ext}
    (d : PairCylDatum (stagePair hΘ P 0) Y) : d.bot = d.top :=
  PresheafHom.ext (fun _ y => (stagePair hΘ P 0).cx.pres.app_eq_of_mem_submodelOn
    (stagePair hΘ P 0).sub d.bot d.top d.agree_base d.agree (stagePair_zero_mem hΘ P y))

end HomotopyHypothesis.Globular.FillerSet
