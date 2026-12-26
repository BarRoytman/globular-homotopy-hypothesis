import HomotopyHypothesis.Cellular.Filling
import HomotopyHypothesis.Globular.PairBoundary
import HomotopyHypothesis.Models.AttachExists
import HomotopyHypothesis.Models.Complex

/-!
# The operation tower

This file formalizes the first half of the blueprint section "The operation tower"
(`sec:operation-tower`) of the chapter "Restriction of cell complexes": operation bases
(`def:operation-base`), the cell data for the pairs outside a family of subsets
(`def:pair-cell-data`), the steps of the operation tower (`def:operation-tower-steps`), the tower
(`def:operation-tower`), its colimit (`def:operation-colimit`) and the operation complex
(`def:operation-tower-complex`), with `lem:operation-tower-complex` and
`lem:operation-tower-injective`. The operations on the stages and on the colimit are in
`OpColimit.lean`.

Let `F : C → C'` be a morphism of globular extensions and `K` filler data over `F`: for each
index `j`, a parallel pair `p_j` of `n_j`-cells of `C` at an object `S_j`, and a filler in `C'`
of the image of `p_j` under `F`. An element `w ∈ Z(S_j)` of a presheaf `Z` on `C` has the
boundary datum `∂_{p_j} w` of dimension `n_j + 1`, and an operation for `p_j` gives each such `w`
an `(n_j + 1)`-cell with that boundary datum. This file uses only the pairs of `K`; the fillers
enter in `OpModel.lean`.

An operation base `B = (Z, O, o, L)` (`OpBase`) is a model `Z` of `C`, given operation values
`o_j(w)` at the elements `w` of subsets `O_j ⊆ Z(S_j)`, and cell data `L` on `Z`. Its operation
tower is the chain `Z = Z^{(0)} → Z^{(1)} → Z^{(2)} → ⋯` of models of `C` (`opChain`) in which
* `Z^{(1)}` is `Z` with the cells of `L` attached, together with a cell `c_{j,w}` along
  `∂_{p_j} w` for each `j` and each `w ∈ Z(S_j)` outside `O_j`;
* `Z^{(m+2)}` is `Z^{(m+1)}` with a cell `c_{j,w}` along `∂_{p_j} w` attached for each `j` and
  each `w ∈ Z^{(m+1)}(S_j)` that is not the image of an element of `Z^{(m)}(S_j)`.

Each step is the chosen attachment of `def:attach-model`, so it attaches the listed cells
(`opAttach`); if attaching cells to models of `C` is injective at every `S_j`, then every step is
injective at every `S_j` (`opChain_step_injective`). With the cocone of the objectwise colimit
`Z^{(∞)}` the tower presents the leg `λ_0 : Z → Z^{(∞)}` as a relative cell complex
(`opComplex`).

The formalization differs from the blueprint in one point of encoding. The steps are produced by
one recursion that gives each step together with its source and its target (`OpStep`,
`opStep`), so that the target of each step is the source of the next by definition; the chain,
its cell data and its attached cells are read off by cases on the index (`opChain`, `opCells`,
`opNewCell`). The condition "is the image of an element of the stage before" is written with the
image at `S_j` (`imageAt`) in the recursion and as an existential on the chain; the two readings
agree (`image_step_iff`), as the proof of `def:operation-tower` records.

## Background

* Filler data `K` over `F` (`FillerData`, `def:filler-data`, in `Cellular/Filling.lean`): an
  index set `K.Index` and, for each `j`, a parallel pair `K.pair j` of `C` at the object
  `(K.pair j).obj`, of cells of dimension `(K.pair j).dim`, with a filler in `C'` of its image.
* The boundary datum `∂_p w` of an element `w` at a parallel pair `p` (`Presheaf.pairBdry`,
  `def:pair-boundary`, in `Globular/PairBoundary.lean`).
* Cell data and attachments (`CellData`, `IsAttachment`, `def:cell-data`, `def:is-attachment`),
  and injectivity of attaching cells at an object (`AttachInjectiveAt`, `def:attach-injective`),
  all in `Models/Attach.lean`; the sum of two families of cell data (`CellData.sum`,
  `def:cell-data-operations`); and, for cell data on a model `X`, the chosen morphism of models
  out of `X` attaching their cells (`attachModel`, `attachIncl`, `attachCell`,
  `isAttachment_attachIncl`, `def:attach-model`, `thm:attachment-exists`, in
  `Models/AttachExists.lean`).
* Presentations of relative cell complexes (`RelCellComplex`, `def:rel-cell-complex`, in
  `Models/Complex.lean`), and the objectwise colimit of a chain of models with its cocone, which
  is a colimit of models (`modelChainColim`, `modelChainCocone`, `modelChainCocone_isColimit`,
  `def:model-chain-colimit`, `thm:model-chain-colimit`, in `Models/ChainColimit.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C C' : GlobularExtension} {F : GlobularFunctor C C'} (K : FillerData F)

/-- **The cell data for the pairs outside a family of subsets** (blueprint `def:pair-cell-data`).
For a model `Z` of `C` and a subset `D_j ⊆ Z(S_j)` for every index `j` of `K`, given as a
predicate, these are the cell data on `Z` with one cell of dimension `n_j + 1` and boundary datum
`∂_{p_j} w` for each pair `(j, w)` of an index `j` and an element `w ∈ Z(S_j) \ D_j`. In the
operation tower, `D_j` is `O_j` at step `0` and the image of the previous step at the later
steps. -/
def opPairCells (Z : Mod C) (D : (j : K.Index) → Z.val.obj (K.pair j).obj → Prop) :
    CellData Z.val where
  Index := Σ j : K.Index, {w : Z.val.obj (K.pair j).obj // ¬ D j w}
  dim a := (K.pair a.1).dim + 1
  bdry a := Z.val.pairBdry (K.pair a.1) a.2.val

/-- **Operation base** (blueprint `def:operation-base`). An operation base `B = (Z, O, o, L)` for
the filler data `K` consists of a model `Z` of `C` (`base`); for each index `j`, a subset
`O_j ⊆ Z(S_j)` of the elements that already carry an operation value, given as a predicate
(`old`), and for each `w ∈ O_j` an `(n_j + 1)`-cell `o_j(w)` of `Z` (`op`) with
`∂ o_j(w) = ∂_{p_j} w` (`bdry_op`); and cell data `L` on `Z` (`extra`), the extra cell data,
attached at step `0` of the operation tower together with the cells for the pairs. -/
structure OpBase : Type 1 where
  base : Mod C
  old : (j : K.Index) → base.val.obj (K.pair j).obj → Prop
  op : (j : K.Index) → (w : base.val.obj (K.pair j).obj) → old j w →
    base.val.Cell ((K.pair j).dim + 1)
  bdry_op : ∀ (j : K.Index) (w : base.val.obj (K.pair j).obj) (h : old j w),
    base.val.bdryOf ((K.pair j).dim + 1) (op j w h) = base.val.pairBdry (K.pair j) w
  extra : CellData base.val

/-- A step of the operation tower together with its source and its target: two models of `C` and
a morphism of models from the one to the other. The recursion `opStep` produces one for each `m`,
so that the target of each step is the source of the next by definition
(blueprint `def:operation-tower-steps` (2)). -/
structure OpStep (C : GlobularExtension) : Type 1 where
  src : Mod C
  tgt : Mod C
  map : (modelCat C).Hom src tgt

/-- **The image of a morphism of models at `S_j`** (blueprint `def:operation-tower-steps` (1)).
For a morphism of models `f : X → Y` of `C`, an index `j` and an element `w ∈ Y(S_j)`, the
proposition that `w = f(x)` for some `x ∈ X(S_j)`. -/
def imageAt {X Y : Mod C} (f : (modelCat C).Hom X Y) (j : K.Index)
    (w : Y.val.obj (K.pair j).obj) : Prop :=
  ∃ x : X.val.obj (K.pair j).obj, f.app _ x = w

/-- **The steps of the operation tower** (blueprint `def:operation-tower-steps` (2)), by
recursion on `m`. The step `i_0` goes from the base `Z` to the chosen attachment to `Z` of the
cells of the sum of `L` and the cell data for the pairs outside `O` (`CellData.sum`,
`attachModel`, `attachIncl`). The step `i_{m+1}` goes from the target of `i_m` to the chosen
attachment to it of the cell data for the pairs outside the image of `i_m`. -/
noncomputable def opStep (B : OpBase K) (n : Nat) : OpStep C :=
  Nat.rec (motive := fun _ => OpStep C)
    ⟨B.base, attachModel B.base (CellData.sum B.extra (opPairCells K B.base B.old)),
      attachIncl B.base _⟩
    (fun _ s => ⟨s.tgt, attachModel s.tgt (opPairCells K s.tgt (imageAt K s.map)),
      attachIncl _ _⟩)
    n

/-- **The operation tower** of an operation base (blueprint `def:operation-tower`), as a chain of
models of `C` starting at the base `Z`: the stage `Z^{(m+1)}` is the target of the step `i_m` of
`opStep`, and the step `Z^{(m)} → Z^{(m+1)}` is `i_m`. The steps are defined by cases on the index,
as the stages of a chain are (stage `0` is the base, stage `m + 1` the target of `i_m`), so that
each step is the morphism `i_m` of the recursion by definition. -/
noncomputable def opChain (B : OpBase K) : ChainFrom (modelCat C) B.base where
  next m := (opStep K B m).tgt
  step
    | 0 => (opStep K B 0).map
    | m + 1 => (opStep K B (m + 1)).map

/-- **The cell data `L_m` attached at step `m` of the operation tower**, cell data on the stage
`Z^{(m)}` (blueprint `def:operation-tower`): at step `0`, the sum `L ⊔ L'_0` of `L` and the cell
data for the pairs outside `O`; at step `m + 1`, the cell data on `Z^{(m+1)}` for the pairs outside
the image of `i_m`. -/
noncomputable def opCells (B : OpBase K) : (n : Nat) → CellData ((opChain K B).obj n).val
  | 0 => CellData.sum B.extra (opPairCells K B.base B.old)
  | m + 1 => opPairCells K (opStep K B m).tgt (imageAt K (opStep K B m).map)

/-- **The cells attached at step `m` of the operation tower**, cells of the stage `Z^{(m+1)}`
(blueprint `def:operation-tower`): the attached cells of the chosen attachment (`attachCell`). The
cell at the index `(j, w)` of the cell data for the pairs is the cell written `c_{j,w}` in the
blueprint, and the cell at an index `a` of `L` is `c_a`. -/
noncomputable def opNewCell (B : OpBase K) :
    (n : Nat) → (a : (opCells K B n).Index) →
      ((opChain K B).next n).val.Cell ((opCells K B n).dim a)
  | 0, a => attachCell B.base _ a
  | m + 1, a => attachCell (opStep K B m).tgt _ a

/-- **The steps of the operation tower attach their cells** (blueprint
`lem:operation-tower-complex`). For every `m`, the step `i_m : Z^{(m)} → Z^{(m+1)}` attaches the
cells of step `m` (`opNewCell`) to `Z^{(m)}` along the cell data `L_m` (`opCells`). Each step is
a chosen attachment, which attaches its cells by `thm:attachment-exists`
(`isAttachment_attachIncl`). -/
theorem opAttach (B : OpBase K) :
    ∀ n : Nat, IsAttachment ((opChain K B).step n) (opCells K B n) (opNewCell K B n)
  | 0 => isAttachment_attachIncl _ _
  | _ + 1 => isAttachment_attachIncl _ _

/-- **The steps are injective at the objects of the pairs** (blueprint
`lem:operation-tower-injective`). If attaching cells to models of `C` is injective at `S_j` for
every index `j` of `K` (`def:attach-injective`), then the map `i_m : Z^{(m)}(S_j) → Z^{(m+1)}(S_j)`
is injective for every `j` and every `m`, since `i_m` attaches cells (`opAttach`). -/
theorem opChain_step_injective (B : OpBase K)
    (hinj : ∀ j : K.Index, AttachInjectiveAt C (K.pair j).obj) :
    ∀ (j : K.Index) (m : Nat), Function.Injective (((opChain K B).step m).app (K.pair j).obj) :=
  fun j m => hinj j _ _ _ _ _ (opAttach K B m)

/-- **The colimit `Z^{(∞)}` of the operation tower** (blueprint `def:operation-colimit`): the
objectwise colimit of the chain of models `opChain` (`def:model-chain-colimit`). It is an
abbreviation, so that its elements unfold to classes of pairs of an index `m` and an element of
`Z^{(m)}`. -/
noncomputable abbrev opColim (B : OpBase K) : Mod C := modelChainColim (opChain K B)

/-- **The legs `λ_m : Z^{(m)} → Z^{(∞)}` of the colimit of the operation tower** (blueprint
`def:operation-colimit`): the legs of the objectwise colimit (`def:model-chain-colimit`). -/
noncomputable abbrev opLeg (B : OpBase K) (n : Nat) :
    (modelCat C).Hom ((opChain K B).obj n) (opColim K B) :=
  (modelChainCocone (opChain K B)).leg n

/-- **The operation complex** (blueprint `def:operation-tower-complex`): the presentation of the
leg `λ_0 : Z → Z^{(∞)}` as a relative cell complex whose chain is the operation tower, whose cell
data and attached cells are those of `opCells` and `opNewCell` (each step attaches them by
`opAttach`), and whose cocone is that of the objectwise colimit, a colimit of models by
`thm:model-chain-colimit`. -/
noncomputable def opComplex (B : OpBase K) :
    RelCellComplex (opLeg K B 0) where
  chain := opChain K B
  cells := opCells K B
  newCell := opNewCell K B
  attach := opAttach K B
  cocone := modelChainCocone (opChain K B)
  leg_zero := rfl
  isColimit := modelChainCocone_isColimit (opChain K B)

/-- An element `w ∈ Z^{(m+1)}(S_j)` is the image under the step of the chain `opChain` of an
element of `Z^{(m)}(S_j)` exactly when it is in the image of the morphism `i_m` of the recursion
`opStep` (`imageAt`). The two conditions are two encodings of "`w` is in the image of `i_m`"; the
proof of blueprint `def:operation-tower` records that they agree. -/
theorem image_step_iff (B : OpBase K) (m : Nat) (j : K.Index)
    (w : ((opChain K B).next m).val.obj (K.pair j).obj) :
    (∃ x : ((opChain K B).obj m).val.obj (K.pair j).obj, ((opChain K B).step m).app _ x = w)
      ↔ imageAt K (opStep K B m).map j w := by
  cases m with
  | zero => exact Iff.rfl
  | succ m => exact Iff.rfl

end HomotopyHypothesis.Model
