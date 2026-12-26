import HomotopyHypothesis.Transfinite.ClassicalComplexes
import HomotopyHypothesis.Prerequisites.TransfiniteChainNat
import HomotopyHypothesis.Models.Complex

/-!
# Presentations of relative cell complexes indexed by `ℕ` are of length `ℕ`

Let `E` be a globular extension and `Q` a presentation of a morphism of models `i : X → X'` of `E`
as a relative cell complex (`def:rel-cell-complex`), with stages `X = X^{(0)}, X^{(1)}, …`, steps
`i_k : X^{(k)} → X^{(k+1)}`, cell data `K_k` on `X^{(k)}` with sets `A_k`, dimensions `dim_k a` and
boundary data `β_{k,a}`, attached cells `c_{k,a}` of `X^{(k+1)}`, and cocone `λ`. This file reads
`Q` as a presentation of length `ℕ` of `i`, with the same index set and the same attached cells. It
formalizes the end of the blueprint section "Relative cell complexes of length `I`"
(`sec:transfinite-complexes`): the definition `def:complex-length-nat` (`RelCellComplex.toT`,
`RelCellComplex.natBdry`) and the lemma `lem:omega-complex-transfinite`
(`RelCellComplex.toT_cellOf`, `IsRelCellComplex.isTransfinite`).

The presentation of length `ℕ` of `Q` has the chain of length `ℕ` of the chain of `Q`
(`def:chain-length-nat`), with the object `X^{(n+1)}` at the element `n ∈ ℕ`; at `n` it attaches
the cells `a ∈ A_n`, each with source stage `natPred n` (the stage before `n`: the base for
`n = 0`, the element `k` for `n = k + 1`), dimension `dim_n a`, boundary datum `β_{n,a}` and cell
`c_{n,a}`; its cocone has the legs of `Q`. The stage at `n` is free by `lem:free-stage-model-succ`,
since the morphism of the chain of length `ℕ` from `natPred n` to `n` is the step `i_n`, which
attaches the cells `c_{n,a}` (`RelCellComplex.natAttach`). The boundary data are given by cases on
`n` (`RelCellComplex.natBdry`), so that in each case the object at `natPred n` is `X^{(n)}` by
definition; the index sets and the dimensions are those of `K_n` for every `n`.

## Background

Recall from `Models/Complex.lean` that a presentation `Q : RelCellComplex i` of a morphism of
models `i : X → X'` (`def:rel-cell-complex`) has a chain `Q.chain` of models starting at `X`,
indexed by `ℕ`, cell data `Q.cells n` on its stage `n`, cells `Q.newCell n a` of the stage `n + 1`
attached by the step `n` (`Q.attach n`, `def:is-attachment`), and a colimit cocone `Q.cocone` with
legs `λ_n` and `λ_0 = i`; its index set `Q.Idx` is the set of the pairs `(n, a)`, and
`Q.cellOf (n, a)` is the attached cell `(dim_n a, λ_{n+1}(c_{n,a}))` (`def:presentation-index`).
`IsRelCellComplex i` says that `i` has a presentation.

Recall from `Prerequisites/TransfiniteChainNat.lean` that a chain `c` indexed by `ℕ` has a chain
of length `ℕ`, `c.toT`, with the object `X^{(n+1)}` at the element `n` (`def:chain-length-nat`);
that a colimit cocone of `c` is a colimit cocone of `c.toT` with the same legs
(`ChainFrom.CoconeAt.toT_isColimit`, `lem:omega-chain-transfinite`); that `n` is the successor of
the stage `natPred n` (`natPred_isSucc`, `lem:nat-pred-succ`); and that the step `i_n` is the
morphism of `c.toT` from `natPred n` to `n` (`ChainFrom.step_eq_toT_none` for `n = 0`,
`ChainFrom.step_eq_toT_some` for `n = k + 1`; `lem:omega-chain-transfinite`). Presentations of
length `I` (`TRelCellComplex`) with their index sets and attached cells are those of
`Transfinite/Complexes.lean`, and freeness at a successor stage (`isFreeStageModel_of_succ`) is in
`Transfinite/ClassicalComplexes.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'}

/-- The boundary data of the presentation of length `ℕ` of a presentation (`def:complex-length-nat`,
part (ii)). For a presentation `Q` of `i : X → X'` as a relative cell complex, a natural number `n`
and an index `a ∈ A_n`, the boundary datum `β_{n,a}`, read as a boundary datum of the object of the
chain of length `ℕ` at `natPred n`. It is given by cases on `n`, so that in each case that object is
`X^{(n)}` by definition. -/
def RelCellComplex.natBdry (Q : RelCellComplex i) :
    (n : Nat) → (a : (Q.cells n).Index) → (Q.chain.toT.obj (natPred n)).val.Bdry ((Q.cells n).dim a)
  | 0, a => (Q.cells 0).bdry a
  | k + 1, a => (Q.cells (k + 1)).bdry a

/-- The cell data `K_n` read on the object of the chain of length `ℕ` at `natPred n`: for a
presentation `Q` of `i : X → X'` as a relative cell complex and a natural number `n`, the cell data
with the set `A_n`, the dimensions `dim_n a` and the boundary data `RelCellComplex.natBdry Q n`. It
serves the proof of `def:complex-length-nat` and has no blueprint node of its own. -/
def RelCellComplex.natCells (Q : RelCellComplex i) (n : Nat) :
    CellData (Q.chain.toT.obj (natPred n)).val where
  Index := (Q.cells n).Index
  dim := (Q.cells n).dim
  bdry := Q.natBdry n

/-- The morphism of the chain of length `ℕ` from `natPred n` to `n` attaches the cells of step `n`:
for a presentation `Q` of `i : X → X'` as a relative cell complex and every `n ∈ ℕ`, that morphism
attaches the cells `c_{n,a}` along `RelCellComplex.natCells Q n` (`def:is-attachment`). By cases on
`n`, the morphism is the step `i_n` (`ChainFrom.step_eq_toT_none`, `ChainFrom.step_eq_toT_some`),
which attaches these cells (`Q.attach n`). It serves the proof of `def:complex-length-nat` and has
no blueprint node of its own. -/
theorem RelCellComplex.natAttach (Q : RelCellComplex i) : ∀ n : Nat,
    IsAttachment (Q.chain.toT.map (WellOrder.nat.stages.le_of_lt (natPred_isSucc n).left))
      (Q.natCells n) (Q.newCell n)
  | 0 => Eq.subst (motive := fun f => IsAttachment f (Q.cells 0) (Q.newCell 0))
      Q.chain.step_eq_toT_none (Q.attach 0)
  | k + 1 => Eq.subst (motive := fun f => IsAttachment f (Q.cells (k + 1)) (Q.newCell (k + 1)))
      (Q.chain.step_eq_toT_some k) (Q.attach (k + 1))

/-- The presentation of length `ℕ` of a presentation of a relative cell complex
(`def:complex-length-nat`). For a presentation `Q` of a morphism of models `i : X → X'` as a
relative cell complex (`def:rel-cell-complex`), the presentation of length `ℕ` of `i`
(`def:transfinite-rel-cell-complex`) with (i) the chain of length `ℕ` of the chain of `Q`
(`def:chain-length-nat`); (ii) at `n ∈ ℕ`, the cells `a ∈ A_n`, each with source stage
`natPred n`, dimension `dim_n a`, boundary datum `β_{n,a}` (`RelCellComplex.natBdry`) and cell
`c_{n,a}`; and (iii) the cocone of `Q` read at the stages of length `ℕ` (`ChainFrom.CoconeAt.toT`),
with the leg `λ_0 = i` at the base. The stage at `n` is free by `lem:free-stage-model-succ`, since
`n` is the successor of `natPred n` and the morphism between them attaches the cells of step `n`
(`RelCellComplex.natAttach`). -/
noncomputable def RelCellComplex.toT (Q : RelCellComplex i) : TRelCellComplex WellOrder.nat i where
  tower :=
    { chain := Q.chain.toT
      Index := fun n => (Q.cells n).Index
      src := fun n _ => natPred n
      src_lt := fun n _ => (natPred_isSucc n).left
      dim := fun n a => (Q.cells n).dim a
      bdry := fun n a => Q.natBdry n a
      newCell := fun n a => Q.newCell n a
      free := fun n => isFreeStageModel_of_succ Q.chain.toT n (natPred_isSucc n) (Q.natCells n)
        (Q.newCell n) (Q.natAttach n) }
  cocone := Q.cocone.toT
  leg_base := Q.leg_zero
  isColimit := ChainFrom.CoconeAt.toT_isColimit Q.isColimit

/-- The index set and the attached cells of the presentation of length `ℕ`
(`lem:omega-complex-transfinite`, part (1)): for a presentation `Q` of `i : X → X'` as a relative
cell complex, the index set of `RelCellComplex.toT Q` is that of `Q`, and every index `(n, a)` has
the same attached cell `(dim_n a, λ_{n+1}(c_{n,a}))` in both (`def:presentation-index`,
`def:transfinite-presentation-index`), by definition. -/
theorem RelCellComplex.toT_cellOf (Q : RelCellComplex i) (a : Q.Idx) :
    Q.toT.cellOf a = Q.cellOf a := rfl

/-- A relative cell complex is a relative cell complex of some length
(`lem:omega-complex-transfinite`, part (2)): if a morphism of models `i : X → X'` is a relative cell
complex (`def:rel-cell-complex`), then it is a relative cell complex of some length
(`def:transfinite-rel-cell-complex`, part (2)), with `I = ℕ` and the presentation
`RelCellComplex.toT`. -/
theorem IsRelCellComplex.isTransfinite (h : IsRelCellComplex i) :
    IsTransfiniteRelCellComplex i :=
  Nonempty.elim h (fun Q => ⟨Nat, WellOrder.nat, ⟨Q.toT⟩⟩)

end HomotopyHypothesis.Model
