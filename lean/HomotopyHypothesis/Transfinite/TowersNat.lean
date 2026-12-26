import HomotopyHypothesis.Transfinite.ClassicalTowers
import HomotopyHypothesis.Prerequisites.TransfiniteChainNat
import HomotopyHypothesis.Globular.FillerCast

/-!
# Presentations indexed by `ℕ` are presentations of length `ℕ`

Let `F : E → E'` be a morphism of globular extensions and `P` a presentation of `F` as a relative
cellular morphism (`def:rel-cellular`), with tower `T` (`def:cellular-tower`): stages `E_n` with
`E_0 = E`, steps `F_n : E_n → E_{n+1}`, and filler data `K_n = (I_n, p_n, h_n)` whose fillers `F_n`
adjoins exactly. This file reads `T` as a cellular tower of length `ℕ` and `P` as a presentation
of length `ℕ` of `F`, with the same set of generators and the same fillers read in `E'`. It
formalizes the end of the blueprint section "Towers of length `I`" (`sec:transfinite-towers`): the
definitions `def:tower-length-nat` (`CellularTower.toT`, `CellularTower.natPair`,
`CellularTower.natFiller`) and `def:presentation-length-nat` (`RelCellular.toT`), and the lemma
`lem:omega-is-transfinite` (`RelCellular.toT_gen`, `RelCellular.toT_genCell`,
`IsRelativeCellular.isTransfinite`).

The tower of length `ℕ` of `T` has the chain of length `ℕ` of the chain of `T`
(`def:chain-length-nat`), with the object `E_{n+1}` at the element `n ∈ ℕ`. Its generators
adjoined at `n` are the indices `i ∈ I_n`, each with source stage `natPred n` (the stage before
`n`: the base for `n = 0`, the element `k` for `n = k + 1`), the pair `p_{n,i}`, and the filler
`h_{n,i}` carried along the equation between `F_n` and the morphism of the chain from `natPred n`
to `n`. The cocone of the presentation of length `ℕ` has the legs of `P`. So the two towers have
the same set of generators, and the identity of that set preserves the fillers read in `E'`
(`rem:length-nat`).

The stage at `n` is free by `lem:free-stage-succ`, applied to the filler data `K_n` carried along
the same equation (`FillerData.cast`), which keeps the index set and the pairs by definition and
the fillers as packaged cells (`rem:filler-moves`). The pairs and the fillers are given by cases
on `n`, for `n = 0` and for `n = k + 1`, so that in each case the object at `natPred n` is `E_n` by
definition (`rem:omega-chain-transfinite`).

## Background

Recall from `Cellular/Tower.lean` that a cellular tower `T : CellularTower E`
(`def:cellular-tower`) has a chain `T.chain` of globular extensions starting at `E`, indexed by
`ℕ`, filler data `T.fillers n` over its step `n`, and the property `T.free n` that the step adjoins
exactly their fillers (`def:is-filling-by`); its generators `T.Gen` are the pairs `(n, i)` of a
step and an index of `T.fillers n` (`def:tower-generator`). A presentation `P : RelCellular F`
(`def:rel-cellular`) has a tower `P.tower` and a colimit cocone `P.cocone` with legs `λ_n` and
`λ_0 = F`; the packaged filler of a generator `(n, i)` in `E'` is `P.genCell (n, i)`, the packaged
cell of `λ_{n+1}(h_{n,i})` (`def:gen-filler-cell`, `Transfinite/Towers.lean`).
`IsRelativeCellular F` says that `F` has a presentation (`def:is-rel-cellular`).

Recall from `Prerequisites/TransfiniteChainNat.lean` that a chain `c` indexed by `ℕ` has a chain
of length `ℕ`, `c.toT`, with the object `E_{n+1}` at the element `n` (`def:chain-length-nat`); that
a colimit cocone of `c` is a colimit cocone of `c.toT` with the same legs
(`ChainFrom.CoconeAt.toT_isColimit`, `lem:omega-chain-transfinite`); that `n` is the successor of
the stage `natPred n` (`natPred_isSucc`, `lem:nat-pred-succ`); and that the step `F_n` is the
morphism of `c.toT` from `natPred n` to `n` (`ChainFrom.step_eq_toT_none` for `n = 0`,
`ChainFrom.step_eq_toT_some` for `n = k + 1`; `lem:omega-chain-transfinite`). Recall from
`Globular/FillerCast.lean` that `Filler.cast h φ` is a filler `φ` of `G(p)` read as a filler of
`G'(p)` along an equation `h : G = G'`, with the same packaged cell (`Filler.cast_cellT`,
`def:filler-along-equations`), and from `Globular/CellTriple.lean` that a morphism carries equal
packaged cells to equal packaged cells (`GlobularFunctor.cellT_congr`, `rem:packaged-cells`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Filler data carried along an equation of morphisms. For morphisms `F, F' : E → E'` of globular
extensions with `F = F'` and filler data `K` over `F` (`def:filler-data`), the filler data over
`F'` with the index set and the pairs of `K`, by definition, and the fillers of `K` carried along
the equation (`Filler.cast`, `def:filler-along-equations`), with their packaged cells unchanged
(`rem:filler-moves`). It serves the proof of `def:tower-length-nat` and has no blueprint node of
its own. -/
def FillerData.cast {E E' : GlobularExtension} {F F' : GlobularFunctor E E'} (h : F = F')
    (K : FillerData F) : FillerData F' where
  Index := K.Index
  pair := K.pair
  filler i := Filler.cast h (K.filler i)

/-- Adjoining exactly the fillers survives carrying the filler data along an equation of morphisms:
for morphisms `F, F' : E → E'` of globular extensions with `F = F'` and filler data `K` over `F`
such that `F` adjoins exactly the fillers of `K` (`def:is-filling-by`), `F'` adjoins exactly the
fillers of `FillerData.cast h K`. It serves the proof of `def:tower-length-nat` and has no
blueprint node of its own. -/
theorem IsFillingBy.cast {E E' : GlobularExtension} {F F' : GlobularFunctor E E'} (h : F = F')
    {K : FillerData F} (hK : IsFillingBy K) : IsFillingBy (FillerData.cast h K) := by
  subst h
  exact hK

variable {E : GlobularExtension}

/-- The pairs of the tower of length `ℕ` of a cellular tower (`def:tower-length-nat`, part (ii)).
For a cellular tower `T` from `E`, a natural number `n` and an index `i ∈ I_n`, the pair `p_{n,i}`,
read as a parallel pair of the object of the chain of length `ℕ` at `natPred n`. It is given by
cases on `n`, so that in each case that object is `E_n` by definition. -/
def CellularTower.natPair (T : CellularTower E) :
    (n : Nat) → (T.fillers n).Index → ParallelPair (T.chain.toT.obj (natPred n))
  | 0, i => (T.fillers 0).pair i
  | k + 1, i => (T.fillers (k + 1)).pair i

/-- The fillers of the tower of length `ℕ` of a cellular tower (`def:tower-length-nat`, part (ii)).
For a cellular tower `T` from `E`, a natural number `n` and an index `i ∈ I_n`, the filler
`h_{n,i}`, carried along the equation between the step `F_n` and the morphism of the chain of
length `ℕ` from `natPred n` to `n` (`ChainFrom.step_eq_toT_none`, `ChainFrom.step_eq_toT_some`,
`def:filler-along-equations`). It is given by cases on `n`. -/
noncomputable def CellularTower.natFiller (T : CellularTower E) :
    (n : Nat) → (i : (T.fillers n).Index) →
      Filler (T.chain.toT.next n) (ParallelPair.map
        (T.chain.toT.map (WellOrder.nat.stages.le_of_lt (natPred_isSucc n).left)) (T.natPair n i))
  | 0, i => Filler.cast T.chain.step_eq_toT_none ((T.fillers 0).filler i)
  | k + 1, i => Filler.cast (T.chain.step_eq_toT_some k) ((T.fillers (k + 1)).filler i)

/-- The tower of length `ℕ` of a cellular tower (`def:tower-length-nat`). For a cellular tower `T`
from `E` (`def:cellular-tower`), with steps `F_n` and filler data `K_n = (I_n, p_n, h_n)`, the
cellular tower of length `ℕ` (`def:transfinite-tower`) with the chain of length `ℕ` of the chain
of `T` (`def:chain-length-nat`) and, at `n ∈ ℕ`, the generators `i ∈ I_n`, each with source stage
`natPred n`, the pair `p_{n,i}` (`CellularTower.natPair`) and the filler `h_{n,i}` carried along the
step (`CellularTower.natFiller`). The stage at `n` is free by `lem:free-stage-succ`, since `n` is
the successor of `natPred n` and the morphism between them adjoins exactly the fillers of `K_n`
carried along the same equation (`FillerData.cast`, `IsFillingBy.cast`). -/
noncomputable def CellularTower.toT (T : CellularTower E) : TCellularTower E WellOrder.nat where
  chain := T.chain.toT
  Index n := (T.fillers n).Index
  src n _ := natPred n
  src_lt n _ := (natPred_isSucc n).left
  pair n i := T.natPair n i
  filler n i := T.natFiller n i
  free n := match n with
    | 0 => isFreeStage_of_succ T.chain.toT 0 (natPred_isSucc 0)
        (FillerData.cast T.chain.step_eq_toT_none (T.fillers 0))
        (IsFillingBy.cast _ (T.free 0))
    | k + 1 => isFreeStage_of_succ T.chain.toT (k + 1) (natPred_isSucc (k + 1))
        (FillerData.cast (T.chain.step_eq_toT_some k) (T.fillers (k + 1)))
        (IsFillingBy.cast _ (T.free (k + 1)))

/-- The presentation of length `ℕ` of a presentation (`def:presentation-length-nat`). For a
presentation `P` of a morphism `F : E → E'` of globular extensions as a relative cellular morphism
(`def:rel-cellular`), with legs `λ_n`, the presentation of length `ℕ` of `F`
(`def:transfinite-rel-cellular`) with the tower of length `ℕ` of the tower of `P`
(`CellularTower.toT`) and the cocone of `P` read at the stages of length `ℕ`
(`ChainFrom.CoconeAt.toT`): the leg `λ_0 = F` at the base and the leg `λ_{n+1}` at `n ∈ ℕ`. -/
noncomputable def RelCellular.toT {E' : GlobularExtension} {F : GlobularFunctor E E'}
    (P : RelCellular F) : TRelCellular WellOrder.nat F where
  tower := P.tower.toT
  cocone := P.cocone.toT
  leg_base := P.leg_zero
  isColimit := ChainFrom.CoconeAt.toT_isColimit P.isColimit

/-- The generators of the presentation of length `ℕ` (`lem:omega-is-transfinite`, part (1), first
half): for a presentation `P` of `F : E → E'` as a relative cellular morphism, the set of
generators of the tower of length `ℕ` of its tower (`def:transfinite-tower-generator`) is the set
of generators of its tower (`def:tower-generator`), by definition. -/
theorem RelCellular.toT_gen {E' : GlobularExtension} {F : GlobularFunctor E E'}
    (P : RelCellular F) : P.toT.tower.Gen = P.tower.Gen := rfl

/-- The fillers of the generators of the presentation of length `ℕ`, read in the target
(`lem:omega-is-transfinite`, part (1), second half). For a presentation `P` of `F : E → E'` as a
relative cellular morphism and every generator `g = (n, i)` of its tower, the filler of `g` read in
`E'` as a generator of `RelCellular.toT P` (`def:transfinite-rel-cellular`, part (3)) is the
packaged filler of `g` in `E'` (`def:gen-filler-cell`), the packaged cell of `λ_{n+1}(h_{n,i})`.
By cases on `n`: the filler of `g` in the tower of length `ℕ` is `h_{n,i}` carried along an
equation of morphisms, with the same packaged cell (`Filler.cast_cellT`), and `λ_{n+1}` carries
equal packaged cells to equal packaged cells (`GlobularFunctor.cellT_congr`). -/
theorem RelCellular.toT_genCell {E' : GlobularExtension} {F : GlobularFunctor E E'}
    (P : RelCellular F) : ∀ g : P.tower.Gen, P.toT.genCell g = P.genCell g
  | ⟨0, i⟩ => (P.cocone.leg 1).cellT_congr
      (Filler.cast_cellT P.tower.chain.step_eq_toT_none ((P.tower.fillers 0).filler i))
  | ⟨k + 1, i⟩ => (P.cocone.leg (k + 2)).cellT_congr
      (Filler.cast_cellT (P.tower.chain.step_eq_toT_some k) ((P.tower.fillers (k + 1)).filler i))

/-- A relative cellular morphism is relative cellular of some length (`lem:omega-is-transfinite`,
part (2)): if a morphism `F : E → E'` of globular extensions is relative cellular
(`def:is-rel-cellular`), then it is relative cellular of some length
(`def:transfinite-rel-cellular`, part (2)), with `I = ℕ` and the presentation `RelCellular.toT`. -/
theorem IsRelativeCellular.isTransfinite {E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : IsRelativeCellular F) : IsTransfiniteRelCellular F :=
  Nonempty.elim hF (fun P => ⟨Nat, WellOrder.nat, ⟨P.toT⟩⟩)

end HomotopyHypothesis.Globular
