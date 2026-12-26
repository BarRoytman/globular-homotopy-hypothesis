import HomotopyHypothesis.FreeModels.RankedCellsChain

/-!
# The chain of stages as a presentation

The chain of stages of a system of ranked generators is a presentation of the base of the
constructed solution, attaching at step `k` exactly the cells of the generators of rank `k`.
Blueprint chapter "Free models on globular sets" (`ch:free-models`), section "Attaching ranked
generators" (`sec:ranked-cells`): the first paragraph of the proof of
`thm:ranked-cells-presentation`.

The presentation `colimComplex` of `f₀ : X → Z` has the chain of the stages `X^{(k)}`, at step `k`
the cell data `K_k` of the generators of rank `k` with the attached cells `c_{k,h}`, and the
colimit cocone `λ`, with `λ_0 = f₀`. Its index set is the set of the pairs `(k, h)` with
`r(h) = k`; the map `(k, h) ↦ h` is a bijection onto the generators, with inverse
`h ↦ (r(h), h)`, and the attached cell of `(k, h)` is `(|h|, λ_{k+1}(c_{k,h})) = (|h|, y⁰_h)`
(`colimComplex_attachesExactly`).

The cell data of the chain at step `n` (`chainCells`) have the index set of the generators of rank
`n` and their dimensions, given by one formula for every `n`; only the boundary data, whose type
mentions the `n`-th object of the chain, are given by cases on `n` (`chainCellBdry`). So the index
`(n, a)` of the presentation determines its generator `a` with no case split.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X : Mod E}

/-- The boundary data of the cells attached at step `n` of the chain of stages, read on the `n`-th
object of the chain: those of `K_n` (`stageCells`), by cases on `n`. -/
noncomputable def RankedCells.chainCellBdry (S : RankedCells X) :
    (n : Nat) → (a : {h : S.Gen // S.rank h = n}) → (S.stageChain.obj n).val.Bdry (S.dim a.val)
  | 0 => (S.stageCells (S.stage 0)).bdry
  | n + 1 => (S.stageCells (S.stage (n + 1))).bdry

/-- The cell data attached at step `n` of the chain of stages, on its `n`-th object: the set of the
generators of rank `n`, their dimensions, and the boundary data of `K_n`. -/
noncomputable def RankedCells.chainCells (S : RankedCells X) (n : Nat) :
    CellData (S.stageChain.obj n).val where
  Index := {h : S.Gen // S.rank h = n}
  dim a := S.dim a.val
  bdry := S.chainCellBdry n

/-- The presentation of the base `f₀` of the constructed solution as a relative cell complex
(`def:rel-cell-complex`): the chain of stages, the cells `c_{n,h}` of the generators `h` of rank
`n` attached at step `n` by `i_n` (`thm:attachment-exists`), and the colimit cocone `λ`
(`thm:model-chain-colimit`). -/
noncomputable def RankedCells.colimComplex (S : RankedCells X) : RelCellComplex S.colimBase where
  chain := S.stageChain
  cells := S.chainCells
  newCell n := attachCell (S.stage n).model (S.stageCells (S.stage n))
  attach n := match n with
    | 0 => S.isAttachment_stageStep 0
    | n + 1 => S.isAttachment_stageStep (n + 1)
  cocone := S.colimCocone
  leg_zero := rfl
  isColimit := S.colimCocone_isColimit

/-- The presentation `colimComplex` attaches exactly the cells `(|h|, y⁰_h)` of the generators,
the cell of `h` at step `r(h)` (`def:attaches-exactly`): the bijection from its index set onto the
generators is `(n, h) ↦ h`, with inverse `h ↦ (r(h), h)`. -/
theorem RankedCells.colimComplex_attachesExactly (S : RankedCells X) :
    S.colimComplex.AttachesExactly (fun h : S.Gen => ⟨S.dim h, S.colimGen h⟩)
      (fun h k => S.rank h = k) := by
  refine ⟨fun a => a.2.val, fun a b hab => ?_, fun h => ⟨⟨S.rank h, ⟨h, rfl⟩⟩, rfl⟩,
    fun a => ?_⟩
  · revert hab
    cases a with
    | mk n a =>
      cases b with
      | mk m b =>
        cases a with
        | mk g hg =>
          cases b with
          | mk g' hg' =>
            intro hab
            have he : g = g' := hab
            subst he
            subst hg
            subst hg'
            rfl
  · cases a with
    | mk n a =>
      cases a with
      | mk g hg =>
        subst hg
        exact ⟨rfl, rfl⟩

end HomotopyHypothesis.Model
