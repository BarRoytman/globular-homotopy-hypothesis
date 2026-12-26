import HomotopyHypothesis.Transfinite.ModelStage
import HomotopyHypothesis.Prerequisites.ChainOfSteps
import HomotopyHypothesis.Models.Complex

/-!
# `ω` suffices for relative cell complexes

Let `E` be a globular extension, `I` a well-ordered set and `P` a presentation of length `I` of a
morphism of models `i : X → X'` of `E` as a relative cell complex
(`def:transfinite-rel-cell-complex`). This file proves that `i` has a presentation `Q` as a
relative cell complex, indexed by the natural numbers (`def:rel-cell-complex`), that attaches
exactly the cells of `P` (`def:attaches-exactly`), with stage clauses that hold at every step:
there is a bijection `e` from the index set of `Q` onto that of `P` with
`cell_P(e(r)) = cell_Q(r)` for every index `r` of `Q`. There is no hypothesis on `E`. It formalizes
the second half of the blueprint section "`ω` suffices" (`sec:omega-suffices`): the definition
`def:rounds-model-omega` (`omegaChain`, `omegaBdry`, `omegaCells`, `omegaPresentation`) and the
theorem `thm:omega-suffices-models` (`exists_relCellComplex_of_transfinite`, restated as
`TRelCellComplex.exists_relCellComplex` in `Transfinite/Main.lean`, which the blueprint's `\lean`
tag names).

The presentation `Q` is the presentation of the rounds at the top (`sec:transfinite-rounds`,
`Transfinite/ModelLevels.lean` to `Transfinite/ModelStage.lean`): its chain is
`X = B^{(⊤,0)} → B^{(⊤,1)} → ⋯`, with the steps `b^⊤_n`; its step `n` attaches the cells
`ζ^⊤_{n,g}` along `K_⊤(S_n)`, for the cells `g` of `P` new at `S_n`; and its legs
`π^⊤_n : B^{(⊤,n)} → X'` form a colimit cocone by `isChainColimit_top`. The bijection sends
`(n, g)` to `g`: it is injective because a cell is new at one round at most (`new_unique`) and
surjective because every cell is new at some round (`exists_new`), and the attached cell of
`(n, g)` is `π^⊤_{n+1}(ζ^⊤_{n,g}) = i_{st(g),⊤}(c_g) = λ_{st(g)}(c_g)` (`Round.nextPi_c`). The
rounds enter only this proof and the corresponding proof for globular extensions
(`Transfinite/ExtOmega.lean`; `rem:rounds-local`).

The cell data at step `n` have the index set `N_⊤(S_n)` and the dimensions `dim g`, with no case
distinction on `n`; only their boundary data are given by cases on `n` (`omegaBdry`), so that the
`n`-th object of the chain is `B^{(⊤,n)}` by definition in each case (`rem:rounds-encoding`). So
the index `(n, g)` gives its cell `g` of `P` with no case distinction.

## Background

Recall from `Models/Complex.lean` that a presentation `Q : RelCellComplex i` of a morphism of
models `i : X → X'` as a relative cell complex (`def:rel-cell-complex`) consists of a chain
`Q.chain` of models starting at `X`, indexed by `ℕ`, cell data `Q.cells n` on its stage `n`,
cells `Q.newCell n a` of the stage `n + 1` that the step `n` attaches along them (`Q.attach n`,
`def:is-attachment`), and a colimit cocone `Q.cocone` whose leg at `0` is `i`. Its index set
`Q.Idx` consists of the pairs `(n, a)`, and `Q.cellOf (n, a)` is the attached cell of `(n, a)`,
the image of `Q.newCell n a` in `X'`, with its dimension (`def:presentation-index`).
`Q.AttachesExactly cell stage` (`def:attaches-exactly`) says that some bijection `e` from `Q.Idx`
onto the index set of the family `cell` satisfies `cell (e a) = Q.cellOf a` and the stage clause
`stage (e a) n` for every index `a = (n, a')`. Recall from `Transfinite/Complexes.lean` that the
index set `P.Idx` of a presentation of length `I` consists of the pairs `g = (a, c)` of `a ∈ I`
and a cell `c` attached at `a`, and that `P.cellOf g` is `λ_a(c_g)` with its dimension
(`def:transfinite-presentation-index`). Recall from `Prerequisites/ChainOfSteps.lean` the chain
`ChainFrom.ofSteps` of given stages and steps, the cocone `ChainFrom.ofStepsCocone` of compatible
legs (`def:chain-of-steps`), and `ChainFrom.ofStepsCocone_isColimit` (`lem:chain-of-steps`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'} {I : Type}
  {W : WellOrder I}

/-- The chain of the presentation of the rounds of models at the top (`def:rounds-model-omega`, part
(1)). For a presentation `P` of length `I` of `i : X → X'`, the chain
`X = B^{(⊤,0)} → B^{(⊤,1)} → ⋯` of the models of the rounds at the top and their steps `b^⊤_n`
(`ChainFrom.ofSteps`, `def:chain-of-steps`). It starts at `X` because round `0` is `X` at every
level. -/
noncomputable def omegaChain (P : TRelCellComplex W i) : ChainFrom (modelCat E) X :=
  ChainFrom.ofSteps (fun n => rB P n .top) (fun n => rι P n .top)

/-- The boundary data of the cell data at step `n` of the presentation of the rounds at the top
(`def:rounds-model-omega`, part (2)). For a presentation `P` of length `I` of `i : X → X'`, a
natural number `n` and `g ∈ N_⊤(S_n)`, the boundary datum `t^{src(g),⊤}_n(q_{n,g})` of `K_⊤(S_n)`,
read as a boundary datum of the `n`-th object of `omegaChain P`. It is given by cases on `n`, so
that in each case that object is `B^{(⊤,n)}` by definition. -/
noncomputable def omegaBdry (P : TRelCellComplex W i) :
    (n : Nat) → (g : (rounds P n).Index .top) →
      ((omegaChain P).obj n).val.Bdry (P.tower.dim g.val.1 g.val.2)
  | 0, g => ((rounds P 0).cells .top).bdry g
  | k + 1, g => ((rounds P (k + 1)).cells .top).bdry g

/-- The cell data `K_⊤(S_n)` at step `n` of the presentation of the rounds at the top
(`def:rounds-model-omega`, part (2)). For a presentation `P` of length `I` of `i : X → X'` and a
natural number `n`, the cell data on the `n`-th object of `omegaChain P` with the set
`N_⊤(S_n)`, which is the set of all the cells new at `S_n` since every level lies at or below the
top, the dimensions `dim g` and the boundary data `omegaBdry P n`. -/
noncomputable def omegaCells (P : TRelCellComplex W i) (n : Nat) :
    CellData ((omegaChain P).obj n).val where
  Index := (rounds P n).Index .top
  dim g := P.tower.dim g.val.1 g.val.2
  bdry := omegaBdry P n

/-- The presentation of the rounds of models at the top (`def:rounds-model-omega`). For a
presentation `P` of length `I` of `i : X → X'`, the presentation of `i` as a relative cell complex
(`def:rel-cell-complex`) whose chain is `omegaChain P`, whose step `n` attaches the cells
`ζ^⊤_{n,g}` along `omegaCells P n` (the attachment of the round `S_n` at the top, given by cases
on `n` as the boundary data are), and whose cocone has the legs `π^⊤_n : B^{(⊤,n)} → X'`
(`ChainFrom.ofStepsCocone`, `def:rounds-model-omega`, part (3)). Its leg at `0` is
`π^⊤_0 = i_{*,⊤} = λ_* = i`, and the cocone is a colimit cocone by `isChainColimit_top` and
`lem:chain-of-steps`. -/
noncomputable def omegaPresentation (P : TRelCellComplex W i) : RelCellComplex i where
  chain := omegaChain P
  cells := omegaCells P
  newCell n g := (rounds P n).c .top g
  attach n := match n with
    | 0 => (rounds P 0).isAtt .top
    | k + 1 => (rounds P (k + 1)).isAtt .top
  cocone := ChainFrom.ofStepsCocone (fun n => rπ P n .top) (fun n => (rounds P n).nextPi_ι .top)
  leg_zero := P.leg_base
  isColimit := ChainFrom.ofStepsCocone_isColimit (isChainColimit_top P)

/-- `ω` suffices for relative cell complexes (`thm:omega-suffices-models`). Let `E` be a globular
extension, `I` a well-ordered set with well-order `W` and `P` a presentation of length `I` of a
morphism of models `i : X → X'` of `E` as a relative cell complex
(`def:transfinite-rel-cell-complex`). Then `i` has a presentation `Q` as a relative cell complex
(`def:rel-cell-complex`) that attaches exactly the cells `cell_P(g)`, `g ∈ A_P`, with stage
clauses that hold at every step (`def:attaches-exactly`, `def:transfinite-presentation-index`):
there is a bijection `e : A_Q → A_P` with `cell_P(e(r)) = cell_Q(r)` for every `r ∈ A_Q`. In the
proof `Q` is `omegaPresentation P` and `e(n, g) = g`. The blueprint's `\lean` tag names the
restatement `TRelCellComplex.exists_relCellComplex` in `Transfinite/Main.lean`. -/
theorem exists_relCellComplex_of_transfinite (P : TRelCellComplex W i) :
    ∃ Q : RelCellComplex i, Q.AttachesExactly P.cellOf (fun _ _ => True) := by
  refine ⟨omegaPresentation P, fun a => a.2.val, fun a b hab => ?_, fun g => ?_,
    fun a => ?_⟩
  · -- Injectivity: a cell is new at one round at most.
    obtain ⟨n, g⟩ := a
    obtain ⟨n', g'⟩ := b
    have hval : g.val = g'.val := hab
    have hg' : (rounds P n').New g.val :=
      Eq.subst (motive := fun x => (rounds P n').New x) hval.symm g'.property.1
    have hn : n = n' := new_unique P g.property.1 hg'
    subst hn
    exact congrArg (Sigma.mk n) (Subtype.ext hval)
  · -- Surjectivity: every cell is new at some round, and is attached there at the top.
    obtain ⟨n, hn⟩ := exists_new P g
    exact ⟨⟨n, ⟨g, hn, trivial⟩⟩, rfl⟩
  · -- The attached cell of `(n, g)` is `π^⊤_{n+1}(ζ^⊤_{n,g}) = λ_{st(g)}(c_g)`.
    obtain ⟨n, g⟩ := a
    refine ⟨?_, trivial⟩
    exact congrArg (Sigma.mk (P.tower.dim g.val.1 g.val.2)) ((rounds P n).nextPi_c .top g).symm

end HomotopyHypothesis.Model
