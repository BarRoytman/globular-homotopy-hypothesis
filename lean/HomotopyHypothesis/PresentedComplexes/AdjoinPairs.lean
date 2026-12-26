import HomotopyHypothesis.PresentedComplexes.RepCellImage
import HomotopyHypothesis.PresentedComplexes.Adjoin
import HomotopyHypothesis.PresentedComplexes.Colimit
import HomotopyHypothesis.Cellular.FillUniversal
import HomotopyHypothesis.Globular.ExtColimChain

/-!
# Adjoining fillers of pairs of representables, and the chosen colimit of a chain

This file formalizes the subsections "Adjoining fillers of pairs of representables" and "The chosen
colimit of a chain" of the section "Adjoining fillers and colimits"
(`sec:presentedcomplexes-constructions`) of the chapter "Complexes over a presented extension". Both
constructions are made over an arbitrary globular extension `Θ`.

Let `E` be a presented extension over `Θ` with base `λ`. A family of pairs of representables
`P = (U_i, m_i, y_i, y'_i)_{i ∈ I}` of `E` consists of tables `U_i` and parallel `m_i`-cells
`y_i, y'_i` of the representables `D^{U_i}_E`; its pair at `i` is the pair `p_i` read at the object
`λ(|U_i|_Θ)` along the chosen cocone `𝖼^Θ_{U_i}` (`def:rep-pairs`: `PresentedExt.RepPairs`,
`PresentedExt.adjoinPairsPair`). The chosen filling `(E'_P, F_P, h)` of `P` is a morphism
`F_P : E → E'_P` of globular extensions with fillers `h_i` of the image pairs `F_P(p_i)` such that
`F_P` adjoins exactly these fillers (`def:adjoin-pairs-map`, `lem:adjoin-pairs-map`). The extension
adjoining fillers of `P` is the presented extension `E⟦P⟧ = E[K_P]` of `def:presented-adjoin`, with
a new generator `X_i` of arity table `U_i` and dimension `m_i` for each `i` and the cellular
morphism `(F_P, γ_P) : E → E⟦P⟧` (`def:adjoin-pairs`). The outputs of its generators are those of
`def:presented-adjoin-generators` (3), and `lem:adjoin-pairs` computes their faces: the output of
`X_i` has source `F_P(y_i)` and target `F_P(y'_i)`.

The second part concerns cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented extensions
over `Θ`, for `n ≥ 0`. It chooses once a colimit cocone `d` under the chain of the stages and steps
`(E_n, ϖ_n)` in `GExt` (`def:chosen-chain-cocone`, `lem:chosen-chain-cocone`), and forms along it
the colimit `E_∞` of `def:presented-colimit` with its legs `(d_n, γ^∞_n) : E_n → E_∞`
(`def:chosen-chain-colimit`). In the Lean statements the family of steps `(ϖ_n, γ_n)` is the
argument `σ`, and `(σ n).map` is the morphism of globular extensions `ϖ_n`.

The declarations used by later files are `PresentedExt.adjoinPairs`, `PresentedExt.adjoinPairsHom`,
`PresentedExt.adjoinPairsNew`, `PresentedExt.adjoinPairs_src_output`,
`PresentedExt.adjoinPairs_tgt_output`, `PresentedExt.chosenColim`, `PresentedExt.chosenColimLeg`,
and the properties of the two choices, `PresentedExt.isFillingBy_adjoinPairsData` and
`PresentedExt.chosenColimCocone_isColimit`.

The proofs are those of the blueprint. The chosen filling of `P` is the chosen filling extension of
the pairs `p_i` (`chosenFillExt`, `chosenFillGlobular`, `chosenFillFiller` in
`Cellular/ChosenFilling.lean`, `def:chosen-filling`), a choice from `thm:filling-exists`; the chosen
colimit is chosen with `Classical.choose` from part (1) of `thm:chain-ext-colimit`. No declaration
of the file uses the extensions constructed in the proofs of these theorems (`rem:adjoin-pairs`,
`rem:chosen-chain-colimit`). The
faces of the output of `X_i` come from `thm:presented-adjoin` (c), which in Lean is an equation of
pairs formed by a dimension and a cell; the dimensions agree by definition, and the equation of the
cells is extracted from it. The theorems `PresentedExt.adjoinPairs_ext`,
`PresentedExt.adjoinPairsHom_map` and `PresentedExt.chosenColimLeg_def` are unfolding equations with
no blueprint node of their own.

## Background

A presented extension `E` over `Θ` (`PresentedExt Θ`, `def:presented-extension`) is a globular
extension `E.ext` with a base `λ : Θ → E.ext`, sets `E.Gen T n` of generators of arity table `T` and
dimension `n`, and outputs `φ_X`, `(n+1)`-cells of the representable `D^T_E` (`tableRep E.ext T`,
the representable model on the vertex `|T|_E` of the chosen cocone `𝖼^E_T = chosenCocone E T`). A
morphism of presented extensions `(σ, γ)` (`PresentedExt.Hom`, `def:presented-hom`) is a morphism
`σ` of globular extensions compatible with the bases, with an injective map `γ` of generators
compatible with the outputs; it is cellular (`PresentedExt.CellularHom`,
`def:presented-cellular-hom`) when the outputs of the generators outside the image of `γ` present
`σ`.

A parallel pair (`ParallelPair`, `def:parallel-pair`) is a dimension, an object and two parallel
cells there; a filler (`Filler`, `def:filler`) is a cell one dimension higher with that source and
target. Filler data `K = (I, p, h)` over `F : E → E'` (`FillerData F`, `def:filler-data`) consists
of pairs `p_i` of `E` and fillers `h_i` in `E'` of their images; `IsFillingBy K`
(`def:is-filling-by`) says that `F` adjoins exactly the fillers of `K`. The pair read at `λ(a)`
(`pairAt`, `def:pair-at-object`) moves a pair of parallel cells of `D^U_E` to the object `λ(a)`
along a globular sum structure `(U, s)` on `a`; here `s` is the chosen cocone `𝖼^Θ_U`, read as a
globular sum structure on its vertex `|U|_Θ` (`GlobularSumOn.chosen Θ U`). For filler data `K` over
`F : E → E'` whose pairs lie at the objects `λ(a_i)`, the first subsection of the section forms the
presented extension `E[K]` (`PresentedExt.adjoin`, `def:presented-adjoin`),
whose generators are the old generators `old X` of `E` and one new generator `new i` for each index
`i` (`PresentedExt.AdjoinGen`, `def:presented-adjoin-generators`), and the cellular morphism
`E → E[K]` (`PresentedExt.adjoinHom`). For a morphism `σ : E → E'` and a cell `z` of `D^U_E`, the
cell `σ(z)` of `D^U_{E'}` is `repCompareCell σ U z` (`RepCellImage.lean`), the comparison `ζ^σ_U(z)`
(`def:representable-comparison`) read through `def:cell-to-restrict`.

The chain of stages `X_n` and steps `x_n` in a category is `ChainFrom.ofSteps`
(`def:chain-of-steps`); a cocone under a chain (`CoconeAt`, `def:chain-cocone`) has legs compatible
with the steps, and it is a colimit (`IsColimit`, `def:chain-colimit`) when every cocone factors
through it by exactly one morphism. The category `GExt` of globular extensions (`def:ext-cat`) is
`extCat`. For a colimit cocone `d` under the chain of the stages and steps `(E_n, ϖ_n)`, the second
subsection of the section forms the colimit `E_∞` (`PresentedExt.colim`,
`def:presented-colimit`) and its legs (`PresentedExt.colimLeg`, `thm:presented-colimit` (b)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-! ### Adjoining fillers of pairs of representables -/

/-- **Family of pairs of representables** (`def:rep-pairs` (1)). For a presented extension `E`
over `Θ`, a family `P = (U_i, m_i, y_i, y'_i)_{i ∈ I}` consists of a set `I` and, for each `i ∈ I`,
a table `U_i`, a number `m_i ≥ 0` and parallel `m_i`-cells `y_i, y'_i` of the representable
`D^{U_i}_E`. The cells of `D^{U_i}_E` are the cells of `E` at `|U_i|_E`, and the field `parallel`
states parallelism there, which is parallelism in `D^{U_i}_E`. -/
structure PresentedExt.RepPairs (E : PresentedExt Θ) : Type 1 where
  /-- The index set `I`. -/
  Index : Type
  /-- The table `U_i`. -/
  table : Index → Table
  /-- The dimension `m_i` of the two cells. -/
  dim : Index → Nat
  /-- The first cell `y_i`. -/
  src : (i : Index) → (tableRep E.ext (table i)).val.Cell (dim i)
  /-- The second cell `y'_i`. -/
  tgt : (i : Index) → (tableRep E.ext (table i)).val.Cell (dim i)
  /-- The cells `y_i` and `y'_i` are parallel. -/
  parallel : ∀ i : Index, Parallel E.ext (dim i) (src i) (tgt i)

/-- **The pair of a family at an index** (`def:rep-pairs` (2)). For a presented extension `E` over
`Θ` with base `λ`, a family `P` of pairs of representables of `E` and `i ∈ I`, the pair `p_i` read
at `λ(|U_i|_Θ)` of `(y_i, y'_i)` along the chosen cocone `𝖼^Θ_{U_i}`: the parallel pair of `E` of
dimension `m_i` at `λ(|U_i|_Θ)` given by
`p_i = (ζ_i(y_i), ζ_i(y'_i))`, `ζ_i = ζ_{𝖼^E_{U_i}, λ_* 𝖼^Θ_{U_i}}`. -/
noncomputable def PresentedExt.adjoinPairsPair (E : PresentedExt Θ) (P : E.RepPairs)
    (i : P.Index) : ParallelPair E.ext :=
  pairAt E.base (GlobularSumOn.chosen Θ (P.table i)) (P.src i) (P.tgt i) (P.parallel i)

/-- **The chosen filling of a family of pairs**, its globular extension (`def:adjoin-pairs-map`).
For a presented extension `E` over `Θ` and a family `P` of pairs of representables of `E`, the
globular extension `E'_P` of the chosen filling `(E'_P, F_P, h)` of `P`: the chosen filling
extension of the pairs `p_i` (`def:chosen-filling`). -/
noncomputable def PresentedExt.adjoinPairsTarget (E : PresentedExt Θ) (P : E.RepPairs) :
    GlobularExtension :=
  chosenFillExt (E.adjoinPairsPair P)

/-- **The chosen filling of a family of pairs**, its morphism (`def:adjoin-pairs-map`). For a
presented extension `E` over `Θ` and a family `P` of pairs of representables of `E`, the morphism
of globular extensions `F_P : E → E'_P` of the chosen filling of `P`: the chosen filling morphism
of the pairs `p_i` (`def:chosen-filling`). -/
noncomputable def PresentedExt.adjoinPairsMap (E : PresentedExt Θ) (P : E.RepPairs) :
    GlobularFunctor E.ext (E.adjoinPairsTarget P) :=
  chosenFillGlobular (E.adjoinPairsPair P)

/-- **The chosen filling of a family of pairs**, its filler data (`def:adjoin-pairs-map`). For a
presented extension `E` over `Θ` and a family `P` of pairs of representables of `E` indexed by `I`,
the filler data `K_P = (I, p, h)` over `F_P`, formed by the pairs `p_i` of `P` and the chosen
fillers `h_i` of their images (`def:chosen-filling`). -/
noncomputable def PresentedExt.adjoinPairsData (E : PresentedExt Θ) (P : E.RepPairs) :
    FillerData (E.adjoinPairsMap P) :=
  ⟨P.Index, E.adjoinPairsPair P, chosenFillFiller (E.adjoinPairsPair P)⟩

/-- **The chosen filling adjoins exactly the fillers of its data** (`lem:adjoin-pairs-map`, first
part). For a presented extension `E` over `Θ` and a family `P` of pairs of representables of `E`,
the morphism `F_P` of the chosen filling adjoins exactly the fillers of its filler data `K_P`. It
is the property of the chosen filling extension (`def:chosen-filling`). -/
theorem PresentedExt.isFillingBy_adjoinPairsData (E : PresentedExt Θ) (P : E.RepPairs) :
    IsFillingBy (E.adjoinPairsData P) :=
  isFillingBy_chosenFillGlobular (E.adjoinPairsPair P)

/-- **The extension adjoining fillers of a family of pairs** (`def:adjoin-pairs` (1)). For a
presented extension `E` over `Θ` with base `λ` and a family `P` of pairs of representables of `E`,
the presented extension `E⟦P⟧ = E[K_P]` of `def:presented-adjoin` (1), formed with the objects
`a_i = |U_i|_Θ` of `Θ` and the chosen cocones `𝖼^Θ_{U_i}` as globular sum structures on them. Its
globular extension is `E'_P` and its base is `F_P ∘ λ`. The last argument, the equation
`p_i` lies at `λ(a_i)`, holds by definition. -/
noncomputable def PresentedExt.adjoinPairs (E : PresentedExt Θ) (P : E.RepPairs) : PresentedExt Θ :=
  E.adjoin (E.adjoinPairsData P) (E.isFillingBy_adjoinPairsData P)
    (fun i => (chosenCocone Θ (P.table i)).pt) (fun i => GlobularSumOn.chosen Θ (P.table i))
    (fun _ => rfl)

/-- **The morphism adjoining fillers of a family of pairs** (`def:adjoin-pairs` (3)). For a
presented extension `E` over `Θ` and a family `P` of pairs of representables of `E`, the cellular
morphism of presented extensions `(F_P, γ_P) : E → E⟦P⟧` of `def:presented-adjoin` (2), with `γ_P`
the inclusion of the generators of `E`. -/
noncomputable def PresentedExt.adjoinPairsHom (E : PresentedExt Θ) (P : E.RepPairs) :
    PresentedExt.CellularHom E (E.adjoinPairs P) :=
  E.adjoinHom (E.adjoinPairsData P) (E.isFillingBy_adjoinPairsData P)
    (fun i => (chosenCocone Θ (P.table i)).pt) (fun i => GlobularSumOn.chosen Θ (P.table i))
    (fun _ => rfl)

/-- **The new generator of an index** (`def:adjoin-pairs` (2)). For a presented extension `E` over
`Θ`, a family `P` of pairs of representables of `E` and `i ∈ I`, the generator `X_i` of `E⟦P⟧` of
arity table `U_i` and dimension `m_i` given by the index `i`. Its type is that of `new i` by
definition, since the chosen structure on `|U_i|_Θ` has table `U_i` and the pair `p_i` has
dimension `m_i`; no transport occurs (`rem:adjoin-pairs`). -/
noncomputable def PresentedExt.adjoinPairsNew (E : PresentedExt Θ) (P : E.RepPairs)
    (i : P.Index) : (E.adjoinPairs P).Gen (P.table i) (P.dim i) :=
  PresentedExt.AdjoinGen.new (E := E) (K := E.adjoinPairsData P)
    (a := fun i => (chosenCocone Θ (P.table i)).pt) (s := fun i => GlobularSumOn.chosen Θ (P.table i)) i

/-! ### Generators and outputs of `E⟦P⟧` -/

/-- The globular extension underlying `E⟦P⟧` is `E'_P`, by definition (`def:adjoin-pairs` (1)). -/
theorem PresentedExt.adjoinPairs_ext (E : PresentedExt Θ) (P : E.RepPairs) :
    (E.adjoinPairs P).ext = E.adjoinPairsTarget P := rfl

/-- The morphism of globular extensions underlying `(F_P, γ_P) : E → E⟦P⟧` is `F_P`, by definition
(`def:adjoin-pairs` (3)). -/
theorem PresentedExt.adjoinPairsHom_map (E : PresentedExt Θ) (P : E.RepPairs) :
    (E.adjoinPairsHom P).map = E.adjoinPairsMap P := rfl

/-- **Generators after adjoining fillers of a family of pairs** (`lem:adjoin-pairs` (a)). For a
presented extension `E` over `Θ`, a family `P` of pairs of representables of `E`, a table `T`,
`n ≥ 0` and a generator `X ∈ Gen^E_{T,n}`, the map `γ_P` sends `X` to `X` read as a generator of
`E⟦P⟧`, the generator `old X` of the first summand. -/
theorem PresentedExt.adjoinPairsHom_gen (E : PresentedExt Θ) (P : E.RepPairs) {T : Table}
    {n : Nat} (X : E.Gen T n) :
    (E.adjoinPairsHom P).gen X = PresentedExt.AdjoinGen.old X := rfl

/-- **The pairs of the chosen filling** (`lem:adjoin-pairs-map`, second part). For a presented
extension `E` over `Θ` with base `λ`, a family `P` of pairs of representables of `E` and `i ∈ I`,
the pair of the filler data `K_P` at `i` is the pair `p_i` of `P` at `i`, the pair read at
`λ(|U_i|_Θ)` of `(y_i, y'_i)` along `𝖼^Θ_{U_i}`. -/
theorem PresentedExt.adjoinPairsData_pair (E : PresentedExt Θ) (P : E.RepPairs) (i : P.Index) :
    (E.adjoinPairsData P).pair i
      = pairAt E.base (GlobularSumOn.chosen Θ (P.table i)) (P.src i) (P.tgt i) (P.parallel i) :=
  rfl

/-- **The source of the output of a new generator** (`lem:adjoin-pairs` (b), source). For a
presented extension `E` over `Θ`, a family `P = (U_i, m_i, y_i, y'_i)_{i ∈ I}` of pairs of
representables of `E` with chosen filling `(E'_P, F_P, h)`, and `i ∈ I`, the output of the new
generator `X_i`, an `(m_i+1)`-cell of `D^{U_i}_{E'_P}`, has source `s(φ_{X_i}) = F_P(y_i)`. -/
theorem PresentedExt.adjoinPairs_src_output (E : PresentedExt Θ) (P : E.RepPairs) (i : P.Index) :
    (tableRep (E.adjoinPairs P).ext (P.table i)).val.src
        ((E.adjoinPairs P).output (E.adjoinPairsNew P i))
      = repCompareCell (E.adjoinPairsHom P).map (P.table i) (P.src i) := by
  -- Part (c) of `thm:presented-adjoin` at the index `i`, with `y = y_i` and `y' = y'_i`: the pair
  -- of `K_P` at `i` is the pair read at `λ(|U_i|_Θ)` of `(y_i, y'_i)` by definition. Its source
  -- part is an equation of pairs formed by a dimension and a cell.
  have h := (E.adjoinOutput_src_tgt (E.adjoinPairsData P) (fun i => (chosenCocone Θ (P.table i)).pt)
    (fun i => GlobularSumOn.chosen Θ (P.table i)) (fun _ => rfl) i (P.src i) (P.tgt i)
    (P.parallel i) rfl).left
  -- Both dimensions are `m_i` by definition, so the second components are equal cells.
  have h2 := eq_of_heq (Sigma.mk.inj h).right
  exact h2

/-- **The target of the output of a new generator** (`lem:adjoin-pairs` (b), target). For a
presented extension `E` over `Θ`, a family `P = (U_i, m_i, y_i, y'_i)_{i ∈ I}` of pairs of
representables of `E` with chosen filling `(E'_P, F_P, h)`, and `i ∈ I`, the output of the new
generator `X_i`, an `(m_i+1)`-cell of `D^{U_i}_{E'_P}`, has target `t(φ_{X_i}) = F_P(y'_i)`. -/
theorem PresentedExt.adjoinPairs_tgt_output (E : PresentedExt Θ) (P : E.RepPairs) (i : P.Index) :
    (tableRep (E.adjoinPairs P).ext (P.table i)).val.tgt
        ((E.adjoinPairs P).output (E.adjoinPairsNew P i))
      = repCompareCell (E.adjoinPairsHom P).map (P.table i) (P.tgt i) := by
  -- Part (c) of `thm:presented-adjoin` at the index `i`, target part, as for the source.
  have h := (E.adjoinOutput_src_tgt (E.adjoinPairsData P) (fun i => (chosenCocone Θ (P.table i)).pt)
    (fun i => GlobularSumOn.chosen Θ (P.table i)) (fun _ => rfl) i (P.src i) (P.tgt i)
    (P.parallel i) rfl).right
  have h2 := eq_of_heq (Sigma.mk.inj h).right
  exact h2

/-! ### The chosen colimit of a chain -/

/-- **The chosen colimit cocone of a chain**, its vertex (`def:chosen-chain-cocone`). For
presented extensions `E_n` over `Θ` and cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}`, `n ≥ 0`,
the vertex `L` of the colimit cocone under the chain of the stages and steps `(E_n, ϖ_n)` in `GExt`
chosen once and for all. -/
noncomputable def PresentedExt.chosenColimExt (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) : GlobularExtension :=
  Classical.choose (exists_chain_colimit_extCat
    (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map))).left

/-- **The chosen colimit cocone of a chain** (`def:chosen-chain-cocone`). For presented extensions
`E_n` over `Θ` and cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}`, `n ≥ 0`, the colimit cocone `d`
with vertex `L` and legs `d_n` under the chain of the stages and steps `(E_n, ϖ_n)` in `GExt`,
chosen once and for all. -/
noncomputable def PresentedExt.chosenColimCocone (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) :
    (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt
      (PresentedExt.chosenColimExt E σ) :=
  Classical.choose (Classical.choose_spec (exists_chain_colimit_extCat
    (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map))).left)

/-- **The chosen colimit cocone is a colimit** (`lem:chosen-chain-cocone`). For presented
extensions `E_n` over `Θ` and cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}`, `n ≥ 0`, the chosen
colimit cocone of the chain is a colimit cocone under the chain of the stages and steps
`(E_n, ϖ_n)` in `GExt`. -/
theorem PresentedExt.chosenColimCocone_isColimit (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) :
    (PresentedExt.chosenColimCocone E σ).IsColimit :=
  Classical.choose_spec (Classical.choose_spec (exists_chain_colimit_extCat
    (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map))).left)

/-- **The chosen colimit of a chain of cellular morphisms** (`def:chosen-chain-colimit` (1)). For
presented extensions `E_n` over `Θ` with bases `λ_n` and cellular morphisms
`(ϖ_n, γ_n) : E_n → E_{n+1}`, `n ≥ 0`, the colimit `E_∞` of the chain along the chosen colimit
cocone `d` (`def:presented-colimit`): the globular extension `L` with base `d_0 ∘ λ_0` and the
generators and outputs of `def:presented-colimit-generators`. -/
noncomputable def PresentedExt.chosenColim (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) : PresentedExt Θ :=
  PresentedExt.colim E σ (PresentedExt.chosenColimCocone E σ)
    (PresentedExt.chosenColimCocone_isColimit E σ)

/-- **The legs of the chosen colimit** (`def:chosen-chain-colimit` (2)). For presented extensions
`E_n` over `Θ` and cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}`, `n ≥ 0`, and for `n ≥ 0`, the
morphism of presented extensions `(d_n, γ^∞_n) : E_n → E_∞` of `thm:presented-colimit` (b), with
`d_n` the `n`-th leg of the chosen colimit cocone. -/
noncomputable def PresentedExt.chosenColimLeg (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (n : Nat) :
    PresentedExt.Hom (E n) (PresentedExt.chosenColim E σ) :=
  PresentedExt.colimLeg E σ (PresentedExt.chosenColimCocone E σ)
    (PresentedExt.chosenColimCocone_isColimit E σ) n

/-- The leg of the chosen colimit at `n` is the leg of the colimit of `def:presented-colimit` along
the chosen cocone, by definition. -/
theorem PresentedExt.chosenColimLeg_def (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (n : Nat) :
    PresentedExt.chosenColimLeg E σ n
      = PresentedExt.colimLeg E σ (PresentedExt.chosenColimCocone E σ)
          (PresentedExt.chosenColimCocone_isColimit E σ) n := rfl

end HomotopyHypothesis.Globular
