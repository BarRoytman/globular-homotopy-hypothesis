import HomotopyHypothesis.PresentedComplexes.Presented
import HomotopyHypothesis.Transfinite.Towers

/-!
# The one-step presentation of a filling, and pairs read at an object of `Θ`

This file formalizes the first two subsections of the blueprint section "Adjoining fillers and
colimits" (`sec:presentedcomplexes-constructions`).

Let `F : E → E'` be a morphism of globular extensions and `K = (I, p, h)` filler data over `F`
such that `F` adjoins exactly the fillers of `K`. The first part presents `F` as a relative
cellular morphism by the one-step tower `T_K`. Its chain is `E → E' → E' → ⋯`, with the steps
`F_0 = F` and `F_{n+1} = id_{E'}`; its filler data are `K` at step `0` and empty at the later
steps (`def:filling-one-step-tower`: `fillingChain`, `fillingTower`); and the cocone `μ` of the
presentation has the legs `μ_0 = F` and `μ_{n+1} = id_{E'}` (`def:filling-one-step`: `fillingCocone`,
`RelCellular.ofFilling`, `RelCellular.ofFillingIndex`).
Every generator of `T_K` has the form `(0, j)` with `j ∈ I`. Sending `(0, j)` to its index `j` is a
bijection onto `I`, and the generator `(0, j)` has the arity `Z_j`, the dimension `n_j` and as
packaged filler the packaged cell of `h_j`, for the pair `p_j` of dimension `n_j` at the object
`Z_j` (`lem:filling-one-step`:
`RelCellular.ofFillingIndex_injective`, `RelCellular.ofFillingIndex_surjective`,
`RelCellular.ofFilling_gen`).

The second part fixes a morphism `λ : Θ → E` and an object `a` of `Θ` with a globular sum structure
of table `U`. It moves a pair of parallel cells of the representable `D^U_E` to a parallel pair of
`E` at the object `λ(a)` (`def:pair-at-object`: `pairAt`).

The formalization follows the blueprint proofs. The proof `fillingCocone_isColimit` that `μ` is a
colimit is part of the proof of `def:filling-one-step` (2). The steps, the filler data and the legs are
defined by cases on `n`, so that the stage at `n + 1` is `E'` by definition. The proof that
`pairAt` is a parallel pair identifies parallel cells of `E` at an object `Z` with parallel cells of
the representable model `y(Z)` (`parallel_yonedaModel`, `parallel_of_yonedaModel`, in
`SumCompare.lean`).

The main declarations are `RelCellular.ofFilling` with its three lemmas, which the proof of
`thm:presented-adjoin` uses (`PresentedComplexes/Adjoin.lean`), and `pairAt`.

## Background

Filler data `K` over `F : E → E'` (`FillerData F`, in `Cellular/Filling.lean`, `def:filler-data`)
consist of an index set `I` (`K.Index`), a parallel pair `p_j` of `E` (`K.pair j`) for every
`j ∈ I`, and a filler `h_j` in `E'` (`K.filler j`) of its image `F(p_j)`. The morphism `F` adjoins
exactly the fillers of `K` (`IsFillingBy K`, `def:is-filling-by`) if, for every morphism
`G : E → D` and every family of fillers in `D` of the pairs `G(p_j)`, there is exactly one
morphism `V : E' → D` with `V ∘ F = G` that carries each `h_j` to the prescribed filler. The empty
filler data over a morphism (`FillerData.empty`, in `Cellular/Identity.lean`,
`def:empty-filler-data`) have no indices.

A cellular tower from `E` (`CellularTower E`, in `Cellular/Tower.lean`, `def:cellular-tower`) is a
chain `E = E_0 → E_1 → ⋯` of globular extensions (`ChainFrom extCat E`, `def:chain`) together with
filler data `K_n` over each step `F_n` such that `F_n` adjoins exactly the fillers of `K_n`. Its
generators (`Gen`, `def:tower-generator`) are the pairs `(n, j)` of a step `n` and an index `j` of
`K_n`. A presentation of `F` as a relative cellular morphism (`RelCellular F`, `def:rel-cellular`)
is a cellular tower from `E` together with a colimit cocone with vertex `E'` under its chain
(`CoconeAt` and `CoconeAt.IsColimit`, in `Prerequisites/Chain.lean`, `def:chain-cocone` and
`def:chain-colimit`) whose leg at `0` is `F`. For a presentation `P` and a generator `r = (k, j)`
whose pair lies at the object `S` of `E_k`, the arity `P.genArity r` is the object `a_r` of `E`
that the composite `F_{<k}` of the first `k` steps carries to `S`, and `P.genSystem.pairDim r` is
the dimension `d_r` of the pair (`Cellular/Generators.lean`, `def:presentation-generators`). The
filler of `r` in `E'` (`def:gen-filler`) is the image of the filler of `(k, j)` under the leg at
`k + 1`; `P.genCell r` is this filler packaged as a triple of a dimension, an object and a cell
(`Transfinite/Towers.lean`, `rem:packaged-cells`).

A globular sum structure `s` on an object `a` of `Θ` (`GlobularSumOn Θ a`, in
`Globular/GlobularSumOn.lean`, `def:globular-sum-structure`) is a table `U` (`s.table`) together
with a colimit cocone `s.cocone` under `ι ∘ Δ_U` with vertex `a`. For a morphism `λ : Θ → E` and a
cocone `c` in `Θ`, `λ.mapCocone c` is the image cocone `λ_* c` (`Globular/Cell.lean`,
`def:image-cocone`). The chosen cocone `𝖼^E_U` of `U` in `E` is `chosenCocone E U`, with vertex
`|U|_E` (`Globular/Comparison.lean`, `def:chosen-cocone`), and the representable `D^U_E` is the
representable model `y(|U|_E)`. For a globular sum `c` of `U` in `E` with vertex `Z` and a cocone
`c'` with vertex `Z'`, `sumCompare hc c'` is the comparison `ζ_{c,c'} : y(Z) → y(Z')`
(`PresentedComplexes/SumCompare.lean`, `def:globular-sum-comparison`), the morphism of models that
sends the leg of `c` at each long vertex to the leg of `c'` there. Two `m`-cells of `E` at an
object are parallel (`Parallel E m`, `def:parallel-pair`) when `m = 0` or when they have the same
source and the same target; `Presheaf.Parallel` is the same condition for the cells of a presheaf
(`def:presheaf-parallel`). A parallel pair of `E` (`ParallelPair E`) is a dimension, an object and
two parallel cells at that object.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E E' : GlobularExtension}

/-! ### The one-step presentation of a filling -/

/-- **The one-step chain** (`def:filling-one-step-tower` (1)). The chain `E → E' → E' → ⋯` with the
steps `F_0 = F` and `F_{n+1} = id_{E'}`. -/
def fillingChain (F : GlobularFunctor E E') : ChainFrom extCat E where
  next _ := E'
  step n := match n with
    | 0 => F
    | _ + 1 => GlobularFunctor.id E'

/-- **The one-step tower** of a filling (`def:filling-one-step-tower` (2)). Let `F : E → E'` be a morphism of
globular extensions and `K` filler data over `F` such that `F` adjoins exactly the fillers of `K`.
The one-step tower `T_K` is the cellular tower from `E` with the chain `E → E' → E' → ⋯` of
`fillingChain F`, with the filler data `K_0 = K`, and with the empty filler data `K_{n+1}` over
`id_{E'}` for every `n ≥ 0`. The step `0` adjoins exactly the fillers of `K` by the hypothesis
`hK`, and the later steps adjoin exactly the fillers of the empty filler data by
`lem:empty-filling-id`. -/
def fillingTower {F : GlobularFunctor E E'} (K : FillerData F) (hK : IsFillingBy K) :
    CellularTower E where
  chain := fillingChain F
  fillers n := match n with
    | 0 => K
    | _ + 1 => FillerData.empty (GlobularFunctor.id E')
  free n := match n with
    | 0 => hK
    | _ + 1 => isFillingBy_empty_id E'

/-- **The one-step cocone** (`def:filling-one-step` (1)). The cocone `μ` with vertex `E'` under the
one-step chain `E → E' → E' → ⋯` of `fillingChain F`, with the legs `μ_0 = F` and
`μ_{n+1} = id_{E'}`. The cocone equations
`μ_1 ∘ F = μ_0` and `μ_{n+2} ∘ id_{E'} = μ_{n+1}` hold by definition. -/
def fillingCocone (F : GlobularFunctor E E') : (fillingChain F).CoconeAt (C := extCat) E' where
  leg n := match n with
    | 0 => F
    | _ + 1 => GlobularFunctor.id E'
  leg_step n := match n with
    | 0 => rfl
    | _ + 1 => rfl

/-- The cocone `μ` of `fillingCocone F` is a colimit (proof of `def:filling-one-step` (2)).
For a cocone `δ` with vertex `W` under the chain, the cocone equations give `δ_{k+1} = δ_1` for every
`k ≥ 0` and `δ_0 = δ_1 ∘ F`, so `δ_1` is the unique morphism `m : E' → W` with `m ∘ μ_n = δ_n` for
every `n`. -/
theorem fillingCocone_isColimit (F : GlobularFunctor E E') :
    (fillingCocone F).IsColimit := by
  intro W e
  -- The legs of `δ` at the identity steps agree: `δ_{k+1} = δ_1`, by induction on `k`.
  have hc : ∀ k : Nat, e.leg (k + 1) = e.leg 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact Eq.trans (e.leg_step (k + 1)) ih
  -- The morphism `δ_1` is compatible with the legs; it is unique because `μ_1 = id_{E'}`.
  refine ⟨e.leg 1, fun n => ?_, fun m hm => hm 1⟩
  cases n with
  | zero => exact e.leg_step 0
  | succ k => exact (hc k).symm

/-- The one-step presentation of a filling (`def:filling-one-step` (2)). Let `F : E → E'` be a
morphism of globular extensions and `K` filler data over `F` such that `F` adjoins exactly the
fillers of `K` (`def:is-filling-by`). The one-step presentation of `F` by `K` is the presentation
`(T_K, μ)` of `F` as a relative cellular morphism formed by the one-step tower `T_K` of
`fillingTower` and the cocone `μ` of `fillingCocone`, whose leg at `0` is `F`. -/
def RelCellular.ofFilling {F : GlobularFunctor E E'} (K : FillerData F) (hK : IsFillingBy K) :
    RelCellular F where
  tower := fillingTower K hK
  cocone := fillingCocone F
  leg_zero := rfl
  isColimit := fillingCocone_isColimit F

/-- The index of a generator of the one-step tower (`def:filling-one-step` (3)). Let `F : E → E'`
be a morphism of globular extensions and `K = (I, p, h)` filler data over `F` such that `F` adjoins
exactly the fillers of `K`. The generator `(0, j)` of the one-step tower `T_K` has the index
`j ∈ I`. The filler data at the steps `n + 1` are indexed by the empty type, so the tower has no
generator `(n + 1, x)`, and the second clause of the definition is vacuous. -/
def RelCellular.ofFillingIndex {F : GlobularFunctor E E'} (K : FillerData F)
    (hK : IsFillingBy K) : (RelCellular.ofFilling K hK).tower.Gen → K.Index
  | ⟨0, j⟩ => j
  | ⟨_ + 1, x⟩ => Empty.elim x

/-- The generators of the one-step presentation, injectivity of the index
(`lem:filling-one-step` (1)). Let `F : E → E'` be a morphism of globular extensions and `K` filler
data over `F` such that `F` adjoins exactly the fillers of `K`. Two generators of the one-step
tower `T_K` with the same index are equal. -/
theorem RelCellular.ofFillingIndex_injective {F : GlobularFunctor E E'} (K : FillerData F)
    (hK : IsFillingBy K) : Function.Injective (RelCellular.ofFillingIndex K hK)
  | ⟨0, _⟩, ⟨0, _⟩, h => congrArg (Sigma.mk 0) h
  | ⟨0, _⟩, ⟨_ + 1, x⟩, _ => Empty.elim x
  | ⟨_ + 1, x⟩, _, _ => Empty.elim x

/-- The generators of the one-step presentation, surjectivity of the index
(`lem:filling-one-step` (1)). Let `F : E → E'` be a morphism of globular extensions and
`K = (I, p, h)` filler data over `F` such that `F` adjoins exactly the fillers of `K`. Every
`j ∈ I` is the index of a generator of the one-step tower `T_K`, namely of `(0, j)`. -/
theorem RelCellular.ofFillingIndex_surjective {F : GlobularFunctor E E'} (K : FillerData F)
    (hK : IsFillingBy K) : Function.Surjective (RelCellular.ofFillingIndex K hK) :=
  fun j => ⟨⟨0, j⟩, rfl⟩

/-- The generators of the one-step presentation, arity, dimension and filler
(`lem:filling-one-step` (2)). Let `F : E → E'` be a morphism of globular extensions and
`K = (I, p, h)` filler data over `F` such that `F` adjoins exactly the fillers of `K`; for `j ∈ I`
let the pair `p_j` have dimension `n_j` and lie at the object `Z_j` of `E`. Let `P` be the one-step
presentation of `F` by `K`, `r` a generator of its tower and `j` the index of `r`. Then the arity of
`r` is `a_r = Z_j`, its dimension is `d_r = n_j`, and its filler in `E'` is the filler `h_j` of
`F(p_j)`. The fillers are compared as packaged cells (`rem:packaged-cells`), because by
`def:gen-filler` the filler of `r` lies at the object `μ_1(F(Z_j))` rather than at `F(Z_j)`. -/
theorem RelCellular.ofFilling_gen {F : GlobularFunctor E E'} (K : FillerData F)
    (hK : IsFillingBy K) (r : (RelCellular.ofFilling K hK).tower.Gen) :
    (RelCellular.ofFilling K hK).genArity r = (K.pair (RelCellular.ofFillingIndex K hK r)).obj ∧
      (RelCellular.ofFilling K hK).genSystem.pairDim r
        = (K.pair (RelCellular.ofFillingIndex K hK r)).dim ∧
      (RelCellular.ofFilling K hK).genCell r
        = E'.cellT (K.filler (RelCellular.ofFillingIndex K hK r)).cell := by
  -- Every generator is `(0, j)`: the filler data at the steps `k + 1` have no indices.
  cases r with
  | mk k j =>
    cases k with
    | succ k => exact Empty.elim j
    | zero =>
      -- The arity is `F_{<0}^{-1}(Z_j)` (`lem:presentation-generator-arity` (2)), and the
      -- composite `F_{<0}` of no steps is the identity of `E`, so the arity is `Z_j`.
      have hr : (RelCellular.ofFilling K hK).tower.objSect.r 0 (K.pair j).obj = (K.pair j).obj :=
        (RelCellular.ofFilling K hK).tower.objSect.upTo_r 0 (K.pair j).obj
      have harity : (RelCellular.ofFilling K hK).genArity ⟨0, j⟩ = (K.pair j).obj :=
        Eq.trans ((RelCellular.ofFilling K hK).genArity_eq 0 j) hr
      -- The filler is the image of `h_j` under the leg `μ_1 = id_{E'}`, which is `h_j`
      -- (`lem:image-cell-composite` (1)). The dimension `n_j` holds by definition.
      have hcell : (GlobularFunctor.id E').cell (K.filler j).cell = (K.filler j).cell :=
        GlobularFunctor.id_cell E' (K.filler j).cell
      exact ⟨harity, rfl, congrArg (fun c => E'.cellT c) hcell⟩

/-! ### Pairs read at an object of `Θ` -/

/-- The pair read at an object (`def:pair-at-object`). Let `λ : Θ → E` be a morphism of globular
extensions, `a` an object of `Θ`, `(U, s)` a globular sum structure on `a`, `m ≥ 0`, and `y, y'`
parallel `m`-cells of `E` at the vertex `|U|_E` of the chosen cocone `𝖼^E_U`, that is, parallel
`m`-cells of `D^U_E`. Let `ζ = ζ_{𝖼^E_U, λ_* s} : D^U_E → y(λ(a))` be the comparison of the chosen
cocone with the image cocone `λ_* s`. The pair read at `λ(a)` is the parallel pair of `E` of
dimension `m` at `λ(a)` with source `ζ(y)` and target `ζ(y')`. In Lean the morphism `λ` is `base`,
the table `U` is `s.table`, and `hp` is the hypothesis that `y` and `y'` are parallel. The cells
`ζ(y)` and `ζ(y')` are parallel because morphisms of presheaves preserve parallel cells
(`lem:presheaf-map-parallel`). -/
noncomputable def pairAt {Θ : GlobularExtension} (base : GlobularFunctor Θ E) {a : Θ.cat.Obj}
    (s : GlobularSumOn Θ a) {m : Nat} (y y' : E.Cell m (chosenCocone E s.table).pt)
    (hp : Parallel E m y y') : ParallelPair E where
  dim := m
  obj := base.obj a
  src := (sumCompare (chosenCocone_isColimit E s.table) (base.mapCocone s.cocone)).app _ y
  tgt := (sumCompare (chosenCocone_isColimit E s.table) (base.mapCocone s.cocone)).app _ y'
  parallel := parallel_of_yonedaModel m _ _ (Presheaf.map_parallel
    (sumCompare (chosenCocone_isColimit E s.table) (base.mapCocone s.cocone)) m y y'
    (parallel_yonedaModel m y y' hp))

/-- The pair read at `λ(a)` (`def:pair-at-object`) lies at the object `λ(a)`, by definition. -/
theorem pairAt_obj {Θ : GlobularExtension} (base : GlobularFunctor Θ E) {a : Θ.cat.Obj}
    (s : GlobularSumOn Θ a) {m : Nat} (y y' : E.Cell m (chosenCocone E s.table).pt)
    (hp : Parallel E m y y') : (pairAt base s y y' hp).obj = base.obj a := rfl

/-- The pair read at `λ(a)` (`def:pair-at-object`) has the dimension `m` of its cells, by
definition. -/
theorem pairAt_dim {Θ : GlobularExtension} (base : GlobularFunctor Θ E) {a : Θ.cat.Obj}
    (s : GlobularSumOn Θ a) {m : Nat} (y y' : E.Cell m (chosenCocone E s.table).pt)
    (hp : Parallel E m y y') : (pairAt base s y y' hp).dim = m := rfl

end HomotopyHypothesis.Globular
