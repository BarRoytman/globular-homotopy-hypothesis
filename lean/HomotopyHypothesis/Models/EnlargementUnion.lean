import HomotopyHypothesis.Models.Enlargement
import HomotopyHypothesis.Models.ChainColimitOfSteps

/-!
# The union of a sequence of enlargements: stages, steps, legs and cells

This file formalizes def:presentation-union-sequence, def:presentation-union-stages,
def:presentation-union, def:presentation-union-new-cells and def:presentation-union-cells of the
section "Composites of relative cell complexes" (`sec:models-flatten`,
chapter/models/flatten.tex) of the blueprint chapter on models. That the union is an enlargement
(lem:presentation-union, def:presentation-union-cocone, def:presentation-union-enlargement) is in
`Models/EnlargementUnionAttach.lean` and `Models/EnlargementUnionColimit.lean`.

The setting, fixed throughout this file and the next two. `Z_0 → Z_1 → ⋯` is a chain of models
given by its stages `Z_i` (`Zobj`) and steps `j_i : Z_i → Z_{i+1}` (`Zstep`), as in
sec:chain-steps; `f_0 : X → Z_0` is a morphism of models and `P^0` a presentation of `f_0`
(def:rel-cell-complex). Write `f_i : X → Z_i` for the composite `j_{i-1} ∘ ⋯ ∘ j_0 ∘ f_0`
(`unionMap`). For every `i` and every presentation `R` of `f_i` there is given an enlargement
`e_i(R)` of `R` along `j_i` (`ext i R`, def:presentation-enlargement). The presentations
`P^{i+1}` of `f_{i+1}` given by `e_i(P^i)` (`unionPres`) form a sequence, each enlarging the one
before, with comparison morphisms `h^i_n : P^i_n → P^{i+1}_n` (`vhom`).

The union `U` of the sequence (`uchain`, def:presentation-union) has stage `U_0 = X` and, for
`n ≥ 1`, stage `U_n = V_n`, the objectwise colimit of the stages `n` of the presentations along
the comparison morphisms (`ustage`); its steps are induced by the steps of the presentations
(`ustep`). The legs `v^i_n : P^i_n → U_n` (`vleg`) are a colimit cocone at every stage
(`vleg_isChainColimit`) and commute with the steps (`vleg_step`). At step `n` the union attaches
the cells of `P^0` at step `n` and the new cells of every enlargement at step `n`, all pushed to
`U_n` (`ucells`, with the cells `ucellsNew`); that it does so is part (1) of
lem:presentation-union (`uattach`, `Models/EnlargementUnionAttach.lean`). Only stage `0` is
special: there every `P^i_0` is `X` and every comparison morphism the identity, and the constant
chain takes the place of the colimit (lem:chain-colimit-constant).

The declarations of this file are internal to the construction of the union and live in the
namespace `RelCellComplex.Union`; each takes the setting `Zobj Zstep f₀ P₀ ext` as explicit
arguments. The union as an enlargement is `unionExt` (`Models/EnlargementUnionColimit.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

namespace RelCellComplex.Union

variable {X : Mod E} (Zobj : Nat → Mod E)
  (Zstep : (i : Nat) → (modelCat E).Hom (Zobj i) (Zobj (i + 1)))
  (f₀ : (modelCat E).Hom X (Zobj 0))

/-- The composite `f_i = j_{i-1} ∘ ⋯ ∘ j_0 ∘ f_0 : X → Z_i` of the first morphism with the first
`i` steps of the chain `(Z_i, j_i)` (blueprint def:presentation-union-sequence), defined by
recursion: `f_0` is given and `f_{i+1} = j_i ∘ f_i`. -/
def unionMap : (i : Nat) → (modelCat E).Hom X (Zobj i)
  | 0 => f₀
  | i + 1 => (modelCat E).comp (Zstep i) (unionMap i)

variable (P₀ : RelCellComplex f₀)
  (ext : (i : Nat) → (Q : RelCellComplex (unionMap Zobj Zstep f₀ i)) →
    Q.Enlargement (Zstep i))

/-- The sequence of presentations `P^i` of `f_i` (blueprint def:presentation-union-sequence):
`P^0`, then each the presentation given by the enlargement of the one before, `P^{i+1}` given by
`e_i(P^i)`. -/
def unionPres : (i : Nat) → RelCellComplex (unionMap Zobj Zstep f₀ i)
  | 0 => P₀
  | i + 1 => (ext i (unionPres i)).toComplex

/-- The comparison morphism `h^i_n : P^i_n → P^{i+1}_n` of the enlargement `e_i(P^i)`, from stage
`n` of a presentation to stage `n` of the next (blueprint def:presentation-union-sequence). -/
def vhom (i n : Nat) :
    (modelCat E).Hom ((unionPres Zobj Zstep f₀ P₀ ext i).chain.obj n)
      ((unionPres Zobj Zstep f₀ P₀ ext (i + 1)).chain.obj n) :=
  (ext i (unionPres Zobj Zstep f₀ P₀ ext i)).hom n

/-- The stages `n` of all the presentations, `i ↦ P^i_n`, the stages of a chain whose steps are
the comparison morphisms `h^i_n` (blueprint def:presentation-union-stages, part (1)). -/
abbrev vobj (n : Nat) : Nat → Mod E := fun i => (unionPres Zobj Zstep f₀ P₀ ext i).chain.obj n

/-- The objectwise colimit `V_n` of the stages `n` of the presentations along the comparison
morphisms, as a model (`chainColimModel`, def:model-chain-steps-colimit); for `n ≥ 1` it is stage
`n` of the union (blueprint def:presentation-union-stages, part (1)). -/
def ustage (n : Nat) : Mod E :=
  chainColimModel (vobj Zobj Zstep f₀ P₀ ext n) (fun i => vhom Zobj Zstep f₀ P₀ ext i n)

/-- The induced step `t_n : V_n → V_{n+1}` (blueprint def:presentation-union-stages, part (2)):
the morphism out of the colimit `V_n` given by the steps `x^i_n : P^i_n → P^i_{n+1}` of the
presentations followed by the legs of `V_{n+1}`. These form a cocone because the comparison
morphisms commute with the steps (`hom_step`). For `n ≥ 1` it is step `n` of the union. -/
def ustep (n : Nat) :
    (modelCat E).Hom (ustage Zobj Zstep f₀ P₀ ext n) (ustage Zobj Zstep f₀ P₀ ext (n + 1)) :=
  chainColimDesc (fun i => (vobj Zobj Zstep f₀ P₀ ext n i).val)
    (fun i => vhom Zobj Zstep f₀ P₀ ext i n)
    (fun i => (modelCat E).comp
      (chainColimModelLeg (vobj Zobj Zstep f₀ P₀ ext (n + 1))
        (fun i => vhom Zobj Zstep f₀ P₀ ext i (n + 1)) i)
      ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n))
    (fun i => by
      have hs := (ext i (unionPres Zobj Zstep f₀ P₀ ext i)).hom_step n
      refine Eq.trans (congrArg (fun t => (modelCat E).comp
        (chainColimModelLeg (vobj Zobj Zstep f₀ P₀ ext (n + 1))
          (fun i => vhom Zobj Zstep f₀ P₀ ext i (n + 1)) (i + 1)) t) hs.symm) ?_
      exact congrArg (fun t => (modelCat E).comp t
          ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n))
        ((isChainColimit_chainColimModel (vobj Zobj Zstep f₀ P₀ ext (n + 1))
          (fun i => vhom Zobj Zstep f₀ P₀ ext i (n + 1))).leg_step i))

/-- The union `U` of the sequence (blueprint def:presentation-union): the chain starting at
`X` whose stage `n ≥ 1` is `V_n` (`ustage`); its step `s_0` is the step `x^0_0 : X → P^0_1` of
`P^0` followed by the leg `P^0_1 → U_1`, and its step `s_n` for `n ≥ 1` is the induced step
`t_n` (`ustep n`). -/
def uchain : ChainFrom (modelCat E) X where
  next n := ustage Zobj Zstep f₀ P₀ ext (n + 1)
  step n := match n with
    | 0 => (modelCat E).comp
        (chainColimModelLeg (vobj Zobj Zstep f₀ P₀ ext 1)
          (fun i => vhom Zobj Zstep f₀ P₀ ext i 1) 0)
        (P₀.chain.step 0)
    | k + 1 => ustep Zobj Zstep f₀ P₀ ext (k + 1)

/-- The leg `v^i_n : P^i_n → U_n` from stage `n` of the `i`-th presentation to stage `n` of the
union (blueprint def:presentation-union): the identity of `X` at `n = 0`, and the leg of the
colimit `V_n` for `n ≥ 1`. -/
def vleg (i : Nat) : (n : Nat) →
    (modelCat E).Hom ((unionPres Zobj Zstep f₀ P₀ ext i).chain.obj n)
      ((uchain Zobj Zstep f₀ P₀ ext).obj n)
  | 0 => (modelCat E).id X
  | k + 1 => chainColimModelLeg (vobj Zobj Zstep f₀ P₀ ext (k + 1))
      (fun i => vhom Zobj Zstep f₀ P₀ ext i (k + 1)) i

/-- At every stage `n` the legs `v^i_n` are a colimit cocone of the chain `i ↦ P^i_n`
(def:chain-colimit-unbundled): for `n ≥ 1` this is the objectwise colimit
(lem:model-chain-steps-colimit); at `n = 0` every `P^i_0` is `X` and every comparison morphism
`h^i_0` the identity (`hom_zero`), so the identities of `X` are a colimit cocone
(lem:chain-colimit-constant). No blueprint node of its own. -/
theorem vleg_isChainColimit (n : Nat) :
    IsChainColimit (vobj Zobj Zstep f₀ P₀ ext n) (fun i => vhom Zobj Zstep f₀ P₀ ext i n)
      (fun i => vleg Zobj Zstep f₀ P₀ ext i n) := by
  cases n with
  | zero =>
    exact isChainColimit_const X (fun i => vhom Zobj Zstep f₀ P₀ ext i 0)
      (fun i => (ext i (unionPres Zobj Zstep f₀ P₀ ext i)).hom_zero)
  | succ k =>
    exact isChainColimit_chainColimModel (vobj Zobj Zstep f₀ P₀ ext (k + 1))
      (fun i => vhom Zobj Zstep f₀ P₀ ext i (k + 1))

/-- The legs commute with the steps: `v^i_{n+1} ∘ x^i_n = s_n ∘ v^i_n`, where `x^i_n` is step `n`
of `P^i` and `s_n` step `n` of the union. For `n ≥ 1` this is the definition of the step of the
union; at `n = 0` it follows by induction on `i` from `h^i_1 ∘ x^i_0 = x^{i+1}_0 ∘ h^i_0`
(`hom_step`), `h^i_0 = id_X` (`hom_zero`) and the cocone equations of the legs at stage `1`. No
blueprint node of its own. -/
theorem vleg_step (i n : Nat) :
    (modelCat E).comp (vleg Zobj Zstep f₀ P₀ ext i (n + 1))
        ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n)
      = (modelCat E).comp ((uchain Zobj Zstep f₀ P₀ ext).step n)
          (vleg Zobj Zstep f₀ P₀ ext i n) := by
  cases n with
  | zero =>
    -- At stage `0` every `P^i_0` is `X`; induction on `i`.
    induction i with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ ih
      have hs := (ext j (unionPres Zobj Zstep f₀ P₀ ext j)).hom_step 0
      have h0 := (ext j (unionPres Zobj Zstep f₀ P₀ ext j)).hom_zero
      have hl := (isChainColimit_chainColimModel (vobj Zobj Zstep f₀ P₀ ext 1)
        (fun i => vhom Zobj Zstep f₀ P₀ ext i 1)).leg_step j
      refine Eq.trans (congrArg (fun t => (modelCat E).comp
        (vleg Zobj Zstep f₀ P₀ ext (j + 1) 1)
        (((unionPres Zobj Zstep f₀ P₀ ext (j + 1)).chain.step 0).comp t)) h0).symm ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp
        (vleg Zobj Zstep f₀ P₀ ext (j + 1) 1) t) hs.symm) ?_
      exact congrArg (fun t => (modelCat E).comp t
        ((unionPres Zobj Zstep f₀ P₀ ext j).chain.step 0)) hl
  | succ k => rfl

/-- The new cell data of the union at step `n` (blueprint def:presentation-union-new-cells): the
sum over `i` of the new cell data `N^i_n` of the enlargement `e_i(P^i)`, pushed to `U_n` along
`v^{i+1}_n` (`CellData.sigma`, `CellData.map`, def:cell-data-operations). -/
def unew (n : Nat) : CellData ((uchain Zobj Zstep f₀ P₀ ext).obj n).val :=
  CellData.sigma (fun i =>
    ((ext i (unionPres Zobj Zstep f₀ P₀ ext i)).new n).map (vleg Zobj Zstep f₀ P₀ ext (i + 1) n))

/-- The new cells of the union at step `n` (blueprint def:presentation-union-new-cells): at the
index `(i, b)`, the new cell `d^i_{n,b}` of the enlargement `e_i(P^i)`, pushed to `U_{n+1}` along
`v^{i+1}_{n+1}`. -/
def unewCell (n : Nat) (q : (unew Zobj Zstep f₀ P₀ ext n).Index) :
    ((uchain Zobj Zstep f₀ P₀ ext).next n).val.Cell ((unew Zobj Zstep f₀ P₀ ext n).dim q) :=
  (vleg Zobj Zstep f₀ P₀ ext (q.1 + 1) (n + 1)).app _
    ((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).newCell n q.2)

/-- The cell data of the union at step `n` (blueprint def:presentation-union-cells): the cell
data `K^0_n` of `P^0` at step `n`, pushed along `v^0_n`, and the new cell data of every
enlargement (`unew`), as one sum. -/
abbrev ucells (n : Nat) : CellData ((uchain Zobj Zstep f₀ P₀ ext).obj n).val :=
  ((P₀.cells n).map (vleg Zobj Zstep f₀ P₀ ext 0 n)).sum (unew Zobj Zstep f₀ P₀ ext n)

/-- The cells of the union at step `n` (blueprint def:presentation-union-cells): the cells
`c^0_{n,a}` of `P^0`, pushed along `v^0_{n+1}`, and the new cells of every enlargement
(`unewCell`). -/
abbrev ucellsNew (n : Nat) :
    (q : (ucells Zobj Zstep f₀ P₀ ext n).Index) →
      ((uchain Zobj Zstep f₀ P₀ ext).next n).val.Cell ((ucells Zobj Zstep f₀ P₀ ext n).dim q) :=
  CellData.sumCell (fun b => (vleg Zobj Zstep f₀ P₀ ext 0 (n + 1)).app _ (P₀.newCell n b))
    (unewCell Zobj Zstep f₀ P₀ ext n)

/-- Cells for the cell data of the `i`-th presentation at step `n`, read off a family of cells `z`
for the cell data of the union at step `n`. The cell data of `P^{i+1}` at step `n` are those of
`P^i`, pushed forward, and the new ones of the `i`-th enlargement, so by recursion on `i` every
index of `P^i` at step `n` names an index of the union. Used for the universal property of the
steps of the union (lem:presentation-union, part (1)); no blueprint node. -/
def urowCell (n : Nat) {W : Mod E}
    (z : (q : (ucells Zobj Zstep f₀ P₀ ext n).Index) →
      W.val.Cell ((ucells Zobj Zstep f₀ P₀ ext n).dim q)) :
    (i : Nat) → (x : ((unionPres Zobj Zstep f₀ P₀ ext i).cells n).Index) →
      W.val.Cell (((unionPres Zobj Zstep f₀ P₀ ext i).cells n).dim x)
  | 0, x => z (Sum.inl x)
  | i + 1, Sum.inl y => urowCell n z i y
  | i + 1, Sum.inr a => z (Sum.inr ⟨i, a⟩)

end RelCellComplex.Union

end HomotopyHypothesis.Model
