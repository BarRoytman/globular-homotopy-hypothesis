import HomotopyHypothesis.Models.EnlargementUnionAttach

/-!
# The union of a sequence of enlargements: its cocone, and the union as an enlargement

This file formalizes def:presentation-union-cocone, parts (2) and (3) of lem:presentation-union,
and def:presentation-union-enlargement, in the section "Composites of relative cell complexes"
(`sec:models-flatten`, chapter/models/flatten.tex) of the blueprint chapter on models.

The setting is that of `Models/EnlargementUnion.lean`: a chain `Z_0 → Z_1 → ⋯` with steps `j_i`,
a presentation `P^0` of `f_0 : X → Z_0`, and enlargements `P^{i+1}` of `P^i` along `j_i`; the
union `U` has stages `U_0 = X` and `U_n = V_n`, the colimit of the stages `P^i_n`, with legs
`v^i_n : P^i_n → U_n`. Let moreover `δ_i : Z_i → Z_∞` be morphisms with `δ_{i+1} ∘ j_i = δ_i`.

* The legs `u_n` of the union to `Z_∞` (`uleg`, `ucocone`): at stage `n ≥ 1` the morphism
  `U_n → Z_∞` induced by the `δ_i ∘ λ^i_n`, where `λ^i` are the legs of `P^i`; so it restricts to
  them, `u_n ∘ v^i_n = δ_i ∘ λ^i_n` (`uleg_vleg`, part (2) of lem:presentation-union).
* The two colimits commute (`ucocone_isColimit`, part (3) of lem:presentation-union): if `δ` is a
  colimit cocone of the chain `(Z_i, j_i)`, the cocone of the union is a colimit.
* With the attachment property of its steps (`uattach`, part (1)), the union is an enlargement
  of `P^0` along `δ_0` (`unionExt`), whose new cells at step `n` are the new cells of all the
  enlargements at step `n`. Its legs on a new cell and on an element of a stage of a `P^i` are
  read off `uleg_vleg` (`ucocone_unewCell`, `ucocone_vleg_app`); through these two equations the
  flattening theorem reads off its cells, and the stages in which the dependencies of the cells
  lie.

The declarations other than `unionExt` are internal to the construction and live in the
namespace `RelCellComplex.Union`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

section Union

variable {X : Mod E} (Zobj : Nat → Mod E)
  (Zstep : (i : Nat) → (modelCat E).Hom (Zobj i) (Zobj (i + 1)))
  (f₀ : (modelCat E).Hom X (Zobj 0)) (P₀ : RelCellComplex f₀)
  (ext : (i : Nat) → (Q : RelCellComplex (RelCellComplex.Union.unionMap Zobj Zstep f₀ i)) →
    Q.Enlargement (Zstep i))
  {Zinf : Mod E} (δ : (i : Nat) → (modelCat E).Hom (Zobj i) Zinf)

namespace RelCellComplex.Union

/-- Every composite `f_i`, followed into the vertex of a cocone `δ` of the chain `(Z_i, j_i)`, is
the first one: `δ_i ∘ f_i = δ_0 ∘ f_0`, by induction on `i` from `δ_{i+1} ∘ j_i = δ_i`. No
blueprint node. -/
theorem unionMap_leg (hδ : ∀ i : Nat, (modelCat E).comp (δ (i + 1)) (Zstep i) = δ i)
    (i : Nat) :
    (modelCat E).comp (δ i) (unionMap Zobj Zstep f₀ i) = (modelCat E).comp (δ 0) f₀ := by
  induction i with
  | zero => rfl
  | succ j ih =>
    exact Eq.trans (congrArg (fun t => (modelCat E).comp t (unionMap Zobj Zstep f₀ j)) (hδ j)) ih

/-- The legs `u_n : U_n → Z_∞` of the union to the vertex of a cocone `δ` of the chain
`(Z_i, j_i)` (blueprint def:presentation-union-cocone): at stage `0` the morphism `δ_0 ∘ f_0`; at
stage `n ≥ 1` the morphism out of the colimit `V_n` given by the morphisms `δ_i ∘ λ^i_n`, which
form a cocone since `λ^{i+1}_n ∘ h^i_n = j_i ∘ λ^i_n` (`leg_hom`) and `δ_{i+1} ∘ j_i = δ_i`. -/
def uleg (hδ : ∀ i : Nat, (modelCat E).comp (δ (i + 1)) (Zstep i) = δ i) :
    (n : Nat) → (modelCat E).Hom ((uchain Zobj Zstep f₀ P₀ ext).obj n) Zinf
  | 0 => (modelCat E).comp (δ 0) f₀
  | k + 1 => chainColimDesc (fun i => (vobj Zobj Zstep f₀ P₀ ext (k + 1) i).val)
      (fun i => vhom Zobj Zstep f₀ P₀ ext i (k + 1))
      (fun i => (modelCat E).comp (δ i) ((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg (k + 1)))
      (fun i => by
        have hl := (ext i (unionPres Zobj Zstep f₀ P₀ ext i)).leg_hom (k + 1)
        refine Eq.trans (congrArg (fun t => (modelCat E).comp (δ (i + 1)) t) hl) ?_
        exact congrArg (fun t => (modelCat E).comp t
          ((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg (k + 1))) (hδ i))

/-- The legs of the union restrict to the legs of each presentation (blueprint
lem:presentation-union, part (2)): `u_n ∘ v^i_n = δ_i ∘ λ^i_n` for all `i, n ≥ 0`. At stage `0`
from `λ^i_0 = f_i` (`leg_zero`) and `unionMap_leg`; at stage `n ≥ 1` by definition of `u_n`. -/
theorem uleg_vleg (hδ : ∀ i : Nat, (modelCat E).comp (δ (i + 1)) (Zstep i) = δ i) (i n : Nat) :
    (modelCat E).comp (uleg Zobj Zstep f₀ P₀ ext δ hδ n) (vleg Zobj Zstep f₀ P₀ ext i n)
      = (modelCat E).comp (δ i) ((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg n) := by
  cases n with
  | zero =>
    exact (Eq.trans (congrArg (fun t => (modelCat E).comp (δ i) t)
      (unionPres Zobj Zstep f₀ P₀ ext i).leg_zero) (unionMap_leg Zobj Zstep f₀ δ hδ i)).symm
  | succ k => rfl

/-- The cocone `u` of the union at the vertex `Z_∞` of a cocone `δ` of the chain `(Z_i, j_i)`
(blueprint def:presentation-union-cocone), with the legs `u_n` (`uleg`). The cocone equations
`u_{n+1} ∘ s_n = u_n` hold because morphisms out of `U_n` are determined by the legs `v^i_n`
(`vleg_isChainColimit`), on which both sides are `δ_i ∘ λ^i_n` (`uleg_vleg`, `vleg_step` and the
cocone equations of `P^i`). -/
def ucocone (hδ : ∀ i : Nat, (modelCat E).comp (δ (i + 1)) (Zstep i) = δ i) :
    (uchain Zobj Zstep f₀ P₀ ext).CoconeAt Zinf where
  leg := uleg Zobj Zstep f₀ P₀ ext δ hδ
  leg_step n := by
    refine (vleg_isChainColimit Zobj Zstep f₀ P₀ ext n).hom_ext Zinf _ _ (fun i => ?_)
    refine Eq.trans (congrArg (fun t => (modelCat E).comp
      (uleg Zobj Zstep f₀ P₀ ext δ hδ (n + 1)) t) (vleg_step Zobj Zstep f₀ P₀ ext i n).symm) ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t
      ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n))
      (uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ i (n + 1))) ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp (δ i) t)
      ((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg_step n)) ?_
    exact (uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ i n).symm

/-- The two colimits commute (blueprint lem:presentation-union, part (3)): if the `δ_i` are a
colimit cocone of the chain `(Z_i, j_i)` (def:chain-colimit-unbundled), the cocone `u` of the
union at `Z_∞` is a colimit.

First, a cocone `e` under `U` with vertex `W` restricts along the `v^i` to a cocone under each
`P^i`, which gives a morphism `m_i : Z_i → W` out of the vertex of `P^i`. Next, the `m_i` satisfy
`m_{i+1} ∘ j_i = m_i`, by uniqueness for `P^i` (`leg_hom`, and the cocone equations of the
`v^i`), so they factor through `δ` by some `m : Z_∞ → W`. Finally, `m` factors `e`, and it is the
only morphism that does, by the uniqueness clauses of the colimits of the `P^i`, of `δ`, and of
each stage of `U` (`vleg_isChainColimit`). -/
theorem ucocone_isColimit (hδ : IsChainColimit Zobj Zstep δ) :
    (ucocone Zobj Zstep f₀ P₀ ext δ hδ.leg_step).IsColimit := by
  intro W e
  -- First: a cocone under each presentation, and its morphism out of the vertex.
  let ei : (i : Nat) → (unionPres Zobj Zstep f₀ P₀ ext i).chain.CoconeAt W := fun i =>
    { leg := fun n => (modelCat E).comp (e.leg n) (vleg Zobj Zstep f₀ P₀ ext i n)
      leg_step := fun n => by
        refine Eq.trans (congrArg (fun t => (modelCat E).comp (e.leg (n + 1)) t)
          (vleg_step Zobj Zstep f₀ P₀ ext i n)) ?_
        exact congrArg (fun t => (modelCat E).comp t (vleg Zobj Zstep f₀ P₀ ext i n))
          (e.leg_step n) }
  let mi : (i : Nat) → (modelCat E).Hom (Zobj i) W :=
    fun i => (unionPres Zobj Zstep f₀ P₀ ext i).isColimit.desc (ei i)
  have hmi : ∀ i n : Nat,
      (modelCat E).comp (mi i) ((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg n)
        = (modelCat E).comp (e.leg n) (vleg Zobj Zstep f₀ P₀ ext i n) :=
    fun i n => (unionPres Zobj Zstep f₀ P₀ ext i).isColimit.desc_leg (ei i) n
  -- Next: these morphisms form a cocone under the chain `(Z_i, j_i)`.
  have hcompat : ∀ i : Nat, (modelCat E).comp (mi (i + 1)) (Zstep i) = mi i := by
    intro i
    refine (unionPres Zobj Zstep f₀ P₀ ext i).isColimit.hom_ext _ _ (fun n => ?_)
    have hl := (ext i (unionPres Zobj Zstep f₀ P₀ ext i)).leg_hom n
    refine Eq.trans (congrArg (fun t => (modelCat E).comp (mi (i + 1)) t) hl.symm) ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (vhom Zobj Zstep f₀ P₀ ext i n))
      (hmi (i + 1) n)) ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp (e.leg n) t)
      ((vleg_isChainColimit Zobj Zstep f₀ P₀ ext n).leg_step i)) ?_
    exact (hmi i n).symm
  -- Finally: the morphism out of the colimit `Z_∞`, and its uniqueness.
  refine Exists.elim (hδ.desc W mi hcompat) (fun m hm => ⟨m, fun n => ?_, fun m' hm' => ?_⟩)
  · refine (vleg_isChainColimit Zobj Zstep f₀ P₀ ext n).hom_ext W _ _ (fun i => ?_)
    refine Eq.trans (congrArg (fun t => (modelCat E).comp m t)
      (uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ.leg_step i n)) ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t
      ((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg n)) (hm i)) ?_
    exact hmi i n
  · refine hδ.hom_ext W m' m (fun i => ?_)
    refine Eq.trans ?_ (hm i).symm
    refine (unionPres Zobj Zstep f₀ P₀ ext i).isColimit.hom_ext _ _ (fun n => ?_)
    refine Eq.trans (congrArg (fun t => (modelCat E).comp m' t)
      (uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ.leg_step i n).symm) ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (vleg Zobj Zstep f₀ P₀ ext i n))
      (hm' n)) ?_
    exact (hmi i n).symm

/-- The image in `Z_∞` of a new cell of the union is the image of that cell in the vertex of the
presentation that adds it: for a new cell `d` of the enlargement of `P^i` at step `n`,
`u_{n+1}(v^{i+1}_{n+1}(d)) = δ_{i+1}(λ^{i+1}_{n+1}(d))`. The equation `uleg_vleg` at the cell; no
blueprint node of its own. -/
theorem ucocone_unewCell (hδ : ∀ i : Nat, (modelCat E).comp (δ (i + 1)) (Zstep i) = δ i)
    (n : Nat) (q : (unew Zobj Zstep f₀ P₀ ext n).Index) :
    ((ucocone Zobj Zstep f₀ P₀ ext δ hδ).leg (n + 1)).app _ (unewCell Zobj Zstep f₀ P₀ ext n q)
      = (δ (q.1 + 1)).app _
          (((unionPres Zobj Zstep f₀ P₀ ext (q.1 + 1)).cocone.leg (n + 1)).app _
            ((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).newCell n q.2)) :=
  congrArg (fun t : (modelCat E).Hom _ Zinf =>
    t.app _ ((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).newCell n q.2))
    (uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ (q.1 + 1) (n + 1))

/-- The image in `Z_∞` of an element of a stage of a presentation: for `x ∈ P^i_n(o)`,
`u_n(v^i_n(x)) = δ_i(λ^i_n(x))`. The equation `uleg_vleg` at the element; no blueprint node of
its own. -/
theorem ucocone_vleg_app (hδ : ∀ i : Nat, (modelCat E).comp (δ (i + 1)) (Zstep i) = δ i)
    (i n : Nat) {o : E.cat.Obj}
    (x : ((unionPres Zobj Zstep f₀ P₀ ext i).chain.obj n).val.obj o) :
    ((ucocone Zobj Zstep f₀ P₀ ext δ hδ).leg n).app _ ((vleg Zobj Zstep f₀ P₀ ext i n).app _ x)
      = (δ i).app _ (((unionPres Zobj Zstep f₀ P₀ ext i).cocone.leg n).app _ x) :=
  congrArg (fun t : (modelCat E).Hom _ Zinf => t.app _ x)
    (uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ i n)

end RelCellComplex.Union

open RelCellComplex.Union

/-- The union as an enlargement (blueprint def:presentation-union-enlargement): for a colimit
cocone `δ` of the chain `(Z_i, j_i)`, the enlargement of the first presentation `P^0` along `δ_0`
with the chain `U` of the union (`uchain`), the comparison morphisms `v^0_n : P^0_n → U_n`
(`vleg`), the new cell data and new cells of all the enlargements (`unew`, `unewCell`) and the
cocone `u` of the union at `Z_∞` (`ucocone`). It is an enlargement by lem:presentation-union: the
steps attach these cells (`uattach`, part (1)), the cocone restricts to the legs of `P^0`
followed by `δ_0` (`uleg_vleg`, part (2)), and it is a colimit (`ucocone_isColimit`,
part (3)). -/
noncomputable def unionExt (hδ : IsChainColimit Zobj Zstep δ) : P₀.Enlargement (δ 0) where
  chain := uchain Zobj Zstep f₀ P₀ ext
  hom n := vleg Zobj Zstep f₀ P₀ ext 0 n
  hom_zero := rfl
  hom_step n := vleg_step Zobj Zstep f₀ P₀ ext 0 n
  new n := unew Zobj Zstep f₀ P₀ ext n
  newCell n := unewCell Zobj Zstep f₀ P₀ ext n
  attach n := uattach Zobj Zstep f₀ P₀ ext n
  cocone := ucocone Zobj Zstep f₀ P₀ ext δ hδ.leg_step
  leg_zero := rfl
  isColimit := ucocone_isColimit Zobj Zstep f₀ P₀ ext δ hδ
  leg_hom n := uleg_vleg Zobj Zstep f₀ P₀ ext δ hδ.leg_step 0 n

end Union

end HomotopyHypothesis.Model
