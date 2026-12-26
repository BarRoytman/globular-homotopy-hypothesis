import HomotopyHypothesis.Prerequisites.Chain
import HomotopyHypothesis.Prerequisites.Elementary
import HomotopyHypothesis.Models.Attach
import HomotopyHypothesis.Models.ChainColimit
import HomotopyHypothesis.Prerequisites.ChainColimitUnique

/-!
# Relative cell complexes of models, and the bookkeeping of their presentations

This file formalizes most of the section "Relative cell complexes" (`sec:models-complexes`) of the
blueprint chapter on models: def:rel-cell-complex, def:cell-complex, def:complex-cell,
def:presentation-index, def:in-stage, def:attaches-exactly, def:presentation-push,
lem:presentation-push, def:base-or-attached-map and lem:complex-leg-step. Two groups of
declarations have their nodes in the later section "Chains of models" (`sec:models-chains`),
because they rest on its results: lem:complex-injective-invariant, placed after
lem:model-chain-injective, which its proof uses, and the stage rank (def:stage-rank,
lem:stage-rank), placed after lem:model-chain-elt, by which every element lies in some stage.
The chapter on normal forms uses the stage rank.

A relative cell complex `X → X'` is a chain of models indexed by the natural numbers, starting at
`X`, each step attaching a family of cells (`IsAttachment`), together with a colimit cocone with
vertex `X'` in the category of models whose leg at `0` is the given morphism. A cell complex is a
relative cell complex from the empty model.

The bookkeeping of a presentation `Q` of `i : X → X'`, with stages `X^{(n)}`, legs
`λ_n : X^{(n)} → X'` and cells `c_{n,a}` attached at step `n`:
* its index set `Q.Idx`, the pairs `(n, a)`, and the attached cell `λ_{n+1}(c_{n,a})` of an
  index, read in `X'` with its dimension (`Q.cellOf`);
* an element `y` of `X'` lies in stage `n` (`Q.InStage n y`) when it is `λ_n(x)` for some
  `x ∈ X^{(n)}`; the stages are closed under restriction (`InStage.restrict`) and increase
  (`InStage.mono`), and every element lies in some stage, the least one being its stage rank
  (`Q.stageRank y`), so an element outside stage `n` has stage rank greater than `n`
  (`lt_stageRank`);
* `Q` attaches exactly a family of cells `(cell s)_{s ∈ S}` with stage clauses `stage`
  (`Q.AttachesExactly cell stage`) when a bijection from the index set of `Q` onto `S` carries
  each attached cell to the cell of its index, the step of attachment satisfying the stage
  clause. This is how the restriction theorems name the cells they attach.

A presentation moves along an isomorphism of its target (`pushIso`) and along an equality of
morphisms (`ofEq`); a relative cell complex is injective at every object at which attaching
cells is (`injective_of_attachInjectiveAt`). The one-step presentation of an attachment
(`IsAttachment.oneStep`, def:one-step-presentation), and with it the theorem that an attachment is
a relative cell complex (`IsAttachment.isRelCellComplex`, lem:attachment-complex), are in
`Models/OneStep.lean`; the boundary of an attached cell (lem:attached-cell-boundary) is in
`Models/ComplexCells.lean`.

The chains are indexed by the natural numbers rather than by well-ordered sets, as for cellular
extensions (rem:model-complex-omega). This is no restriction: a presentation of any well-ordered
length, over any globular extension, can be replaced by one indexed by the natural numbers that
attaches exactly the same cells (`exists_relCellComplex_of_transfinite`,
thm:omega-suffices-models, `Transfinite/ModelOmega.lean`). A chain of relative cell complexes
indexed by the natural numbers composes to one relative cell complex (thm:flatten,
`exists_flatten`, `Models/FlattenCells.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- A presentation of a morphism of models `i : X → X'` as a relative cell complex (blueprint
def:rel-cell-complex): a chain `X = X^{(0)} → X^{(1)} → ⋯` in the category of models starting at
`X`, with steps `i_k` (`chain`); for every `k`, cell data `K_k` on `X^{(k)}` (`cells k`) and cells
`c_{k,a}` of `X^{(k+1)}` (`newCell k a`) such that `i_k` attaches the cells `c_{k,a}` along `K_k`
(`attach k`); and a cocone `λ` under the chain with vertex `X'` (`cocone`) with `λ_0 = i`
(`leg_zero`) that is a colimit in the category of models (`isColimit`). -/
structure RelCellComplex {X X' : Mod E} (i : (modelCat E).Hom X X') : Type 1 where
  chain : ChainFrom (modelCat E) X
  cells : (n : Nat) → CellData (chain.obj n).val
  newCell : (n : Nat) → (a : (cells n).Index) → (chain.next n).val.Cell ((cells n).dim a)
  attach : ∀ n : Nat, IsAttachment (chain.step n) (cells n) (newCell n)
  cocone : chain.CoconeAt X'
  leg_zero : cocone.leg 0 = i
  isColimit : cocone.IsColimit

/-- A morphism of models `i` is a relative cell complex (blueprint def:rel-cell-complex) if it has
a presentation as a relative cell complex. -/
def IsRelCellComplex {X X' : Mod E} (i : (modelCat E).Hom X X') : Prop :=
  Nonempty (RelCellComplex i)

/-- Cell complexes (blueprint def:cell-complex): a model `X` is a cell complex if some morphism of
models from the empty model to `X` is a relative cell complex. There is exactly one such morphism
(rem:model-cell-complex-unique). -/
def IsCellComplex (X : Mod E) : Prop :=
  ∃ i : (modelCat E).Hom (emptyModel E) X, IsRelCellComplex i

/-- The attached cell of a presentation at `(k, a)` (blueprint def:complex-cell): the image
`λ_{k+1}(c_{k,a})` in `X'` of the cell attached at step `k`, a cell of dimension `dim_k a`. -/
def RelCellComplex.cellAt {X X' : Mod E} {i : (modelCat E).Hom X X'} (P : RelCellComplex i)
    (n : Nat) (a : (P.cells n).Index) : X'.val.Cell ((P.cells n).dim a) :=
  (P.cocone.leg (n + 1)).app _ (P.newCell n a)

section Bookkeeping

variable {X X' : Mod E} {i : (modelCat E).Hom X X'}

/-- The index set of a presentation (blueprint def:presentation-index): the pairs `(k, a)` of a
step `k` and an index `a` of the cell data attached at step `k`. -/
def RelCellComplex.Idx (Q : RelCellComplex i) : Type := Σ n : Nat, (Q.cells n).Index

/-- The attached cell of an index `(k, a)`, with its dimension (blueprint
def:presentation-index): the pair `(dim_k a, λ_{k+1}(c_{k,a}))`, the cell `Q.cellAt k a` of
def:complex-cell together with its dimension. -/
def RelCellComplex.cellOf (Q : RelCellComplex i) (a : Q.Idx) : Σ k : Nat, X'.val.Cell k :=
  ⟨(Q.cells a.1).dim a.2, Q.cellAt a.1 a.2⟩

/-- Elements lying in a stage (blueprint def:in-stage): an element `y ∈ X'(b)` lies in stage `n`
of the presentation if `y = λ_n(x)` for some `x ∈ X^{(n)}(b)`. -/
def RelCellComplex.InStage (Q : RelCellComplex i) (n : Nat) {b : E.cat.Obj}
    (y : X'.val.obj b) : Prop :=
  ∃ x : (Q.chain.obj n).val.obj b, (Q.cocone.leg n).app b x = y

/-- The stages of a presentation are closed under restriction: if `y ∈ X'(b)` lies in stage `n`,
so does `f^* y` for every morphism `f : b' → b`, by naturality of the leg `λ_n`. No blueprint
node. -/
theorem RelCellComplex.InStage.restrict {Q : RelCellComplex i} {n : Nat} {b b' : E.cat.Obj}
    (f : E.cat.Hom b' b) {y : X'.val.obj b} (h : Q.InStage n y) :
    Q.InStage n (X'.val.restrict f y) :=
  Exists.elim h (fun x hx => ⟨(Q.chain.obj n).val.restrict f x,
    Eq.trans ((Q.cocone.leg n).naturality f x) (congrArg (X'.val.restrict f) hx)⟩)

/-- The stages of a presentation increase: an element that lies in stage `r` lies in every stage
`n ≥ r`, as the image of its preimage under the composite of the steps from `r` to `n`. No
blueprint node. -/
theorem RelCellComplex.InStage.mono {Q : RelCellComplex i} {r n : Nat} (hrn : r ≤ n)
    {b : E.cat.Obj} {y : X'.val.obj b} (h : Q.InStage r y) : Q.InStage n y :=
  Exists.elim h (fun x hx => ⟨(chainUp (C := modelCat E) Q.chain.obj Q.chain.step hrn).app b x,
    Eq.trans (PresheafHom.congr_app (Q.cocone.leg_chainUp hrn) b x) hx⟩)

/-- A presentation attaching exactly a family of cells (blueprint def:attaches-exactly): the
presentation `Q` attaches exactly the cells `cell s`, `s ∈ S`, with the stage clauses `stage` if
there is a bijection `e` from the index set of `Q` onto `S` (here: an injective and surjective
map) with `cell (e (k, a)) = Q.cellOf (k, a)` and `stage (e (k, a)) k` for every index `(k, a)`.
So each cell of the family is attached exactly once, at a step satisfying its stage clause
(rem:attaches-exactly). -/
def RelCellComplex.AttachesExactly (Q : RelCellComplex i) {S : Type}
    (cell : S → Σ k : Nat, X'.val.Cell k) (stage : S → Nat → Prop) : Prop :=
  ∃ e : Q.Idx → S, Function.Injective e ∧ Function.Surjective e ∧
    ∀ a : Q.Idx, cell (e a) = Q.cellOf a ∧ stage (e a) a.1

/-- Pushing a presentation along an isomorphism (blueprint def:presentation-push): for an
isomorphism of models `e : X' ≅ X''`, the presentation of `e ∘ i` with the chain, cell data and
attached cells of `Q` and the cocone with legs `e ∘ λ_k`, which stays a colimit
(`ChainFrom.CoconeAt.IsColimit.push`). -/
def RelCellComplex.pushIso (Q : RelCellComplex i) {X'' : Mod E}
    (e : Iso (C := modelCat E) X' X'') : RelCellComplex ((modelCat E).comp e.hom i) where
  chain := Q.chain
  cells := Q.cells
  newCell := Q.newCell
  attach := Q.attach
  cocone := Q.cocone.push e.hom
  leg_zero := congrArg (fun t => (modelCat E).comp e.hom t) Q.leg_zero
  isColimit := Q.isColimit.push e

/-- Cells of a pushed presentation (blueprint lem:presentation-push, part (1)): the attached cell
of an index in the pushed presentation is the image under `e` of its attached cell in `Q`; by
`rfl`. -/
theorem RelCellComplex.cellOf_pushIso (Q : RelCellComplex i) {X'' : Mod E}
    (e : Iso (C := modelCat E) X' X'') (a : Q.Idx) :
    (Q.pushIso e).cellOf a = ⟨(Q.cellOf a).1, e.hom.app _ (Q.cellOf a).2⟩ := rfl

/-- Stages of a pushed presentation (blueprint lem:presentation-push, part (2)): if `y` lies in
stage `n` of `Q`, then `e(y)` lies in stage `n` of the pushed presentation. -/
theorem RelCellComplex.inStage_pushIso (Q : RelCellComplex i) {X'' : Mod E}
    (e : Iso (C := modelCat E) X' X'') (n : Nat) {b : E.cat.Obj} (y : X'.val.obj b)
    (h : Q.InStage n y) : (Q.pushIso e).InStage n (e.hom.app b y) :=
  Exists.elim h (fun x hx => ⟨x, congrArg (e.hom.app b) hx⟩)

/-- A presentation of `i₁` is a presentation of every `i₂ = i₁`: the same data, with the equation
of the leg at `0` composed with `i₁ = i₂`. A transport along an equation between morphisms,
invisible on paper like the transports of rem:transport; no blueprint node. -/
def RelCellComplex.ofEq {i₁ i₂ : (modelCat E).Hom X X'} (Q : RelCellComplex i₁)
    (h : i₁ = i₂) : RelCellComplex i₂ :=
  { Q with leg_zero := Q.leg_zero.trans h }

/-- A relative cell complex is injective where attaching cells is (blueprint
lem:complex-injective-invariant): if attaching cells to models of `E` is injective at the object
`b`, then for every presentation of `i : X → X'` the map `i : X(b) → X'(b)` is injective. Every
step is an attachment, hence injective at `b`, so the leg at `0`, which is `i`, is injective at
`b` (`leg_injective_of_step_injective`, lem:model-chain-injective). -/
theorem RelCellComplex.injective_of_attachInjectiveAt {b : E.cat.Obj}
    (hb : AttachInjectiveAt E b) (Q : RelCellComplex i) : Function.Injective (i.app b) := by
  have h := leg_injective_of_step_injective Q.isColimit b 0
    (fun k _ => hb _ _ _ _ _ (Q.attach k))
  exact Eq.subst (motive := fun t : (modelCat E).Hom X X' => Function.Injective (t.app b))
    Q.leg_zero h

/-- Base cells and attached cells on one index set (blueprint def:base-or-attached-map): the map
from the cells of `X`, of all dimensions, and the index set of the presentation to the cells of
`X'`, sending a cell `(m, x)` of `X` to `(m, i(x))` and an index to its attached cell. The cases
are written by `match`, so that the map reduces on each summand (`baseOrAttached_inl`,
`baseOrAttached_inr`). -/
def RelCellComplex.baseOrAttached (Q : RelCellComplex i) :
    Sum (Σ k : Nat, X.val.Cell k) Q.Idx → Σ k : Nat, X'.val.Cell k
  | Sum.inl x => ⟨x.1, i.app _ x.2⟩
  | Sum.inr a => Q.cellOf a

/-- On a cell `(m, x)` of the base, `baseOrAttached` is `(m, i(x))`; an unfolding equation, by
`rfl`. No blueprint node. -/
theorem RelCellComplex.baseOrAttached_inl (Q : RelCellComplex i)
    (x : Σ k : Nat, X.val.Cell k) : Q.baseOrAttached (Sum.inl x) = ⟨x.1, i.app _ x.2⟩ := rfl

/-- On an index of the presentation, `baseOrAttached` is its attached cell; an unfolding equation,
by `rfl`. No blueprint node. -/
theorem RelCellComplex.baseOrAttached_inr (Q : RelCellComplex i) (a : Q.Idx) :
    Q.baseOrAttached (Sum.inr a) = Q.cellOf a := rfl

/-- An element of a stage, read through a later step (blueprint lem:complex-leg-step): for
`k ≤ M` and `z ∈ X^{(k)}(b)`, `λ_k(z) = λ_{M+1}(i_M(i_{k,M}(z)))`, where `i_{k,M}` is the composite
of the steps from `k` to `M`; by `ChainFrom.CoconeAt.leg_succ_step_chainUp`
(lem:chain-cocone-step). -/
theorem RelCellComplex.leg_eq_leg_step (Q : RelCellComplex i) {k M : Nat} (hkM : k ≤ M)
    {b : E.cat.Obj} (z : (Q.chain.obj k).val.obj b) :
    (Q.cocone.leg k).app b z = (Q.cocone.leg (M + 1)).app b ((Q.chain.step M).app b
      ((chainUp (C := modelCat E) Q.chain.obj Q.chain.step hkM).app b z)) :=
  (congrArg (fun t : (modelCat E).Hom _ X' => t.app b z)
    (ChainFrom.CoconeAt.leg_succ_step_chainUp Q.cocone hkM)).symm

/-! ### The stage rank of an element -/

/-- Every element of `X'` lies in some stage of the presentation, since an element of a colimit
of a chain of models comes from a stage (`exists_stage_elt`). A restatement of
lem:model-chain-elt in terms of the stages of a presentation; no blueprint node. -/
theorem RelCellComplex.exists_inStage (Q : RelCellComplex i) {b : E.cat.Obj}
    (y : X'.val.obj b) : ∃ n, Q.InStage n y :=
  Exists.elim (exists_stage_elt Q.isColimit b y) (fun n hn => ⟨n, hn⟩)

/-- The stage rank of an element `y` of `X'` (blueprint def:stage-rank): the least `n` such that
`y` lies in stage `n`, which exists by `exists_inStage` and the least number principle
(`exists_least`). It is picked by choice; its properties are `inStage_stageRank`, `stageRank_le`
and `stageRank_eq_zero_iff`. -/
noncomputable def RelCellComplex.stageRank (Q : RelCellComplex i) {b : E.cat.Obj}
    (y : X'.val.obj b) : Nat :=
  Classical.choose (exists_least (Q.exists_inStage y))

/-- An element lies in the stage of its stage rank (blueprint lem:stage-rank, part (1)). -/
theorem RelCellComplex.inStage_stageRank (Q : RelCellComplex i) {b : E.cat.Obj}
    (y : X'.val.obj b) : Q.InStage (Q.stageRank y) y :=
  (Classical.choose_spec (exists_least (Q.exists_inStage y))).left

/-- The stage rank is at most every stage containing the element (blueprint lem:stage-rank,
part (2)): if `y` lies in stage `n`, then the stage rank of `y` is at most `n`. -/
theorem RelCellComplex.stageRank_le (Q : RelCellComplex i) {b : E.cat.Obj}
    {y : X'.val.obj b} {n : Nat} (h : Q.InStage n y) : Q.stageRank y ≤ n :=
  Classical.byContradiction (fun hn =>
    (Classical.choose_spec (exists_least (Q.exists_inStage y))).right n
      (Nat.lt_of_not_le hn) h)

/-- An element of `X'` that does not lie in stage `n` has stage rank greater than `n`: it lies in
the stage of its stage rank, hence in every later stage. No blueprint node; a consequence of
def:stage-rank and the increase of the stages. -/
theorem RelCellComplex.lt_stageRank (Q : RelCellComplex i) {n : Nat} {b : E.cat.Obj}
    {y : X'.val.obj b} (h : ¬ Q.InStage n y) : n < Q.stageRank y :=
  Nat.lt_of_not_le (fun hle => h ((Q.inStage_stageRank y).mono hle))

/-- The elements of stage rank `0` are the elements from the base (blueprint lem:stage-rank,
part (3)): the stage rank of `y` is `0` if and only if `y = i(x)` for some `x ∈ X(b)`, since stage
`0` is `X` with the leg `λ_0 = i`. -/
theorem RelCellComplex.stageRank_eq_zero_iff (Q : RelCellComplex i) {b : E.cat.Obj}
    (y : X'.val.obj b) : Q.stageRank y = 0 ↔ ∃ x : X.val.obj b, i.app b x = y := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have h0 := Q.inStage_stageRank y
    rw [h] at h0
    refine Exists.elim h0 (fun x hx => ⟨x, ?_⟩)
    exact Eq.trans (congrArg (fun t : (modelCat E).Hom X X' => t.app b x) Q.leg_zero).symm hx
  · refine Nat.le_zero.mp (Q.stageRank_le (n := 0) ?_)
    refine Exists.elim h (fun x hx => ⟨x, ?_⟩)
    exact Eq.trans (congrArg (fun t : (modelCat E).Hom X X' => t.app b x) Q.leg_zero) hx

end Bookkeeping

end HomotopyHypothesis.Model
