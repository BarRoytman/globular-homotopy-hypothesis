import HomotopyHypothesis.Models.Flatten

/-!
# The flattening theorem

A chain of relative cell complexes indexed by the natural numbers composes to one relative cell
complex, with control of the stage at which each cell is attached. This file formalizes
def:flat-dependency-preimage, lem:flat-presentation-cells and thm:flatten of the section
"Composites of relative cell complexes" (`sec:models-flatten`, chapter/models/flatten.tex) of the
blueprint chapter on models; rem:flatten-dependencies explains the clause on dependencies.

Let `X^{(0)} → X^{(1)} → ⋯` be a chain of models with steps `i_m` and a colimit cocone
`λ_m : X^{(m)} → Y`, let `Q_m` be presentations of the steps, with legs `μ^m_k`, and give every
attached cell of `Q_m` a finite family of elements of the stage it is attached to, its
dependencies. The flattened presentation `R` of `λ_0` (`flatComplex`, `Models/Flatten.lean`) has
its indices labelled bijectively by the indices of all the `Q_m` (`flatLabel`). This file reads
off, for the cell of label `(m, (k, a))`, attached at step `n` of `R`:
* the cell itself, which is the image under `λ_{m+1}` of the attached cell `(k, a)` of `Q_m`
  (`flatComplex_cellAt`): the equations of the outer union, the inner union and the insertion, in
  that order;
* a preimage, in stage `n` of `R`, of each of its dependencies carried to `Y`
  (`RelCellComplex.Flatten.flatDepElt`, `RelCellComplex.Flatten.flatDepElt_leg`): the preimage
  chosen by the schedule, pushed through both unions.

The flattening theorem (`exists_flatten`, thm:flatten) states this as the existence of a
presentation of `λ_0` with a bijection of its indices onto the indices of all the `Q_m`, with the
two clauses; `exists_flatten_option` is the case of at most one dependency per cell, the form used
by the restriction of cell complexes (`ComplexRestriction/`) and by relative cylinders
(`RelativeCylinder/`). The theorem allows any finite family of dependencies; a flattened cell is
attached at some stage containing its dependencies, not necessarily the least one, since the
schedule is a choice (rem:flatten-dependencies).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular RelCellComplex.Union RelCellComplex.Insert RelCellComplex.Flatten

variable {E : GlobularExtension}

section Flatten

variable (obj : Nat → Mod E) (step : (m : Nat) → (modelCat E).Hom (obj m) (obj (m + 1)))
  (Q : (m : Nat) → RelCellComplex (step m))
  (depQ : (m k : Nat) → (a : ((Q m).cells k).Index) → EltFamily ((Q m).chain.obj k).val)
  {Y : Mod E} (leg : (m : Nat) → (modelCat E).Hom (obj m) Y) (hleg : IsChainColimit obj step leg)

/-- The cells of the flattened presentation (blueprint lem:flat-presentation-cells, part (1)):
the attached cell of the flattened presentation with label `(m, (k, a))`, attached at step `n`, is
`λ_{m+1}(μ^m_{k+1}(c^{Q_m}_{k,a}))`, the image under `λ_{m+1}` of the attached cell `(k, a)` of
`Q_m`. It is read off three equations: that of the outer union for a new cell
(`ucocone_unewCell`), the same for the inner union, and that of the insertion
(`insCocone_cell`). -/
theorem flatComplex_cellAt (n m k : Nat) (a : ((Q m).cells k).Index)
    (h : (flatSched obj step Q depQ m k a).stage = n) :
    (flatComplex obj step Q depQ leg hleg).cellAt n (Sum.inr ⟨m, ⟨k, ⟨a, h⟩⟩⟩)
      = (leg (m + 1)).app _ ((Q m).cellAt k a) := by
  -- First: the outer union.
  refine Eq.trans (ucocone_unewCell obj step ((modelCat E).id (obj 0)) (trivialComplex (obj 0))
    (flatStep obj step Q depQ) leg hleg.leg_step n ⟨m, ⟨k, ⟨a, h⟩⟩⟩) ?_
  refine congrArg ((leg (m + 1)).app _) ?_
  -- Next: the inner union.
  refine Eq.trans (ucocone_unewCell (Q m).chain.obj (Q m).chain.step
    (unionMap obj step ((modelCat E).id (obj 0)) m) (flatRow obj step Q depQ m)
    (compStep (Q m) (depQ m)) (Q m).cocone.leg (Q m).cocone.leg_step n ⟨k, ⟨a, h⟩⟩) ?_
  refine congrArg (((Q m).cocone.leg (k + 1)).app _) ?_
  -- Finally: the insertion.
  exact insCocone_cell (flatInner obj step Q depQ m k)
    (schedCells (flatInner obj step Q depQ m k)
      (compSched (Q m) (depQ m) k (flatInner obj step Q depQ m k)))
    (isAttachment_insCells_sched (flatInner obj step Q depQ m k) ((Q m).attach k)
      (compSched (Q m) (depQ m) k (flatInner obj step Q depQ m k))).bdry_cell n
    (Sum.inr ⟨a, h⟩)

/-- The preimages of the dependencies of a flattened cell (blueprint
def:flat-dependency-preimage): for the cell `(k, a)` of `Q_m` scheduled at stage `n` and a
dependency `w_j` of it, the element `x̄_j` of stage `n` of the flattened presentation obtained
from the preimage chosen by the schedule (`StageFor.eltAt`), pushed through the legs of the inner
and of the outer union. -/
noncomputable def RelCellComplex.Flatten.flatDepElt (n m k : Nat) (a : ((Q m).cells k).Index)
    (h : (flatSched obj step Q depQ m k a).stage = n) (j : (depQ m k a).Index) :
    ((flatComplex obj step Q depQ leg hleg).chain.obj n).val.obj ((depQ m k a).obj j) :=
  (vleg obj step ((modelCat E).id (obj 0)) (trivialComplex (obj 0)) (flatStep obj step Q depQ)
    (m + 1) n).app _
    ((vleg (Q m).chain.obj (Q m).chain.step (unionMap obj step ((modelCat E).id (obj 0)) m)
      (flatRow obj step Q depQ m) (compStep (Q m) (depQ m)) k n).app _
      ((flatSched obj step Q depQ m k a).eltAt n h j))

/-- The dependencies of a flattened cell (blueprint lem:flat-presentation-cells, part (2)): the
leg `λ^R_n` of the flattened presentation sends the preimage `x̄_j` (`flatDepElt`) to
`λ_{m+1}(μ^m_k(w_j))`, where `μ^m_k` is the leg of `Q_m` at `k`. By the equations of the outer and
the inner union at an element (`ucocone_vleg_app`) and that of the schedule
(`StageFor.eltAt_eq`). -/
theorem RelCellComplex.Flatten.flatDepElt_leg (n m k : Nat) (a : ((Q m).cells k).Index)
    (h : (flatSched obj step Q depQ m k a).stage = n) (j : (depQ m k a).Index) :
    ((flatComplex obj step Q depQ leg hleg).cocone.leg n).app _
        (flatDepElt obj step Q depQ leg hleg n m k a h j)
      = (leg (m + 1)).app _ (((Q m).cocone.leg k).app _ ((depQ m k a).elt j)) := by
  refine Eq.trans (ucocone_vleg_app obj step ((modelCat E).id (obj 0)) (trivialComplex (obj 0))
    (flatStep obj step Q depQ) leg hleg.leg_step (m + 1) n _) ?_
  refine congrArg ((leg (m + 1)).app _) ?_
  refine Eq.trans (ucocone_vleg_app (Q m).chain.obj (Q m).chain.step
    (unionMap obj step ((modelCat E).id (obj 0)) m) (flatRow obj step Q depQ m)
    (compStep (Q m) (depQ m)) (Q m).cocone.leg (Q m).cocone.leg_step k n _) ?_
  refine congrArg (((Q m).cocone.leg k).app _) ?_
  exact (flatSched obj step Q depQ m k a).eltAt_eq n h j

end Flatten

/-- Flattening a chain of relative cell complexes (blueprint thm:flatten, first statement). Let
`X^{(0)} → X^{(1)} → ⋯` be a chain of models of `E` with stages `obj` and steps `i_m` (`step`), and
`λ_m : X^{(m)} → Y` a colimit cocone of it (`hcol`, def:chain-colimit-unbundled); for every `m`
let `Q_m` be a presentation of `i_m`, with legs `μ^m_k`, and give every index `(k, a)` of `Q_m` a
finite family `dep m (k, a)` of elements of the stage `(Q_m)_k`, its dependencies. Then
`λ_0 : X^{(0)} → Y` has a presentation `R` with a bijection `e` from the index set of `R` onto the
indices `(m, (k, a))` of all the `Q_m` (def:presentation-index) such that, for every index `r` of
`R` attached at step `n`, with `e(r) = (m, (k, a))`:
(1) the attached cell of `r` is `λ_{m+1}` of the attached cell of `(k, a)` in `Q_m`, with the same
dimension;
(2) for every dependency `w_j` of `(k, a)`, the element `λ_{m+1}(μ^m_k(w_j))` of `Y` lies in stage
`n` of `R` (def:in-stage).
The presentation is the flattened presentation (`flatComplex`, def:flat-presentation) and `e` its
labels (`flatLabel`, lem:flat-label-bijective, lem:flat-presentation-cells). -/
theorem exists_flatten (obj : Nat → Mod E)
    (step : (n : Nat) → (modelCat E).Hom (obj n) (obj (n + 1))) {Y : Mod E}
    (leg : (n : Nat) → (modelCat E).Hom (obj n) Y) (hcol : IsChainColimit obj step leg)
    (Q : (n : Nat) → RelCellComplex (step n))
    (dep : (n : Nat) → (a : (Q n).Idx) → EltFamily ((Q n).chain.obj a.1).val) :
    ∃ (R : RelCellComplex (leg 0)) (e : R.Idx → Σ n : Nat, (Q n).Idx),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : R.Idx,
          R.cellOf r = ⟨((Q (e r).1).cellOf (e r).2).1,
            (leg ((e r).1 + 1)).app _ ((Q (e r).1).cellOf (e r).2).2⟩ ∧
          ∀ j : (dep (e r).1 (e r).2).Index,
            R.InStage r.1 ((leg ((e r).1 + 1)).app _
              (((Q (e r).1).cocone.leg (e r).2.1).app _ ((dep (e r).1 (e r).2).elt j))) := by
  let depQ : (m k : Nat) → (a : ((Q m).cells k).Index) → EltFamily ((Q m).chain.obj k).val :=
    fun m k a => dep m ⟨k, a⟩
  refine ⟨flatComplex obj step Q depQ leg hcol, flatLabel obj step Q depQ leg hcol,
    flatLabel_injective obj step Q depQ leg hcol, flatLabel_surjective obj step Q depQ leg hcol,
    fun r => ?_⟩
  cases r with
  | mk n x =>
    cases x with
    | inl x => exact Empty.elim x
    | inr y =>
      cases y with
      | mk m z =>
        cases z with
        | mk k w =>
          cases w with
          | mk a h =>
            exact ⟨congrArg (Sigma.mk _) (flatComplex_cellAt obj step Q depQ leg hcol n m k a h),
              fun j => ⟨flatDepElt obj step Q depQ leg hcol n m k a h j,
                flatDepElt_leg obj step Q depQ leg hcol n m k a h j⟩⟩

/-- Flattening with at most one dependency per cell (blueprint thm:flatten, last sentence): the
statement of `exists_flatten` when the dependency of each index `(k, a)` of `Q_m` is either nothing
or a pair `(b, w)` of an object `b` and an element `w ∈ (Q_m)_k(b)`, part (2) being asked of `w` in
the second case. The family of at most one element is `EltFamily.ofOption`
(def:element-family-at-most-one). This is the form used by the restriction of cell complexes and
by relative cylinders. -/
theorem exists_flatten_option (obj : Nat → Mod E)
    (step : (n : Nat) → (modelCat E).Hom (obj n) (obj (n + 1))) {Y : Mod E}
    (leg : (n : Nat) → (modelCat E).Hom (obj n) Y) (hcol : IsChainColimit obj step leg)
    (Q : (n : Nat) → RelCellComplex (step n))
    (dep : (n : Nat) → (a : (Q n).Idx) →
      Option (Σ b : E.cat.Obj, ((Q n).chain.obj a.1).val.obj b)) :
    ∃ (R : RelCellComplex (leg 0)) (e : R.Idx → Σ n : Nat, (Q n).Idx),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : R.Idx,
          R.cellOf r = ⟨((Q (e r).1).cellOf (e r).2).1,
            (leg ((e r).1 + 1)).app _ ((Q (e r).1).cellOf (e r).2).2⟩ ∧
          ∀ δ, dep (e r).1 (e r).2 = some δ →
            R.InStage r.1 ((leg ((e r).1 + 1)).app _
              (((Q (e r).1).cocone.leg (e r).2.1).app _ δ.2)) := by
  refine Exists.elim (exists_flatten obj step leg hcol Q (fun n a => EltFamily.ofOption (dep n a)))
    (fun R hR => Exists.elim hR (fun e he => ⟨R, e, he.left, he.right.left, fun r => ?_⟩))
  refine ⟨(he.right.right r).left, fun δ hδ => ?_⟩
  have hj := (he.right.right r).right
  rw [hδ] at hj
  exact hj ()

end HomotopyHypothesis.Model
