import HomotopyHypothesis.Models.EnlargementUnionColimit
import HomotopyHypothesis.Models.EnlargementInsertCocone
import HomotopyHypothesis.Models.EnlargementSchedule

/-!
# The composite of two presentations, and the flattened presentation of a chain of presentations

This file formalizes def:presentation-compose, def:flat-presentation-step,
def:flat-presentation-intermediate, def:flat-presentation and lem:flat-label-bijective of the
section "Composites of relative cell complexes" (`sec:models-flatten`,
chapter/models/flatten.tex) of the blueprint chapter on models.

* Composite (`compExt`). Let `P` be a presentation of `f : X → Z` and `Q` a presentation of
  `g : Z → Z'` with stages `Q_k` and steps `y_k`, and give every cell of `Q` a finite family of
  elements of the stage it is attached to, its dependencies. For a presentation `R` of the
  composite `f_k : X → Q_k` of `f` with the first `k` steps of `Q`, the step `y_k` is an
  attachment made at the target of `R`; its cells are scheduled on the stages of `R`, each at a
  stage containing preimages of its boundary datum and of its dependencies (`compSched`,
  def:presentation-stage, def:presentation-schedule), and inserted into `R` (`compStep`,
  def:presentation-insert-enlargement). The union of these insertions over the steps of `Q`,
  starting from `P` (def:presentation-union-enlargement), is an enlargement of `P` along `g`: a
  presentation of `g ∘ f`.
* Flattening (`flatExt`, `flatComplex`). Let `X^{(0)} → X^{(1)} → ⋯` be a chain of models with
  steps `i_m`, a colimit cocone `λ_m : X^{(m)} → Y`, presentations `Q_m` of the steps `i_m` and
  dependencies for their cells. The union over `m` of the composites with the `Q_m`, starting
  from the trivial presentation of `id_{X^{(0)}}` (def:trivial-presentation), is a presentation
  of `λ_0`.
* Labels (`flatLabel`). A cell of the flattened presentation is a new cell of some outer step `m`
  (of the chain) and inner step `k` (of `Q_m`), with an index `a` of the cells of `Q_m` at step
  `k`, scheduled at the stage at which it is attached. Its label `(m, (k, a))` is an index of
  `Q_m`, and the labels are a bijection onto the indices of all the `Q_m`
  (`flatLabel_injective`, `flatLabel_surjective`).

The flattening theorem itself (thm:flatten), with the cells and the stages of the dependencies
of the flattened presentation, is in `Models/FlattenCells.lean`. The construction rests on the
existence of attachments of models (thm:attachment-exists), which holds over every globular
extension.

`compSched`, `compStep`, `flatStep`, `flatRow`, `flatInner` and `flatSched` are internal to the
construction and live in the namespace `RelCellComplex.Flatten`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular RelCellComplex.Union RelCellComplex.Insert

variable {E : GlobularExtension}

/-! ### The composite of two presentations -/

section Comp

variable {X Z Z' : Mod E} {f : (modelCat E).Hom X Z} {g : (modelCat E).Hom Z Z'}
  (P : RelCellComplex f) (Q : RelCellComplex g)
  (depQ : (k : Nat) → (a : (Q.cells k).Index) → EltFamily (Q.chain.obj k).val)

namespace RelCellComplex.Flatten

/-- The schedule of step `k` of `Q` on a presentation `R` of a morphism `X → Q_k` (blueprint
def:presentation-compose, part (1)): for every index `a` of the cell data of `Q` at step `k`, a
stage of `R` for its boundary datum and its dependencies `depQ k a`, picked by choice
(`nonempty_stageFor`, lem:presentation-schedule). -/
noncomputable def compSched (k : Nat) {h : (modelCat E).Hom X (Q.chain.obj k)}
    (R : RelCellComplex h) (a : (Q.cells k).Index) :
    StageFor R ((Q.cells k).bdry a) (depQ k a) :=
  Classical.choice (nonempty_stageFor R ((Q.cells k).bdry a) (depQ k a))

/-- The insertion of step `k` of `Q` (blueprint def:presentation-compose, part (2)): for a
presentation `R` of the composite `f_k : X → Q_k` of `f` with the first `k` steps of `Q`, the
enlargement of `R` along the step `y_k : Q_k → Q_{k+1}` that inserts the cells of that step, each
at its scheduled stage (`insertExt` of the scheduled cells, an attachment by
`isAttachment_insCells_sched`). -/
noncomputable def compStep (k : Nat)
    (R : RelCellComplex (unionMap Q.chain.obj Q.chain.step f k)) :
    R.Enlargement (Q.chain.step k) :=
  insertExt R (schedCells R (compSched Q depQ k R))
    (isAttachment_insCells_sched R (Q.attach k) (compSched Q depQ k R))

end RelCellComplex.Flatten

open RelCellComplex.Flatten

/-- The composite of two presentations (blueprint def:presentation-compose, part (3)): for a
presentation `P` of `f : X → Z`, a presentation `Q` of `g : Z → Z'` and dependencies `depQ` for
the cells of `Q`, the union over the steps `k` of `Q` of the insertions of step `k` (`unionExt`
along the chain of `Q`, whose cocone is a colimit cocone of its stages and steps by
`isChainColimit_iff`, lem:chain-colimit-unbundled), starting from `P`. It is an enlargement of
`P` along the leg `λ^Q_0` of `Q`, which is `g` (`Enlargement.ofEq`). -/
noncomputable def compExt : P.Enlargement g :=
  (unionExt Q.chain.obj Q.chain.step f P (compStep Q depQ) Q.cocone.leg
    ((isChainColimit_iff Q.cocone).mp Q.isColimit)).ofEq Q.leg_zero

end Comp

/-! ### The flattened presentation -/

section Flatten

open RelCellComplex.Flatten

variable (obj : Nat → Mod E) (step : (m : Nat) → (modelCat E).Hom (obj m) (obj (m + 1)))
  (Q : (m : Nat) → RelCellComplex (step m))
  (depQ : (m k : Nat) → (a : ((Q m).cells k).Index) → EltFamily ((Q m).chain.obj k).val)

/-- Composing with a step of a chain (blueprint def:flat-presentation-step): for a presentation
`R` of the composite `X^{(0)} → X^{(m)}` of the first `m` steps, the composite of `R` with the
presentation `Q_m` of the step `i_m` (`compExt`), an enlargement of `R` along `i_m`. -/
noncomputable def RelCellComplex.Flatten.flatStep (m : Nat)
    (R : RelCellComplex (unionMap obj step ((modelCat E).id (obj 0)) m)) :
    R.Enlargement (step m) :=
  compExt R (Q m) (depQ m)

/-- The flattened presentation, as an enlargement of the trivial presentation of `id_{X^{(0)}}`
along the leg `λ_0 : X^{(0)} → Y` of a colimit cocone `λ` of the chain (blueprint
def:flat-presentation, part (1)): the union over the steps `m` of the chain of the composites with
the presentations `Q_m` (`unionExt` along the chain, from `trivialComplex`). -/
noncomputable def flatExt {Y : Mod E} (leg : (m : Nat) → (modelCat E).Hom (obj m) Y)
    (hleg : IsChainColimit obj step leg) : (trivialComplex (obj 0)).Enlargement (leg 0) :=
  unionExt obj step ((modelCat E).id (obj 0)) (trivialComplex (obj 0)) (flatStep obj step Q depQ)
    leg hleg

/-- The flattened presentation `R` of the leg `λ_0 : X^{(0)} → Y` of a colimit cocone `λ` of a
chain of models (blueprint def:flat-presentation, part (1)), for presentations `Q_m` of its steps
and dependencies for their cells: the presentation given by the enlargement `flatExt`. -/
noncomputable def flatComplex {Y : Mod E} (leg : (m : Nat) → (modelCat E).Hom (obj m) Y)
    (hleg : IsChainColimit obj step leg) : RelCellComplex (leg 0) :=
  (flatExt obj step Q depQ leg hleg).toComplex

/-- The intermediate presentation `R^m` (blueprint def:flat-presentation-intermediate, part (1)):
the presentation of the composite `X^{(0)} → X^{(m)}` of the first `m` steps reached after `m`
steps of the outer union (`unionPres`). -/
noncomputable abbrev RelCellComplex.Flatten.flatRow (m : Nat) :
    RelCellComplex (unionMap obj step ((modelCat E).id (obj 0)) m) :=
  unionPres obj step ((modelCat E).id (obj 0)) (trivialComplex (obj 0)) (flatStep obj step Q depQ) m

/-- The intermediate presentation `R^{m,k}` (blueprint def:flat-presentation-intermediate,
part (2)): the presentation reached after `k` steps of the inner union of outer step `m`, a
presentation of the composite of `X^{(0)} → X^{(m)}` with the first `k` steps of `Q_m`
(`unionPres`). -/
noncomputable abbrev RelCellComplex.Flatten.flatInner (m k : Nat) :
    RelCellComplex (unionMap (Q m).chain.obj (Q m).chain.step
      (unionMap obj step ((modelCat E).id (obj 0)) m) k) :=
  unionPres (Q m).chain.obj (Q m).chain.step (unionMap obj step ((modelCat E).id (obj 0)) m)
    (flatRow obj step Q depQ m) (compStep (Q m) (depQ m)) k

/-- The stage `σ^{m,k,a}` (blueprint def:flat-presentation-intermediate, part (3)): the stage of
`R^{m,k}` given to the cell `a` of step `k` of `Q_m` by the schedule of that step (`compSched`). -/
noncomputable abbrev RelCellComplex.Flatten.flatSched (m k : Nat) (a : ((Q m).cells k).Index) :
    StageFor (flatInner obj step Q depQ m k) (((Q m).cells k).bdry a) (depQ m k a) :=
  compSched (Q m) (depQ m) k (flatInner obj step Q depQ m k) a

variable {Y : Mod E} (leg : (m : Nat) → (modelCat E).Hom (obj m) Y)
  (hleg : IsChainColimit obj step leg)

/-- The labels of the flattened presentation (blueprint def:flat-presentation, part (2)): an
index of `R` at step `n` is a new cell of some outer step `m`, inner step `k` and index `a` of the
cells of `Q_m` at step `k`, scheduled at stage `n`, that is, with `n_{σ^{m,k,a}} = n`; its label is
the index `(m, (k, a))` of `Q_m`. The trivial presentation contributes no cells. -/
noncomputable def flatLabel : (flatComplex obj step Q depQ leg hleg).Idx → Σ m : Nat, (Q m).Idx
  | ⟨_, Sum.inl x⟩ => Empty.elim x
  | ⟨_, Sum.inr ⟨m, ⟨k, ⟨a, _⟩⟩⟩⟩ => ⟨m, ⟨k, a⟩⟩

/-- The labels of the flattened presentation are injective (blueprint lem:flat-label-bijective):
the step at which a cell is attached is its scheduled stage, which its label determines. -/
theorem flatLabel_injective : Function.Injective (flatLabel obj step Q depQ leg hleg) := by
  intro q₁ q₂ h
  cases q₁ with
  | mk n₁ x₁ =>
    cases q₂ with
    | mk n₂ x₂ =>
      cases x₁ with
      | inl e => exact Empty.elim e
      | inr y₁ =>
        cases x₂ with
        | inl e => exact Empty.elim e
        | inr y₂ =>
          cases y₁ with
          | mk m₁ z₁ =>
            cases z₁ with
            | mk k₁ w₁ =>
              cases w₁ with
              | mk a₁ h₁ =>
                cases y₂ with
                | mk m₂ z₂ =>
                  cases z₂ with
                  | mk k₂ w₂ =>
                    cases w₂ with
                    | mk a₂ h₂ =>
                      cases h
                      subst h₁
                      subst h₂
                      rfl

/-- The labels of the flattened presentation are surjective (blueprint lem:flat-label-bijective):
every index `(k, a)` of `Q_m` is attached, as a new cell of outer step `m`, at its scheduled stage
`n_{σ^{m,k,a}}`. -/
theorem flatLabel_surjective : Function.Surjective (flatLabel obj step Q depQ leg hleg) := by
  intro s
  cases s with
  | mk m q =>
    cases q with
    | mk k a =>
      exact ⟨⟨(flatSched obj step Q depQ m k a).stage, Sum.inr ⟨m, ⟨k, ⟨a, rfl⟩⟩⟩⟩, rfl⟩

end Flatten

end HomotopyHypothesis.Model
