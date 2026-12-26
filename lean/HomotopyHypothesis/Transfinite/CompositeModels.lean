import HomotopyHypothesis.Transfinite.CompositeModelsTower
import HomotopyHypothesis.Transfinite.ModelOmega

/-!
# Transfinite composites of relative cell complexes

Let `E` be a globular extension, `I` a well-ordered set, `X` a model of `E`, `(X^{(s)}, i_{s,s'})` a
chain of length `I` in the category of models of `E` starting at `X` that is continuous at every
limit stage, and `λ` a colimit cocone under it with vertex `Y`. This file proves that if every
morphism `i_{s,t}` from a stage `s` to its successor `t` has a presentation `Q_{s,t}` as a relative
cell complex, then `λ_* : X → Y` has a presentation `R` whose index set corresponds bijectively to
the triples `(s, t, a)` of such stages and an index `a` of `Q_{s,t}`, with the same attached cells
in `Y`. It formalizes the corollary `cor:transfinite-composite-model` of the blueprint section
"Transfinite composites" (`sec:transfinite-composites`): part (1) is
`exists_relCellComplex_transfinite_composite` and part (2) is
`isRelCellComplex_transfinite_composite`. Nothing is assumed of `E`. It is the counterpart for
models of `cor:transfinite-composite` (`Transfinite/CompositeExt.lean`).

The proof follows Steps 1 to 5 of the blueprint proof. The presentation `(B, λ')` of length
`Lex(I^◁)` of `λ_*` (Steps 1 to 4) is `lexComplex`, in `Transfinite/CompositeModelsTower.lean`.
Step 5 applies `thm:omega-suffices-models` and composes its bijection with the bijection
`lexIdxMap`, which sends the cell `a` attached at `(s, k + 1)` to the triple `(s, s⁺, (k, a))`; the
attached cells agree by definition (`lexComplex_cellOf`), and no packaged cells are needed. The
presentations of the steps are indexed by the pairs `(s, t)` with `t` the successor of `s`, and the
proof meets such an index by substituting `s⁺` for `t` (`rem:transfinite-composite`). The colimit
cocone is a hypothesis, as for every colimit in the library: the statement holds for every colimit
cocone, and one exists because the category of models is cocomplete (`thm:model-colimits`) and a
chain of length `I` has the colimits of its diagram (`lem:transfinite-chain-diagram-colimit`). Read
for `I = ℕ`, part (1) gives part (1) of `thm:flatten` again (`rem:transfinite-composite`).

## Background

Recall from `Transfinite/Complexes.lean` that a presentation `P` of length `I`
(`TRelCellComplex W i`, `def:transfinite-rel-cell-complex`) has an index set `P.Idx` of the pairs
`(t, a)` of `t ∈ I` and a cell `a` attached at `t`, with attached cells `P.cellOf (t, a)` in the
target, with their dimensions (`def:transfinite-presentation-index`); from
`Transfinite/ModelOmega.lean`, `ω` suffices for relative cell complexes
(`exists_relCellComplex_of_transfinite`, `thm:omega-suffices-models`), whose conclusion
`Q.AttachesExactly P.cellOf (fun _ _ => True)` (`def:attaches-exactly`) gives a bijection `e` from
`Q.Idx` onto `P.Idx` with `P.cellOf (e a) = Q.cellOf a`; and from `Models/Complex.lean` that a
presentation `Q : RelCellComplex i` has the index set `Q.Idx` of the pairs `(n, a)` of a step `n`
and an index `a` of its cell data, with attached cells `Q.cellOf (n, a)` in the target, with their
dimensions (`def:presentation-index`), and that `IsRelCellComplex i` says that `i` has a
presentation. `Σ' (s t : Option I) (h : …), X` is the set of the triples of stages `s`, `t`, a
proof `h` and an element of `X`; `Function.Injective` and `Function.Surjective` are from Lean's core
library.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section LexIdx

variable {E : GlobularExtension} {I : Type} {W : WellOrder I} {X : Mod E}
  (c : TChainFrom (modelCat E) W X)
  (Q : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
    RelCellComplex (c.map (W.stages.le_of_lt h.left)))

/-! ### The indices -/

/-- The bijection `θ` of Step 5 of the proof of `cor:transfinite-composite-model`: the cell `a`
attached at `(s, k + 1)` goes to the triple `(s, s⁺, (k, a))`, where `(k, a)` is an index of the
presentation `Q_{s,s⁺}` of the morphism from `s` to its successor. No cell is attached at a start
`(s, 0)`. It has no blueprint node of its own. -/
noncomputable def lexIdxMap :
    (Σ q : W.stages.LexStage, lexCellIndex c Q q) →
      Σ' (s t : Option I) (h : W.stages.IsSucc s t), (Q h).Idx
  | ⟨⟨_, 0, _⟩, i⟩ => Empty.elim i
  | ⟨⟨s, k + 1, v⟩, a⟩ => ⟨s, W.stages.succ (v.resolve_left (Nat.succ_ne_zero k)),
      W.stages.succ_isSucc (v.resolve_left (Nat.succ_ne_zero k)), ⟨k, a⟩⟩

/-- The map `θ` of Step 5 of the proof of `cor:transfinite-composite-model` is injective: two
indices with the same image have the same stage `s`, the same step `k` and the same index `a`. It
has no blueprint node of its own. -/
theorem lexIdxMap_injective : Function.Injective (lexIdxMap c Q) := by
  intro a b hab
  obtain ⟨⟨s, n, v⟩, i⟩ := a
  obtain ⟨⟨s', n', v'⟩, i'⟩ := b
  cases n with
  | zero => exact Empty.elim i
  | succ k =>
    cases n' with
    | zero => exact Empty.elim i'
    | succ k' =>
      cases hab
      rfl

/-- The map `θ` of Step 5 of the proof of `cor:transfinite-composite-model` is surjective: a triple
`(s, t, (k, a))`, with `t` the successor of `s`, is the image of the cell `a` attached at
`(s, k + 1)`, once the successor `s⁺` is substituted for `t` (`WellOrder.IsSucc.eq_succ`). It has
no blueprint node of its own. -/
theorem lexIdxMap_surjective : Function.Surjective (lexIdxMap c Q) := by
  intro y
  obtain ⟨s, t, h, k, a⟩ := y
  have hs : W.stages.HasSucc s := ⟨t, h⟩
  have e : t = W.stages.succ hs := h.eq_succ
  subst e
  exact ⟨⟨⟨s, k + 1, Or.inr hs⟩, a⟩, rfl⟩

/-- The attached cells of the presentation of length `Lex(I^◁)`: Step 5 of the proof of
`cor:transfinite-composite-model`. For the cell `a` attached at `(s, k + 1)`, with image
`(s, s⁺, (k, a))`, the attached cell is `(dim^s_k a, λ_{s⁺}(ρ^s_{k+1}(c^s_{k,a})))`, which is
`λ_{s⁺}` applied to the attached cell `cell_{Q_s}(k, a)` of `Q_s = Q_{s,s⁺}`
(`def:presentation-index`); the two sides are equal by definition, after a case distinction on the
index. It has no blueprint node of its own. -/
theorem lexComplex_cellOf {Y : Mod E} (d : c.CoconeAt Y)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t) (hd : d.IsColimit) :
    ∀ g : (lexComplex c Q d hcont hd).Idx, (lexComplex c Q d hcont hd).cellOf g
      = ⟨((Q (lexIdxMap c Q g).2.2.1).cellOf (lexIdxMap c Q g).2.2.2).1,
        (d.leg (lexIdxMap c Q g).2.1).app _
          ((Q (lexIdxMap c Q g).2.2.1).cellOf (lexIdxMap c Q g).2.2.2).2⟩
  | ⟨⟨_, 0, _⟩, i⟩ => Empty.elim i
  | ⟨⟨_, _ + 1, _⟩, _⟩ => rfl

end LexIdx

/-! ### Transfinite composites -/

/-- Transfinite composites of relative cell complexes (`cor:transfinite-composite-model`, part (1)).
Let `E` be a globular extension, `I` a well-ordered set with well-order `W`, `X` a model of `E`,
`c` a chain `(X^{(s)}, i_{s,s'})` of length `I` in the category of models starting at `X`
(`def:transfinite-chain`) that is continuous at every limit stage
(`def:transfinite-chain-continuous`), and `d` a colimit cocone `λ` under it with vertex `Y`
(`def:transfinite-chain-colimit`). For all stages `s` and `t` such that `t` is the successor of `s`
(`def:succ-limit-stage`), let `Q_{s,t}` be a presentation of `i_{s,t}` as a relative cell complex
(`def:rel-cell-complex`). Then `λ_* : X → Y` has a presentation `R` as a relative cell complex, and
there is a bijection `e` from its index set `A_R` onto the set of the triples `(s, t, a)` of such
stages and an index `a ∈ A_{Q_{s,t}}` (`def:presentation-index`), with
`cell_R(r) = λ_t(cell_{Q_{s,t}}(a))` for every `r ∈ A_R` with `e(r) = (s, t, a)`; here `λ_t` acts
on a cell with its dimension by `λ_t(m, y) = (m, λ_t(y))`. In the proof `R` is given by
`thm:omega-suffices-models` applied to `lexComplex`. -/
theorem exists_relCellComplex_transfinite_composite {E : GlobularExtension} {X Y : Mod E}
    {I : Type} {W : WellOrder I} (c : TChainFrom (modelCat E) W X)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t)
    (Q : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
      RelCellComplex (c.map (W.stages.le_of_lt h.left)))
    (d : c.CoconeAt Y) (hd : d.IsColimit) :
    ∃ (R : RelCellComplex (d.leg none))
      (e : R.Idx → Σ' (s t : Option I) (h : W.stages.IsSucc s t), (Q h).Idx),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : R.Idx, R.cellOf r = ⟨((Q (e r).2.2.1).cellOf (e r).2.2.2).1,
          (d.leg (e r).2.1).app _ ((Q (e r).2.2.1).cellOf (e r).2.2.2).2⟩ := by
  obtain ⟨R, e₀, he₀i, he₀s, he₀c⟩ :=
    exists_relCellComplex_of_transfinite (lexComplex c Q d hcont hd)
  refine ⟨R, fun r => lexIdxMap c Q (e₀ r),
    fun a b hab => he₀i (lexIdxMap_injective c Q hab), fun y => ?_,
    fun r => Eq.trans (he₀c r).left.symm (lexComplex_cellOf c Q d hcont hd (e₀ r))⟩
  obtain ⟨g, hg⟩ := lexIdxMap_surjective c Q y
  obtain ⟨r, hr⟩ := he₀s g
  exact ⟨r, Eq.trans (congrArg (lexIdxMap c Q) hr) hg⟩

/-- Transfinite composites of relative cell complexes are relative cell complexes
(`cor:transfinite-composite-model`, part (2)). Let `E` be a globular extension, `I` a well-ordered
set, `(X^{(s)}, i_{s,s'})` a chain of length `I` in the category of models of `E` starting at `X`,
continuous at every limit stage, such that `i_{s,t}` is a relative cell complex
(`def:rel-cell-complex`) for all stages `s` and `t` with `t` the successor of `s`, and `λ` a colimit
cocone under it with vertex `Y`. Then `λ_* : X → Y` is a relative cell complex. -/
theorem isRelCellComplex_transfinite_composite {E : GlobularExtension} {X Y : Mod E} {I : Type}
    {W : WellOrder I} (c : TChainFrom (modelCat E) W X)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t)
    (hQ : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
      IsRelCellComplex (c.map (W.stages.le_of_lt h.left)))
    (d : c.CoconeAt Y) (hd : d.IsColimit) : IsRelCellComplex (d.leg none) := by
  obtain ⟨R, _⟩ :=
    exists_relCellComplex_transfinite_composite c hcont (fun h => Classical.choice (hQ h)) d hd
  exact ⟨R⟩

end HomotopyHypothesis.Model
