import HomotopyHypothesis.Transfinite.CompositeExtTower
import HomotopyHypothesis.Transfinite.ExtOmega

/-!
# Transfinite composites of relative cellular morphisms

Let `C` be a globular extension, `I` a well-ordered set, `(E_s, F_{s,s'})` a chain of length `I` in
the category of globular extensions starting at `C` that is continuous at every limit stage, and
`λ` a colimit cocone under it with vertex `L`. This file proves that if every morphism `F_{s,t}`
from a stage `s` to its successor `t` has a presentation `R_{s,t}` as a relative cellular
morphism, then `λ_* : C → L` has a presentation whose generators correspond bijectively to the
triples `(s, t, g)` of such stages and a generator `g` of `R_{s,t}`, with the same fillers in `L`.
It formalizes the corollary `cor:transfinite-composite` of the blueprint section "Transfinite
composites" (`sec:transfinite-composites`): part (1) is
`exists_relCellular_transfinite_composite` and part (2) is
`isRelativeCellular_transfinite_composite`. Nothing is assumed of `C`.

The proof follows Steps 1 to 5 of the blueprint proof. The refined chain of length `Lex(I^◁)`, the
lexicographic stages of the stages of length `I` (`W.stages.LexStage`, `def:lex-stages`), with
its tower (Steps 1 to 3) is `lexTower`, in `Transfinite/CompositeExtTower.lean`. With the cocone
`λ'` of Step 4 (`StepChains.lexCocone`, in `Prerequisites/TransfiniteChainLexColimit.lean`), whose
legs are `λ_s` at the starts `(s, 0)` and `λ_{s⁺} ∘ ρ^s_n` at `(s, n)`, `n ≥ 1`, it is a
presentation of length `Lex(I^◁)` of `λ_*` (`lexPresentation`). Step 5 applies `thm:omega-suffices-ext` and composes its
bijection with the bijection `lexGenMap`, which sends the generator `j` adjoined at `(s, k + 1)` to
the triple `(s, s⁺, (k, j))`; `lexPresentation_genCell` compares the fillers. The presentations of
the steps are indexed by the pairs `(s, t)` with `t` the successor of `s`, and the proof meets such
an index by substituting the successor `s⁺` for `t` (`rem:transfinite-composite`). Read for
`I = ℕ`, part (2) gives `thm:rel-cellular-chain` again (`rem:transfinite-composite`).

## Background

Recall from `Transfinite/Towers.lean` that a presentation of length `I` (`TRelCellular W F`,
`def:transfinite-rel-cellular`) is a cellular tower of length `I` with a colimit cocone whose leg
at the base is `F`, and that `TRelCellular.genCell` and `RelCellular.genCell` record the filler of a
generator in the target as a packaged cell; from `Transfinite/ExtOmega.lean`, `ω` suffices for
globular extensions (`exists_relCellular_of_transfinite`, `thm:omega-suffices-ext`); and from
`Cellular/Tower.lean` that a presentation `R : RelCellular F` has generators `R.tower.Gen`, the
pairs `(n, j)` of a step and an index of its filler data, with fillers in the target
`R.genFiller` (`def:gen-filler`), and that `IsRelativeCellular F` says that `F` has a presentation
(`def:is-rel-cellular`). Recall from `Prerequisites/TransfiniteChainLexColimit.lean` the cocone
`StepChains.lexCocone d` of the refined chain given by a cocone `d` under the chain, and
`StepChains.lexCocone_isColimit`. Recall from `Globular/CellTriple.lean` the packaged cells
`D.cellT` (`def:packaged-cell`, `rem:packaged-cells`), with `GlobularFunctor.cellT_congr` and
`GlobularFunctor.cellT_comp`, and from `Globular/FillerCast.lean` that `Filler.cast` keeps packaged
cells (`Filler.cast_cellT`). `Σ' (s t : Option I) (h : …), X` is the set of the triples of stages
`s`, `t`, a proof `h` and an element of `X`; `Function.Injective` and `Function.Surjective` are from
Lean's core library.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section LexPresentation

variable {C : GlobularExtension} {I : Type} {W : WellOrder I} (c : TChainFrom extCat W C)
  (R : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
    RelCellular (c.map (W.stages.le_of_lt h.left)))

/-! ### The presentation -/

/-- The presentation of length `Lex(I^◁)` of a transfinite composite: Step 4 of the proof of
`cor:transfinite-composite`. If the chain is continuous at every limit stage and `λ` is a colimit
cocone under it with vertex `L`, the presentation of length `Lex(I^◁)` of `λ_* : C → L`
(`def:transfinite-rel-cellular`) with the tower `lexTower` and the cocone `λ'` of the refined chain
given by `λ` (`StepChains.lexCocone`), a colimit cocone (`StepChains.lexCocone_isColimit`) whose leg
at the base is `λ_*` by definition. It has no blueprint node of its own. -/
noncomputable def lexPresentation {L : GlobularExtension} (d : c.CoconeAt L)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t) (hd : d.IsColimit) :
    TRelCellular W.stages.lex (d.leg none) where
  tower := lexTower c R hcont
  cocone := (presentationChains c R).lexCocone d
  leg_base := rfl
  isColimit := (presentationChains c R).lexCocone_isColimit d hd

/-! ### The generators -/

/-- The bijection `θ` of Step 5 of the proof of `cor:transfinite-composite`: the generator `j`
adjoined at `(s, k + 1)` goes to the triple `(s, s⁺, (k, j))`, where `(k, j)` is a generator of the
presentation `R_{s,s⁺}` of the morphism from `s` to its successor. No generator is adjoined at a
start `(s, 0)`. It has no blueprint node of its own. -/
noncomputable def lexGenMap :
    (Σ q : W.stages.LexStage, lexIndex c R q) →
      Σ' (s t : Option I) (h : W.stages.IsSucc s t), (R h).tower.Gen
  | ⟨⟨_, 0, _⟩, i⟩ => Empty.elim i
  | ⟨⟨s, k + 1, v⟩, i⟩ => ⟨s, W.stages.succ (v.resolve_left (Nat.succ_ne_zero k)),
      W.stages.succ_isSucc (v.resolve_left (Nat.succ_ne_zero k)), ⟨k, i⟩⟩

/-- The map `θ` of Step 5 of the proof of `cor:transfinite-composite` is injective: two generators
with the same image have the same stage `s`, the same step `k` and the same index `j`. It has no
blueprint node of its own. -/
theorem lexGenMap_injective : Function.Injective (lexGenMap c R) := by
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

/-- The map `θ` of Step 5 of the proof of `cor:transfinite-composite` is surjective: a triple
`(s, t, (k, j))`, with `t` the successor of `s`, is the image of the generator `j` adjoined at
`(s, k + 1)`, once the successor `s⁺` is substituted for `t` (`WellOrder.IsSucc.eq_succ`). It has
no blueprint node of its own. -/
theorem lexGenMap_surjective : Function.Surjective (lexGenMap c R) := by
  intro y
  obtain ⟨s, t, h, k, i⟩ := y
  have hs : W.stages.HasSucc s := ⟨t, h⟩
  have e : t = W.stages.succ hs := h.eq_succ
  subst e
  exact ⟨⟨⟨s, k + 1, Or.inr hs⟩, i⟩, rfl⟩

/-- The fillers of the generators of the presentation of length `Lex(I^◁)`, read in `L`: Step 5 of
the proof of `cor:transfinite-composite`. For the generator `j` adjoined at `(s, k + 1)`, with
image `(s, s⁺, (k, j))`, the filler read in `L` is the packaged cell of
`λ'_{(s,k+1)}(h^s_{k,j}) = λ_{s⁺}(ρ^s_{k+1}(h^s_{k,j}))`, the image under `λ_{s⁺}` of the filler of
`(k, j)` in `E_{s⁺}` (`def:gen-filler`). The filler of the tower is `h^s_{k,j}` carried along an
equation of morphisms, with the same packaged cell (`Filler.cast_cellT`), and the image under the
composite is the iterated image (`GlobularFunctor.cellT_comp`). By cases on `k`, as the fillers are
defined. It has no blueprint node of its own. -/
theorem lexPresentation_genCell {L : GlobularExtension} (d : c.CoconeAt L)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t) (hd : d.IsColimit) :
    ∀ g : (lexTower c R hcont).Gen, (lexPresentation c R d hcont hd).genCell g
      = L.cellT (Filler.map (d.leg (lexGenMap c R g).2.1)
        ((R (lexGenMap c R g).2.2.1).genFiller (lexGenMap c R g).2.2.2)).cell
  | ⟨⟨_, 0, _⟩, i⟩ => Empty.elim i
  | ⟨⟨_, 1, _⟩, _⟩ =>
    Eq.trans (GlobularFunctor.cellT_congr _ (Filler.cast_cellT _ _))
      (GlobularFunctor.cellT_comp _ _ _)
  | ⟨⟨_, _ + 2, _⟩, _⟩ =>
    Eq.trans (GlobularFunctor.cellT_congr _ (Filler.cast_cellT _ _))
      (GlobularFunctor.cellT_comp _ _ _)

end LexPresentation

/-! ### Transfinite composites -/

/-- Transfinite composites of relative cellular morphisms (`cor:transfinite-composite`, part (1)).
Let `C` be a globular extension, `I` a well-ordered set with well-order `W`, `c` a chain
`(E_s, F_{s,s'})` of length `I` in the category of globular extensions starting at `C`
(`def:transfinite-chain`) that is continuous at every limit stage
(`def:transfinite-chain-continuous`), and `d` a colimit cocone `λ` under it with vertex `L`
(`def:transfinite-chain-colimit`). For all stages `s` and `t` such that `t` is the successor of `s`
(`def:succ-limit-stage`), let `R_{s,t}` be a presentation of `F_{s,t}` as a relative cellular
morphism (`def:rel-cellular`). Then `λ_* : C → L` has a presentation `P` as a relative cellular
morphism, and there is a bijection `e` from the generators of `P` onto the set of the triples
`(s, t, g)` of such stages and a generator `g` of `R_{s,t}` (`def:tower-generator`) such that, for
every generator `r` of `P` with `e(r) = (s, t, g)`, the packaged filler of `r` in `L`
(`def:gen-filler-cell`) is the packaged cell of the image under `λ_t` of the filler of `g` in `E_t`
for `R_{s,t}` (`def:gen-filler`). In the proof `P` is given by `thm:omega-suffices-ext` applied to
`lexPresentation`. -/
theorem exists_relCellular_transfinite_composite {C L : GlobularExtension} {I : Type}
    {W : WellOrder I} (c : TChainFrom extCat W C)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t)
    (R : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
      RelCellular (c.map (W.stages.le_of_lt h.left)))
    (d : c.CoconeAt L) (hd : d.IsColimit) :
    ∃ (P : RelCellular (d.leg none))
      (e : P.tower.Gen → Σ' (s t : Option I) (h : W.stages.IsSucc s t), (R h).tower.Gen),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : P.tower.Gen, P.genCell r
          = L.cellT (Filler.map (d.leg (e r).2.1)
            ((R (e r).2.2.1).genFiller (e r).2.2.2)).cell := by
  obtain ⟨P, e₀, he₀i, he₀s, he₀c⟩ :=
    exists_relCellular_of_transfinite (lexPresentation c R d hcont hd)
  refine ⟨P, fun r => lexGenMap c R (e₀ r),
    fun a b hab => he₀i (lexGenMap_injective c R hab), fun y => ?_,
    fun r => Eq.trans (he₀c r) (lexPresentation_genCell c R d hcont hd (e₀ r))⟩
  obtain ⟨g, hg⟩ := lexGenMap_surjective c R y
  obtain ⟨r, hr⟩ := he₀s g
  exact ⟨r, Eq.trans (congrArg (lexGenMap c R) hr) hg⟩

/-- Transfinite composites of relative cellular morphisms are relative cellular
(`cor:transfinite-composite`, part (2)). Let `C` be a globular extension, `I` a well-ordered set,
`(E_s, F_{s,s'})` a chain of length `I` in the category of globular extensions starting at `C`,
continuous at every limit stage, such that `F_{s,t}` is relative cellular (`def:is-rel-cellular`)
for all stages `s` and `t` with `t` the successor of `s`, and `λ` a colimit cocone under it with
vertex `L`. Then `λ_* : C → L` is relative cellular. A colimit cocone exists by
`thm:transfinite-chain-ext-colimit`. -/
theorem isRelativeCellular_transfinite_composite {C L : GlobularExtension} {I : Type}
    {W : WellOrder I} (c : TChainFrom extCat W C)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t)
    (hR : ∀ {s t : Option I} (h : W.stages.IsSucc s t),
      IsRelativeCellular (c.map (W.stages.le_of_lt h.left)))
    (d : c.CoconeAt L) (hd : d.IsColimit) : IsRelativeCellular (d.leg none) := by
  obtain ⟨P, _⟩ :=
    exists_relCellular_transfinite_composite c hcont (fun h => Classical.choice (hR h)) d hd
  exact ⟨P⟩

end HomotopyHypothesis.Globular
