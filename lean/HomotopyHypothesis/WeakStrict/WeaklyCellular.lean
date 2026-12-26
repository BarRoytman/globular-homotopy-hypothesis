import HomotopyHypothesis.WeakStrict.Strictify

/-!
# Cellular over any given completion

This file formalizes `cor:cellular-over-any-completion` of the blueprint section "Weak is
essentially strict" (`sec:weak-essential`, chapter/weakstrict/essential.tex) of the chapter
"Weak and strict": a cellular globular extension is equivalent to one cellular over any given
completion.

Let `C` be cellular over a globular completion `Θ`, and let `Θ'` be a globular completion. Then
some globular extension `C'`, cellular over `Θ'`, is equivalent to `C`
(`exists_cellularOver_of_cellularOver`). The extension `C` is weakly cellular
(`cor:rel-cellular-weakly`), so the class `Θ' → C` (there is one, `prop:completion-initial`) is
weakly relative cellular (`prop:weakly-cellular-any-completion`). Weak is essentially strict
(`thm:weak-strict`; `Θ'` is tabular, `thm:completion-tabular`) gives `C'` cellular over `Θ'` with an
isomorphism `C' ≅ C` up to two-cells, and an isomorphism up to two-cells is an equivalence of
globular extensions (`prop:iso-up-to-equiv`).

## Background

Recall from Cellular/Tower.lean the globular extensions cellular over a completion
(`IsCellularOver`, `def:cellular-over`) and the cellular globular extensions (`IsCellular`,
`def:cellular`); from Globular/Completion.lean the globular completions (`IsCompletion`,
`def:completion`) and the equivalences of globular extensions (`GlobularEquiv`,
`def:globular-equiv`); and from Globular/ClassIso.lean that the globular completions are the
initial objects up to two-cells (`isCompletion_iff_isInitial`, `prop:completion-initial`) and that
an isomorphism up to two-cells is an equivalence (`nonempty_globularEquiv_iff`,
`prop:iso-up-to-equiv`). The weak notions (`IsWeaklyCellular`, `def:weakly-cellular`;
`ExtClass.IsWeaklyRelCellular`, `def:weakly-rel-cellular`) are those of WeakStrict/Notions.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Cellular over any given completion, up to equivalence** (blueprint
`cor:cellular-over-any-completion`). Let `C` be a globular extension cellular over a globular
extension `Θ` (`def:cellular-over`: `Θ` is a globular completion and some morphism `Θ → C` is
relative cellular), and let `Θ'` be a globular completion (`def:completion`). Then there is a
globular extension `C'`, cellular over `Θ'`, with an equivalence of globular extensions from `C'`
to `C` (`def:globular-equiv`). -/
theorem exists_cellularOver_of_cellularOver {Θ Θ' C : GlobularExtension}
    (hC : IsCellularOver Θ C) (hΘ' : IsCompletion Θ') :
    ∃ C' : GlobularExtension, IsCellularOver Θ' C' ∧ Nonempty (GlobularEquiv C' C) := by
  have hw : IsWeaklyCellular C := IsCellular.isWeaklyCellular ⟨Θ, hC⟩
  obtain ⟨f, _⟩ := (isCompletion_iff_isInitial Θ').mp hΘ' C
  obtain ⟨C', F, w, hF, _⟩ :=
    exists_relCellular_of_isWeaklyRelCellular hΘ'.isTabular (hw.isWeaklyRelCellular hΘ' f)
  exact ⟨C', ⟨hΘ', F, hF⟩, nonempty_globularEquiv_iff.mpr ⟨w⟩⟩

end HomotopyHypothesis.Globular
