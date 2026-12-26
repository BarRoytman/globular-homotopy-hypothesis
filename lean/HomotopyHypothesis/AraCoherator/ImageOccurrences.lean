import HomotopyHypothesis.PresentedComplexes.Subterms
import HomotopyHypothesis.PresentedComplexes.Complexes

/-!
# Occurrences of images of cells of representables

This file formalizes the two lemmas on images of cells of representables of the subsection
"Composites as images" of the section "The formal operations and the operations of an extension"
(blueprint `sec:aracoherators-formalops`): `lem:image-occurrences`
(`PresentedExt.isOccurrence_image_tableRep`) and `lem:image-over`
(`PresentedExt.isOver_image_tableRep`). They are used where a composite, a reversal or an identity
cell computed with the operations of an extension is written as an image `f(υ(w))` of a cell of a
representable (`lem:extension-ops-images`) and its occurrences are needed.

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `Z` a complex over `E`, `T` a
table and `f : D^T_E → Z` a morphism of models. An occurrence `(W, g)` of the image `f(z)` of a cell
`z` of `D^T_E` is either `(W, f ∘ g')` for an occurrence `(W, g')` of `z`, or an occurrence of
`f(e)` for a cell `e` of `[T]`, read as a generating cell of `D^T_E`. The proof is
`lem:subterms-image` (b) for the representable complex of `T` (`thm:representable-complex`), whose
attached cells are the generating cells (`lem:representable-complex-cells`). Consequently, if `z`
and every `f(e)` are over a set `H` of generators, so is `f(z)`.

## Background

For a model `Y` of `E`, the subterm relation `E.IsSubterm` (`def:subterm` (1)) is the least relation
in which every cell is a subterm of itself and every member `f(e)` of a generated cell
`X[f] = E.generated X f` that is a subterm of `x` is a subterm of `x`; an occurrence of `x` is a
pair `(X, f)` with `X[f]` a subterm of `x`, and `x` is over a set `H` of generators (`E.IsOver H x`)
when `X ∈ H` for every occurrence `(X, f)` of `x` (`PresentedComplexes/Subterms.lean`). A complex
`Z` over `E` (`CellComplex`) is a model `Z.model` with a presentation whose indices `a` have
attached cells `Z.pres.cellOf a`. The representable complex of `T` (`tableRepComplex E.ext T`,
`def:representable-complex`) has the model `D^T_E = tableRep E.ext T` and attaches the generating
cells `(tableGen E.ext T).app k e` of the cells `e` of `[T]`. Cells of unspecified dimension are
dependent pairs `⟨k, c⟩`, and the image of `z = ⟨k, c⟩` under `f` is `⟨k, f(c)⟩`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **Occurrences of images of cells of representables** (blueprint `lem:image-occurrences`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `Z` a complex over `E`, `T` a
table, `f : D^T_E → Z` a morphism of models and `z` a cell of `D^T_E`. If `(W, g)` is an occurrence
of `f(z)`, then either `g = f ∘ g'` for an occurrence `(W, g')` of `z`, or `(W, g)` is an occurrence
of `f(e)` for a cell `e` of `[T]`, read as a generating cell of `D^T_E`. -/
theorem PresentedExt.isOccurrence_image_tableRep (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) {T : Table} (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (z : Σ k : Nat, (tableRep E.ext T).val.Cell k) {T' : Table} {n' : Nat} (W : E.Gen T' n')
    (g : (modelCat E.ext).Hom (tableRep E.ext T') Z.model)
    (h : E.IsSubterm ⟨n' + 1, E.generated W g⟩ ⟨z.1, f.app _ z.2⟩) :
    (∃ g' : (modelCat E.ext).Hom (tableRep E.ext T') (tableRep E.ext T),
        E.IsSubterm ⟨n' + 1, E.generated W g'⟩ z ∧ g = (modelCat E.ext).comp f g') ∨
      ∃ (k : Nat) (e : T.Cells k),
        E.IsSubterm ⟨n' + 1, E.generated W g⟩ ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  -- `lem:subterms-image` (b) for the representable complex of `T`; its attached cells are the
  -- generating cells (`lem:representable-complex-cells`).
  cases E.isOccurrence_image hΘ (tableRepComplex E.ext T) Z f z W g h with
  | inl h1 => exact Or.inl h1
  | inr h2 =>
    refine Exists.elim h2 (fun a ha => Or.inr ⟨_, (tableRepCell E.ext T a).2, ?_⟩)
    have hcell := ((tableRepCell_spec E.ext T).2.2 a).1
    have ha' := ha.2
    rw [hcell] at ha'
    exact ha'

/-- **Images over a set of generators** (blueprint `lem:image-over`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `H` a set of generators of `E`, `Z` a complex over
`E`, `T` a table and `f : D^T_E → Z` a morphism of models such that `f(e)` is over `H` for every
cell `e` of `[T]`, read as a generating cell of `D^T_E`. Then for every cell `z` of `D^T_E` over
`H`, the image `f(z)` is over `H`. -/
theorem PresentedExt.isOver_image_tableRep (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {H : (T : Table) → (n : Nat) → E.Gen T n → Prop} (Z : CellComplex E.ext) {T : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : ∀ (k : Nat) (e : T.Cells k), E.IsOver H ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩)
    (z : Σ k : Nat, (tableRep E.ext T).val.Cell k) (hz : E.IsOver H z) :
    E.IsOver H ⟨z.1, f.app _ z.2⟩ := by
  -- An occurrence of `f(z)` comes from an occurrence of `z` or is an occurrence of some `f(e)`
  -- (`lem:image-occurrences`); in both cases its generator is in `H`.
  intro T' n' W g hW
  cases E.isOccurrence_image_tableRep hΘ Z f z W g hW with
  | inl h1 => exact Exists.elim h1 (fun g' hg' => hz T' n' W g' hg'.1)
  | inr h2 => exact Exists.elim h2 (fun k hk => Exists.elim hk (fun e he => hf k e T' n' W g he))

end HomotopyHypothesis.Globular
