import HomotopyHypothesis.PresentedComplexes.RelRank

/-!
# The normal form of the cells of a complex

Let `Θ` be a globular completion, `E` a presented extension over `Θ` and `Z` a complex over `E`
with presentation `Q`. This file formalizes the subsection "Complexes" of the blueprint section
"Generated cells and the normal form" (`sec:presentedcomplexes-normalform`) of the chapter
"Complexes over a presented extension": the value map `val_Z` (`PresentedExt.nfMap`,
`def:presented-normal-form-map`) is a bijection onto the cells of `Z`
(`thm:presented-normal-form`, `PresentedExt.nfMap_bijective`), and induction on the cells of `Z`
(`lem:presented-cell-induction`, `PresentedExt.cell_induction`).

Both are the case `X = ∅` of the normal form relative to the base (`thm:relative-normal-form` (a),
`PresentedExt.relNfMap_bijective`, and `lem:relative-cell-induction`,
`PresentedExt.rel_cell_induction`, in `RelNormalForm.lean` and `RelRank.lean`), and the proofs
derive them from it. The empty model has no cell, so no cell of `Z` is old; and no morphism of
models `u : D^T → Z` factors through `∅ → Z` (`CellComplex.not_factors`, no node of its own; it is
the second sentence of the proof of `thm:presented-normal-form`), since `D^T` has an element at the
vertex of its globular sum, its identity, and the empty model has none.

## Background

The value map relative to the base `val_Q : Cell(X) ⊔ A_Q ⊔ G(i) → Cell(Y)` of a presentation `Q`
of `i : X → Y` (`PresentedExt.relNfMap`, `def:relative-normal-form-map`) sends an element
`Sum.inl (k, x)` to the old cell `i(x)`, an element `Sum.inr (Sum.inl a)` to `z_a`, and an element
`Sum.inr (Sum.inr (T, n, W, u))`, with `u : D^T → Y` not factoring through `i`
(`FactorsThrough`, `def:factors-through`), to `W[u]` (`def:generated-cell`). A complex over `E`
(`CellComplex E.ext`, `def:presented-complex`) is a complex relative to the empty model: a model
`Z.model` with a presentation `Z.pres` of `Z.base : ∅ → Z.model`. The hypothesis
`hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The value map of a complex** (`def:presented-normal-form-map`). For a presented extension `E`
over `Θ` and a complex `Z` over `E` with presentation `Q`, the map `val_Z` sending an index `a` of
`Q` to the attached cell `z_a` and a quadruple `(T, n, X, f)` of a table `T`, a number `n`, a
generator `X ∈ Gen_{T,n}` and a morphism of models `f : D^T → Z` to the cell `(n + 1, X[f])`. -/
def PresentedExt.nfMap (E : PresentedExt Θ) (Z : CellComplex E.ext) :
    Sum Z.pres.Idx (Σ T : Table, Σ n : Nat, E.Gen T n ×
        (modelCat E.ext).Hom (tableRep E.ext T) Z.model) →
      Σ k : Nat, Z.model.val.Cell k
  | Sum.inl a => Z.pres.cellOf a
  | Sum.inr ⟨_, n, X, f⟩ => ⟨n + 1, E.generated X f⟩

/-- No morphism out of a representable factors through the base of a complex (a step of the proof
of `thm:presented-normal-form`; no node of its own). For a globular extension `E`, a complex `Z`
over `E`, a table `T` and a morphism of models `u : D^T → Z`, the morphism `u` does not factor
through `∅ → Z`: a morphism `v : D^T → ∅` would send the identity of the vertex of the chosen
globular sum of `T` to an element of the empty model. -/
theorem CellComplex.not_factors {E : GlobularExtension} (Z : CellComplex E) {T : Table}
    (u : (modelCat E).Hom (tableRep E T) Z.model) : ¬ FactorsThrough Z.base u :=
  fun h => Exists.elim h (fun v _ => Empty.elim (v.app _ (E.cat.id (chosenCocone E T).pt)))

/-- **Normal form of cells** (`thm:presented-normal-form`). For a globular completion `Θ`, a
presented extension `E` over `Θ` and a complex `Z` over `E` with presentation `Q`, every cell of `Z`
is `z_a` for exactly one index `a` of `Q`, or `X[f]` for exactly one table `T`, one `n ≥ 0`, one
`X ∈ Gen_{T,n}` and one morphism of models `f : D^T → Z`: the value map is a bijection. -/
theorem PresentedExt.nfMap_bijective (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) :
    Function.Injective (E.nfMap Z) ∧ Function.Surjective (E.nfMap Z) := by
  -- The relative normal form of `Q`, a presentation of `∅ → Z` (thm:relative-normal-form (a)).
  have hR := E.relNfMap_bijective hΘ Z.pres
  -- The inclusion `ι` of the source of `val_Z` into the source of `val_Q`: no morphism factors
  -- through `∅ → Z`, and `val_Z = val_Q ∘ ι`.
  let ι : Sum Z.pres.Idx (Σ T : Table, Σ n : Nat, E.Gen T n ×
        (modelCat E.ext).Hom (tableRep E.ext T) Z.model) →
      Sum (Σ k : Nat, (emptyModel E.ext).val.Cell k) (Sum Z.pres.Idx (E.RelGenIdx Z.base)) :=
    fun t => match t with
      | Sum.inl a => Sum.inr (Sum.inl a)
      | Sum.inr ⟨T, n, W, f⟩ => Sum.inr (Sum.inr ⟨T, n, W, ⟨f, CellComplex.not_factors Z f⟩⟩)
  -- Its left inverse `κ`: the empty model has no cell, so the summand of old cells is empty.
  let κ : Sum (Σ k : Nat, (emptyModel E.ext).val.Cell k) (Sum Z.pres.Idx (E.RelGenIdx Z.base)) →
      Sum Z.pres.Idx (Σ T : Table, Σ n : Nat, E.Gen T n ×
        (modelCat E.ext).Hom (tableRep E.ext T) Z.model) :=
    fun c => match c with
      | Sum.inl x => Empty.elim x.2
      | Sum.inr (Sum.inl a) => Sum.inl a
      | Sum.inr (Sum.inr ⟨T, n, W, u⟩) => Sum.inr ⟨T, n, W, u.val⟩
  have hcomm : ∀ t, E.nfMap Z t = E.relNfMap Z.pres (ι t) := by
    intro t
    cases t with
    | inl a => rfl
    | inr t => rfl
  have hκι : ∀ t, κ (ι t) = t := by
    intro t
    cases t with
    | inl a => rfl
    | inr t => rfl
  have hκ : ∀ c, E.nfMap Z (κ c) = E.relNfMap Z.pres c := by
    intro c
    cases c with
    | inl x => exact Empty.elim x.2
    | inr c =>
      cases c with
      | inl a => rfl
      | inr g => rfl
  refine ⟨fun t t' h => ?_, fun z => ?_⟩
  · -- Injectivity: `val_Q` is injective and `ι` has a left inverse.
    have h1 : ι t = ι t' := hR.1 (Eq.trans (hcomm t).symm (Eq.trans h (hcomm t')))
    exact Eq.trans (hκι t).symm (Eq.trans (congrArg κ h1) (hκι t'))
  · -- Surjectivity: a preimage `c` of `z` under `val_Q` gives the preimage `κ(c)` under `val_Z`.
    exact Exists.elim (hR.2 z) (fun c hc => ⟨κ c, Eq.trans (hκ c) hc⟩)

/-- **Induction on cells** (`lem:presented-cell-induction`). Let `Θ` be a globular completion, `E` a
presented extension over `Θ`, `Z` a complex over `E` and `P` a property of its cells. Suppose that
`P(z_a)` holds whenever `P` holds at the source and the target of `z_a` (no condition if `z_a` has
dimension `0`), and that `P(X[f])` holds whenever `P` holds at the members of `X[f]` and at its
source and target. Then `P` holds at every cell of `Z`. The proof is `lem:relative-cell-induction`
for the presentation of `∅ → Z`: there is no old cell. -/
theorem PresentedExt.cell_induction (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) (P : (Σ k : Nat, Z.model.val.Cell k) → Prop)
    (hatt : ∀ a : Z.pres.Idx, (∀ (m : Nat) (y : Z.model.val.Cell (m + 1)),
      Z.pres.cellOf a = ⟨m + 1, y⟩ → P ⟨m, Z.model.val.src y⟩ ∧ P ⟨m, Z.model.val.tgt y⟩) →
        P (Z.pres.cellOf a))
    (hgen : ∀ (T : Table) (n : Nat) (X : E.Gen T n)
      (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model),
      (∀ (k : Nat) (e : T.Cells k), P ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩) →
        P ⟨n, Z.model.val.src (E.generated X f)⟩ → P ⟨n, Z.model.val.tgt (E.generated X f)⟩ →
          P ⟨n + 1, E.generated X f⟩)
    (z : Σ k : Nat, Z.model.val.Cell k) : P z :=
  E.rel_cell_induction hΘ Z.pres P (fun _ x => Empty.elim x) hatt
    (fun T n X f _ hmem hs ht => hgen T n X f hmem hs ht) z

end HomotopyHypothesis.Globular
