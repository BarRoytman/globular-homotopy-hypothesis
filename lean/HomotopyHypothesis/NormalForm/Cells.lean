import HomotopyHypothesis.Cellular.Identity
import HomotopyHypothesis.ComplexRestriction.Cellular
import HomotopyHypothesis.Models.CompletionComplex

/-!
# The normal form of the cells of a relative cell complex

This file formalizes def:normal-cell-map and thm:normal-form of the section "The ranked normal form
of cells" (`sec:normal-form-cells`, chapter/normalforms/cells.tex) of the blueprint chapter
"Normal forms", for relative cell complexes of models of an extension that is cellular over a
globular completion.

Let `Θ` be a globular completion, `F : Θ → D` a relative cellular morphism with a presentation `P`,
whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers `φ_g`
(def:presentation-generators), and `Q` a presentation of a relative cell complex `i : X → Y` of
models of `D`. Every cell of `Y` is exactly one of: `i(x)` for a unique cell `x` of `X` (an old
cell); the cell attached by `Q` at a unique index (an attached cell); or `φ_g^* w` for a unique
generator `g` and a unique element `w ∈ Y(F(a_g))` that is not in the image of `i` (a generated
cell). This is `IsCompletion.normalCellMap_bijective` (thm:normal-form). "Exactly one of, with
unique data" is the bijectivity of the normal-form map `nc_{P,Q}` (`normalCellMap P Q`,
def:normal-cell-map) from the disjoint union of the three kinds of data to the cells of `Y` of all
dimensions. The ranked normal form, which adds a rank on these cells (thm:normal-form-rank), is in
NormalForm/Rank.lean; the headline forms are in NormalForm/Main.lean.

The proof reads everything in `F^* Y`. Restriction along `F` gives a presentation `Q'` of
`F^* i` attaching exactly the attached cells of `Q` and the generated cells `φ_g^* w`, read in
`F^* Y`, through a bijection `e` of index sets (thm:restriction-cellular, for the cellular
extension `Θ`, thm:completion-cellular). Over the completion `Θ`, every cell of `F^* Y` is
exactly a cell `(F^* i)(x)` for a cell `x` of `F^* X` or a cell attached by `Q'`
(thm:completion-complex-cells). The cells of `F^* X` and of `F^* Y` are those of `X` and of `Y`,
through the identifications of def:cell-to-restrict, and `F^* i` acts on cells as `i` does.
So the map of the theorem, read in `F^* Y`, is the base-or-attached map `ba_{Q'}` of `Q'`
(def:base-or-attached-map) after `e` on the indices. The base-or-attached map is a bijection
over the completion (thm:completion-complex-cells), and `e` is a bijection
(def:attaches-exactly), of which only the surjectivity is used.

The theorem that every relative cell complex of models of `D` is injective at every object of
`D` is cor:complex-injective (`relCellComplex_injective_of_isCellular`,
ComplexRestriction/Main.lean), for the cellular extension `D`; it has no second declaration
here.

## Background

Recall from Models/Complex.lean that a presentation `Q` of `i : X → Y` as a relative cell complex
(`RelCellComplex i`, def:rel-cell-complex) has the index set `Q.Idx` of the pairs `(n, a)` of a step
`n` and an index `a` of the cell data attached at step `n`, and that `Q.cellOf (n, a)` is the cell
attached at that index, read in `Y`, with its dimension (def:presentation-index). Recall from
Cellular/Generators.lean the generator system `P.genSystem` of a presentation `P` of `F`
(def:presentation-generators): generators `g` of the tower of `P` (`P.tower.Gen`), with arities
`a_g = P.genArity g` in `Θ`, numbers `d_g = P.genSystem.pairDim g` and fillers
`φ_g = P.genSystem.fill g`, `(d_g + 1)`-cells of `D` at `F(a_g)`. For a model `Y` of `D` and
`w ∈ Y(F(a_g))`, the generated cell is the restriction `φ_g^* w = Y(φ_g)(w)`
(`Y.val.restrict (P.genSystem.fill g) w`), a `(d_g + 1)`-cell of `Y`. Recall from
ComplexRestriction/RestrictComplexes.lean the restriction index set of `Q`
(`restrictIdx P.genSystem Q`, def:restriction-index): the disjoint union of the index set `Q.Idx`
and the set of the pairs `(g, w)` of a generator `g` and an element `w ∈ Y(F(a_g))` that is not
`i(x)` for any `x ∈ X(F(a_g))`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}

/-- The normal-form map of cells (blueprint def:normal-cell-map). For a morphism `F : Θ → D` of
globular extensions with a presentation `P` as a relative cellular morphism, whose generators `g`
have arities `a_g`, numbers `d_g` and cells `φ_g` (def:presentation-generators), and a
presentation `Q` of a morphism `i : X → Y` of models of `D` as a relative cell complex, the map
`nc_{P,Q} : Cell(X) ⊔ R_{Γ_P}(Q) → Cell(Y)` to the cells of `Y` of all dimensions. Its second
summand is the restriction index set of `Q` (`restrictIdx P.genSystem Q`,
def:restriction-index), whose elements are the indices of `Q` and the pairs `(g, w)` of a
generator `g` and an element `w ∈ Y(F(a_g))` not in the image of `i`. A cell `x` of `X` goes to
`i(x)` (an old cell), an index of `Q` to its attached cell (def:presentation-index), and a pair
`(g, w)` to the generated `(d_g + 1)`-cell `φ_g^* w`. -/
noncomputable def normalCellMap (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y}
    (Q : RelCellComplex i) :
    Sum (Σ k : Nat, X.val.Cell k) (restrictIdx P.genSystem Q) → Σ k : Nat, Y.val.Cell k
  | Sum.inl ⟨k, x⟩ => ⟨k, i.app _ x⟩
  | Sum.inr (Sum.inl a) => Q.cellOf a
  | Sum.inr (Sum.inr ⟨g, w⟩) =>
    ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w.val⟩

/-- The normal form of cells (blueprint thm:normal-form), working form. Let `Θ` be a globular
completion (def:completion), `F : Θ → D` a relative cellular morphism with a presentation `P`
(def:rel-cellular), whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers `φ_g`
(def:presentation-generators), and `Q` a presentation of a relative cell complex `i : X → Y` of
models of `D` (def:rel-cell-complex). Then every `k`-cell of `Y` is exactly one of: `i(x)` for a
unique `k`-cell `x` of `X`; the cell attached by `Q` at a unique index (def:presentation-index); or
`φ_g^* w` for a unique generator `g` with `d_g + 1 = k` and a unique element `w ∈ Y(F(a_g))` not in
the image of `i`. That is, the map `nc_{P,Q}` (`normalCellMap P Q`, def:normal-cell-map) is
injective and surjective.

Proof: restriction along `F` gives a presentation `Q'` of `F^* i` attaching exactly the
attached cells of `Q` and the generated cells, read in `F^* Y`, through a bijection `e` from
the index set of `Q'` (thm:restriction-cellular, `Θ` being cellular by
thm:completion-cellular). Over the completion `Θ`, the map `ba_{Q'}` sending a cell of `F^* X`
to its image under `F^* i` and an index of `Q'` to its attached cell is injective and surjective
(thm:completion-complex-cells). The cells of `X` and of `Y` are read in `F^* X` and `F^* Y` by
the identifications of def:cell-to-restrict, which are bijections (lem:cell-to-restrict-inv),
and `F^* i` acts on cells as `i` does (lem:cell-to-restrict-map). With `α` the reading of the
cells of `F^* X` as cells of `X` on the first summand and `e` on the second, and `r` the reading
of the cells of `Y` in `F^* Y`, `r ∘ nc_{P,Q} ∘ α = ba_{Q'}`. Since `e` is onto, so is `α`, and
the bijectivity of `ba_{Q'}` gives that of `nc_{P,Q}`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.normalCellMap_bijective
    (hΘ : IsCompletion Θ) (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y}
    (Q : RelCellComplex i) :
    Function.Injective (normalCellMap P Q) ∧ Function.Surjective (normalCellMap P Q) := by
  -- The presentation of the restriction, and the base-or-attached bijection of it.
  obtain ⟨Q', e, _, he_surj, he⟩ := IsCellular.restrict_relCellComplex hΘ.isCellular P Q
  have hBi := Q'.baseOrAttached_injective hΘ
  have hBs := Q'.baseOrAttached_surjective hΘ
  -- The map `α` (here `σ`): a cell of `F^* X` is a cell of `X`; an index of `Q'` goes to an
  -- index of the restriction index set through `e`.
  let σ : Sum (Σ k : Nat, (restrictModel F X).val.Cell k) Q'.Idx →
      Sum (Σ k : Nat, X.val.Cell k) (restrictIdx P.genSystem Q) :=
    fun s => match s with
    | Sum.inl x => Sum.inl ⟨x.1, X.val.cellOfRestrict F x.2⟩
    | Sum.inr a => Sum.inr (e a)
  have hσ : Function.Surjective σ := by
    intro t
    match t with
    | Sum.inl ⟨k, x⟩ =>
      refine ⟨Sum.inl ⟨k, X.val.cellToRestrict F x⟩, ?_⟩
      show Sum.inl (Sigma.mk k (X.val.cellOfRestrict F (X.val.cellToRestrict F x)))
        = Sum.inl (Sigma.mk k x)
      rw [X.val.cellOfRestrict_cellToRestrict F x]
    | Sum.inr r =>
      exact Exists.elim (he_surj r) (fun a ha => ⟨Sum.inr a, congrArg Sum.inr ha⟩)
  -- The map `r` (here `ρ`): the cells of `Y`, read in `F^* Y`.
  let ρ : (Σ k : Nat, Y.val.Cell k) → Σ k : Nat, (restrictModel F Y).val.Cell k :=
    fun t => ⟨t.1, Y.val.cellToRestrict F t.2⟩
  have hρ : Function.Injective ρ := by
    intro t t' h
    match t, t', h with
    | ⟨k, y⟩, ⟨k', y'⟩, h' =>
      have h₁ := Sigma.mk.inj h'
      have hk : k = k' := h₁.left
      subst hk
      have hy : y = y' := Y.val.cellToRestrict_injective F (eq_of_heq h₁.right)
      subst hy
      rfl
  -- The factorization `r ∘ nc_{P,Q} ∘ α = ba_{Q'}`.
  have hfac : ∀ s, ρ (normalCellMap P Q (σ s)) = Q'.baseOrAttached s := by
    intro s
    match s with
    | Sum.inl ⟨k, x⟩ =>
      refine congrArg (Sigma.mk k) ?_
      show Y.val.cellToRestrict F (i.app _ (X.val.cellOfRestrict F x))
        = (restrictModelHom F i).app _ x
      refine Eq.trans (Presheaf.cellToRestrict_map F i (X.val.cellOfRestrict F x)).symm ?_
      exact congrArg ((restrictModelHom F i).app _) (X.val.cellToRestrict_cellOfRestrict F x)
    | Sum.inr a =>
      refine Eq.trans ?_ (he a).left
      show ρ (normalCellMap P Q (Sum.inr (e a))) = restrictIdxCell P.genSystem Q (e a)
      generalize e a = r
      match r with
      | Sum.inl _ => rfl
      | Sum.inr ⟨_, _⟩ => rfl
  -- Injectivity and surjectivity, from those of `ba_{Q'}`.
  refine ⟨fun x x' h => ?_, fun t => ?_⟩
  · refine Exists.elim (hσ x) (fun s hs => Exists.elim (hσ x') (fun s' hs' => ?_))
    subst hs
    subst hs'
    refine congrArg σ (hBi ?_)
    exact Eq.trans (hfac s).symm (Eq.trans (congrArg (fun c => ρ c) h) (hfac s'))
  · refine Exists.elim (hBs (ρ t)) (fun s hs => ⟨σ s, hρ ?_⟩)
    exact Eq.trans (hfac s) hs

end HomotopyHypothesis.Model
