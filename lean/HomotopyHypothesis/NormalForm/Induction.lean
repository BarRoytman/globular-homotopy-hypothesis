import HomotopyHypothesis.NormalForm.Rank
import HomotopyHypothesis.NormalForm.MorphismRank
import HomotopyHypothesis.NormalForm.Morphisms

/-!
# Induction on cells, and induction on morphisms

This file formalizes lem:cell-induction, of the section "The ranked normal form of cells"
(`sec:normal-form-cells`), and lem:morphism-induction, of the section "Morphisms of a cellular
extension over a completion" (`sec:normal-form-morphisms`), of the blueprint chapter "Normal
forms": induction on the cells of a relative cell complex, and on the cells of a cellular
extension at the image of an object of the completion.

Let `Θ` be a globular completion and `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g` in `Θ`,
numbers `d_g` and cells `φ_g : ι(D_{d_g + 1}) → F(a_g)` of `D`.

Induction on cells (`IsCompletion.cell_induction`): for a presentation `Q` of a morphism of
models `i : X → Y` of `D` as a relative cell complex, a property of the cells of `Y`, of all
dimensions, holds for every cell as soon as it holds for the old cells `i(x)`; for each attached
cell `cell_Q(n, a)`, given that it holds for its source and its target when it has positive
dimension; and for each generated cell `φ_g^* w`, with `w ∈ Y(F(a_g))` not in the image of `i`,
given that it holds for the source and the target of `φ_g^* w` and for the cells `F(u)^* w` of
`w`. The proof is strong induction on the rank of the ranked normal form of cells
(thm:normal-form-rank, `IsCompletion.exists_rank`, NormalForm/Rank.lean).

Induction on morphisms (`IsCompletion.morphism_induction`): for an object `Y'` of `Θ`, a
property of the cells of `D` at `F(Y')`, of all dimensions, holds for all of them as soon as it
holds for the images `F(y)` of the cells `y` of `Y'`, and for each composite `w ∘ φ_g`, with
`w : F(a_g) → F(Y')`, given that it holds for its source, its target and the composites
`w ∘ F(u)`. The proof is strong induction on the rank for the normal form of morphisms
(thm:cellular-morphisms, thm:cellular-morphisms-rank, NormalForm/Morphisms.lean and
NormalForm/MorphismRank.lean).

These are the inductions described in rem:normal-form-induction and
rem:cellular-morphisms-induction, stated as lemmas. As for the normal forms, both are properties
of the completion `Θ`, declared as `HomotopyHypothesis.Globular.IsCompletion.cell_induction` and
`HomotopyHypothesis.Globular.IsCompletion.morphism_induction`, so that they read
`hΘ.cell_induction` and `hΘ.morphism_induction` for a proof `hΘ` that `Θ` is a completion.

## Background

Recall from Cellular/Generators.lean the generator system `P.genSystem` of a presentation `P` of
a relative cellular morphism `F : Θ → D` (def:presentation-generators): generators `g` of the
tower of `P` (`P.tower.Gen`), with arities `a_g = P.genArity g` in `Θ`, numbers
`d_g = P.genSystem.pairDim g` and cells `φ_g = P.genSystem.fill g`, `(d_g + 1)`-cells of `D` at
`F(a_g)`. For a `k`-cell `c` of `Θ` at `a_g`, `F.cell c` is its image `F(c)`, a `k`-cell of `D`
at `F(a_g)` (def:image-cell, Globular/Cell.lean); so `Y.val.restrict (F.cell c) w` is the cell
`F(c)^* w` of `Y`, and `D.cat.comp w (F.cell c)` is the cell `w ∘ F(c)` of `D`. Cells of all
dimensions are the pairs `⟨k, y⟩` of a dimension and a cell; for an index `(n, a)` of `Q`, the
equation `Q.cellOf a = ⟨m + 1, y⟩`, the blueprint's `cell_Q(n, a) = (m + 1, y)`, says that the
attached cell has dimension `m + 1` and is the cell `y` (def:presentation-index,
Models/Complex.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}

/-- Induction on cells (blueprint lem:cell-induction). Let `Θ` be a globular completion,
`F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative cellular
morphism, whose generators `g` have arities `a_g`, numbers `d_g` and cells `φ_g`, and `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex. Let `R` be a
property of the cells of `Y`, of all dimensions, such that:
(1) `R(i(x))` for every cell `x` of `X` (`hold`);
(2) for every index `(n, a)` of `Q`: if `R` holds for the source and the target of `y` whenever
`m ≥ 0` and `y` is an `(m + 1)`-cell with `cell_Q(n, a) = (m + 1, y)`, then `R` holds for the
attached cell `cell_Q(n, a)` (`hatt`);
(3) for every generator `g` and every `w ∈ Y(F(a_g))` that is not `i(x)` for any
`x ∈ X(F(a_g))`: if `R(F(u)^* w)` for every cell `u` of `Θ` at `a_g`, and `R` holds for the
source and the target of `φ_g^* w`, then `R(φ_g^* w)` (`hgen`).
Then `R` holds for every cell of `Y`. Proof: strong induction on the rank `ρ` of the ranked
normal form of cells (thm:normal-form-rank), in the form "`R(y)` for every `y` with
`ρ(y) < n`", by induction on `n`; every cell is old, attached or generated, and the cells to
which (2) and (3) refer have smaller rank. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cell_induction (hΘ : IsCompletion Θ)
    (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)
    (R : (Σ k : Nat, Y.val.Cell k) → Prop)
    (hold : ∀ (k : Nat) (x : X.val.Cell k), R ⟨k, i.app _ x⟩)
    (hatt : ∀ a : Q.Idx, (∀ (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
        R ⟨m, Y.val.src y⟩ ∧ R ⟨m, Y.val.tgt y⟩) → R (Q.cellOf a))
    (hgen : ∀ (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g))), (¬ ∃ x, i.app _ x = w) →
        (∀ (k : Nat) (c : Θ.Cell k (P.genArity g)), R ⟨k, Y.val.restrict (F.cell c) w⟩) →
        R ⟨P.genSystem.pairDim g, Y.val.src (Y.val.restrict (P.genSystem.fill g) w)⟩ →
        R ⟨P.genSystem.pairDim g, Y.val.tgt (Y.val.restrict (P.genSystem.fill g) w)⟩ →
        R ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩)
    (y : Σ k : Nat, Y.val.Cell k) : R y := by
  obtain ⟨⟨_, hsurj⟩, ρ, hρ0, hρatt, hρgen⟩ := hΘ.exists_rank P Q
  -- Strong induction on the rank, in the form `∀ n, ∀ y, ρ y < n → R y`.
  have key : ∀ (n : Nat) (y : Σ k : Nat, Y.val.Cell k), ρ y < n → R y := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro y hy
      obtain ⟨s, hs⟩ := hsurj y
      subst hs
      match s with
      | Sum.inl ⟨k, x⟩ => exact hold k x
      | Sum.inr (Sum.inl a) =>
        have hle : ρ (Q.cellOf a) ≤ n := Nat.le_of_lt_succ hy
        refine hatt a (fun m y' h => ⟨ih _ ?_, ih _ ?_⟩)
        · refine Nat.lt_of_lt_of_le (hρatt a m y' h).left ?_
          exact Eq.subst (motive := fun t => ρ t ≤ n) h hle
        · refine Nat.lt_of_lt_of_le (hρatt a m y' h).right ?_
          exact Eq.subst (motive := fun t => ρ t ≤ n) h hle
      | Sum.inr (Sum.inr ⟨g, ⟨w, hw⟩⟩) =>
        have hle := Nat.le_of_lt_succ hy
        exact hgen g w hw (fun k c => ih _ (Nat.lt_of_lt_of_le ((hρgen g w hw).left k c) hle))
          (ih _ (Nat.lt_of_lt_of_le (hρgen g w hw).right.left hle))
          (ih _ (Nat.lt_of_lt_of_le (hρgen g w hw).right.right hle))
  exact key (ρ y + 1) y (Nat.lt_succ_self _)

end HomotopyHypothesis.Model

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}

/-- Induction on morphisms (blueprint lem:morphism-induction). Let `Θ` be a globular completion,
`F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative cellular
morphism, whose generators `g` have arities `a_g`, numbers `d_g` and cells `φ_g`, and `Y'` an
object of `Θ`. Let `R` be a property of the cells of `D` at `F(Y')`, of all dimensions, such
that:
(1) `R(F(y))` for every cell `y` of `Θ` at `Y'` (`himg`);
(2) for every generator `g` and every morphism `w : F(a_g) → F(Y')` of `D`: if `R(w ∘ F(u))` for
every cell `u` of `Θ` at `a_g`, and `R` holds for the source and the target of `w ∘ φ_g`, then
`R(w ∘ φ_g)` (`hgen`).
Then `R` holds for every cell of `D` at `F(Y')`. Proof: strong induction on the rank of
thm:cellular-morphisms-rank; every such cell is an image `F(y)` or a composite `w ∘ φ_g`
(thm:cellular-morphisms), and the cells to which (2) refers have smaller rank. -/
theorem IsCompletion.morphism_induction (hΘ : IsCompletion Θ) (P : RelCellular F)
    (Y' : Θ.cat.Obj) (R : (Σ k : Nat, D.Cell k (F.obj Y')) → Prop)
    (himg : ∀ (k : Nat) (y : Θ.Cell k Y'), R ⟨k, F.cell y⟩)
    (hgen : ∀ (g : P.tower.Gen) (w : D.cat.Hom (F.obj (P.genArity g)) (F.obj Y')),
        (∀ (k : Nat) (c : Θ.Cell k (P.genArity g)), R ⟨k, D.cat.comp w (F.cell c)⟩) →
        R ⟨P.genSystem.pairDim g, D.src (D.cat.comp w (P.genSystem.fill g))⟩ →
        R ⟨P.genSystem.pairDim g, D.tgt (D.cat.comp w (P.genSystem.fill g))⟩ →
        R ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩)
    (h : Σ k : Nat, D.Cell k (F.obj Y')) : R h := by
  obtain ⟨_, hsurj⟩ := hΘ.normalFormMap_bijective P Y'
  obtain ⟨ρ, _, hρ⟩ := hΘ.exists_morphismRank P Y'
  have key : ∀ (n : Nat) (h : Σ k : Nat, D.Cell k (F.obj Y')), ρ h < n → R h := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro h hh
      obtain ⟨s, hs⟩ := hsurj h
      subst hs
      match s with
      | Sum.inl ⟨k, y⟩ => exact himg k y
      | Sum.inr ⟨g, w⟩ =>
        exact hgen g w
          (fun k c => ih _ (Nat.lt_of_lt_of_le ((hρ g w).right.right k c) (Nat.le_of_lt_succ hh)))
          (ih _ (Nat.lt_of_lt_of_le (hρ g w).left (Nat.le_of_lt_succ hh)))
          (ih _ (Nat.lt_of_lt_of_le (hρ g w).right.left (Nat.le_of_lt_succ hh)))
  exact key (ρ h + 1) h (Nat.lt_succ_self _)

end HomotopyHypothesis.Globular
