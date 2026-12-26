import HomotopyHypothesis.NormalForm.Morphisms
import HomotopyHypothesis.NormalForm.MorphismRank
import HomotopyHypothesis.NormalForm.Cells
import HomotopyHypothesis.NormalForm.Rank
import HomotopyHypothesis.NormalForm.Induction
import HomotopyHypothesis.NormalForm.CellTermsDefs
import HomotopyHypothesis.NormalForm.CellTerms
import HomotopyHypothesis.NormalForm.CellTermsUnique
import HomotopyHypothesis.NormalForm.MorphismTerms

/-!
# Normal forms

Front file of the blueprint chapter "Normal forms" (`ch:normal-forms`).

The chapter states the consequences of the restriction theorems over a globular
completion: every morphism of a cellular extension from a globe into the image of a pasting
diagram is of exactly one of two kinds, and every cell of a relative cell complex of models is
exactly one old, attached or generated cell; each comes with a rank that decreases along
boundaries and components, so that induction on morphisms and on cells is possible. The two
inductions are lemmas of NormalForm/Induction.lean: induction on the cells of a relative cell
complex (`IsCompletion.cell_induction`, lem:cell-induction), and induction on the cells of a
cellular extension at the image of an object of the completion
(`IsCompletion.morphism_induction`, lem:morphism-induction).

Principal definitions (in the files imported above): for a relative cellular morphism
`F : Θ → D` with a presentation `P` and an object `Y` of `Θ`, the map `normalFormMap P Y` to the
cells of `F(Y)` from the cells of `Y` and the pairs of a generator of `P` and a morphism of `D`
out of its arity; for a presentation `Q` of a relative cell complex `i : X → Y` of models of
`D`, the map `normalCellMap P Q` to the cells of `Y` from the cells of `X`, the indices of `Q`
and the pairs `(g, w)` of a generator `g` of `P` and an element `w` of `Y` at the image of its
arity not in the image of `i`; the reading `globeRead` of the cells of a restricted
representable as cells of the target; and, for a family `σ` of globular sum structures on the
arities of the generators of `P` (`GlobularSumOn`, Globular/GlobularSumOn.lean), the terms of a
presentation `Q` of a relative cell complex (`CellTerm P σ Q`), their values
(`CellTerm.HasValue`) and the reduced terms (`CellTerm.Reduced`), and the terms at an object `Y`
of `Θ` (`MorphismTerm P σ Y`) with their values (`MorphismTerm.HasValue`).

Headline results, restated here with one-line proofs; the blueprint's `\lean` tags for them
point at these names. Let `Θ` be a globular completion and `F : Θ → D` a relative cellular
morphism with a presentation `P`, whose generators `g` have arities `a_g` in `Θ`, numbers `d_g`
and fillers `φ_g : ι(D_{d_g + 1}) → F(a_g)`. For every object `Y` of `Θ`, every cell
`ι(D_k) → F(Y)` of `D` is exactly one of `F(y)`, for a unique `k`-cell `y` of `Y`, and
`w ∘ φ_g`, for a unique generator `g` with `d_g + 1 = k` and a unique morphism
`w : F(a_g) → F(Y)` (`normalFormMap_bijective`). The rank for the normal form of morphisms
(`exists_morphismRank`) is a function from these cells to the natural numbers that is `0`
exactly on the cells `F(y)` and is larger on a cell `w ∘ φ_g` than on its source, its target and
the composites `w ∘ F(c)` with the images of the cells `c` of `a_g` in `Θ`. For a presentation
`Q` of a relative cell complex `i : X → Y` of models of `D`, every cell of `Y` is exactly one
old cell `i(x)`, one attached cell of `Q`, or one generated cell `φ_g^* w` with
`w ∈ Y(F(a_g))` not in the image of `i` (`normalCellMap_bijective`). The ranked normal form of
cells (`exists_rank`) states this together with a rank on the cells of `Y`, a natural number,
that is `0` exactly on the old cells and is larger on an attached cell of positive dimension
than on its source and target, and on a generated cell `φ_g^* w` than on its source, its target
and the components of `w`. The two statements about morphisms concern globular extensions only
and are declared in the namespace `HomotopyHypothesis.Globular`, the two about cells in
`HomotopyHypothesis.Model`. That every relative cell complex of models of `D` is injective at
every object is `relCellComplex_injective_of_isCellular` (ComplexRestriction/Main.lean), for the
cellular extension `D`.

Terms (sections sec:normal-form-cell-terms and sec:normal-form-morphism-terms). With `F`, `P` and
`Q` as above, but `Θ` any globular extension unless it is said to be a completion, let `σ = (σ_g)_g`
be a family of globular sum structures `σ_g = (T_g, c^g)` on the arities `a_g`, with `m_g` the width
of the table `T_g`. A term of `Q` (def:cell-term) is an old leaf `⌜x⌝` for a cell `x` of `X`, an
attached leaf `⌜s⌝` for an index `s` of `Q`, or a node `g(t_0, …, t_{m_g})`, with one child for each
long vertex `L_j` of the zigzag of `T_g`. The relation "has the value" is the least one in which
`⌜x⌝` has the value `i(x)`, `⌜s⌝` the attached cell `cell_Q(s)` of `s`, and the node the value
`φ_g^* w` for every `w ∈ Y(F(a_g))` such that each `t_j` has the value `F(c^g_{L_j})^* w`. A term is
reduced (def:reduced-term) if it is a leaf, or a node whose children are reduced and not all old
leaves. Every term has at most one value (`CellTerm.value_unique`, thm:cell-terms, part (1)), and if
`Θ` is a globular completion, every cell of `Y` is the value of exactly one reduced term
(`IsCompletion.exists_unique_reduced_cellTerm`, part (2)). Over a completion, a reduced term whose
value is an old cell `i(x)` is an old leaf, and the element `w` of a reduced node is not in the
image of `i` (`IsCompletion.cellTerm_isOldLeaf`, `IsCompletion.cellTerm_node_not_old`,
lem:reduced-term-old). Every term has height at most `n` for some natural number `n`
(`CellTerm.exists_heightLE`, thm:cell-terms-height, part (1)); over a completion, a reduced term
with the value `y` has height at most `ρ(y)` for every function `ρ` from the cells of `Y` to the
natural numbers with `ρ(F(c^g_{L_j})^* w) < ρ(φ_g^* w)` whenever `w` is not in the image of `i`,
such as any rank with the properties of `exists_rank` (`IsCompletion.cellTerm_heightLE_of_hasValue`,
part (2)). Likewise, for an object `Y` of `Θ`, a term at `Y` (def:morphism-term) is a leaf `⌜y⌝` for
a cell `y` of `Θ` at `Y`, or a node `g(t_0, …, t_{m_g})`; the relation "has the value" is the least
one in which `⌜y⌝` has the value `F(y)` and the node the value `w ∘ φ_g` for every morphism
`w : F(a_g) → F(Y)` of `D` such that each `t_j` has the value `w ∘ F(c^g_{L_j})`. Every term at `Y`
has at most one value (`MorphismTerm.value_unique`, thm:morphism-terms, part (1)), and if `Θ` is a
globular completion, every cell of `D` at `F(Y)` is the value of exactly one term at `Y`
(`IsCompletion.exists_unique_morphismTerm`, part (2)). Every term at `Y` has height at most some
`n`, and a term with the value `u` has height at most `ρ(u)` for every function `ρ` from the cells
of `D` at `F(Y)` to the natural numbers with `ρ(w ∘ F(c^g_{L_j})) < ρ(w ∘ φ_g)`
(`MorphismTerm.exists_heightLE`, `MorphismTerm.heightLE_of_hasValue`, thm:morphism-terms-height),
with no completion assumed; over a completion, any rank with the properties of `exists_morphismRank`
is such a function. These results have only their working form and are cited here with no
restatement (rem:normal-form-names). Those that assume a completion are declared as
`HomotopyHypothesis.Globular.IsCompletion.…`; the terms of `Q` are in the namespace
`HomotopyHypothesis.Model` (NormalForm/CellTermsDefs.lean, NormalForm/CellTerms.lean,
NormalForm/CellTermsUnique.lean), the terms at an object in `HomotopyHypothesis.Globular`
(NormalForm/MorphismTerms.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open HomotopyHypothesis.Model

/-- The morphisms of a cellular extension over a completion (blueprint thm:cellular-morphisms).
Let `Θ` be a globular completion, `F : Θ → D` a relative cellular
morphism with a presentation `P`, whose generators `g` have arities `a_g` in `Θ`, numbers `d_g`
and fillers `φ_g : ι(D_{d_g + 1}) → F(a_g)`, and `Y` an object of `Θ`. Then every cell
`ι(D_k) → F(Y)` of `D` is exactly one of: `F(y)` for a unique `k`-cell `y` of `Y`; or
`w ∘ φ_g` for a unique generator `g` with `d_g + 1 = k` and a unique morphism
`w : F(a_g) → F(Y)` of `D`. That is, the map `normalFormMap P Y` is injective and surjective.
The proof is `IsCompletion.normalFormMap_bijective` (NormalForm/Morphisms.lean). -/
theorem normalFormMap_bijective {Θ D : GlobularExtension} (hΘ : IsCompletion Θ)
    {F : GlobularFunctor Θ D} (P : RelCellular F) (Y : Θ.cat.Obj) :
    Function.Injective (normalFormMap P Y) ∧ Function.Surjective (normalFormMap P Y) :=
  hΘ.normalFormMap_bijective P Y

/-- A rank for the normal form of morphisms (blueprint thm:cellular-morphisms-rank). Let `Θ` be a
globular completion, `F : Θ → D` a relative cellular morphism with a presentation `P`, whose
generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers `φ_g : ι(D_{d_g + 1}) → F(a_g)`,
and `Y` an object of `Θ`. Then there is a rank `ρ` on the cells of `D` at `F(Y)`, of all dimensions,
with values in the natural numbers, such that: a `k`-cell `u : ι(D_k) → F(Y)` has rank `0` if and
only if it is `F(y)` for a `k`-cell `y` of `Y`; and for every generator `g` and every morphism
`w : F(a_g) → F(Y)` of `D`, the source and the target of the cell `w ∘ φ_g`, and every composite
`w ∘ F(c)`, for `c` a `k`-cell of `Θ` at `a_g` and `F(c)` its image, have smaller rank than
`w ∘ φ_g`. With `normalFormMap_bijective`, by which every cell of `D` at `F(Y)` is exactly one
`F(y)` or one `w ∘ φ_g`, induction on these cells is strong induction on `ρ`. The proof is
`IsCompletion.exists_morphismRank` (NormalForm/MorphismRank.lean). -/
theorem exists_morphismRank {Θ D : GlobularExtension} (hΘ : IsCompletion Θ)
    {F : GlobularFunctor Θ D} (P : RelCellular F) (Y : Θ.cat.Obj) :
    ∃ ρ : (Σ k : Nat, D.Cell k (F.obj Y)) → Nat,
      (∀ (k : Nat) (u : D.Cell k (F.obj Y)), ρ ⟨k, u⟩ = 0 ↔ ∃ y : Θ.Cell k Y, F.cell y = u) ∧
      (∀ (g : P.tower.Gen) (w : D.cat.Hom (F.obj (P.genArity g)) (F.obj Y)),
        ρ ⟨P.genSystem.pairDim g, D.src (D.cat.comp w (P.genSystem.fill g))⟩
            < ρ ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩ ∧
          ρ ⟨P.genSystem.pairDim g, D.tgt (D.cat.comp w (P.genSystem.fill g))⟩
            < ρ ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩ ∧
          ∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
            ρ ⟨k, D.cat.comp w (F.cell c)⟩
              < ρ ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩) :=
  hΘ.exists_morphismRank P Y

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.Model

open HomotopyHypothesis.Globular

/-- The normal form of cells (blueprint thm:normal-form). Let `Θ` be a globular completion,
`F : Θ → D` a relative cellular morphism with a presentation `P`, whose generators `g` have arities
`a_g` in `Θ`, numbers `d_g` and fillers `φ_g`, and `Q` a presentation of a relative cell complex
`i : X → Y` of models of `D`. Then every `k`-cell of `Y` is exactly one of: `i(x)` for a unique
`k`-cell `x` of `X`; the cell attached by `Q` at a unique index; or the generated cell `φ_g^* w` for
a unique generator `g` with `d_g + 1 = k` and a unique element `w ∈ Y(F(a_g))` not in the image of
`i`. That is, the map `normalCellMap P Q` is injective and surjective. The proof is
`IsCompletion.normalCellMap_bijective` (NormalForm/Cells.lean). -/
theorem normalCellMap_bijective {Θ D : GlobularExtension} (hΘ : IsCompletion Θ)
    {F : GlobularFunctor Θ D} (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y}
    (Q : RelCellComplex i) :
    Function.Injective (normalCellMap P Q) ∧ Function.Surjective (normalCellMap P Q) :=
  hΘ.normalCellMap_bijective P Q

/-- The ranked normal form of cells (blueprint thm:normal-form-rank). Let `Θ` be a globular
completion, `F : Θ → D` a relative cellular morphism with a presentation `P`, whose generators `g`
have arities `a_g` in `Θ`, numbers `d_g` and fillers `φ_g`, and `Q` a presentation of a relative
cell complex `i : X → Y` of models of `D`. Then every `k`-cell of `Y` is exactly one of: `i(x)` for
a unique `k`-cell `x` of `X`; the cell attached by `Q` at a unique index; or the generated cell
`φ_g^* w` for a unique generator `g` with `d_g + 1 = k` and a unique element `w ∈ Y(F(a_g))` not in
the image of `i` (the map `normalCellMap P Q` is injective and surjective). And there is a rank `ρ`
on the cells of `Y`, of all dimensions, with values in the natural numbers, such that: a cell has
rank `0` if and only if it is `i(x)` for a cell `x` of `X`; the source and the target of an attached
cell of `Q` of positive dimension have smaller rank than the cell; and for every generator `g` and
every `w ∈ Y(F(a_g))` not in the image of `i`, every component `F(c)^* w` of `w`, for `c` a cell of
`Θ` at `a_g`, and the source and the target of the generated cell `φ_g^* w` have smaller rank than
`φ_g^* w`. The proof is `IsCompletion.exists_rank` (NormalForm/Rank.lean). -/
theorem exists_rank {Θ D : GlobularExtension} (hΘ : IsCompletion Θ) {F : GlobularFunctor Θ D}
    (P : RelCellular F) {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i) :
    (Function.Injective (normalCellMap P Q) ∧ Function.Surjective (normalCellMap P Q)) ∧
    ∃ ρ : (Σ k : Nat, Y.val.Cell k) → Nat,
      (∀ (k : Nat) (y : Y.val.Cell k), ρ ⟨k, y⟩ = 0 ↔ ∃ x : X.val.Cell k, i.app _ x = y) ∧
      (∀ (a : Q.Idx) (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
        ρ ⟨m, Y.val.src y⟩ < ρ ⟨m + 1, y⟩ ∧ ρ ⟨m, Y.val.tgt y⟩ < ρ ⟨m + 1, y⟩) ∧
      (∀ (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g))), (¬ ∃ x, i.app _ x = w) →
        (∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
          ρ ⟨k, Y.val.restrict (F.cell c) w⟩
            < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩) ∧
        ρ ⟨P.genSystem.pairDim g, Y.val.src (Y.val.restrict (P.genSystem.fill g) w)⟩
            < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ ∧
          ρ ⟨P.genSystem.pairDim g, Y.val.tgt (Y.val.restrict (P.genSystem.fill g) w)⟩
            < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩) :=
  hΘ.exists_rank P Q

end HomotopyHypothesis.Model
