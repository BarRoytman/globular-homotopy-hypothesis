import HomotopyHypothesis.PresentedComplexes.Representables
import HomotopyHypothesis.Models.Complex
import HomotopyHypothesis.FreeModels.Main
import HomotopyHypothesis.FreeModels.Depth
import HomotopyHypothesis.Supports.Closed

/-!
# Complexes over a globular extension, and the representable complex of a table

This file formalizes the first two subsections of the blueprint section "Complexes and pairs"
(`sec:presentedcomplexes-complexes`) of the chapter "Complexes over a presented extension". Let
`E` be a globular extension and `X` a model of `E`. A complex over `E` relative to `X` is a model
`Z` of `E` together with a morphism of models `i : X → Z` and a presentation `Q` of `i` as a
relative cell complex (`RelComplex`, `def:presented-complex` (1)). A complex over `E` is a complex
relative to the empty model (`CellComplex`, `def:presented-complex` (2)), and the model of a
complex is a cell complex (`CellComplex.isCellComplex`, `lem:presented-complex-cell-complex`). For a globular set `W`, every
`n`-cell of `W` has depth `n` relative to the empty sub-presheaf of `W` (`depth_emptySub`,
`lem:depth-empty`).

Let `T` be a table. There is a presentation of the morphism `∅ → D^T` as a relative cell complex
that attaches exactly the generating cells of `D^T`, one for each cell `e` of the globular set
`[T]`, at the step given by the depth of `e` relative to the empty sub-presheaf of `[T]`
(`exists_tableRepPres`, `thm:representable-complex`). The file fixes one such presentation `Q_T`,
the bijection `π_T` from its indices onto the cells of `[T]` of all dimensions, and the inverse
of `π_T` (`tableRepComplex`, `tableRepCell`, `tableRepIdx`, `def:representable-complex`). An index
`a` with `π_T(a) = (n, e)` has the attached cell `(n, (𝖼^E_T)_♯(e))` and the step `n`
(`tableRepCell_spec`, `lem:representable-complex-cells`). The three parts of
`cor:representable-complex-index` are `tableRepCell_idx`, `tableRepIdx_cell` and
`cellOf_tableRepIdx`. The declarations used in the rest of the chapter are `RelComplex`,
`CellComplex`, `tableRepComplex`, `tableRepCell`, `tableRepIdx` and the four properties of the last
two.

The formalization departs from the blueprint in three places. First, a complex over `E` is a
term of `RelComplex E ∅`, so the morphism `∅ → Z` is a field of a complex (`base`) although there
is exactly one such morphism (`eq_emptyHom`); a presentation is a presentation of a given morphism
(`rem:presented-complex`). `CellComplex E` is an abbreviation of `RelComplex E ∅`, so a complex is
also a complex relative to the empty model, with no conversion. The morphism `emptyHom Y` from the empty model to a model `Y`, and its
uniqueness, are the content of `rem:empty-model-initial`; they have no blueprint node. Second, the
family attached by the presentation of `exists_tableRepPres` is indexed by the cells of `[T]`
outside the empty sub-presheaf, as in `thm:free-on-relative-complex`, rather than by all cells of
`[T]` (`rem:representable-complex`); `tableRepCell` forgets the condition. Third, the inverse
`π_T^{-1}` is defined by choosing, for each cell of `[T]`, an index with that image under `π_T`.
So `π_T(π_T^{-1}(n, e)) = (n, e)` holds by the choice, and `π_T^{-1}(π_T(a)) = a` follows from it
and the injectivity of `π_T`, as in the proof of `cor:representable-complex-index`.

## Background

A presentation `Q` of a morphism of models `i : X → X'` as a relative cell complex
(`RelCellComplex i`, in `Models/Complex.lean`, `def:rel-cell-complex`) is a chain of models
indexed by the natural numbers, starting at `X`, whose steps attach families of cells, together
with a colimit cocone at `X'` whose leg at stage `0` is `i`. Its indices (`Q.Idx`,
`def:presentation-index`) are the pairs `(n, a)` of a step `n` and an element `a` of the index
set of the cells attached at step `n`, and `cell_Q(n, a)` (`Q.cellOf`) is the image in `X'` of
the cell attached at step `n` with index `a`, together with its dimension. The presentation attaches exactly a family of cells `(y_s)` indexed by a set `S`,
with stage clauses `R_s` (`Q.AttachesExactly`, `def:attaches-exactly`), if there is a bijection
`e` from the indices of `Q` onto `S` such that `y_{e(a)} = cell_Q(a)` and `R_{e(a)}(n)` hold for
every index `a = (n, a')`. A model `X` is a cell complex (`IsCellComplex`, `def:cell-complex`) if
some morphism of models from the empty model (`emptyModel`, `def:empty-model`) to `X` is a
relative cell complex.

Let `W` be a globular set and `A` a sub-presheaf of `W`. The depth `dp_A(w)` of an `n`-cell `w`
of `W` relative to `A` (`depth W A n w`, in `FreeModels/Depth.lean`, `def:depth`) is defined by
recursion on `n`: it is `0` for `n = 0`, and for `n = m + 1` it is the larger of the
contributions of the source and the target of `w`, where the contribution of an `m`-cell `v` is
`0` if `v` lies in `A` and `dp_A(v) + 1` otherwise (`depthContribution`). The sub-presheaf
`emptySub W` (in `FreeModels/Free.lean`) has no element.

The representable `D^T` of a table `T` (`tableRep E T`, in
`PresentedComplexes/Representables.lean`, `def:table-representable`) is the representable model
on the vertex of the chosen globular sum `𝖼^E_T` of `T` in `E`. Its generating cells
(`tableGen E T`) are the images `(𝖼^E_T)_♯(e)` of the cells `e` of `[T]` (`T.cellSet`) under the
map of globular sets `(𝖼^E_T)_♯ : [T] → D^T` of `def:table-cell-hom`. Cells of all dimensions
are dependent pairs: `Σ n : Nat, T.Cells n` is the set `Cell([T])` of the pairs `(n, e)` of a
natural number `n` and a cell `e ∈ [T]_n`, and `Σ k : Nat, Y.val.Cell k` is the same set for a
model `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Complexes -/

/-- **The morphism from the empty model** (`def:empty-model-hom`). For a model `Y` of `E`, the
morphism of models from the empty model to `Y`, whose components are the maps out of the empty
set. -/
def emptyHom (Y : Mod E) : (modelCat E).Hom (emptyModel E) Y where
  app _ x := Empty.elim x
  naturality _ x := Empty.elim x

/-- Uniqueness of the morphism from the empty model (`rem:empty-model-initial`). For a model `Y`
of `E`, every morphism of models `g` from the empty model to `Y` is `emptyHom Y`. -/
theorem eq_emptyHom {Y : Mod E} (g : (modelCat E).Hom (emptyModel E) Y) : g = emptyHom Y :=
  PresheafHom.ext (fun _ x => Empty.elim x)

variable (E) in
/-- **Complex relative to a model** (`def:presented-complex` (1)). Let `E` be a globular extension
and `X` a model of `E`. A complex over `E` relative to `X` is a triple `(Z, i, Q)` of a model `Z` of
`E`, a morphism of models `i : X → Z` and a presentation `Q` of `i` as a relative cell complex.
The indices of the complex are the indices of `Q` (`pres.Idx`), and the attached cell of an index
`a` is the cell `z_a` of `Z` with `cell_Q(a) = (k, z_a)` for its dimension `k` (`pres.cellOf a`).
-/
structure RelComplex (X : Mod E) : Type 1 where
  /-- The model `Z`. -/
  model : Mod E
  /-- The morphism `i : X → Z`, the base map of the complex. -/
  base : (modelCat E).Hom X model
  /-- The presentation `Q` of `i` as a relative cell complex. -/
  pres : RelCellComplex base

variable (E) in
/-- **Complex over a globular extension** (`def:presented-complex` (2)). A complex over `E` is a
complex over `E` relative to the empty model: a model `Z` of `E` with a presentation of the
morphism of models `∅ → Z` as a relative cell complex. The base map is `emptyHom Z` by
`eq_emptyHom`. -/
abbrev CellComplex : Type 1 := RelComplex E (emptyModel E)

/-- **The model of a complex is a cell complex** (`lem:presented-complex-cell-complex`). Let `E`
be a globular extension and `(Z, i, Q)` a complex over `E`. Then the model `Z` is a cell complex:
the presentation `Q` shows that `i` is a relative cell complex. -/
theorem CellComplex.isCellComplex (Z : CellComplex E) : IsCellComplex Z.model :=
  ⟨Z.base, ⟨Z.pres⟩⟩

/-! ### Depth relative to the empty sub-presheaf -/

/-- **Depth relative to the empty sub-presheaf is the dimension** (`lem:depth-empty`). Let `W` be
a globular set and `∅_W` the sub-presheaf of `W` with no element. Then `dp_{∅_W}(w) = n` for every
natural number `n` and every `n`-cell `w` of `W`. The proof is by induction on `n`. -/
theorem depth_emptySub (W : Presheaf Globe.category) :
    ∀ (n : Nat) (w : W.obj n), depth W (emptySub W) n w = n
  | 0, _ => rfl
  | n + 1, w => by
    -- The source and the target of `w` lie outside `∅_W`, so each contributes its depth plus
    -- one, which is `n + 1` by the induction hypothesis; the depth of `w` is the larger of the two.
    have hσ : depthContribution W (emptySub W) (depth W (emptySub W) n)
        (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w) = n + 1 :=
      Eq.trans (ite_eq_right (fun h => h))
        (congrArg (fun k => k + 1) (depth_emptySub W n _))
    have hτ : depthContribution W (emptySub W) (depth W (emptySub W) n)
        (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w) = n + 1 :=
      Eq.trans (ite_eq_right (fun h => h))
        (congrArg (fun k => k + 1) (depth_emptySub W n _))
    show Nat.max
        (depthContribution W (emptySub W) (depth W (emptySub W) n)
          (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w))
        (depthContribution W (emptySub W) (depth W (emptySub W) n)
          (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w)) = n + 1
    rw [hσ, hτ]
    exact Nat.max_self (n + 1)

/-! ### The representable complex of a table -/

variable (E) in
/-- **The representable of a table is a complex** (`thm:representable-complex`). Let `E` be a
globular extension, `T` a table, and `∅_{[T]}` the sub-presheaf of `[T]` with no element. There
is a presentation `Q` of the morphism of models `∅ → D^T` from the empty model as a relative cell
complex that attaches exactly the generating cells `(n, (𝖼^E_T)_♯(e))`, one for each cell
`(n, e)` of `[T]`, with the stage clause of `(n, e)` holding at `k` if and only if
`dp_{∅_{[T]}}(e) = k`. The family is indexed by the cells of `[T]` outside `∅_{[T]}`, which are
all the cells of `[T]` (`rem:representable-complex`). The proof is `thm:free-on-relative-complex`
for the sub-presheaf `∅_{[T]}`, the empty model, free on it with the empty map
(`isFreeOn_emptySub`), and `D^T`, free on `[T]` through its generating cells
(`isFreeOn_tableRep`). -/
theorem exists_tableRepPres (T : Table) :
    ∃ P : RelCellComplex (emptyHom (tableRep E T)),
      P.AttachesExactly
        (fun c : Σ n : Nat, {w : T.Cells n // ¬ (emptySub T.cellSet).mem n w} =>
          ⟨c.1, (tableGen E T).app c.1 c.2.val⟩)
        (fun c k => depth T.cellSet (emptySub T.cellSet) c.1 c.2.val = k) :=
  exists_standard_presentation (emptySub T.cellSet) (isFreeOn_emptySub E T.cellSet)
    (isFreeOn_tableRep E T) (emptyHom _) (PresheafHom.ext (fun _ x => False.elim x.property))

variable (E) in
/-- **The representable complex of a table** (`def:representable-complex`). For a globular
extension `E` and a table `T`, the complex `(D^T, i, Q_T)` over `E`, where `i : ∅ → D^T` is the
morphism from the empty model and `Q_T` is a presentation of `i`, chosen once, among those given
by `thm:representable-complex` (`exists_tableRepPres`). -/
noncomputable def tableRepComplex (T : Table) : CellComplex E where
  model := tableRep E T
  base := emptyHom (tableRep E T)
  pres := Classical.choose (exists_tableRepPres E T)

/-- The model of the representable complex of `T` is `D^T`; an unfolding equation, for
rewriting. -/
theorem tableRepComplex_model (T : Table) : (tableRepComplex E T).model = tableRep E T := rfl

variable (E) in
/-- **The cell of `[T]` of an index** (`def:representable-complex`). The map
`π_T : A_{Q_T} → Cell([T])` from the indices of the representable complex of `T` to the cells of
`[T]` of all dimensions. It is the bijection that witnesses that `Q_T` attaches exactly the
generating cells (`def:attaches-exactly`), followed by forgetting that a cell lies outside the
empty sub-presheaf of `[T]`. -/
noncomputable def tableRepCell (T : Table) (a : (tableRepComplex E T).pres.Idx) :
    Σ n : Nat, T.Cells n :=
  ⟨(Classical.choose (Classical.choose_spec (exists_tableRepPres E T)) a).1,
    (Classical.choose (Classical.choose_spec (exists_tableRepPres E T)) a).2.val⟩

variable (E) in
/-- **The attached cells of the representable complex** (`lem:representable-complex-cells`). Let
`E` be a globular extension and `T` a table. The map `π_T` is a bijection from the indices of the
representable complex of `T` onto `Cell([T])`, and every index `a` with `π_T(a) = (n, e)`
satisfies `cell_{Q_T}(a) = (n, (𝖼^E_T)_♯(e))` and `step(a) = n`. -/
theorem tableRepCell_spec (T : Table) :
    Function.Injective (tableRepCell E T) ∧ Function.Surjective (tableRepCell E T) ∧
      ∀ a, (tableRepComplex E T).pres.cellOf a
          = ⟨(tableRepCell E T a).1, (tableGen E T).app _ (tableRepCell E T a).2⟩ ∧
        (tableRepComplex E T).pres.step a = (tableRepCell E T a).1 := by
  -- Forgetting that a cell lies outside the empty sub-presheaf is injective.
  have hS : ∀ c c' : Σ n : Nat, {w : T.Cells n // ¬ (emptySub T.cellSet).mem n w},
      (⟨c.1, c.2.val⟩ : Σ n : Nat, T.Cells n) = ⟨c'.1, c'.2.val⟩ → c = c' := by
    intro c c' h
    cases c with
    | mk n w =>
      cases c' with
      | mk n' w' =>
        have h1 := Sigma.mk.inj h
        cases h1 with
        | intro hn hw =>
          subst hn
          exact congrArg (Sigma.mk n) (Subtype.ext (eq_of_heq hw))
  have hP := Classical.choose_spec (exists_tableRepPres E T)
  have he := Classical.choose_spec hP
  -- The stage clause gives `step(a) = dp_{∅_{[T]}}(e)`, which is `n` by `lem:depth-empty`.
  refine ⟨fun a b hab => he.1 (hS _ _ hab), fun x => ?_, fun a =>
    ⟨(he.2.2 a).1.symm, Eq.trans (he.2.2 a).2.symm (depth_emptySub T.cellSet _ _)⟩⟩
  -- Surjectivity: every cell of `[T]` lies outside the empty sub-presheaf.
  refine Exists.elim (he.2.1 ⟨x.1, ⟨x.2, fun h => h⟩⟩) (fun a ha => ⟨a, ?_⟩)
  show (⟨(Classical.choose hP a).1, (Classical.choose hP a).2.val⟩ : Σ n : Nat, T.Cells n) = x
  rw [ha]

variable (E) in
/-- **The index of a cell of `[T]`** (`def:representable-complex`). The inverse
`π_T^{-1} : Cell([T]) → A_{Q_T}` of `π_T`. It sends a cell `(n, e)` of `[T]` to an index whose
image under `π_T` is `(n, e)`, chosen by the surjectivity of `π_T`
(`lem:representable-complex-cells`). -/
noncomputable def tableRepIdx (T : Table) (x : Σ n : Nat, T.Cells n) :
    (tableRepComplex E T).pres.Idx :=
  Classical.choose ((tableRepCell_spec E T).2.1 x)

/-- **The index of a cell of `[T]`**, part (1) (`cor:representable-complex-index`). Let `E` be a
globular extension and `T` a table. For every cell `x = (n, e)` of `[T]`,
`π_T(π_T^{-1}(x)) = x`. It holds by the choice of `π_T^{-1}(x)`. -/
theorem tableRepCell_idx (T : Table) (x : Σ n : Nat, T.Cells n) :
    tableRepCell E T (tableRepIdx E T x) = x :=
  Classical.choose_spec ((tableRepCell_spec E T).2.1 x)

/-- **The index of a cell of `[T]`**, part (2) (`cor:representable-complex-index`). Let `E` be a
globular extension and `T` a table. For every index `a` of the representable complex of `T`,
`π_T^{-1}(π_T(a)) = a`. It follows from part (1) and the injectivity of `π_T`. -/
theorem tableRepIdx_cell (T : Table) (a : (tableRepComplex E T).pres.Idx) :
    tableRepIdx E T (tableRepCell E T a) = a :=
  (tableRepCell_spec E T).1 (tableRepCell_idx T (tableRepCell E T a))

/-- **The index of a cell of `[T]`**, part (3) (`cor:representable-complex-index`). Let `E` be a
globular extension and `T` a table. For every natural number `n` and every `e ∈ [T]_n`,
`cell_{Q_T}(π_T^{-1}(n, e)) = (n, (𝖼^E_T)_♯(e))`: the attached cell of the index of `e` is the
generating cell of `e`. -/
theorem cellOf_tableRepIdx (T : Table) {n : Nat} (e : T.Cells n) :
    (tableRepComplex E T).pres.cellOf (tableRepIdx E T ⟨n, e⟩) = ⟨n, (tableGen E T).app n e⟩ := by
  refine Eq.trans ((tableRepCell_spec E T).2.2 (tableRepIdx E T ⟨n, e⟩)).1 ?_
  rw [tableRepCell_idx T ⟨n, e⟩]

end HomotopyHypothesis.Model
