import HomotopyHypothesis.Globular.TableFamilies
import HomotopyHypothesis.FreeModels.Free
import HomotopyHypothesis.Globular.Comparison
import HomotopyHypothesis.Coherator.PairSum

/-!
# Representables of tables and the morphisms of models named by families

This file formalizes the first two subsections of the section "Representables of tables" of the
chapter "Complexes over a presented extension" (blueprint `sec:presentedcomplexes-representables`).
Let `E` be a globular extension and `T` a table of width `k`. The first subsection defines the
representable `D^T_E = y(|T|_E)` of `T` over `E`, with its generating cells and its main disks
(`def:table-representable`), and proves that it is free on the globular set `[T]`
(`lem:table-representable-free`). The second describes the morphisms of models out of the
representable model `y(Z)` on the vertex `Z` of a globular sum `c` of `T`: a family `y` over `T` in
a model `Y` names a morphism of models `⟨y⟩_c : y(Z) → Y` (`def:family-morphism`), and
`u ↦ (u(c_{L_0}), …, u(c_{L_k}))` is a bijection from the morphisms of models `y(Z) → Y` to the
families over `T` in `Y`, with inverse `y ↦ ⟨y⟩_c` (`thm:table-representable-families` and
`lem:family-morphism-values`). The file also proves `lem:table-cell-leg`,
`lem:table-representable-point`, `lem:family-morphism-comp` and `lem:family-morphism-point`. The
third subsection, the comparison of two globular sums of one table, is in
PresentedComplexes/SumCompare.lean.

The results on named morphisms are stated for an arbitrary globular sum `c`; the representable
`D^T_E` is the case of the chosen cocone `𝖼^E_T`, and the file treats it after them. The main
declarations are `familyMap` (the morphism `⟨y⟩_c`), the three parts `isFamily_legs`,
`familyMap_leg` and `hom_ext_legs` of `thm:table-representable-families`, and `tableRep`,
`tableGen`, `tableDisk` and `isFreeOn_tableRep` for the representable of a table.

The formal proofs follow the blueprint proofs. Two points are particular to the formalization. The
morphism `⟨y⟩_c` is obtained from the freeness of `y(Z)` by a choice (`IsFreeOn.lift`), as
`rem:family-morphism` records; `hom_ext_legs` shows that the choice does not matter. Both equations
of `lem:table-representable-point` hold by definition: the chosen cocone of a point table is the
cocone of width zero on the nose, and the binary globular sum is defined as the vertex of the
chosen cocone of the binary table.

## Background

Throughout, `T` is a table of width `k` with long labels `a_i = T(L_i)`. A position `i ≤ k` is an
element of `Fin (T.width + 1)`, and `Sum.inl i` is the long vertex `L_i` of the zigzag graph of
`T`. The `n`-cells of `[T]` form the set `T.Cells n`, and the main disk `m_i = [L_i, id_{a_i}]`
of `[T]` at a position `i` is `T.disk i` (Globular/TableDisks.lean, `def:table-main-disk`). The notions
below appear in the statements of this file.

Cocones and globular sums. A cocone `c` under the diagram `ι ∘ Δ_T` of `T` in `E` is an element of
`Cocone (Functor.comp E.incl T.functor)` (`def:cocone`, `def:table-diagram`); its vertex `c.pt` is
an object `Z` of `E`, and its leg at a vertex `X` is the morphism `c.leg X = c_X : ι(D_{T(X)}) → Z`.
In this chapter a globular sum of `T` in `E` is a colimit cocone, and the hypothesis
`hc : IsColimit c` says that `c` is one (`def:colimit`). The chosen cocone `𝖼^E_T` of `T` in `E`
(`chosenCocone E T`, in Globular/Comparison.lean, `def:chosen-cocone`) is a colimit cocone
(`chosenCocone_isColimit`, `lem:chosen-cocone-colimit`); its vertex is written `|T|_E`.

Models. For an object `Z` of `E`, the representable model `y(Z)` (`yonedaModel E Z`, in
Models/Model.lean, `def:representable-model`) has as `n`-cells the morphisms `ι(D_n) → Z` of `E`,
and restriction along a morphism of globes `f` is composition with `ι(f)`. In particular each leg
`c_{L_i}` of a cocone `c` with vertex `Z` is an `a_i`-cell of `y(Z)`. The `n`-globe model `D^n` is
`y(ι(D_n))` (`globeModel E n`, `def:globe-model`). For a model `Y`, the type `Y.val.Cell n` is the
set of `n`-cells of `Y`, and `globCells Y.val` is its underlying globular set `ι^*Y` (in
FreeModels/FreeDefs.lean, `def:underlying-globular-set`). A morphism of models `u : Y → Y'` is an
element of `(modelCat E).Hom Y Y'`, the expression `u.app _ x` is the value `u(x)` at a cell `x`,
`(modelCat E).comp g u` is the composite `g ∘ u`, and `PresheafHom.restrictAlong E.incl u` is the
morphism of globular sets `ι^*u : ι^*Y → ι^*Y'`.

Cells named by a cocone. For a cocone `c` with vertex `Z` and a cell `e = [X, f]` of `[T]`, the
cell `tableCell c e` of `y(Z)` is `c_♯(e) = c_X ∘ ι(f)` (in Globular/TableCell.lean,
`def:table-cell-map`), and `tableCellHom c : [T] → ι^*y(Z)` is the morphism of globular sets with
these components (in FreeModels/Free.lean, `def:table-cell-hom`).

Freeness. A model `F` is free on a globular set `W` through a morphism of globular sets
`η : W → ι^*F` (`IsFreeOn W F η`, in FreeModels/FreeDefs.lean, `def:free-on`) if for every model
`Y` and every morphism of globular sets `φ : W → ι^*Y` there is exactly one morphism of models
`g : F → Y` with `ι^*g ∘ η = φ`; `IsFreeOn.lift` chooses it. By `isFreeOn_yonedaModel`
(`thm:representable-free`), the representable model `y(Z)` on the vertex `Z` of a globular sum `c`
of `T` is free on `[T]` through `c_♯`.

Families. A family over `T` in a globular set `W` (`T.IsFamily W x`, in Globular/TableFamilies.lean,
`def:table-family`) is a tuple `x = (x_0, …, x_k)` of cells `x_i ∈ W_{a_i}` with
`σ_{b_j,a_j}^* x_j = τ_{b_j,a_{j+1}}^* x_{j+1}` for every `j < k`, where `b_j = T(S_j)` is the
`j`-th short label. A family over `T` in a model `Y` is a family over `T` in `ι^*Y`. A family `x`
names the morphism of globular sets `⌈x⌉ : [T] → W` (`T.familyHom W x hx`,
`def:table-family-map`), determined by `⌈x⌉(m_i) = x_i` for every position `i`.

Point and binary tables. The point table `⟨n⟩` (`Table.point n`, `def:point-table`) has width `0`
and the single label `n`. For natural numbers `p`, `j`, `q` with `j < p` and `j < q`, the binary
table `T^{p,q}_j` (`Table.pair p j q hp hq`, `def:pair-table`) has width `1`, long labels `p` and
`q` and short label `j`, and the binary globular sum `D_p ⨿_j D_q` (`pairSum E p j q hp hq`, in
Coherator/PairSum.lean, `def:pair-sum`) is the vertex of its chosen cocone.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Generating cells of a globular sum -/

/-- **The generating cell of a main disk is a leg** (blueprint `lem:table-cell-leg`). Let `E` be a
globular extension, `T` a table of width `k` and `c` a cocone under `ι ∘ Δ_T`. Then
`c_♯(m_i) = c_{L_i}` for every position `i ≤ k`. -/
theorem tableCell_leg {T : Table} (c : Cocone (Functor.comp E.incl T.functor))
    (i : Fin (T.width + 1)) : tableCell c (T.disk i) = c.leg (Sum.inl i) :=
  Eq.trans (congrArg (fun t => E.cat.comp (c.leg (Sum.inl i)) t)
    (E.incl.map_id (T.label (Sum.inl i)))) (E.cat.comp_id _)

/-! ### Families and morphisms out of a representable -/

/-- **Morphisms out of the representable on the vertex of a cocone are families**, part (a) (blueprint
`thm:table-representable-families`). Let `E` be a globular extension, `T` a table of width `k`,
`c` a cocone under `ι ∘ Δ_T` with vertex `Z`, `Y` a model of `E` and `u : y(Z) → Y` a morphism of
models. Then the tuple `(u(c_{L_0}), …, u(c_{L_k}))` is a family over `T` in `Y`. The cocone need
not be a colimit. -/
theorem isFamily_legs {T : Table} {c : Cocone (Functor.comp E.incl T.functor)} (Y : Mod E)
    (u : (modelCat E).Hom (yonedaModel E c.pt) Y) :
    T.IsFamily (globCells Y.val) (fun i => u.app _ (c.leg (Sum.inl i))) := by
  intro j
  -- The legs at `L_j` and `L_{j+1}` satisfy the gluing equation in `y(Z)` (lem:cocone-glue), and
  -- `u` commutes with restriction.
  have hglue := cocone_glue E.incl T c j
  refine Eq.trans (u.naturality _ (c.leg (Sum.inl j.castSucc))).symm ?_
  refine Eq.trans ?_ (u.naturality _ (c.leg (Sum.inl j.succ)))
  exact congrArg (u.app _) hglue

/-- **Morphisms out of the representable on the vertex of a cocone are families**, part (c) (blueprint
`thm:table-representable-families`). Let `E` be a globular extension, `T` a table of width `k`,
`c` a globular sum of `T` in `E` with vertex `Z`, `Y` a model of `E`, and `u, u' : y(Z) → Y`
morphisms of models with `u(c_{L_i}) = u'(c_{L_i})` for every position `i ≤ k`. Then `u = u'`. -/
theorem hom_ext_legs {T : Table} {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c)
    {Y : Mod E} (u u' : (modelCat E).Hom (yonedaModel E c.pt) Y)
    (h : ∀ i : Fin (T.width + 1), u.app _ (c.leg (Sum.inl i)) = u'.app _ (c.leg (Sum.inl i))) :
    u = u' := by
  -- By freeness of `y(Z)` on `[T]` it suffices that `ι^*u ∘ c_♯` and `ι^*u' ∘ c_♯` agree, and by
  -- lem:table-family-hom (b) it suffices that they agree at the main disks `m_i`.
  refine (isFreeOn_yonedaModel hc).hom_ext u u' (T.hom_ext_disk _ _ (fun i => ?_))
  show u.app _ (tableCell c (T.disk i)) = u'.app _ (tableCell c (T.disk i))
  rw [tableCell_leg c i]
  exact h i

/-- **The morphism of models named by a family** (blueprint `def:family-morphism`). Let `E` be a
globular extension, `T` a table of width `k`, `c` a globular sum of `T` in `E` with vertex `Z`, `Y`
a model of `E` and `y = (y_0, …, y_k)` a family over `T` in `Y`. The morphism of models named by `y`
through `c` is the morphism `⟨y⟩_c : y(Z) → Y` that the freeness of `y(Z)` on `[T]` through `c_♯`
assigns to the morphism of globular sets `⌈y⌉ : [T] → ι^*Y`. The tuple `y` is a function on
positions whose value at `i` is an `a_i`-cell of `Y`, and `hy` is the proof that it is a
family. -/
noncomputable def familyMap {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (Y : Mod E) (y : (i : Fin (T.width + 1)) → Y.val.Cell (T.label (Sum.inl i)))
    (hy : T.IsFamily (globCells Y.val) y) : (modelCat E).Hom (yonedaModel E c.pt) Y :=
  (isFreeOn_yonedaModel hc).lift Y (T.familyHom (globCells Y.val) y hy)

/-- **The values of a named morphism**, part (a) (blueprint `lem:family-morphism-values`). Let `E`
be a globular extension, `T` a table, `c` a globular sum of `T` in `E`, `Y` a model of `E` and `y`
a family over `T` in `Y`. Then `⟨y⟩_c(c_♯(e)) = ⌈y⌉(e)` for every `n ≥ 0` and every
`e ∈ [T]_n`. -/
theorem familyMap_tableCell {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (Y : Mod E) (y : (i : Fin (T.width + 1)) → Y.val.Cell (T.label (Sum.inl i)))
    (hy : T.IsFamily (globCells Y.val) y) {n : Nat} (e : T.Cells n) :
    (familyMap hc Y y hy).app _ (tableCell c e) = (T.familyHom (globCells Y.val) y hy).app n e :=
  PresheafHom.congr_app ((isFreeOn_yonedaModel hc).lift_spec Y _) n e

/-- **Morphisms out of the representable on the vertex of a cocone are families**, part (b) (blueprint
`thm:table-representable-families`). Let `E` be a globular extension, `T` a table of width `k`,
`c` a globular sum of `T` in `E`, `Y` a model of `E` and `y` a family over `T` in `Y`. Then
`⟨y⟩_c(c_{L_i}) = y_i` for every position `i ≤ k`. -/
theorem familyMap_leg {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (Y : Mod E) (y : (i : Fin (T.width + 1)) → Y.val.Cell (T.label (Sum.inl i)))
    (hy : T.IsFamily (globCells Y.val) y) (i : Fin (T.width + 1)) :
    (familyMap hc Y y hy).app _ (c.leg (Sum.inl i)) = y i := by
  rw [← tableCell_leg c i]
  exact Eq.trans (familyMap_tableCell hc Y y hy (T.disk i)) (T.familyHom_disk (globCells Y.val) y hy i)

/-- **The values of a named morphism**, part (b) (blueprint `lem:family-morphism-values`). Let `E`
be a globular extension, `T` a table of width `k`, `c` a globular sum of `T` in `E` with vertex
`Z`, `Y` a model of `E` and `u : y(Z) → Y` a morphism of models. Then
`u = ⟨(u(c_{L_0}), …, u(c_{L_k}))⟩_c`; the tuple is a family by `isFamily_legs`. -/
theorem eq_familyMap {T : Table} {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c)
    {Y : Mod E} (u : (modelCat E).Hom (yonedaModel E c.pt) Y) :
    u = familyMap hc Y (fun i => u.app _ (c.leg (Sum.inl i))) (isFamily_legs Y u) :=
  hom_ext_legs hc _ _ (fun i => (familyMap_leg hc Y _ (isFamily_legs Y u) i).symm)

/-- **Composing a named morphism** (blueprint `lem:family-morphism-comp`). Let `E` be a globular
extension, `T` a table of width `k`, `c` a globular sum of `T` in `E`, `Y` and `Y'` models of `E`,
`g : Y → Y'` a morphism of models and `y` a family over `T` in `Y`. Then the tuple
`g(y) = (g(y_0), …, g(y_k))` is a family over `T` in `Y'`, and `g ∘ ⟨y⟩_c = ⟨g(y)⟩_c`. The proof
that `g(y)` is a family is the argument `T.isFamily_map (PresheafHom.restrictAlong E.incl g) hy`,
part (a) of `lem:table-family-natural` for `ι^*g`. -/
theorem comp_familyMap {T : Table} {c : Cocone (Functor.comp E.incl T.functor)} (hc : IsColimit c)
    {Y Y' : Mod E} (g : (modelCat E).Hom Y Y')
    (y : (i : Fin (T.width + 1)) → Y.val.Cell (T.label (Sum.inl i)))
    (hy : T.IsFamily (globCells Y.val) y) :
    (modelCat E).comp g (familyMap hc Y y hy)
      = familyMap hc Y' (fun i => g.app _ (y i))
          (T.isFamily_map (PresheafHom.restrictAlong E.incl g) hy) :=
  hom_ext_legs hc _ _ (fun i => Eq.trans (congrArg (g.app _) (familyMap_leg hc Y y hy i))
    (familyMap_leg hc Y' (fun i' => g.app _ (y i'))
      (T.isFamily_map (PresheafHom.restrictAlong E.incl g) hy) i).symm)

/-! ### The representable of a table -/

variable (E) in
/-- **The representable of a table** (blueprint `def:table-representable`). For a globular
extension `E` and a table `T`, the representable of `T` over `E` is the representable model
`D^T_E = y(|T|_E)` on the vertex of the chosen cocone `𝖼^E_T`. -/
noncomputable def tableRep (T : Table) : Mod E :=
  yonedaModel E (chosenCocone E T).pt

/-- Unfolding equation of `tableRep`, for rewriting. -/
theorem tableRep_def (T : Table) : tableRep E T = yonedaModel E (chosenCocone E T).pt := rfl

variable (E) in
/-- **The generating cells of the representable of a table** (blueprint
`def:table-representable`). For a globular extension `E` and a table `T`, the morphism of globular
sets `c_♯ : [T] → ι^*D^T_E` of the chosen cocone `c = 𝖼^E_T`; its values are the generating cells
of `D^T_E`. -/
noncomputable def tableGen (T : Table) : PresheafHom T.cellSet (globCells (tableRep E T).val) :=
  tableCellHom (chosenCocone E T)

/-- Unfolding equation of `tableGen`, for rewriting: its value at a cell `e` of `[T]` is
`c_♯(e)` for the chosen cocone `c`. -/
theorem tableGen_app (T : Table) {n : Nat} (e : T.Cells n) :
    (tableGen E T).app n e = tableCell (chosenCocone E T) e := rfl

variable (E) in
/-- **The main disks of the representable of a table** (blueprint `def:table-representable`). For
a globular extension `E`, a table `T` of width `k` and a position `i ≤ k`, the main disk of
`D^T_E` at `i` is the `a_i`-cell `c_{L_i} : ι(D_{a_i}) → |T|_E`, the leg of the chosen cocone
`c = 𝖼^E_T` at the long vertex `L_i`. -/
noncomputable def tableDisk (T : Table) (i : Fin (T.width + 1)) :
    (tableRep E T).val.Cell (T.label (Sum.inl i)) :=
  (chosenCocone E T).leg (Sum.inl i)

/-- Unfolding equation of `tableDisk`, for rewriting. -/
theorem tableDisk_def (T : Table) (i : Fin (T.width + 1)) :
    tableDisk E T i = (chosenCocone E T).leg (Sum.inl i) := rfl

/-- **The generating cell of a main disk is a leg**, second sentence (blueprint
`lem:table-cell-leg`). For a globular extension `E`, a table `T` of width `k` and a position
`i ≤ k`, the generating cell `c_♯(m_i)` of the main disk `m_i` of `[T]`, for the chosen cocone
`c = 𝖼^E_T`, is the main disk of `D^T_E` at `i`. -/
theorem tableGen_disk (T : Table) (i : Fin (T.width + 1)) :
    (tableGen E T).app _ (T.disk i) = tableDisk E T i :=
  tableCell_leg (chosenCocone E T) i

variable (E) in
/-- **The representable of a table is free on its globular set** (blueprint
`lem:table-representable-free`). For a globular extension `E` and a table `T`, the representable
`D^T_E` is free on `[T]` through `c_♯ : [T] → ι^*D^T_E` for the chosen cocone `c = 𝖼^E_T`. -/
theorem isFreeOn_tableRep (T : Table) : IsFreeOn T.cellSet (tableRep E T) (tableGen E T) :=
  isFreeOn_yonedaModel (chosenCocone_isColimit E T)

variable (E) in
/-- **Representables of point tables**, part (a) (blueprint `lem:table-representable-point`). For
a globular extension `E` and `n ≥ 0`, the representable of the point table `⟨n⟩` is the `n`-globe
model: `D^{⟨n⟩}_E = D^n`. The equation holds by definition, since the chosen cocone of `⟨n⟩` has
vertex `ι(D_n)` on the nose. -/
theorem tableRep_point (n : Nat) : tableRep E (Table.point n) = globeModel E n := rfl

variable (E) in
/-- **Representables of binary tables**, part (b) (blueprint `lem:table-representable-point`). For
a globular extension `E` and natural numbers `p`, `j`, `q` with `j < p` and `j < q`, the
representable of the binary table `T^{p,q}_j` is the representable model on the binary globular
sum: `D^{T^{p,q}_j}_E = y(D_p ⨿_j D_q)`. The equation holds by definition. -/
theorem tableRep_pair (p j q : Nat) (hp : j < p) (hq : j < q) :
    tableRep E (Table.pair p j q hp hq) = yonedaModel E (pairSum E p j q hp hq) := rfl

/-! ### Cells as morphisms out of a globe -/

/-- **The morphism named by a cell** (blueprint `def:family-morphism`, last paragraph). For a
globular extension `E`, a model `Y` of `E`, `n ≥ 0` and an `n`-cell `x` of `Y`, the morphism of
models `⟨x⟩ : D^{⟨n⟩}_E → Y` named by the family `(x)` over the point table `⟨n⟩` through the
chosen cocone. -/
noncomputable def globeMap (Y : Mod E) {n : Nat} (x : Y.val.Cell n) :
    (modelCat E).Hom (tableRep E (Table.point n)) Y :=
  familyMap (chosenCocone_isColimit E (Table.point n)) Y (fun _ => x)
    (Table.isFamily_point (globCells Y.val) x)

/-- **Cells as morphisms out of a globe**, part (a) (blueprint `lem:family-morphism-point`). Let
`E` be a globular extension, `Y` a model of `E`, `n ≥ 0`, and `d` the main disk of `D^{⟨n⟩}_E` at
its only position `0`. Then `⟨x⟩(d) = x` for every `n`-cell `x` of `Y`. The position `0` of the
point table is written `⟨0, Nat.zero_lt_succ 0⟩`. -/
theorem globeMap_disk (Y : Mod E) {n : Nat} (x : Y.val.Cell n) :
    (globeMap Y x).app _ (tableDisk E (Table.point n) ⟨0, Nat.zero_lt_succ 0⟩) = x :=
  familyMap_leg (chosenCocone_isColimit E (Table.point n)) Y (fun _ => x)
    (Table.isFamily_point (globCells Y.val) x) ⟨0, Nat.zero_lt_succ 0⟩

/-- **Cells as morphisms out of a globe**, part (b) (blueprint `lem:family-morphism-point`). Let
`E` be a globular extension, `Y` a model of `E`, `n ≥ 0`, and `d` the main disk of `D^{⟨n⟩}_E` at
its only position `0`. Then every morphism of models `u : D^{⟨n⟩}_E → Y` satisfies
`u = ⟨u(d)⟩`. -/
theorem eq_globeMap {Y : Mod E} {n : Nat} (u : (modelCat E).Hom (tableRep E (Table.point n)) Y) :
    u = globeMap Y (u.app _ (tableDisk E (Table.point n) ⟨0, Nat.zero_lt_succ 0⟩)) := by
  refine hom_ext_legs (chosenCocone_isColimit E (Table.point n)) _ _ (fun i => ?_)
  -- Case split on the position: `0` is the only position of the point table.
  cases i with
  | mk k hk =>
    cases k with
    | zero => exact (globeMap_disk Y _).symm
    | succ k => exact absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero k)

end HomotopyHypothesis.Model
