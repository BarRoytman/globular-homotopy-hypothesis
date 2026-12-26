import HomotopyHypothesis.VerticalTable.Folding
import HomotopyHypothesis.RelativeCylinder.MarkingCylinder
import HomotopyHypothesis.RelativeCylinder.MarkingCylinderExists
import HomotopyHypothesis.RelativeCylinder.ConjugateNatural

/-!
# The middle cells of the vertical datum

This file formalizes the middle cells of the vertical datum, the first part of the section
"The unfolding map and the vertical homotopy" of the chapter "Fillers through the vertical table"
(blueprint `sec:verticaltable-vertical`). Let `Θ` be a globular completion, `𝒜` a presented
extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of
`𝒜`, `E` a presented extension over `Θ`, and `ι : 𝒜 → E` a morphism of presented extensions, with
morphism of globular extensions `υ`. Composites, reversals and identity cells are those of the
operations `O^υ`, and chosen fillers are taken for `χ` and `ι`. Let `S` be a marking of a table
`T`, `d = ℓ(S)` its least mark dimension and `U_S` its vertical table. The dimension property is
used only through the top `θ_U`, which is a morphism of models under it (`def:vertical-top`).

For a mark `v` of `S` of dimension `k`, the middle cell `γ_v` (`def:vertical-middle-cells`) is the
`(k + 1)`-cell of `D^{U_S}_E` defined by recursion on `k`: at a lowest mark `u`,
`γ_u = û ∗_d (Ĝ_u)⁻¹`; at a mark `v` of dimension `k > d`, `γ_v = fill_{U_S}((β_U(v))^γ, θ_U(v))`,
the chosen filler of the conjugate of `β_U(v)` along `v` by the middle cells of lower dimension and
of the top `θ_U(v)`. The main declarations are `midCell`, `midCell_lowest` and `midCell_higher`.
That every `γ_v` is over the formal coherences is proved in `MiddleCellsFormal.lean`.

The recursion of `def:vertical-middle-cells` runs on a bound (`rem:vertical-middle-cells-encoding`):
`midCellUpTo` defines the middle cells of the marks of dimension less than `e`, a family of middle
cells below `e` (`Model.MiddleCellsBelow`, `def:middle-cells`), by recursion on `e`, with step
`midCase`; `midCellUpTo_eq` shows that they do not depend on the bound; `midCell` takes the bound
`k + 1`; and the two formulas of the definition are `midCell_lowest` and `midCell_higher`
(`lem:vertical-middle-cells-equations`). Since `k = d` is a hypothesis in `midCase` and not a
definitional equality, the case `k = d` reads the mark as a `d`-cell (`lowestPoint`,
VerticalTable/Top.lean) and the `(d + 1)`-cell `û ∗_d (Ĝ_u)⁻¹` as a `(k + 1)`-cell, both by
restriction along identity morphisms `σ^=` of globes (`lem:globe-source-or-id`).

## Background

The representable `D^T_E` is `tableRep E.ext T`, and `(tableGen E.ext T).app k e` is the generating
cell of a `k`-cell `e` of `[T]`, which the blueprint writes `e`. The vertical table
`U_S = S.verticalTable` (VerticalTable/Table.lean, `def:vertical-table`) is obtained from `T` by
raising the long labels at the positions whose main disk is a lowest mark and inserting pairs of
labels `d + 1, d` in front of the positions that start a thick `d`-run. The bottom
`β_U : D^T_E → D^{U_S}_E` is `bottom E.ext S`; it sends the generating cell of a cell of `[T]` to a
generating cell (`bottom_tableGen`, `lem:vertical-bottom-generating`). The vertical disk `û` of a
lowest mark `u` is the `(d + 1)`-cell `S.verticalDisk u hu` of `[U_S]` (VerticalTable/Disks.lean,
`def:vertical-bottom`, `def:vertical-disk`). The top `θ_U : D^T_E → D^{U_S}_E` is `top hΘ hA χ ι S`
(VerticalTable/TopMap.lean, `def:vertical-top`). The return path `Ĝ_u = returnPath O S u`
(VerticalTable/ReturnPaths.lean, `def:return-path`) is a `(d + 1)`-cell of `D^{U_S}_E` from `s(û)`
to `β_U(u)`. The folding map `λ : D^{U_S}_E → J_S` is `fold O S` (VerticalTable/Folding.lean,
`def:folding-map`). In these names `O` stands for composition operations, here `O^υ`.

A mark of `S` is a cell `v` of `[T]` outside `S`: `S.IsMark v` unfolds to `¬ S.cells.mem k v`, the
form in which the hypothesis appears in some statements below. A lowest mark is a mark of dimension
`d = S.leastDim`. A cell `z` of a model of `E` is over the formal coherences
(`AraCoherator.IsOverFormal ι ⟨k, z⟩`, AraCoherator/Generators.lean,
`def:formal-coherences-of-extension`) if every generator of `E` with a generated cell among the
subterms of `z` is the image under `ι` of a generator of `𝒜`. The operations `O^υ` are
`AraCoherator.extensionOps χ ι`; their composite `m ∗_j x` (`whiskerL`) is a total function,
with the value `x` when `m` and `x` are not composable (`rem:ops-composites-encoding`). The chosen
filler `fill_U(c, c')` (`AraCoherator.chosenFiller χ ι U c c'`,
AraCoherator/ChosenFillers.lean, `def:chosen-filler`) of two `m`-cells of `D^U_E` is the image of a
value of `χ` when `(c, c')` is the image of an admissible pair over `𝒜`, and the identity cell `1_c`
otherwise. When the generators of `𝒜` have the dimension property, every parallel pair over the
formal coherences is such an image, and its chosen filler is an `(m + 1)`-cell from `c` to `c'`
(`lem:chosen-filler`).

For a presheaf `W` on the globe category, a sub-presheaf `A` of `W`, a model `Y`, an `n`-cell `w`
of `W`, a cell `x` of `Y` and a family `h` sending each `k`-cell `v` of `W` outside `A`, for `k < n`,
to a `(k + 1)`-cell `h(v)` of `Y`, the partial conjugates `x^{h,w}_{<j}` (`conjugateUpTo`) and the
conjugate `x^{h,w}` (`conjugate`) are formed by composing `x`, for `j < n`, with `h(t_j(w))` on the
left and with the reversal of `h(s_j(w))` on the right, a factor being left out when its face lies
in `A` (RelativeCylinder/ConjugateDefs.lean, `def:conjugate-along`); the blueprint writes `(f(w))^h`
when `x = f(w)`. In this file `W = [T]` and `A = S`. The family `h` is compatible at `v` with graded
maps `f₀`, `f₁` (`IsCompatibleAt`, `def:compatible-at`) if `s(h(v)) = (f₀(v))^h` and
`t(h(v)) = f₁(v)`; for a morphism `f` out of `D^T_E`, `(tableCellMap f).app` is the graded map
`e ↦ f(e)`. A cylinder datum for `S` in a model `Y` (`MarkingCylDatum`,
RelativeCylinder/MarkingDatum.lean, `def:marking-cylinder-datum`) consists of a bottom and a top
`D^T_E → Y` that agree on the cells of `S`, and of middle cells compatible with them at every mark.
The relative cylinder `J_S` is `relCyl O S`, with model `(relCyl O S).cx.model`
(`def:chosen-relative-cylinder`), and `RelCylinder.lift` gives the lift `J_S → Y` of a cylinder
datum in `Y` (`def:relative-cylinder-lift`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {Θ : GlobularExtension}

/-- The case split of `def:vertical-middle-cells` at a mark `v` of dimension `k`, given the middle
cells `below` of the marks of dimension less than `k`: the step of the recursion `midCellUpTo`. If
`k = d`, it is the composite `û ∗_d (Ĝ_u)⁻¹` for the lowest mark `u` that is `v` read as a `d`-cell
(`def:lowest-readings` (1)), read back as a `(k + 1)`-cell, and it does not use `below`; otherwise it is the chosen filler of the
conjugate of `β_U(v)` along `v` by `below` and of `θ_U(v)`. -/
noncomputable def midCase (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking)
    (k : Nat)
    (v : T.Cells k) (hv : S.IsMark v)
    (below : Model.MiddleCellsBelow T.cellSet S.cells (tableRep E.ext S.verticalTable) k) :
    (tableRep E.ext S.verticalTable).val.Cell (k + 1) :=
  @dite _ (k = S.leastDim) (Classical.propDecidable _)
    (fun h => (globCells (tableRep E.ext S.verticalTable).val).restrict
      (Globe.sourceOrId _ _ (Nat.succ_le_succ (Nat.le_of_eq h)))
      ((AraCoherator.extensionOps χ ι).whiskerL _ (Nat.lt_succ_self _)
        ((tableGen E.ext S.verticalTable).app _
          (S.verticalDisk (S.lowestPoint v h) (S.isMark_lowestPoint v hv h)))
        ((AraCoherator.extensionOps χ ι).reversal _
          (returnPath (AraCoherator.extensionOps χ ι) S (S.lowestPoint v h)))))
    (fun _ => AraCoherator.chosenFiller χ ι S.verticalTable
      (conjugate (AraCoherator.extensionOps χ ι) T.cellSet S.cells (tableRep E.ext S.verticalTable)
        v ((bottom E.ext S).app _ ((tableGen E.ext T).app k v)) below)
      ((top hΘ hA χ ι S).app _ ((tableGen E.ext T).app k v)))

/-- The middle cells of the marks of dimension less than a bound `e`, defined by recursion on `e`
with step `midCase` (`rem:vertical-middle-cells-encoding`). -/
noncomputable def midCellUpTo (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) (e : Nat) :
    Model.MiddleCellsBelow T.cellSet S.cells (tableRep E.ext S.verticalTable) e :=
  Nat.rec (motive := fun e => Model.MiddleCellsBelow T.cellSet S.cells
      (tableRep E.ext S.verticalTable) e)
    (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun _ ih k hk v hv => midCase hΘ hA χ ι S k v hv
      (fun k' hk' v' hv' => ih k' (Nat.lt_of_lt_of_le hk' (Nat.le_of_lt_succ hk)) v' hv'))
    e

/-- The recursion step of `midCellUpTo`, stated for rewriting: at the bound `e + 1` it is `midCase`
applied to the middle cells below the bound `e`. -/
theorem midCellUpTo_succ (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) (e k : Nat)
    (hk : k < e + 1) (v : T.Cells k) (hv : ¬ S.cells.mem k v) :
    midCellUpTo hΘ hA χ ι S (e + 1) k hk v hv = midCase hΘ hA χ ι S k v hv
      (fun k' hk' v' hv' => midCellUpTo hΘ hA χ ι S e k' (Nat.lt_of_lt_of_le hk' (Nat.le_of_lt_succ hk)) v' hv') :=
  rfl

/-- The middle cells of `midCellUpTo` do not depend on the bound: for two bounds `e` and `e'`
greater than `k`, they agree at every mark of dimension `k`. The proof is an induction on `e`. -/
theorem midCellUpTo_eq (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) :
    ∀ (e e' k : Nat) (hk : k < e) (hk' : k < e') (v : T.Cells k) (hv : ¬ S.cells.mem k v),
      midCellUpTo hΘ hA χ ι S e k hk v hv = midCellUpTo hΘ hA χ ι S e' k hk' v hv := by
  intro e
  induction e with
  | zero => intro e' k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ e ih =>
    intro e' k hk hk' v hv
    cases e' with
    | zero => exact absurd hk' (Nat.not_lt_zero k)
    | succ e' =>
      rw [midCellUpTo_succ, midCellUpTo_succ]
      have hfam : (fun k' (hk'' : k' < k) v' hv' => midCellUpTo hΘ hA χ ι S e k'
            (Nat.lt_of_lt_of_le hk'' (Nat.le_of_lt_succ hk)) v' hv')
          = (fun k' (hk'' : k' < k) v' hv' => midCellUpTo hΘ hA χ ι S e' k'
            (Nat.lt_of_lt_of_le hk'' (Nat.le_of_lt_succ hk')) v' hv') := by
        funext k' hk'' v' hv'
        exact ih e' k' _ _ v' hv'
      rw [hfam]

/-- **The middle cells of the vertical datum** (blueprint `def:vertical-middle-cells`). Let
`Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, and `S` a marking of a
table `T` with `d = ℓ(S)`. For a mark `v` of `S` of dimension `k`, the middle cell `γ_v` is a
`(k + 1)`-cell of `D^{U_S}_E`; its two defining formulas are `midCell_lowest` and `midCell_higher`.
It is defined as the value of `midCellUpTo` at the bound `k + 1`
(`rem:vertical-middle-cells-encoding`). -/
noncomputable def midCell (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) : (tableRep E.ext S.verticalTable).val.Cell (k + 1) :=
  midCellUpTo hΘ hA χ ι S (k + 1) k (Nat.lt_succ_self k) v hv

/-- The recursion equation of the middle cells: `γ_v` is `midCase` applied to the family of the
middle cells of lower dimension. The formulas `midCell_lowest` and `midCell_higher` are read off
from it. -/
theorem midCell_eq_midCase (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) :
    midCell hΘ hA χ ι S v hv = midCase hΘ hA χ ι S k v hv (fun _ _ v' hv' => midCell hΘ hA χ ι S v' hv') := by
  have hfam : (fun k' (hk' : k' < k) v' hv' => midCellUpTo hΘ hA χ ι S k k'
        (Nat.lt_of_lt_of_le hk' (Nat.le_of_lt_succ (Nat.lt_succ_self k))) v' hv')
      = (fun k' (_ : k' < k) (v' : T.Cells k') (hv' : ¬ S.cells.mem k' v') => midCell hΘ hA χ ι S v' hv') := by
    funext k' hk' v' hv'
    exact midCellUpTo_eq hΘ hA χ ι S k (k' + 1) k' _ (Nat.lt_succ_self k') v' hv'
  exact Eq.trans (midCellUpTo_succ hΘ hA χ ι S k k (Nat.lt_succ_self k) v hv)
    (congrArg (midCase hΘ hA χ ι S k v hv) hfam)

/-- **The middle cell at a lowest mark** (blueprint `lem:vertical-middle-cells-equations`
(1)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, and `S` a
marking of a table `T` with `d = ℓ(S)`. For every lowest mark `u` of `S`, that is, every `d`-cell
`u` of `[T]` with `u ∉ S`, `γ_u = û ∗_d (Ĝ_u)⁻¹`: the composite, computed with `O^υ`, of the
vertical disk `û`, read as a generating cell of `D^{U_S}_E`, after the reversal of the return path
`Ĝ_u`. -/
theorem midCell_lowest (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) (hu : S.IsMark u) :
    midCell hΘ hA χ ι S u hu = (AraCoherator.extensionOps χ ι).whiskerL _ (Nat.lt_succ_self _)
      ((tableGen E.ext S.verticalTable).app _ (S.verticalDisk u hu))
      ((AraCoherator.extensionOps χ ι).reversal _
        (returnPath (AraCoherator.extensionOps χ ι) S u)) := by
  rw [midCell_eq_midCase]
  refine Eq.trans (dite_eq_left rfl) ?_
  have key : ∀ (u' : T.Cells S.leastDim) (hu' : S.IsMark u'), u' = u →
      (AraCoherator.extensionOps χ ι).whiskerL (tableRep E.ext S.verticalTable) (Nat.lt_succ_self _)
          ((tableGen E.ext S.verticalTable).app _ (S.verticalDisk u' hu'))
          ((AraCoherator.extensionOps χ ι).reversal _
            (returnPath (AraCoherator.extensionOps χ ι) S u'))
        = (AraCoherator.extensionOps χ ι).whiskerL (tableRep E.ext S.verticalTable) (Nat.lt_succ_self _)
          ((tableGen E.ext S.verticalTable).app _ (S.verticalDisk u hu))
          ((AraCoherator.extensionOps χ ι).reversal _
            (returnPath (AraCoherator.extensionOps χ ι) S u)) := by
    intro u' hu' he
    subst he
    rfl
  rw [Globe.sourceOrId_self]
  exact Eq.trans ((globCells (tableRep E.ext S.verticalTable).val).restrict_id _ _)
    (key _ _ (S.lowestPoint_self u))

/-- **The middle cell at a higher mark** (blueprint `lem:vertical-middle-cells-equations`
(2)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, and `S` a
marking of a table `T` with `d = ℓ(S)`. For every `k > d` and every mark `v` of `S` of dimension
`k`, `γ_v = fill_{U_S}((β_U(v))^γ, θ_U(v))`: the chosen filler of the conjugate of `β_U(v)` along
`v` by the middle cells of the marks of dimension less than `k`, formed with `O^υ`, and of the top
`θ_U(v)`. -/
theorem midCell_higher (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) (hk : S.leastDim < k) :
    midCell hΘ hA χ ι S v hv = AraCoherator.chosenFiller χ ι S.verticalTable
      (conjugate (AraCoherator.extensionOps χ ι) T.cellSet S.cells (tableRep E.ext S.verticalTable)
        v ((bottom E.ext S).app _ ((tableGen E.ext T).app k v))
        (fun _ _ v' hv' => midCell hΘ hA χ ι S v' hv'))
      ((top hΘ hA χ ι S).app _ ((tableGen E.ext T).app k v)) := by
  rw [midCell_eq_midCase]
  exact dite_eq_right (fun h => Nat.lt_irrefl _ (Eq.subst (motive := fun t => S.leastDim < t) h hk))

end VerticalTable

end HomotopyHypothesis.Globular
