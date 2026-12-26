import HomotopyHypothesis.AraCoherator.ChosenPersist
import HomotopyHypothesis.Coherator.CompositeFaces
import HomotopyHypothesis.AraCoherator.ImageOccurrences

/-!
# The double reversal filler

This file formalizes the subsection "The double reversal filler" of the section "Chosen
fillers, and Ara coherators are coherators" of the chapter "Ara coherators" (blueprint
`sec:aracoherators-chosen`): `def:double-reversal-filler` (`doubleReversalFiller`) and
`lem:double-reversal-filler` (`doubleReversalFiller_src`, `doubleReversalFiller_tgt`,
`doubleReversalFiller_map`). These four declarations are the results of the file.

Let `𝒜` and `E` be presented extensions over `Θ`, `χ` an admissible contraction of `𝒜`,
`(υ, γ) : 𝒜 → E` a morphism of presented extensions, `Y` a model of `E`, `j ≥ 0` and `x` a
`(j+1)`-cell of `Y`. Reversals are computed with the operations `O^υ` of `E` along `(υ, γ)`. Let `d`
be the main disk of the representable `D^{⟨j+1⟩}_E` of the point table `⟨j+1⟩` at its only position
`0`. The double reversal filler of `x` is the `(j+2)`-cell `ω_x = ⟨x⟩(fill_{⟨j+1⟩}(d, (d⁻¹)⁻¹))` of
`Y`, the image of the chosen filler of the pair `(d, (d⁻¹)⁻¹)` under the morphism
`⟨x⟩ : D^{⟨j+1⟩}_E → Y` named by `x`. When `Θ` is a globular completion and the generators of `𝒜`
have the dimension property, its source is `x` and its target is `(x⁻¹)⁻¹`; every morphism of models
`g : Y → Y'` satisfies `g(ω_x) = ω_{g(x)}`.

The proofs follow the blueprint. Steps 1, 2 and 3 of the proof of `lem:double-reversal-filler`
check that the pair `(d, (d⁻¹)⁻¹)` satisfies the hypotheses of `lem:chosen-filler`; they are
`parallel_genericDisk_reversal`, `isOverFormal_genericDisk` and
`isOverFormal_genericDisk_reversal`, proved once for the representable, so that no hypothesis on
`x` or on `Y` is needed (`rem:double-reversal-filler`). The cell `d` is `genericDisk E.ext j`.

In Step 3, the reversal of a `(j+1)`-cell `z` of `D^{⟨j+1⟩}_E` is the image `⟨z⟩(υ(r_j))` of the
reversal operation `r_j` of `O(χ)` (`lem:extension-ops-images` (c)); `υ(r_j)` is over `im γ`
(`lem:faces-over-image` (a)), and `⟨z⟩` sends the cells of `[⟨j+1⟩]` to the restrictions `y^* z`
(`lem:point-table-cells`, `globeMap_tableGen_point`), so `z⁻¹` is over `im γ` when every `y^* z` is
(`lem:image-over`). Every restriction of `d` is a generating cell
(`isOverFormal_restrict_genericDisk`), and a restriction of `d⁻¹` is either `d⁻¹` itself or a
restriction of `d` (`restrict_reversal_cases`, which factors a globe map through a top face by
`lem:globe-top-face-factor` and then applies `lem:ops-reversal-faces`). The auxiliary results
`tableGen_point_cell`, `globeMap_tableGen_point`, `restrict_reversal_cases` and
`isOverFormal_restrict_genericDisk` have no blueprint label.

## Background

From `AraCoherator/Generators.lean`: a morphism of presented extensions `(υ, γ) : 𝒜 → E` is an
element `ι` of `PresentedExt.Hom 𝓐 E`, with `υ = ι.map` and `γ = ι.gen`, and `IsOverFormal ι ⟨k, z⟩`
says that the `k`-cell `z` of a model of `E` is over the formal coherences, that is, over the set
`im γ` (`def:formal-coherences-of-extension`); the cell is given with its dimension. From
`AraCoherator/FormalOps.lean`: `extensionOps χ ι` is `O^υ = υ_♯O(χ)`, the composition operations of
`E` along `(υ, γ)` (`def:extension-ops`). For composition operations `O` on a globular extension, a
model `Y` and a `(j+1)`-cell `m` of `Y`, `O.reversal Y m` is the reversal `m⁻¹` computed with `O`
(`def:ops-composites`, in `Coherator/Composites.lean`). From `AraCoherator/ChosenFillers.lean`:
`chosenFiller χ ι U c c'` is the chosen filler `fill_U(c, c')` of two `m`-cells `c`, `c'` of `D^U_E`
(`def:chosen-filler`); when `c` and `c'` are parallel and over the formal coherences it goes from
`c` to `c'` (`lem:chosen-filler`).

From `PresentedComplexes/Representables.lean`: `tableRep E T` is the representable `D^T_E` of a
table `T` (`def:table-representable`), `tableDisk E T i` is its main disk at the position `i`,
`tableGen E T` is the morphism of globular sets `c_♯` from `[T]` to the cells of `D^T_E` whose
values are the generating cells, and `globeMap Y x` is the morphism of models
`⟨x⟩ : D^{⟨n⟩}_E → Y` named by an `n`-cell `x` of `Y` (`def:family-morphism`). For a globe map
`y : D_k → D_n` and an `n`-cell `z` of a model `Y`, `Y.val.restrict (E.incl.map y) z` is the
restriction `y^* z`, and `(Table.point n).cell (Table.pointVert n) y` is the cell `[L_0, y]` of
`[⟨n⟩]`. The predicate `Parallel E m c c'` (`def:parallel-pair`) holds when `m = 0`, and otherwise
when `c` and `c'` have the same source and the same target. The predicate `IsCompletion Θ` says that
`Θ` is a globular completion (`def:completion`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ E' : GlobularExtension}

namespace AraCoherator

/-- The main disk `d` of `D^{⟨j+1⟩}_E` at the only position `0` of the point table `⟨j+1⟩`. The
double reversal filler is defined from the chosen filler of `d` and `(d⁻¹)⁻¹`
(`def:double-reversal-filler`). -/
noncomputable def genericDisk (E : GlobularExtension) (j : Nat) :
    (tableRep E (Table.point (j + 1))).val.Cell (j + 1) :=
  tableDisk E (Table.point (j + 1)) ⟨0, Nat.zero_lt_succ 0⟩

/-- Step 1 of the proof of `lem:double-reversal-filler`: for composition operations `O` on a
globular extension `E'`, the main disk `d` of `D^{⟨j+1⟩}_{E'}` and its double reversal
`(d⁻¹)⁻¹` computed with `O` are parallel, since `s((d⁻¹)⁻¹) = t(d⁻¹) = s(d)` and
`t((d⁻¹)⁻¹) = s(d⁻¹) = t(d)` (`lem:ops-reversal-faces`). -/
theorem parallel_genericDisk_reversal (O : CompositionOps E') (j : Nat) :
    Parallel E' (j + 1) (genericDisk E' j)
      (O.reversal (tableRep E' (Table.point (j + 1)))
        (O.reversal (tableRep E' (Table.point (j + 1))) (genericDisk E' j))) :=
  ⟨Eq.trans (O.reversal_tgt _ (genericDisk E' j)).symm (O.reversal_src _ _).symm,
    Eq.trans (O.reversal_src _ (genericDisk E' j)).symm (O.reversal_tgt _ _).symm⟩

/-- Step 2 of the proof of `lem:double-reversal-filler`: the main disk `d` of `D^{⟨j+1⟩}_E` is over
the formal coherences. It is the generating cell of the main disk of `[⟨j+1⟩]`
(`lem:table-cell-leg`), hence the attached cell of an index of the representable complex of
`⟨j+1⟩` (`cor:representable-complex-index` (3)), and attached cells are over every set of
generators (`cor:subterm-over` (b)). -/
theorem isOverFormal_genericDisk (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (j : Nat) :
    IsOverFormal ι ⟨j + 1, genericDisk E.ext j⟩ := by
  have h := E.isOver_cellOf hΘ (tableRepComplex E.ext (Table.point (j + 1)))
    (tableRepIdx E.ext (Table.point (j + 1)) ⟨_, (Table.point (j + 1)).disk ⟨0, Nat.zero_lt_succ 0⟩⟩)
    (FormalGen ι)
  have he := cellOf_tableRepIdx (E := E.ext) (Table.point (j + 1))
    ((Table.point (j + 1)).disk ⟨0, Nat.zero_lt_succ 0⟩)
  have hd := tableGen_disk (E := E.ext) (Table.point (j + 1)) ⟨0, Nat.zero_lt_succ 0⟩
  exact Eq.subst (motive := fun t => E.IsOver (FormalGen ι) t)
    (Eq.trans he (congrArg (fun t => (⟨j + 1, t⟩ : Σ k : Nat, (tableRep E.ext (Table.point (j + 1))).val.Cell k)) hd)) h

/-- For `n ≥ 0` and a globe map `y : D_k → D_n`, the generating cell of the cell `[L_0, y]` of
`[⟨n⟩]` is the restriction `y^* d` of the main disk `d` of `D^{⟨n⟩}_{E'}`. With
`globeMap_tableGen_point` it describes the members of the generated cells of `D^{⟨n⟩}_{E'}` in
Step 3 of the proof of `lem:double-reversal-filler`. -/
theorem tableGen_point_cell (n : Nat) {k : Nat} (y : Globe.Hom k n) :
    (tableGen E' (Table.point n)).app k ((Table.point n).cell (Table.pointVert n) y)
      = (tableRep E' (Table.point n)).val.restrict (E'.incl.map y)
          (tableDisk E' (Table.point n) ⟨0, Nat.zero_lt_succ 0⟩) := by
  -- Step 1: `[L_0, y]` is the restriction of the main disk `[L_0, id]` of `[⟨n⟩]` along `y`
  -- (the content of `lem:table-main-disk-restrict`).
  have h1 : (Table.point n).cell (Table.pointVert n) y
      = (Table.point n).cellSet.restrict y ((Table.point n).disk ⟨0, Nat.zero_lt_succ 0⟩) :=
    congrArg ((Table.point n).cell (Table.pointVert n)) (Globe.id_comp k n y).symm
  -- Step 2: the generating cells commute with restriction, and the generating cell of the main
  -- disk of `[⟨n⟩]` is `d` (`lem:table-cell-leg`).
  rw [h1]
  exact Eq.trans ((tableGen E' (Table.point n)).naturality y _)
    (congrArg (fun t => (tableRep E' (Table.point n)).val.restrict (E'.incl.map y) t)
      (tableGen_disk (E := E') (Table.point n) ⟨0, Nat.zero_lt_succ 0⟩))

/-- For a model `Y` of `E'`, an `n`-cell `x` of `Y` and a globe map `y : D_k → D_n`, the morphism
`⟨x⟩ : D^{⟨n⟩}_{E'} → Y` sends the generating cell of `[L_0, y]` to the restriction `y^* x`: the
generating cell is `y^* d` (`tableGen_point_cell`), `⟨x⟩` commutes with restriction, and
`⟨x⟩(d) = x` (`lem:family-morphism-point` (a)). These images are the members of a generated cell
`X[⟨x⟩]`. -/
theorem globeMap_tableGen_point (Y : Mod E') {n k : Nat} (x : Y.val.Cell n) (y : Globe.Hom k n) :
    (globeMap Y x).app _ ((tableGen E' (Table.point n)).app k
        ((Table.point n).cell (Table.pointVert n) y))
      = Y.val.restrict (E'.incl.map y) x := by
  rw [tableGen_point_cell n y]
  exact Eq.trans (PresheafHom.naturality (globeMap Y x) (E'.incl.map y) _)
    (congrArg (fun t => Y.val.restrict (E'.incl.map y) t) (globeMap_disk Y x))

/-- Restrictions of a reversal. Let `O` be composition operations on a globular extension `E'`, `Y`
a model of `E'`, `x` a `(j+1)`-cell of `Y` and `y : D_k → D_{j+1}` a globe map. Then either
`k = j + 1` and `y` is the identity, or there is a globe map `y' : D_k → D_{j+1}` with
`y^*(x⁻¹) = y'^* x`, where `x⁻¹` is the reversal computed with `O`. In the second case
`y = ε_{j,j+1} ∘ ψ` for a label `ε ∈ {σ, τ}` and a globe map `ψ` (`lem:globe-top-face-factor`),
`ε_{j,j+1}^*(x⁻¹) = ε'_{j,j+1}^* x` for the other label `ε'` (`lem:ops-reversal-faces`), and
`y' = ε'_{j,j+1} ∘ ψ`. The first alternative is an equation of pairs `(k, y)`, since `k` and
`j + 1` are different indices. Used in Step 3 of the proof of `lem:double-reversal-filler` for the
members of `(d⁻¹)⁻¹`. -/
theorem restrict_reversal_cases (O : CompositionOps E') (Y : Mod E') {j k : Nat}
    (x : Y.val.Cell (j + 1)) (y : Globe.Hom k (j + 1)) :
    (⟨k, y⟩ : Σ i : Nat, Globe.Hom i (j + 1)) = ⟨j + 1, Globe.id (j + 1)⟩ ∨
      ∃ y' : Globe.Hom k (j + 1), Y.val.restrict (E'.incl.map y) (O.reversal Y x)
        = Y.val.restrict (E'.incl.map y') x := by
  -- Step 1: restriction along `ε ∘ ψ` is restriction along `ψ` after the face `ε`.
  have hfc : ∀ (e : Globe.Face) (ψ : Globe.Hom k j) (z : Y.val.Cell (j + 1)),
      Y.val.restrict (E'.incl.map (Globe.comp (Globe.face j (j + 1) (Nat.lt_succ_self j) e) ψ)) z
        = Y.val.restrict (E'.incl.map ψ) (Y.val.restrictCell e z) := fun e ψ z =>
    Eq.trans (congrArg (fun f => Y.val.restrict f z) (E'.incl.map_comp _ _))
      (Y.val.restrict_comp _ _ z)
  cases Globe.eq_id_or_face_comp y with
  | inl hid => exact Or.inl hid
  | inr hf =>
    refine Or.inr ?_
    exact Exists.elim hf (fun e he => Exists.elim he (fun ψ hψ => by
      subst hψ
      -- Step 2: the face `ε` of `x⁻¹` is the opposite face of `x`.
      cases e with
      | sigma =>
        refine ⟨Globe.comp (Globe.face j (j + 1) (Nat.lt_succ_self j) Globe.Face.tau) ψ, ?_⟩
        rw [hfc, hfc]
        exact congrArg (fun t => Y.val.restrict (E'.incl.map ψ) t) (O.reversal_src Y x)
      | tau =>
        refine ⟨Globe.comp (Globe.face j (j + 1) (Nat.lt_succ_self j) Globe.Face.sigma) ψ, ?_⟩
        rw [hfc, hfc]
        exact congrArg (fun t => Y.val.restrict (E'.incl.map ψ) t) (O.reversal_tgt Y x)))

/-- Every restriction `y^* d` of the main disk `d` of `D^{⟨j+1⟩}_E` along a globe map
`y : D_k → D_{j+1}` is over the formal coherences. It is the generating cell of `[L_0, y]`
(`tableGen_point_cell`), hence the attached cell of an index of the representable complex of
`⟨j+1⟩` (`cor:representable-complex-index` (3)), and attached cells are over every set of
generators (`cor:subterm-over` (b)). -/
theorem isOverFormal_restrict_genericDisk (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (j : Nat) {k : Nat} (y : Globe.Hom k (j + 1)) :
    IsOverFormal ι ⟨k, (tableRep E.ext (Table.point (j + 1))).val.restrict (E.ext.incl.map y)
      (genericDisk E.ext j)⟩ := by
  -- Step 1: the generating cell of `[L_0, y]` is an attached cell of the representable complex.
  have h := E.isOver_cellOf hΘ (tableRepComplex E.ext (Table.point (j + 1)))
    (tableRepIdx E.ext (Table.point (j + 1))
      ⟨k, (Table.point (j + 1)).cell (Table.pointVert (j + 1)) y⟩)
    (FormalGen ι)
  have he := cellOf_tableRepIdx (E := E.ext) (Table.point (j + 1))
    ((Table.point (j + 1)).cell (Table.pointVert (j + 1)) y)
  -- Step 2: it is the restriction `y^* d`.
  have hd : (tableGen E.ext (Table.point (j + 1))).app k
        ((Table.point (j + 1)).cell (Table.pointVert (j + 1)) y)
      = (tableRep E.ext (Table.point (j + 1))).val.restrict (E.ext.incl.map y) (genericDisk E.ext j) :=
    tableGen_point_cell (j + 1) y
  exact Eq.subst (motive := fun t => E.IsOver (FormalGen ι) t)
    (Eq.trans he (congrArg (fun t => (⟨k, t⟩ : Σ i : Nat, (tableRep E.ext (Table.point (j + 1))).val.Cell i))
      hd)) h

/-- Step 3 of the proof of `lem:double-reversal-filler`: the double reversal `(d⁻¹)⁻¹` of the main
disk `d` of `D^{⟨j+1⟩}_E`, computed with `O^υ`, is over the formal coherences. -/
theorem isOverFormal_genericDisk_reversal (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (j : Nat) :
    IsOverFormal ι ⟨j + 1, (extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1)))
      ((extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j))⟩ := by
  -- Step 1: for a `(j+1)`-cell `x` of `D^{⟨j+1⟩}_E`, the reversal `x⁻¹ = ⟨x⟩(υ(r_j))`
  -- (`lem:extension-ops-images` (c)) is over the formal coherences when every restriction `y^* x`
  -- is: `υ(r_j)` is over `im γ` (`lem:faces-over-image` (a)), and the images under `⟨x⟩` of the
  -- cells `[L_0, y]` of `[⟨j+1⟩]` (`lem:point-table-cells`) are the restrictions `y^* x`
  -- (`lem:image-over` in the representable complex of `⟨j+1⟩`).
  have hgen : ∀ x : (tableRep E.ext (Table.point (j + 1))).val.Cell (j + 1),
      (∀ (k : Nat) (y : Globe.Hom k (j + 1)), IsOverFormal ι
        ⟨k, (tableRep E.ext (Table.point (j + 1))).val.restrict (E.ext.incl.map y) x⟩) →
      IsOverFormal ι ⟨j + 1, (extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) x⟩ := by
    intro x hx
    have hr := (extensionOps_reversal_identity_eq_image χ ι (tableRep E.ext (Table.point (j + 1)))
      x ((tableRep E.ext (Table.point (j + 1))).val.src x)).1
    rw [hr]
    refine E.isOver_image_tableRep hΘ (tableRepComplex E.ext (Table.point (j + 1)))
      (globeMap (tableRep E.ext (Table.point (j + 1))) x) (fun k e => ?_)
      ⟨j + 1, repCompareCell ι.map (Table.point (j + 1)) (χ.compositionOps.reversalOp j)⟩
      (ι.isOver_repCompare hΘ _ _)
    exact Exists.elim (Table.point_cell (j + 1) e) (fun y hy => by
      subst hy
      rw [globeMap_tableGen_point]
      exact hx k y)
  -- Step 2: `d⁻¹` is over the formal coherences, its members being restrictions of `d`.
  have hd1 : IsOverFormal ι ⟨j + 1,
      (extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j)⟩ :=
    hgen _ (fun k y => isOverFormal_restrict_genericDisk hΘ ι j y)
  -- Step 3: `(d⁻¹)⁻¹` is over the formal coherences: a restriction of `d⁻¹` is `d⁻¹` itself or a
  -- restriction of `d`.
  refine hgen _ (fun k y => ?_)
  cases restrict_reversal_cases (extensionOps χ ι) (tableRep E.ext (Table.point (j + 1)))
    (genericDisk E.ext j) y with
  | inl hid =>
    have hrid : (tableRep E.ext (Table.point (j + 1))).val.restrict
          (E.ext.incl.map (Globe.category.id (j + 1)))
          ((extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j))
        = (extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j) :=
      Eq.trans (congrArg (fun f => (tableRep E.ext (Table.point (j + 1))).val.restrict f
          ((extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j)))
          (E.ext.incl.map_id (j + 1)))
        ((tableRep E.ext (Table.point (j + 1))).val.restrict_id _ _)
    have hat : IsOverFormal ι ⟨j + 1, (tableRep E.ext (Table.point (j + 1))).val.restrict
        (E.ext.incl.map (Globe.category.id (j + 1)))
        ((extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j))⟩ :=
      Eq.subst (motive := fun t => IsOverFormal ι ⟨j + 1, t⟩) hrid.symm hd1
    exact Eq.subst (motive := fun s : (Σ i : Nat, Globe.Hom i (j + 1)) => IsOverFormal ι
        ⟨s.1, (tableRep E.ext (Table.point (j + 1))).val.restrict (E.ext.incl.map s.2)
          ((extensionOps χ ι).reversal (tableRep E.ext (Table.point (j + 1))) (genericDisk E.ext j))⟩)
      hid.symm hat
  | inr hy =>
    exact Exists.elim hy (fun y' hy' => by
      rw [hy']
      exact isOverFormal_restrict_genericDisk hΘ ι j y')

/-- **The double reversal filler** (blueprint `def:double-reversal-filler`). Let `𝒜` and `E` be
presented extensions over `Θ`, `χ` an admissible contraction of `𝒜`, `(υ, γ) : 𝒜 → E` a morphism of
presented extensions, `Y` a model of `E`, `j ≥ 0` and `x` a `(j+1)`-cell of `Y`. Let `d` be the main
disk of `D^{⟨j+1⟩}_E` at its only position `0`, with reversals computed with `O^υ`. The double
reversal filler of `x` is the `(j+2)`-cell `ω_x = ⟨x⟩(fill_{⟨j+1⟩}(d, (d⁻¹)⁻¹))` of `Y`. The
morphism `(υ, γ)` is the argument `ι`. -/
noncomputable def doubleReversalFiller {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {j : Nat} (x : Y.val.Cell (j + 1)) :
    Y.val.Cell (j + 1 + 1) :=
  (globeMap Y x).app _ (chosenFiller χ ι (Table.point (j + 1)) (genericDisk E.ext j)
    ((extensionOps χ ι).reversal _ ((extensionOps χ ι).reversal _ (genericDisk E.ext j))))

/-- **The double reversal filler**, part (a), source (blueprint `lem:double-reversal-filler` (a)).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`(υ, γ) : 𝒜 → E` a morphism of presented extensions, `Y` a model of `E`, `j ≥ 0` and `x` a
`(j+1)`-cell of `Y`. Then `s(ω_x) = x`. -/
theorem doubleReversalFiller_src (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {j : Nat} (x : Y.val.Cell (j + 1)) :
    Y.val.src (doubleReversalFiller χ ι Y x) = x := by
  refine Eq.trans (Presheaf.map_src (globeMap Y x) _).symm ?_
  rw [chosenFiller_src hΘ hA χ ι _ _ _ (parallel_genericDisk_reversal _ j)
    (isOverFormal_genericDisk hΘ ι j) (isOverFormal_genericDisk_reversal hΘ χ ι j)]
  exact globeMap_disk Y x

/-- **The double reversal filler**, part (a), target (blueprint `lem:double-reversal-filler` (a)).
Under the hypotheses of `doubleReversalFiller_src`, `t(ω_x) = (x⁻¹)⁻¹`, with reversals computed with
`O^υ`. -/
theorem doubleReversalFiller_tgt (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {j : Nat} (x : Y.val.Cell (j + 1)) :
    Y.val.tgt (doubleReversalFiller χ ι Y x)
      = (extensionOps χ ι).reversal Y ((extensionOps χ ι).reversal Y x) := by
  refine Eq.trans (Presheaf.map_tgt (globeMap Y x) _).symm ?_
  rw [chosenFiller_tgt hΘ hA χ ι _ _ _ (parallel_genericDisk_reversal _ j)
    (isOverFormal_genericDisk hΘ ι j) (isOverFormal_genericDisk_reversal hΘ χ ι j),
    (extensionOps χ ι).reversal_map (globeMap Y x), (extensionOps χ ι).reversal_map (globeMap Y x)]
  exact congrArg (fun t => (extensionOps χ ι).reversal Y ((extensionOps χ ι).reversal Y t))
    (globeMap_disk Y x)

/-- **The double reversal filler**, part (b) (blueprint `lem:double-reversal-filler` (b)).
Let `𝒜` and `E` be presented extensions over `Θ`, `χ` an admissible contraction of `𝒜`,
`(υ, γ) : 𝒜 → E` a morphism of presented extensions, `Y` and `Y'` models of `E`, `g : Y → Y'` a
morphism of models, `j ≥ 0` and `x` a `(j+1)`-cell of `Y`. Then `g(ω_x) = ω_{g(x)}`. The value of
`g` at a cell is `g.app _`. -/
theorem doubleReversalFiller_map {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {Y Y' : Mod E.ext} (g : (modelCat E.ext).Hom Y Y')
    {j : Nat} (x : Y.val.Cell (j + 1)) :
    g.app _ (doubleReversalFiller χ ι Y x) = doubleReversalFiller χ ι Y' (g.app _ x) := by
  have h : (modelCat E.ext).comp g (globeMap Y x) = globeMap Y' (g.app _ x) :=
    Eq.trans (eq_globeMap _) (congrArg (globeMap Y') (congrArg (g.app _) (globeMap_disk Y x)))
  exact PresheafHom.congr_app h _ _

end AraCoherator

end HomotopyHypothesis.Globular
