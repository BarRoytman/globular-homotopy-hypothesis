import HomotopyHypothesis.AraCoherator.TruncatedPairs
import HomotopyHypothesis.AraCoherator.FormalOps

/-!
# Chosen fillers

Let `𝒜` be a presented extension over `Θ`, `χ` an admissible contraction of `𝒜` and `(υ, γ) : 𝒜 → E`
a morphism of presented extensions. This file formalizes the first part of the section "Chosen
fillers, and Ara coherators are coherators" (`sec:aracoherators-chosen`): the chosen filler
`fill_U(c, c')` (`def:chosen-filler`: `chosenFiller`, with its value `chosenFillerOf` at an
admissible pair), `lem:chosen-filler-lifts` (`chosenFiller_of` for part (a),
`chosenFiller_of_not_parallel` for part (b)), `lem:chosen-filler` (`chosenFiller_src`,
`chosenFiller_tgt`, `isOverFormal_chosenFiller`) and `lem:chosen-filler-low`
(`chosenFiller_of_dim_le`). Auxiliary, without label: `chosenFiller_eq_of` (case (1) of the
definition, as an equation) and `exists_admissible_lift` (the lifts of `lem:truncated-formal-pairs`
for a parallel pair over `im γ`). In the proof of `lem:chosen-filler-low`, cells over the equal
tables `U_{≤m+1}` and `U` are compared by heterogeneous equalities (`HEq`), each proved by
substituting one table for the other; the first step, that `ϱ̂_{m+1}` is the identity, is
`truncRep_heq_of_dim_le`.

## Background

`IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A morphism
`ι : PresentedExt.Hom 𝓐 E` (`def:presented-hom`) is `(υ, γ)`, with `υ = ι.map` and `γ = ι.gen`, and
`repCompareCell σ U z` is the image `σ(z)` of a cell `z` of `D^U_E = tableRep E U`
(`def:repcell-image`). `IsAdmissiblePair E U y y'` (`def:admissible-pair`) says that `y`, `y'` are
parallel (`Parallel`, `def:parallel-pair`) and `dim U ≤ m + 1`; an admissible contraction `χ` gives
a filler `χ U m y y' h` of every admissible pair (`def:admissible-contraction`).
`IsOverFormal ι ⟨m, x⟩` says that `x` is over `im γ` (`def:formal-coherences-of-extension`). The
source truncation `U_{≤q}` is `U.truncate q` (`def:table-truncate`) and
`ϱ̂_q = truncRep E U q : D^{U_{≤q}}_E → D^U_E` is the truncation morphism
(`def:truncation-morphism`). Parts (a), (b), (c) of `lem:truncated-formal-pairs` are
`exists_truncated`, `truncated_unique`, `parallel_of_truncated`. Finally, `extensionOps χ ι` is
`O^υ` (`def:extension-ops`), and `O.identity Y y` is the identity cell `1_y` computed with `O`
(`def:ops-identity-cells`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- Two cells equal to a parallel pair are parallel. -/
theorem parallel_of_eq {E : GlobularExtension} {m : Nat} {Z : E.cat.Obj} {a b a' b' : E.Cell m Z}
    (h : Parallel E m a b) (ha : a = a') (hb : b = b') : Parallel E m a' b' := by
  subst ha
  subst hb
  exact h

namespace AraCoherator

variable {𝓐 E : PresentedExt Θ}

/-! ### The chosen filler -/

/-- **The value at an admissible pair** (blueprint `def:chosen-filler`). For a table `U`, `m ≥ 0`,
`V = U_{≤m+1}` and an admissible pair `(c₀, c₀')` of `m`-cells of `D^V_𝒜`, the `(m+1)`-cell
`ϱ̂_{m+1}(υ(χ_V(c₀, c₀')))` of `D^U_E`, where `(υ, γ) : 𝒜 → E` is the argument `ι`. -/
noncomputable def chosenFillerOf (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (U : Table) {m : Nat} (c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m)
    (h₀ : IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀') :
    (tableRep E.ext U).val.Cell (m + 1) :=
  (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ (χ _ m c₀ c₀' h₀).cell)

/-- Equal lifts give equal values of `chosenFillerOf`, whatever the proofs of their
admissibility. -/
theorem chosenFillerOf_congr (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (U : Table) {m : Nat} {c₀ c₀' d₀ d₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m}
    (h : c₀ = d₀) (h' : c₀' = d₀') (h₀ : IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀')
    (k₀ : IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) d₀ d₀') :
    chosenFillerOf χ ι U c₀ c₀' h₀ = chosenFillerOf χ ι U d₀ d₀' k₀ := by
  subst h
  subst h'
  rfl

open Classical in
/-- **The chosen filler** (blueprint `def:chosen-filler`). Let `𝒜` be a presented extension
over `Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`(υ, γ) : 𝒜 → E` a morphism of presented extensions, `U` a table, `m ≥ 0`, `c` and `c'` `m`-cells
of `D^U_E` and `V = U_{≤m+1}`. If there is an admissible pair `(c₀, c₀')` of `m`-cells of `D^V_𝒜`
with `ϱ̂_{m+1}(υ(c₀)) = c` and `ϱ̂_{m+1}(υ(c₀')) = c'`, choose one, and
`fill_U(c, c') = ϱ̂_{m+1}(υ(χ_V(c₀, c₀')))`; otherwise `fill_U(c, c') = 1_c`, the identity cell of
`c` for the operations `O^υ` of `E`. -/
noncomputable def chosenFiller (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (U : Table) {m : Nat} (c c' : (tableRep E.ext U).val.Cell m) :
    (tableRep E.ext U).val.Cell (m + 1) :=
  if h : ∃ c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m,
      IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀' ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀) = c ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀') = c' then
    chosenFillerOf χ ι U (Classical.choose h) (Classical.choose (Classical.choose_spec h))
      (Classical.choose_spec (Classical.choose_spec h)).1
  else (extensionOps χ ι).identity _ c

/-- Case (1) of `def:chosen-filler` as an equation, used to unfold the definition: when the
pair `(c, c')` has an admissible lift, the chosen filler is `chosenFillerOf` at the lift picked by
choice. -/
theorem chosenFiller_eq_of (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (U : Table) {m : Nat} (c c' : (tableRep E.ext U).val.Cell m)
    (h : ∃ c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m,
      IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀' ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀) = c ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀') = c') :
    chosenFiller χ ι U c c'
      = chosenFillerOf χ ι U (Classical.choose h) (Classical.choose (Classical.choose_spec h))
          (Classical.choose_spec (Classical.choose_spec h)).1 :=
  dite_eq_left h

/-- **Chosen fillers of pairs that are not parallel** (blueprint `lem:chosen-filler-lifts` (b)). If
the `m`-cells `c` and `c'` of `D^U_E` are not parallel, then `fill_U(c, c') = 1_c`, the identity
cell for the operations `O^υ` (case (2) of `def:chosen-filler`). A pair with an admissible lift is
parallel, since `ϱ̂_{m+1}` and `υ` keep parallel pairs (`lem:repcell-image-faces` (b),
`lem:presheaf-map-parallel`). -/
theorem chosenFiller_of_not_parallel (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (U : Table) {m : Nat} (c c' : (tableRep E.ext U).val.Cell m)
    (hn : ¬ Parallel E.ext m c c') : chosenFiller χ ι U c c' = (extensionOps χ ι).identity _ c :=
  dite_eq_right (fun h => Exists.elim h (fun _ hc₀ => Exists.elim hc₀ (fun _ hl => hn
    (parallel_of_eq (parallel_truncRep E.ext U (m + 1) (parallel_repCompareCell ι.map _ hl.1.1))
      hl.2.1 hl.2.2))))

/-- **Chosen fillers read at given pairs** (blueprint `lem:chosen-filler-lifts` (a)). Let `Θ` be
a globular completion, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of `𝒜`,
`E` a presented extension over `Θ`, `(υ, γ) : 𝒜 → E` a morphism of presented extensions, `U` a
table, `m ≥ 0` and `V = U_{≤m+1}`. Let `(c₀, c'₀)` be an admissible pair of `m`-cells of `D^V_𝒜`,
and put `c = ϱ̂_{m+1}(υ(c₀))` and `c' = ϱ̂_{m+1}(υ(c'₀))`. Then
`fill_U(c, c') = ϱ̂_{m+1}(υ(χ_V(c₀, c'₀)))`. -/
theorem chosenFiller_of (hΘ : IsCompletion Θ) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat}
    (c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m)
    (h₀ : IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀') :
    chosenFiller χ ι U ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀))
        ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀'))
      = chosenFillerOf χ ι U c₀ c₀' h₀ := by
  -- The pair has the admissible lift `(c₀, c'₀)`, so case (1) of the definition applies; the lift
  -- picked by the definition is `(c₀, c'₀)` by `lem:truncated-formal-pairs` (b).
  have h : ∃ d₀ d₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m,
      IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) d₀ d₀' ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀)
          = (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀) ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀')
          = (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀') :=
    ⟨c₀, c₀', h₀, rfl, rfl⟩
  exact Eq.trans (chosenFiller_eq_of χ ι U _ _ h)
    (chosenFillerOf_congr χ ι U
      (truncated_unique hΘ ι U _ _ (Classical.choose_spec (Classical.choose_spec h)).2.1)
      (truncated_unique hΘ ι U _ _ (Classical.choose_spec (Classical.choose_spec h)).2.2) _ _)

/-! ### Chosen fillers fill (`lem:chosen-filler`) -/

/-- Let `Θ` be a globular completion, let the generators of `𝒜` have the dimension property, and let
`c`, `c'` be parallel `m`-cells of `D^U_E` over `im γ`. Then some admissible pair `(c₀, c₀')` of
`D^{U_{≤m+1}}_𝒜` has `ϱ̂_{m+1}(υ(c₀)) = c` and `ϱ̂_{m+1}(υ(c₀')) = c'`, by
`lem:truncated-formal-pairs` (a), (c) and `lem:table-truncate-dim`. The first step of the proof of
`lem:chosen-filler`. -/
theorem exists_admissible_lift (hΘ : IsCompletion Θ)
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (ι : PresentedExt.Hom 𝓐 E) (U : Table)
    {m : Nat} (c c' : (tableRep E.ext U).val.Cell m) (hp : Parallel E.ext m c c')
    (hc : IsOverFormal ι ⟨m, c⟩) (hc' : IsOverFormal ι ⟨m, c'⟩) :
    ∃ c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m,
      IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀' ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀) = c ∧
        (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀') = c' :=
  Exists.elim (exists_truncated hΘ hA ι U c hc) (fun c₀ h₀ =>
    Exists.elim (exists_truncated hΘ hA ι U c' hc') (fun c₀' h₀' =>
      ⟨c₀, c₀', ⟨parallel_of_truncated hΘ ι U c₀ c₀' (parallel_of_eq hp h₀.symm h₀'.symm),
        Table.dim_truncate_le U (m + 1)⟩, h₀, h₀'⟩))

/-- For an admissible pair `(c₀, c'₀)` of `m`-cells of `D^V_𝒜`, `V = U_{≤m+1}`, the cell
`ϱ̂_{m+1}(υ(χ_V(c₀, c'₀)))` runs from `ϱ̂_{m+1}(υ(c₀))` to `ϱ̂_{m+1}(υ(c'₀))`. It is part (a) of
`lem:chosen-filler` before the lifts are identified with `c`, `c'`. -/
theorem chosenFillerOf_src_tgt (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (U : Table) {m : Nat} (c₀ c₀' : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell m)
    (h₀ : IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) c₀ c₀') :
    (tableRep E.ext U).val.src (chosenFillerOf χ ι U c₀ c₀' h₀)
        = (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀) ∧
      (tableRep E.ext U).val.tgt (chosenFillerOf χ ι U c₀ c₀' h₀)
        = (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ c₀') := by
  -- The filler `χ_V(c₀, c'₀)` runs from `c₀` to `c'₀`, and both the image along `υ` and `ϱ̂_{m+1}`
  -- commute with sources and targets.
  have hspec := (χ _ m c₀ c₀' h₀).is_filler
  refine ⟨?_, ?_⟩
  · refine Eq.trans (Presheaf.map_src (truncRep E.ext U (m + 1)) _).symm ?_
    refine congrArg (fun t => (truncRep E.ext U (m + 1)).app _ t) ?_
    exact Eq.trans (repCompareCell_src ι.map _ _).symm (congrArg (repCompareCell ι.map _) hspec.left)
  · refine Eq.trans (Presheaf.map_tgt (truncRep E.ext U (m + 1)) _).symm ?_
    refine congrArg (fun t => (truncRep E.ext U (m + 1)).app _ t) ?_
    exact Eq.trans (repCompareCell_tgt ι.map _ _).symm (congrArg (repCompareCell ι.map _) hspec.right)

/-- **Chosen fillers fill**, the source (blueprint `lem:chosen-filler` (a)). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`(υ, γ) : 𝒜 → E` a morphism of presented extensions, `U` a table, `m ≥ 0`, and `c`, `c'` parallel
`m`-cells of `D^U_E`, both over `im γ`. Then `s(fill_U(c, c')) = c`. -/
theorem chosenFiller_src (hΘ : IsCompletion Θ) (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat}
    (c c' : (tableRep E.ext U).val.Cell m) (hp : Parallel E.ext m c c')
    (hc : IsOverFormal ι ⟨m, c⟩) (hc' : IsOverFormal ι ⟨m, c'⟩) :
    (tableRep E.ext U).val.src (chosenFiller χ ι U c c') = c := by
  have h := exists_admissible_lift hΘ hA ι U c c' hp hc hc'
  rw [chosenFiller_eq_of χ ι U c c' h]
  exact Eq.trans (chosenFillerOf_src_tgt χ ι U _ _ _).left
    (Classical.choose_spec (Classical.choose_spec h)).2.1

/-- **Chosen fillers fill**, the target (blueprint `lem:chosen-filler` (a)). Under the
hypotheses of `chosenFiller_src`, `t(fill_U(c, c')) = c'`. -/
theorem chosenFiller_tgt (hΘ : IsCompletion Θ) (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat}
    (c c' : (tableRep E.ext U).val.Cell m) (hp : Parallel E.ext m c c')
    (hc : IsOverFormal ι ⟨m, c⟩) (hc' : IsOverFormal ι ⟨m, c'⟩) :
    (tableRep E.ext U).val.tgt (chosenFiller χ ι U c c') = c' := by
  have h := exists_admissible_lift hΘ hA ι U c c' hp hc hc'
  rw [chosenFiller_eq_of χ ι U c c' h]
  exact Eq.trans (chosenFillerOf_src_tgt χ ι U _ _ _).right
    (Classical.choose_spec (Classical.choose_spec h)).2.2

/-- **Chosen fillers are over the formal coherences** (blueprint `lem:chosen-filler` (b)).
Under the hypotheses of `chosenFiller_src`, the chosen filler `fill_U(c, c')` is over `im γ`. -/
theorem isOverFormal_chosenFiller (hΘ : IsCompletion Θ)
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat} (c c' : (tableRep E.ext U).val.Cell m)
    (hp : Parallel E.ext m c c') (hc : IsOverFormal ι ⟨m, c⟩) (hc' : IsOverFormal ι ⟨m, c'⟩) :
    IsOverFormal ι ⟨m + 1, chosenFiller χ ι U c c'⟩ := by
  rw [chosenFiller_eq_of χ ι U c c' (exists_admissible_lift hΘ hA ι U c c' hp hc hc')]
  -- The image `υ(χ_V(c₀, c'₀))` is over `im γ` (`lem:faces-over-image` (a)), and `ϱ̂_{m+1}` keeps
  -- cells over `im γ` (`lem:truncation-over`).
  exact E.isOver_truncRep hΘ (FormalGen ι) U (m + 1) _ (ι.isOver_repCompare hΘ _ _)

/-! ### Chosen fillers of admissible pairs (`lem:chosen-filler-low`) -/

/-- Let `V = U` be equal tables and `f : D^V_E → D^U_E` a morphism of models that sends the main
disk of `D^V_E` at every position `i` to a cell equal to it along `V = U`. Then `f` sends every
cell `x` of `D^V_E` to a cell equal to `x` along `V = U`. This is the form of
`thm:table-representable-families` (c) used in the proof of `truncRep_heq_of_dim_le`. -/
theorem heq_of_tableDisk_heq (E : GlobularExtension) {V U : Table} (h : V = U)
    (f : (modelCat E).Hom (tableRep E V) (tableRep E U))
    (hf : ∀ i : Fin (V.width + 1), HEq (f.app _ (tableDisk E V i)) (tableDisk E V i))
    {k : Nat} (x : (tableRep E V).val.Cell k) : HEq (f.app _ x) x := by
  subst h
  -- After the substitution, `f` and the identity agree on the main disks, and the chosen cocone is
  -- a colimit cocone (`lem:chosen-cocone-colimit`), so `f` is the identity.
  have hid : f = (modelCat E).id _ :=
    hom_ext_legs (chosenCocone_isColimit E _) f ((modelCat E).id _) (fun i => eq_of_heq (hf i))
  rw [hid]
  exact HEq.rfl

/-- For equal tables `V = U`, the main disks of `D^V_E` and `D^U_E` at positions with the same value
are equal along `V = U`. An auxiliary lemma of `truncRep_heq_of_dim_le`. -/
theorem tableDisk_heq (E : GlobularExtension) {V U : Table} (h : V = U) (i : Fin (V.width + 1))
    (i' : Fin (U.width + 1)) (hi : i.val = i'.val) : HEq (tableDisk E V i) (tableDisk E U i') := by
  subst h
  have hii : i = i' := Fin.eq_of_val_eq hi
  subst hii
  exact HEq.rfl

/-- Cells of `[U]` of dimensions `n = n'` that are equal along `n = n'` have generating cells in
`D^U_E` equal along `n = n'`. An auxiliary lemma of `truncRep_heq_of_dim_le`. -/
theorem tableGen_heq (E : GlobularExtension) (U : Table) {n n' : Nat} (hn : n = n')
    (x : U.Cells n) (x' : U.Cells n') (hx : HEq x x') :
    HEq ((tableGen E U).app n x) ((tableGen E U).app n' x') := by
  subst hn
  have hxx : x = x' := eq_of_heq hx
  subst hxx
  exact HEq.rfl

/-- When `n = a_j`, the `n`-cell `[L_j, σ^=_{n,a_j}]` of `[U]` is the main disk `m_j`, along the
equality `n = a_j`, because `σ^=_{a,a} = id_a` (`Globe.sourceOrId_self`). This is the computation
`x_e = m_e` of the terms of the truncation family in `rem:table-truncate-low-identity`. -/
theorem cell_sourceOrId_heq_disk (U : Table) (j j' : Fin (U.width + 1)) (hj : j = j') (n : Nat)
    (hle : n ≤ U.label (Sum.inl j)) (hn : n = U.label (Sum.inl j')) :
    HEq (U.cell (Sum.inl j) (Globe.sourceOrId n _ hle)) (U.disk j') := by
  subst hj
  subst hn
  rw [Globe.sourceOrId_self]
  exact HEq.rfl

/-- **The truncation morphism at a table of small dimension is the identity.** Let `E` be a globular
extension, `U` a table and `q` a natural number with `dim U ≤ q`. Then `U_{≤q} = U`
(`lem:table-truncate-low` (b)), and the truncation morphism `ϱ̂_q : D^{U_{≤q}}_E → D^U_E` sends
every cell `x` to a cell equal to `x` along `U_{≤q} = U`. This is the first step of the blueprint
proof of `lem:chosen-filler-low`; it has no label of its own. -/
theorem truncRep_heq_of_dim_le (E : GlobularExtension) (U : Table) {q : Nat} (hU : U.dim ≤ q)
    {k : Nat} (x : (tableRep E (U.truncate q)).val.Cell k) :
    HEq ((truncRep E U q).app _ x) x := by
  have hV : U.truncate q = U := U.truncate_eq_self hU
  -- By `heq_of_tableDisk_heq` it suffices that `ϱ̂_q` sends the main disk at `i` to the main disk
  -- at `i`. First, `i` is a position of `U` kept at itself (`lem:table-truncate-low` (a)).
  refine heq_of_tableDisk_heq E hV (truncRep E U q) (fun i => ?_) x
  have hw : (U.truncate q).width = U.width := congrArg Table.width hV
  have hi : i.val < U.width + 1 := Eq.subst (motive := fun w => i.val < w + 1) hw i.isLt
  have hk : U.keptPos q i.val = i.val := U.keptPos_eq_self hU hi
  have hj : (⟨U.keptPos q i.val, U.keptPos_lt_succ_width q i.val⟩ : Fin (U.width + 1)) = ⟨i.val, hi⟩ :=
    Fin.eq_of_val_eq hk
  -- Next, the truncated label `min(a_i, q)` is `a_i`, since `a_i ≤ dim U ≤ q`.
  have hn : min (U.longAt (U.keptPos q i.val)) q = U.label (Sum.inl ⟨i.val, hi⟩) := by
    rw [hk, Nat.min_eq_left (Nat.le_trans (U.longAt_le_dim i.val) hU), U.longAt_of_lt hi]
  -- So the term of the truncation family at `i` is `m_i`, and `ϱ̂_q` sends the main disk at `i` to
  -- the generating cell of `m_i` (`lem:truncation-morphism-cells` (b)), which is the main disk of
  -- `D^U_E` at `i` (`lem:table-cell-leg`).
  have hcell : HEq (U.truncCell q i) (U.disk ⟨i.val, hi⟩) :=
    cell_sourceOrId_heq_disk U _ _ hj _ (U.truncate_long_le q i.val) hn
  have hgen : HEq ((tableGen E U).app _ (U.truncCell q i)) ((tableGen E U).app _ (U.disk ⟨i.val, hi⟩)) :=
    tableGen_heq E U hn _ _ hcell
  rw [truncRep_tableDisk E U q i]
  refine HEq.trans hgen ?_
  rw [tableGen_disk U ⟨i.val, hi⟩]
  exact (tableDisk_heq E hV i ⟨i.val, hi⟩ rfl).symm

/-- For equal tables `V = U`, every cell of `D^U_E` is equal, along `V = U`, to a cell of `D^V_E`.
It reads the cells `c₀`, `c'₀` of `chosenFiller_of_dim_le` as cells of `D^{U_{≤m+1}}_𝒜`. -/
theorem exists_heq_cell (E : GlobularExtension) {V U : Table} (h : V = U) {k : Nat}
    (c : (tableRep E U).val.Cell k) : ∃ d : (tableRep E V).val.Cell k, HEq d c := by
  subst h
  exact ⟨c, HEq.rfl⟩

/-- For equal tables `V = U`, cells of `D^V_E` and `D^U_E` equal along `V = U` have images under a
morphism `σ` of globular extensions equal along `V = U`. Auxiliary to `chosenFiller_of_dim_le`. -/
theorem repCompareCell_heq {E E' : GlobularExtension} (σ : GlobularFunctor E E') {V U : Table}
    (h : V = U) {k : Nat} (d : (tableRep E V).val.Cell k) (c : (tableRep E U).val.Cell k)
    (hd : HEq d c) : HEq (repCompareCell σ V d) (repCompareCell σ U c) := by
  subst h
  have hdc : d = c := eq_of_heq hd
  subst hdc
  exact HEq.rfl

/-- For equal tables `V = U`, two cells of `D^V_E` that are equal along `V = U` to a parallel pair
of `D^U_E` are parallel. An auxiliary lemma of `chosenFiller_of_dim_le`. -/
theorem parallel_of_heq {E : GlobularExtension} {V U : Table} (h : V = U) {k : Nat}
    (d d' : (tableRep E V).val.Cell k) (c c' : (tableRep E U).val.Cell k) (hd : HEq d c)
    (hd' : HEq d' c') (hp : Parallel E k c c') : Parallel E k d d' := by
  subst h
  have hdc : d = c := eq_of_heq hd
  have hdc' : d' = c' := eq_of_heq hd'
  subst hdc
  subst hdc'
  exact hp

/-- For equal tables `V = U`, admissible pairs `(d, d')` of `m`-cells of `D^V_𝒜` and
`(c, c')` of `D^U_𝒜` equal to each other along `V = U`, the cells `υ(χ_V(d, d'))` and
`υ(χ_U(c, c'))` are equal along `V = U`. Auxiliary to `chosenFiller_of_dim_le`. -/
theorem repCompareCell_contraction_heq (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) {V U : Table} (h : V = U) {m : Nat}
    (d d' : (tableRep 𝓐.ext V).val.Cell m) (c c' : (tableRep 𝓐.ext U).val.Cell m)
    (hd : HEq d c) (hd' : HEq d' c') (hpd : IsAdmissiblePair 𝓐.ext V d d')
    (hpc : IsAdmissiblePair 𝓐.ext U c c') :
    HEq (repCompareCell ι.map V (χ V m d d' hpd).cell) (repCompareCell ι.map U (χ U m c c' hpc).cell) := by
  subst h
  have hdc : d = c := eq_of_heq hd
  have hdc' : d' = c' := eq_of_heq hd'
  subst hdc
  subst hdc'
  exact HEq.rfl

/-- **Chosen fillers of admissible pairs** (blueprint `lem:chosen-filler-low`). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of `𝒜`, `E`
a presented extension over `Θ`, `(υ, γ) : 𝒜 → E` a morphism of presented extensions, `m ≥ 0`, `U` a
table and `(c₀, c'₀)` an admissible pair of `m`-cells of `D^U_𝒜` (so `dim U ≤ m + 1`). Then
`fill_U(υ(c₀), υ(c'₀)) = υ(χ_U(c₀, c'₀))`. -/
theorem chosenFiller_of_dim_le (hΘ : IsCompletion Θ) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {m : Nat} (c₀ c₀' : (tableRep 𝓐.ext U).val.Cell m)
    (h : IsAdmissiblePair 𝓐.ext U c₀ c₀') :
    chosenFiller χ ι U (repCompareCell ι.map U c₀) (repCompareCell ι.map U c₀')
      = repCompareCell ι.map U (χ U m c₀ c₀' h).cell := by
  -- Put `V = U_{≤m+1}`, so that `V = U` (`lem:table-truncate-low` (b)), and read `c₀`, `c'₀` as
  -- cells `d₀`, `d'₀` of `D^V_𝒜`.
  have hV : U.truncate (m + 1) = U := U.truncate_eq_self h.2
  refine Exists.elim (exists_heq_cell 𝓐.ext hV c₀) (fun d₀ hd₀ => ?_)
  refine Exists.elim (exists_heq_cell 𝓐.ext hV c₀') (fun d₀' hd₀' => ?_)
  have hp₀ : IsAdmissiblePair 𝓐.ext (U.truncate (m + 1)) d₀ d₀' :=
    ⟨parallel_of_heq hV d₀ d₀' c₀ c₀' hd₀ hd₀' h.1, Table.dim_truncate_le U (m + 1)⟩
  -- Since `ϱ̂_{m+1}` is the identity (`truncRep_heq_of_dim_le`), `ϱ̂_{m+1}(υ(d₀)) = υ(c₀)` and
  -- `ϱ̂_{m+1}(υ(d'₀)) = υ(c'₀)`.
  have ha : (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀) = repCompareCell ι.map U c₀ :=
    eq_of_heq (HEq.trans (truncRep_heq_of_dim_le E.ext U h.2 _)
      (repCompareCell_heq ι.map hV d₀ c₀ hd₀))
  have ha' : (truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀')
      = repCompareCell ι.map U c₀' :=
    eq_of_heq (HEq.trans (truncRep_heq_of_dim_le E.ext U h.2 _)
      (repCompareCell_heq ι.map hV d₀' c₀' hd₀'))
  -- So the chosen filler is read at the lifts `d₀`, `d'₀` (`lem:chosen-filler-lifts`).
  have h1 : chosenFiller χ ι U ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀))
      ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀'))
        = chosenFillerOf χ ι U d₀ d₀' hp₀ :=
    chosenFiller_of hΘ χ ι U d₀ d₀' hp₀
  -- That value is `υ(χ_U(c₀, c'₀))`, again because `ϱ̂_{m+1}` is the identity.
  have h2 : chosenFillerOf χ ι U d₀ d₀' hp₀ = repCompareCell ι.map U (χ U m c₀ c₀' h).cell :=
    eq_of_heq (HEq.trans (truncRep_heq_of_dim_le E.ext U h.2
        (repCompareCell ι.map _ (χ _ m d₀ d₀' hp₀).cell))
      (repCompareCell_contraction_heq χ ι hV d₀ d₀' c₀ c₀' hd₀ hd₀' hp₀ h))
  have h3 : chosenFiller χ ι U (repCompareCell ι.map U c₀) (repCompareCell ι.map U c₀')
      = chosenFiller χ ι U ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀))
          ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ d₀')) := by
    rw [ha, ha']
  exact Eq.trans h3 (Eq.trans h1 h2)

end AraCoherator

end HomotopyHypothesis.Globular
