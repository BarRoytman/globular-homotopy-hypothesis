import HomotopyHypothesis.PresentedComplexes.RelNormalForm
import HomotopyHypothesis.Coherator.FacesAndElements

/-!
# The chosen normal form, the rank and induction on cells over the base

This file formalizes the subsection "The chosen normal form, the rank and induction on cells" of
the section "Generated cells and the normal form" (`sec:presentedcomplexes-normalform`) of the
blueprint chapter "Complexes over a presented extension". Throughout, `Θ` is a globular
completion, `E` a presented extension over `Θ`, and `Q` a presentation of a morphism of models
`i : X → Y` of `E` as a relative cell complex.

Since the value map relative to the base `val_Q` is a bijection (`thm:relative-normal-form` (a)),
every cell `y` of `Y` has exactly one preimage, its normal form relative to the base
(`PresentedExt.relNfOf`, `def:relative-cell-normal-form`), chosen by the axiom of choice:
`inl (k, x)` with `y = i(x)`, `inr (inl a)` with `y = z_a`, or `inr (inr (T, n, W, u))` with
`y = W[u]` and `u` not factoring through `i`. The theorems `relNfMap_relNfOf` and
`relNfOf_relNfMap` say that it is the inverse of `val_Q`; they are the specification stated in the
proof of `def:relative-cell-normal-form` and have no node of their own. The rank relative to the
base (`PresentedExt.relRank`, `def:relative-rank`) is a function with the properties of
`thm:relative-normal-form` (b), chosen once; `relRank_spec` states them. Induction on the cells of
`Y` over the base (`PresentedExt.rel_cell_induction`, `lem:relative-cell-induction`) has one case
for each kind of cell, and the case of the old cells assumes nothing about smaller cells. The
source, the target and every proper face of a cell outside the base have smaller rank
(`PresentedExt.relRank_src_tgt_lt`, `PresentedExt.relRank_cellFace_lt`, `lem:relative-rank-faces`).
The formalization follows the blueprint.

Two consequences of the uniqueness in `thm:relative-normal-form` (a) close the file; they have no
blueprint node and are the steps that the proofs of `lem:subterm-basic` and `cor:subterm-over`
take from the normal form. A generated cell `W[f]`, for any morphism `f`, is not an attached cell
(`PresentedExt.generated_ne_cellOf`): if `f = i ∘ v` it is the old cell `i(W[v])`
(`lem:generated-cell-natural` (a)), and otherwise it is the generated cell of `(T, n, W, f)`. A
generated cell `W[f]` with `f` not factoring through `i` determines `(T, n, W, f)`
(`PresentedExt.eq_of_generated_eq`).

## Background

The value map `val_Q` (`PresentedExt.relNfMap`) and the set `G(i)` (`PresentedExt.RelGenIdx`) of
its generated indices are defined in `RelNormalForm.lean` (`def:relative-normal-form-map`); a
morphism `u : D^T → Y` factors through `i` (`FactorsThrough i u`, `FactorBase.lean`,
`def:factors-through`) if `u = i ∘ v` for some `v`. A presented extension `E` has generators
`E.Gen T n` and generated cells `E.generated W u = W[u]` (`def:presented-extension`,
`def:generated-cell`); `Q.Idx` and `Q.cellOf a = (k, z_a)` are the index set and the attached
cells of `Q` (`Models/Complex.lean`, `def:presentation-index`). The image `im i` of `i` is
`SubPresheaf.range i` (`def:sub-presheaf-preimage` (2)). `cellFace Y.val hj ε y` is the face
`s_j(y)` (`ε = σ`) or `t_j(y)` (`ε = τ`) of a `k`-cell `y` in dimension `j < k`
(`Coherator/FacesAndElements.lean`, `def:iterated-face`).
-/
set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The normal form of a cell relative to the base** (blueprint `def:relative-cell-normal-form`).
For a globular completion `Θ`, a presented extension `E` over `Θ`, a presentation `Q` of a
morphism of models `i : X → Y` of `E` as a relative cell complex and a cell `y` of `Y` (of any
dimension), the preimage of `y` under the value map `val_Q`, chosen by the axiom of choice from the
surjectivity of `val_Q` (`thm:relative-normal-form` (a)). -/
noncomputable def PresentedExt.relNfOf (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i)
    (y : Σ k : Nat, Y.val.Cell k) : Sum (Σ k : Nat, X.val.Cell k) (Sum Q.Idx (E.RelGenIdx i)) :=
  Classical.choose ((E.relNfMap_bijective hΘ Q).2 y)

/-- The value map `val_Q` sends the normal form of `y` relative to the base back to `y` (proof of
`def:relative-cell-normal-form`; no node of its own). Hypotheses as for `relNfOf`. -/
theorem PresentedExt.relNfMap_relNfOf (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i)
    (y : Σ k : Nat, Y.val.Cell k) : E.relNfMap Q (E.relNfOf hΘ Q y) = y :=
  Classical.choose_spec ((E.relNfMap_bijective hΘ Q).2 y)

/-- The normal form of `val_Q(c)` relative to the base is `c`, for every element `c` of the source
of `val_Q`, by the injectivity of `val_Q` (proof of `def:relative-cell-normal-form`; no node of its
own). Read at the three summands: the normal form of `i(x)` is `x`, that of `z_a` is `a`, and that
of `W[u]`, `u` not factoring through `i`, is `(T, n, W, u)`. Hypotheses as for `relNfOf`. -/
theorem PresentedExt.relNfOf_relNfMap (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i)
    (c : Sum (Σ k : Nat, X.val.Cell k) (Sum Q.Idx (E.RelGenIdx i))) :
    E.relNfOf hΘ Q (E.relNfMap Q c) = c :=
  (E.relNfMap_bijective hΘ Q).1 (E.relNfMap_relNfOf hΘ Q (E.relNfMap Q c))

/-- **The rank relative to the base** (blueprint `def:relative-rank`). For a globular completion
`Θ`, a presented extension `E` over `Θ` and a presentation `Q` of a morphism of models `i : X → Y`
of `E` as a relative cell complex, a function `ρ : Cell(Y) → ℕ` with the three properties of
`thm:relative-normal-form` (b), chosen once by the axiom of choice; `relRank_spec` states them. -/
noncomputable def PresentedExt.relRank (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    (Σ k : Nat, Y.val.Cell k) → Nat :=
  Classical.choose (E.exists_relRank hΘ Q)

/-- **The properties of the rank relative to the base** (blueprint `def:relative-rank`). Under the
hypotheses of `relRank`, the rank `ρ`: (1) vanishes at a `k`-cell `y` exactly when `y = i(x)` for a
`k`-cell `x` of `X`; (2) decreases from an attached cell `z_a` of positive dimension to its source
and its target; (3) decreases from a generated cell `W[u]`, `u : D^T → Y` not factoring through
`i`, to every member `u(e)`, to its source and to its target. -/
theorem PresentedExt.relRank_spec (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    (∀ (k : Nat) (y : Y.val.Cell k),
        E.relRank hΘ Q ⟨k, y⟩ = 0 ↔ ∃ x : X.val.Cell k, i.app _ x = y) ∧
      (∀ (a : Q.Idx) (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
        E.relRank hΘ Q ⟨m, Y.val.src y⟩ < E.relRank hΘ Q ⟨m + 1, y⟩ ∧
          E.relRank hΘ Q ⟨m, Y.val.tgt y⟩ < E.relRank hΘ Q ⟨m + 1, y⟩) ∧
      ∀ (T : Table) (n : Nat) (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) Y),
        (¬ FactorsThrough i u) →
        (∀ (k : Nat) (e : T.Cells k),
          E.relRank hΘ Q ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩
            < E.relRank hΘ Q ⟨n + 1, E.generated W u⟩) ∧
        E.relRank hΘ Q ⟨n, Y.val.src (E.generated W u)⟩
            < E.relRank hΘ Q ⟨n + 1, E.generated W u⟩ ∧
        E.relRank hΘ Q ⟨n, Y.val.tgt (E.generated W u)⟩
            < E.relRank hΘ Q ⟨n + 1, E.generated W u⟩ :=
  Classical.choose_spec (E.exists_relRank hΘ Q)

/-- **Induction on cells over the base** (blueprint `lem:relative-cell-induction`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `Q` a presentation of a morphism of models
`i : X → Y` of `E` as a relative cell complex and `P` a property of the cells of `Y` (of any
dimension). Suppose that (1) `P(i(x))` holds for every cell `x` of `X` (`hbase`); (2) for every
index `a`, `P` holds at `z_a` provided it holds at the source and the target of `z_a` whenever
`z_a` has positive dimension (`hatt`); (3) for every table `T`, every `n`, every `W ∈ Gen_{T,n}` and
every `u : D^T → Y` that does not factor through `i`, `P(W[u])` holds provided `P` holds at every
member `u(e)`, at the source and at the target of `W[u]` (`hgen`). Then `P` holds at every cell of
`Y`. -/
theorem PresentedExt.rel_cell_induction (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i)
    (P : (Σ k : Nat, Y.val.Cell k) → Prop)
    (hbase : ∀ (k : Nat) (x : X.val.Cell k), P ⟨k, i.app _ x⟩)
    (hatt : ∀ a : Q.Idx, (∀ (m : Nat) (y : Y.val.Cell (m + 1)),
      Q.cellOf a = ⟨m + 1, y⟩ → P ⟨m, Y.val.src y⟩ ∧ P ⟨m, Y.val.tgt y⟩) → P (Q.cellOf a))
    (hgen : ∀ (T : Table) (n : Nat) (W : E.Gen T n)
      (u : (modelCat E.ext).Hom (tableRep E.ext T) Y),
      (¬ FactorsThrough i u) →
      (∀ (k : Nat) (e : T.Cells k), P ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩) →
        P ⟨n, Y.val.src (E.generated W u)⟩ → P ⟨n, Y.val.tgt (E.generated W u)⟩ →
          P ⟨n + 1, E.generated W u⟩)
    (y : Σ k : Nat, Y.val.Cell k) : P y := by
  -- Induction on `N`: `P` holds at every cell of rank less than `N` (the rank of
  -- def:relative-rank).
  suffices h : ∀ (N : Nat) (y : Σ k : Nat, Y.val.Cell k), E.relRank hΘ Q y < N → P y from
    h _ y (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => exact fun y hy => absurd hy (Nat.not_lt_zero _)
  | succ N ih =>
    intro y hy
    -- The cell `y` is `val_Q(c)` for some `c` (thm:relative-normal-form (a)); one case per summand.
    refine Exists.elim ((E.relNfMap_bijective hΘ Q).2 y) (fun c hc => ?_)
    subst hc
    cases c with
    | inl x =>
      cases x with
      | mk k x => exact hbase k x
    | inr c =>
      cases c with
      | inl a =>
        refine hatt a (fun m y hy' => ?_)
        have h2 : E.relRank hΘ Q ⟨m + 1, y⟩ < N + 1 := by
          rw [← hy']
          exact hy
        have h3 := (E.relRank_spec hΘ Q).2.1 a m y hy'
        exact ⟨ih _ (Nat.lt_of_lt_of_le h3.1 (Nat.le_of_lt_succ h2)),
          ih _ (Nat.lt_of_lt_of_le h3.2 (Nat.le_of_lt_succ h2))⟩
      | inr t =>
        cases t with
        | mk T t =>
          cases t with
          | mk n t =>
            cases t with
            | mk W u =>
              have hs := (E.relRank_spec hΘ Q).2.2 T n W u.val u.property
              exact hgen T n W u.val u.property
                (fun k e => ih _ (Nat.lt_of_lt_of_le (hs.1 k e) (Nat.le_of_lt_succ hy)))
                (ih _ (Nat.lt_of_lt_of_le hs.2.1 (Nat.le_of_lt_succ hy)))
                (ih _ (Nat.lt_of_lt_of_le hs.2.2 (Nat.le_of_lt_succ hy)))

/-- **Faces of cells outside the base have smaller rank**, part (a) (blueprint
`lem:relative-rank-faces` (a)). Let `Θ` be a globular completion, `E` a presented extension over
`Θ` and `Q` a presentation of a morphism of models `i : X → Y` of `E` as a relative cell complex,
with rank `ρ` relative to the base. For every `m ≥ 0` and every `(m+1)`-cell `y` of `Y` outside
`im i`: `ρ(s(y)) < ρ(y)` and `ρ(t(y)) < ρ(y)`. -/
theorem PresentedExt.relRank_src_tgt_lt (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) {m : Nat}
    (y : Y.val.Cell (m + 1)) (hy : ¬ (SubPresheaf.range i).mem _ y) :
    E.relRank hΘ Q ⟨m, Y.val.src y⟩ < E.relRank hΘ Q ⟨m + 1, y⟩ ∧
      E.relRank hΘ Q ⟨m, Y.val.tgt y⟩ < E.relRank hΘ Q ⟨m + 1, y⟩ := by
  -- By thm:relative-normal-form (a), `y` is an old, an attached or a generated cell.
  refine Exists.elim ((E.relNfMap_bijective hΘ Q).2 ⟨m + 1, y⟩) (fun c hc => ?_)
  cases c with
  | inl x =>
    -- An old cell `i(x)` lies in the base, against the hypothesis.
    cases x with
    | mk k x =>
      cases hc
      exact absurd ⟨x, rfl⟩ hy
  | inr c =>
    cases c with
    | inl a => exact (E.relRank_spec hΘ Q).2.1 a m y hc
    | inr g =>
      cases g with
      | mk T g =>
        cases g with
        | mk n g =>
          cases g with
          | mk W u =>
            cases hc
            exact ((E.relRank_spec hΘ Q).2.2 T _ W u.val u.property).2

/-- **Faces of cells outside the base have smaller rank**, part (b) (blueprint
`lem:relative-rank-faces` (b)). Under the hypotheses of part (a): for every `k ≥ 0`, every `k`-cell
`y` of `Y` outside `im i`, every `j < k` and both labels `ε`, the face `s_j(y)` or `t_j(y)` has rank
less than `ρ(y)`. -/
theorem PresentedExt.relRank_cellFace_lt (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    ∀ {k : Nat} (y : Y.val.Cell k), ¬ (SubPresheaf.range i).mem _ y →
      ∀ {j : Nat} (hj : j < k) (ε : Globe.Face),
        E.relRank hΘ Q ⟨j, cellFace Y.val hj ε y⟩ < E.relRank hΘ Q ⟨k, y⟩ := by
  -- Induction on `k`.
  intro k
  induction k with
  | zero => exact fun _ _ j hj => absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro y hy j hj ε
    have hst := E.relRank_src_tgt_lt hΘ Q y hy
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hjm =>
      -- `j < m`: the face of `y` in dimension `j` is that of `s(y)` (lem:iterated-face-face).
      have h₁ : cellFace Y.val hj ε y = cellFace Y.val hjm ε (Y.val.src y) :=
        (cellFace_cellFace Y.val hjm (Nat.lt_succ_self m) ε Globe.Face.sigma y).symm
      rw [h₁]
      by_cases hs : (SubPresheaf.range i).mem _ (Y.val.src y)
      · -- `s(y)` in the base: so is its face, of rank `0 < ρ(y)`.
        have hmem : (SubPresheaf.range i).mem _ (cellFace Y.val hjm ε (Y.val.src y)) :=
          (SubPresheaf.range i).restrict_mem (E.ext.incl.map (Globe.face j m hjm ε)) hs
        have h0 : E.relRank hΘ Q ⟨j, cellFace Y.val hjm ε (Y.val.src y)⟩ = 0 :=
          ((E.relRank_spec hΘ Q).1 j _).mpr hmem
        rw [h0]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hst.1
      · -- Otherwise the induction hypothesis at `s(y)` and part (a).
        exact Nat.lt_trans (ih (Y.val.src y) hs hjm ε) hst.1
    | inr hjm =>
      -- `j = m`: the faces are `s(y)` and `t(y)`, part (a).
      subst hjm
      cases ε with
      | sigma => exact hst.1
      | tau => exact hst.2

/-! ### Two consequences of the uniqueness in the normal form -/

/-- A generated cell is not an attached cell (a consequence of `thm:relative-normal-form` (a); no
node of its own). Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `Q` a
presentation of a morphism of models `i : X → Y` of `E` as a relative cell complex, `W ∈ Gen_{T,n}`
a generator, `f : D^T → Y` a morphism of models and `a` an index of `Q`. Then
`(n + 1, W[f]) ≠ (k, z_a)`. If `f = i ∘ v`, the cell `W[f] = i(W[v])` is old
(`lem:generated-cell-natural` (a)); otherwise it is the generated cell of `(T, n, W, f)`. -/
theorem PresentedExt.generated_ne_cellOf (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) {T : Table}
    {n : Nat} (W : E.Gen T n) (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) (a : Q.Idx) :
    (⟨n + 1, E.generated W f⟩ : Σ k : Nat, Y.val.Cell k) ≠ Q.cellOf a := by
  intro h
  refine Classical.byCases (p := FactorsThrough i f) (fun hf => ?_) (fun hf => ?_)
  · refine Exists.elim hf (fun v hv => ?_)
    have h1 : E.relNfMap Q (Sum.inl ⟨n + 1, E.generated W v⟩)
        = E.relNfMap Q (Sum.inr (Sum.inl a)) := by
      show (⟨n + 1, i.app _ (E.generated W v)⟩ : Σ k : Nat, Y.val.Cell k) = Q.cellOf a
      rw [E.app_generated W i v, hv]
      exact h
    cases (E.relNfMap_bijective hΘ Q).1 h1
  · have h1 : E.relNfMap Q (Sum.inr (Sum.inr ⟨T, n, W, ⟨f, hf⟩⟩))
        = E.relNfMap Q (Sum.inr (Sum.inl a)) := h
    cases (E.relNfMap_bijective hΘ Q).1 h1

/-- A generated cell with a morphism that does not factor through the base determines its data (a
consequence of `thm:relative-normal-form` (a); no node of its own). Let `Θ`, `E`, `Q` and `i` be as
in `generated_ne_cellOf`, `W ∈ Gen_{T,n}` a generator and `f : D^T → Y` a morphism of models that
does not factor through `i`. If `(n' + 1, W'[f']) = (n + 1, W[f])` for a generator
`W' ∈ Gen_{T',n'}` and a morphism of models `f' : D^{T'} → Y`, then
`(T', n', W', f') = (T, n, W, f)`. -/
theorem PresentedExt.eq_of_generated_eq (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) {T : Table}
    {n : Nat} (W : E.Gen T n) (f : (modelCat E.ext).Hom (tableRep E.ext T) Y)
    (hf : ¬ FactorsThrough i f) {T' : Table} {n' : Nat} (W' : E.Gen T' n')
    (f' : (modelCat E.ext).Hom (tableRep E.ext T') Y)
    (h : (⟨n' + 1, E.generated W' f'⟩ : Σ k : Nat, Y.val.Cell k) = ⟨n + 1, E.generated W f⟩) :
    (⟨T', n', W', f'⟩ : Σ T : Table, Σ n : Nat, E.Gen T n ×
        (modelCat E.ext).Hom (tableRep E.ext T) Y) = ⟨T, n, W, f⟩ := by
  refine Classical.byCases (p := FactorsThrough i f') (fun hf' => ?_) (fun hf' => ?_)
  · -- `f' = i ∘ v`: the cell `W'[f'] = i(W'[v])` is old, and `W[f]` is not.
    refine Exists.elim hf' (fun v hv => ?_)
    have h1 : E.relNfMap Q (Sum.inl ⟨n' + 1, E.generated W' v⟩)
        = E.relNfMap Q (Sum.inr (Sum.inr ⟨T, n, W, ⟨f, hf⟩⟩)) := by
      show (⟨n' + 1, i.app _ (E.generated W' v)⟩ : Σ k : Nat, Y.val.Cell k)
        = ⟨n + 1, E.generated W f⟩
      rw [E.app_generated W' i v, hv]
      exact h
    cases (E.relNfMap_bijective hΘ Q).1 h1
  · -- Otherwise both are generated cells, and the value map is injective.
    have h1 : E.relNfMap Q (Sum.inr (Sum.inr ⟨T', n', W', ⟨f', hf'⟩⟩))
        = E.relNfMap Q (Sum.inr (Sum.inr ⟨T, n, W, ⟨f, hf⟩⟩)) := h
    have h2 := Sum.inr.inj (Sum.inr.inj ((E.relNfMap_bijective hΘ Q).1 h1))
    exact congrArg (fun g : E.RelGenIdx i => (⟨g.1, g.2.1, g.2.2.1, g.2.2.2.val⟩ :
      Σ T : Table, Σ n : Nat, E.Gen T n × (modelCat E.ext).Hom (tableRep E.ext T) Y)) h2

end HomotopyHypothesis.Globular
