import HomotopyHypothesis.NormalForm.CellTerms

/-!
# Terms of the cells of a relative cell complex: uniqueness, and heights

This file formalizes the uniqueness half and the assembled statement of thm:cell-terms (2), and
thm:cell-terms-height, of the section "Terms of the cells of a relative cell complex"
(`sec:normal-form-cell-terms`, chapter/normalforms/cellterms.tex) of the blueprint chapter "Normal
forms".

Let `Θ` and `D` be globular extensions, and `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g`, numbers
`d_g` and cells `φ_g` (def:presentation-generators). Let `σ = (T_g, c^g)_g` be a family of
globular sum structures on the arities (def:globular-sum-structure), with `m_g` the width of
`T_g`, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex. The results:

* over a completion, two reduced terms of `Q` with the same value are equal
  (`IsCompletion.cellTerm_eq_of_value`), so every cell of `Y` is the value of exactly one reduced
  term (thm:cell-terms, part (2): `IsCompletion.exists_unique_reduced_cellTerm`). With part (1)
  (`CellTerm.value_unique`, NormalForm/CellTerms.lean), "has the value" is a one-to-one
  correspondence between the reduced terms of `Q` that have a value and the cells of `Y`. The
  chapter states its other results of the form "exactly one, with unique data" as the
  bijectivity of a map (thm:normal-form, thm:cellular-morphisms). Here no map exists without
  choosing the element of every node by the axiom of choice, so the two parts state instead that
  the relation is the graph of a bijection;
* every term of `Q` has height at most `n` for some natural number `n` (thm:cell-terms-height,
  part (1): `CellTerm.exists_heightLE`), with no completion: every node has finitely many
  children (lem:term-height-finite). This is the sense in which every term is finite;
* over a completion, every reduced term with the value `y` has height at most `ρ(y)`, for every
  function `ρ` from the cells of `Y` to the natural numbers that is larger on a generated cell
  `φ_g^* w`, with `w` not in the image of `i`, than on the long components of `w`
  (thm:cell-terms-height, part (2): `IsCompletion.cellTerm_heightLE_of_hasValue`). Every rank of
  thm:normal-form-rank is such a function, by its part (b)(3) at the cells `u = c^g_{L_j}`; so is
  the stage rank for every presentation as in lem:normal-form-stage-rank, by its part (3). The
  bound refines the finiteness of part (1) and is not its reason: a term is finite because each
  of its nodes has finitely many children, while the ranks are what make every cell have a term,
  through lem:cell-induction.

As in NormalForm/CellTerms.lean, the results that assume a completion are declared as
`HomotopyHypothesis.Globular.IsCompletion.…`, and they have only this working form, with no
second name in NormalForm/Main.lean.

## Background

Recall from NormalForm/CellTermsDefs.lean the terms of `Q` (`CellTerm P σ Q`, def:cell-term):
old leaves `⌜x⌝` for the cells `x` of `X`, attached leaves `⌜s⌝` for the indices `s` of `Q`, and
nodes `g(t_0, …, t_{m_g})` with one child for each long vertex `L_j` of the zigzag of `T_g`. A
term has the value a cell `y` of `Y` (`CellTerm.HasValue P σ Q t y`) by the least relation such
that `⌜x⌝` has the value `i(x)`, `⌜s⌝` the attached cell `cell_Q(s)`, and `g(t_j)_j` the value
`φ_g^* w` whenever every `t_j` has the value `F(c^g_{L_j})^* w`, the long component
`Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w` of `w ∈ Y(F(a_g))`. A term is reduced
(`CellTerm.Reduced`, def:reduced-term) if it is a leaf, or a node whose children are reduced and
not all old leaves. Recall from Prerequisites/Terms.lean that a term has height at most `n`
(`t.HeightLE n`, def:term-height) by two rules: every leaf has height at most every `n`, and a node
has height at most `n + 1` when each of its children has height at most `n`. Recall from
Globular/Completion.lean that `IsCompletion Θ` says that `Θ` is a globular completion
(def:completion). A cell of `Y` of any dimension is a pair `⟨k, y⟩` of a number `k` and a `k`-cell
`y`; `i.app _ x` is `i(x)`, and `Y.val.restrict f w` is `f^* w`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}
  {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- The uniqueness half of blueprint thm:cell-terms (2): two reduced terms with the same value are
equal. The node names the assembled statement `IsCompletion.exists_unique_reduced_cellTerm`. Let `Θ`
be a globular completion (def:completion), `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g` and cells
`φ_g`, `σ = (T_g, c^g)_g` a family of globular sum structures on the arities, and `Q` a presentation
of a morphism of models `i : X → Y` of `D` as a relative cell complex. If `t` and `t'` are reduced
terms of `Q` (def:reduced-term) that both have the value `y` (def:cell-term), then `t = t'`. Proof:
induction on `t`, for every reduced `t'` and every cell `y`, with `nc_{P,Q}` the normal-form map of
cells (def:normal-cell-map). The value of a reduced term is `nc_{P,Q}` of its datum: `x` for an old
leaf `⌜x⌝`, `s` for an attached leaf `⌜s⌝`, and `(g, w)` for a node of element `w`. The last lies in
the third summand of the domain of `nc_{P,Q}` because `w` is not in the image of `i`
(lem:reduced-term-old (2)). The injectivity of `nc_{P,Q}` (thm:normal-form) gives `t` and `t'` the
same kind and the same datum; leaves are then equal. For nodes `g(t_j)_j` and `g(t'_j)_j` of the
same element `w`, the children `t_j` and `t'_j` are reduced and both have the value
`F(c^g_{L_j})^* w`, so `t_j = t'_j` by induction, and the nodes are equal. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellTerm_eq_of_value
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i) :
    ∀ (t t' : CellTerm P σ Q) (y : Σ k : Nat, Y.val.Cell k),
      CellTerm.Reduced P σ Q t → CellTerm.Reduced P σ Q t' →
      CellTerm.HasValue P σ Q t y → CellTerm.HasValue P σ Q t' y → t = t' := by
  have hinj : Function.Injective (normalCellMap P Q) := (hΘ.normalCellMap_bijective P Q).left
  -- The value of a reduced term is `nc_{P,Q}` of its datum: the cell `x` of an old leaf, the
  -- index `s` of an attached leaf, or the pair `(g, w)` of a node, `w` not old.
  have hdatum : ∀ (t : CellTerm P σ Q) (y : Σ k : Nat, Y.val.Cell k),
      CellTerm.Reduced P σ Q t → CellTerm.HasValue P σ Q t y →
      (∃ x, t = Term.leaf (Sum.inl x) ∧ y = normalCellMap P Q (Sum.inl x)) ∨
      (∃ s, t = Term.leaf (Sum.inr s) ∧ y = normalCellMap P Q (Sum.inr (Sum.inl s))) ∨
      (∃ (g : P.tower.Gen) (ts : Fin ((σ g).table.width + 1) → CellTerm P σ Q)
        (w : Y.val.obj (F.obj (P.genArity g))) (hw : ¬ ∃ x, i.app _ x = w),
        t = Term.node g ts ∧ y = normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hw⟩⟩)) ∧
        ∀ j, CellTerm.HasValue P σ Q (ts j)
          ⟨(σ g).table.label (Sum.inl j), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩) := by
    intro t y hred h
    cases t with
    | leaf l =>
      cases l with
      | inl x =>
        have hy : y = ⟨x.1, i.app _ x.2⟩ := CellTerm.value_old P σ Q h
        exact Or.inl ⟨x, rfl, hy⟩
      | inr s =>
        have hy : y = Q.cellOf s := CellTerm.value_att P σ Q h
        exact Or.inr (Or.inl ⟨s, rfl, hy⟩)
    | node g ts =>
      obtain ⟨w, hy, hw⟩ := CellTerm.value_node P σ Q h
      have hwn : ¬ ∃ x, i.app _ x = w := hΘ.cellTerm_node_not_old P σ Q hred w hw
      exact Or.inr (Or.inr ⟨g, ts, w, hwn, rfl, hy, hw⟩)
  intro t
  induction t with
  | leaf l =>
    intro t' y hred hred' h h'
    rcases hdatum _ y hred h with ⟨x, hx, hy⟩ | ⟨s, hs, hy⟩ | ⟨g, ts, w, hw, ht, _, _⟩
    · -- `t = ⌜x⌝`; the datum of `t'` is then the same cell `x`.
      rcases hdatum t' y hred' h' with ⟨x', hx', hy'⟩ | ⟨s', _, hy'⟩ | ⟨g', _, w', hw', _, hy', _⟩
      · have h1 : normalCellMap P Q (Sum.inl x) = normalCellMap P Q (Sum.inl x') :=
          Eq.trans hy.symm hy'
        have h2 : x = x' := Sum.inl.inj (hinj h1)
        have h3 : (Term.leaf (Sum.inl x) : CellTerm P σ Q) = Term.leaf (Sum.inl x') :=
          congrArg (fun z => Term.leaf (Sum.inl z)) h2
        exact Eq.trans hx (Eq.trans h3 hx'.symm)
      · have h1 : normalCellMap P Q (Sum.inl x) = normalCellMap P Q (Sum.inr (Sum.inl s')) :=
          Eq.trans hy.symm hy'
        exact absurd (hinj h1) Sum.inl_ne_inr
      · have h1 : normalCellMap P Q (Sum.inl x)
            = normalCellMap P Q (Sum.inr (Sum.inr ⟨g', ⟨w', hw'⟩⟩)) := Eq.trans hy.symm hy'
        exact absurd (hinj h1) Sum.inl_ne_inr
    · -- `t = ⌜s⌝`; the datum of `t'` is then the same index `s`.
      rcases hdatum t' y hred' h' with ⟨x', _, hy'⟩ | ⟨s', hs', hy'⟩ | ⟨g', _, w', hw', _, hy', _⟩
      · have h1 : normalCellMap P Q (Sum.inr (Sum.inl s)) = normalCellMap P Q (Sum.inl x') :=
          Eq.trans hy.symm hy'
        exact absurd (hinj h1) Sum.inr_ne_inl
      · have h1 : normalCellMap P Q (Sum.inr (Sum.inl s))
            = normalCellMap P Q (Sum.inr (Sum.inl s')) := Eq.trans hy.symm hy'
        have h2 : s = s' := Sum.inl.inj (Sum.inr.inj (hinj h1))
        have h3 : (Term.leaf (Sum.inr s) : CellTerm P σ Q) = Term.leaf (Sum.inr s') :=
          congrArg (fun z => Term.leaf (Sum.inr z)) h2
        exact Eq.trans hs (Eq.trans h3 hs'.symm)
      · have h1 : normalCellMap P Q (Sum.inr (Sum.inl s))
            = normalCellMap P Q (Sum.inr (Sum.inr ⟨g', ⟨w', hw'⟩⟩)) := Eq.trans hy.symm hy'
        exact absurd (Sum.inr.inj (hinj h1)) Sum.inl_ne_inr
    · -- A leaf is not a node.
      have hne : (Term.leaf l : CellTerm P σ Q) ≠ Term.node g ts :=
        Term.leaf_ne_node (V := fun g => Fin ((σ g).table.width + 1)) l g ts
      exact absurd ht hne
  | node g ts ih =>
    intro t' y hred hred' h h'
    obtain ⟨w, hy, hw⟩ := CellTerm.value_node P σ Q h
    have hwn : ¬ ∃ x, i.app _ x = w := hΘ.cellTerm_node_not_old P σ Q hred w hw
    have hy0 : y = normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hwn⟩⟩)) := hy
    rcases hdatum t' y hred' h' with ⟨x', _, hy'⟩ | ⟨s', _, hy'⟩ | ⟨g', ts', w', hw', ht', hy', hv'⟩
    · have h1 : normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hwn⟩⟩))
          = normalCellMap P Q (Sum.inl x') := Eq.trans hy0.symm hy'
      exact absurd (hinj h1) Sum.inr_ne_inl
    · have h1 : normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hwn⟩⟩))
          = normalCellMap P Q (Sum.inr (Sum.inl s')) := Eq.trans hy0.symm hy'
      exact absurd (Sum.inr.inj (hinj h1)) Sum.inr_ne_inl
    · -- `t'` is a node with the same generator and the same element; its children are
      -- then equal to those of `t`, by induction.
      have h1 : normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hwn⟩⟩))
          = normalCellMap P Q (Sum.inr (Sum.inr ⟨g', ⟨w', hw'⟩⟩)) := Eq.trans hy0.symm hy'
      have h2 : (⟨g, ⟨w, hwn⟩⟩ : Σ g : P.tower.Gen,
            {w : Y.val.obj (F.obj (P.genArity g)) // ¬ ∃ x, i.app _ x = w})
          = ⟨g', ⟨w', hw'⟩⟩ := Sum.inr.inj (Sum.inr.inj (hinj h1))
      have hg : g = g' := (Sigma.mk.inj h2).left
      subst hg
      have hsub : (⟨w, hwn⟩ : {w : Y.val.obj (F.obj (P.genArity g)) // ¬ ∃ x, i.app _ x = w})
          = ⟨w', hw'⟩ := eq_of_heq (Sigma.mk.inj h2).right
      have hww : w = w' := congrArg Subtype.val hsub
      subst hww
      subst ht'
      have hred₁ : ∀ j, CellTerm.Reduced P σ Q (ts j) := (CellTerm.reduced_node P σ Q hred).left
      have hred₂ : ∀ j, CellTerm.Reduced P σ Q (ts' j) := (CellTerm.reduced_node P σ Q hred').left
      have hchild : ∀ j, ts j = ts' j := fun j =>
        ih j (ts' j) _ (hred₁ j) (hred₂ j) (hw j) (hv' j)
      have hts : ts = ts' := funext hchild
      subst hts
      rfl

/-- Terms of the cells of a relative cell complex, part (2) (blueprint thm:cell-terms (2)). Let
`Θ` be a globular completion (def:completion), `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g`,
`σ = (T_g, c^g)_g` a family of globular sum structures on the arities, and `Q` a presentation of
a morphism of models `i : X → Y` of `D` as a relative cell complex. Then every cell `y` of `Y`, of
any dimension, is the value (def:cell-term) of exactly one reduced term of `Q`
(def:reduced-term): some reduced term `t` has the value `y`, and every reduced term with the value
`y` equals `t`. With part (1) (`CellTerm.value_unique`), "has the value" is a one-to-one
correspondence between the reduced terms of `Q` that have a value and the cells of `Y`. Proof:
existence is `IsCompletion.exists_reduced_cellTerm`, and uniqueness is
`IsCompletion.cellTerm_eq_of_value`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.exists_unique_reduced_cellTerm
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i)
    (y : Σ k : Nat, Y.val.Cell k) :
    ∃ t : CellTerm P σ Q, (CellTerm.Reduced P σ Q t ∧ CellTerm.HasValue P σ Q t y) ∧
      ∀ t' : CellTerm P σ Q, CellTerm.Reduced P σ Q t' ∧ CellTerm.HasValue P σ Q t' y →
        t' = t := by
  obtain ⟨t, ht⟩ := hΘ.exists_reduced_cellTerm P σ Q y
  refine ⟨t, ht, fun t' ht' => ?_⟩
  exact hΘ.cellTerm_eq_of_value P σ Q t' t y ht'.left ht.left ht'.right ht.right

/-- The heights of the terms of cells, part (1) (blueprint thm:cell-terms-height (1)): every term
is finite. Let `Θ` and `D` be globular
extensions, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `σ = (T_g, c^g)_g` a family of globular sum structures on the arities of its
generators, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex. Then every term of `Q` (def:cell-term) has height at most `n` for some natural number `n`
(def:term-height). No completion is assumed. Proof: lem:term-height-finite, since each set
`{0, …, m_g}` of children of a node of `g`, `m_g` the width of `T_g`, is finite (def:finite-set):
by lem:zigzag-bound, the sum of a family of natural numbers indexed by it bounds the family. -/
theorem CellTerm.exists_heightLE (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i) :
    ∀ t : CellTerm P σ Q, ∃ n : Nat, t.HeightLE n := by
  have hfin : ∀ g : P.tower.Gen, IsFinite (Fin ((σ g).table.width + 1)) :=
    fun g f => ⟨Zigzag.finBound _ f, Zigzag.le_finBound _ f⟩
  exact Term.exists_heightLE hfin

/-- The heights of the terms of cells, part (2) (blueprint thm:cell-terms-height (2)). Let `Θ` be
a
globular completion (def:completion), `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g`, numbers
`d_g` and cells `φ_g`, `σ = (T_g, c^g)_g` a family of globular sum structures on the arities, with
`m_g` the width of `T_g`, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex. Let `ρ` be a function from the cells of `Y`, of all dimensions, to the
natural numbers such that `ρ(F(c^g_{L_j})^* w) < ρ(φ_g^* w)` for every generator `g`, every
`w ∈ Y(F(a_g))` that is not `i(x)` for any `x ∈ X(F(a_g))`, and every `j ≤ m_g`. Then for every
cell `y` of `Y`, every reduced term of `Q` (def:reduced-term) with the value `y` (def:cell-term)
has height at most `ρ(y)` (def:term-height). Every rank of thm:normal-form-rank satisfies the
hypothesis on `ρ`, by its part (b)(3) at the cells `u = c^g_{L_j}`. Proof: induction on the term,
for every cell `y`. A leaf has height at most `ρ(y)`. Let `g(t_j)_j` be a reduced node with the
value `y = φ_g^* w`. Then `w` is not of the form `i(x)` (lem:reduced-term-old, part (2)), so
`ρ(F(c^g_{L_j})^* w) < ρ(y)` for every `j`. The long row contains `L_0`, so `ρ(y) > 0`, that is,
`ρ(y) = m + 1` for some `m`. By induction each `t_j` has height at most
`ρ(F(c^g_{L_j})^* w) ≤ m`, hence at most `m` (lem:term-height-mono), so the node has height at
most `m + 1`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellTerm_heightLE_of_hasValue
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i)
    (ρ : (Σ k : Nat, Y.val.Cell k) → Nat)
    (hρ : ∀ (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g))), (¬ ∃ x, i.app _ x = w) →
      ∀ j : Fin ((σ g).table.width + 1),
        ρ ⟨(σ g).table.label (Sum.inl j), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩
          < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩) :
    ∀ (t : CellTerm P σ Q) (y : Σ k : Nat, Y.val.Cell k),
      CellTerm.Reduced P σ Q t → CellTerm.HasValue P σ Q t y → t.HeightLE (ρ y) := by
  intro t
  induction t with
  | leaf l => exact fun y _ _ => Term.HeightLE.leaf l (ρ y)
  | node g ts ih =>
    intro y hred h
    obtain ⟨w, hy, hw⟩ := CellTerm.value_node P σ Q h
    subst hy
    have hwn : ¬ ∃ x, i.app _ x = w := hΘ.cellTerm_node_not_old P σ Q hred w hw
    have hlt : ∀ j : Fin ((σ g).table.width + 1),
        ρ ⟨(σ g).table.label (Sum.inl j), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩
          < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ :=
      hρ g w hwn
    -- The long row has the vertex `L_0`, so `ρ(y) > 0`, and `ρ(y) = m + 1` for some `m`.
    have hlt₀ : ρ ⟨(σ g).table.label (Sum.inl ⟨0, Nat.zero_lt_succ _⟩),
          Y.val.restrict (F.cell ((σ g).leg (Sum.inl ⟨0, Nat.zero_lt_succ _⟩))) w⟩
        < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ :=
      hlt ⟨0, Nat.zero_lt_succ _⟩
    have hpos : 0 < ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ :=
      Nat.zero_lt_of_lt hlt₀
    have hne : ρ ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ ≠ 0 :=
      Nat.ne_of_gt hpos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hm]
    -- Each child has height at most `m`, by induction and lem:term-height-mono.
    have hchild : ∀ j, (ts j).HeightLE m := by
      intro j
      have hj : ρ ⟨(σ g).table.label (Sum.inl j),
          Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩ < m.succ :=
        Eq.subst (motive := fun r => _ < r) hm (hlt j)
      have hle : ρ ⟨(σ g).table.label (Sum.inl j),
          Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩ ≤ m := Nat.le_of_lt_succ hj
      have hredj : CellTerm.Reduced P σ Q (ts j) := (CellTerm.reduced_node P σ Q hred).left j
      have hih : (ts j).HeightLE (ρ ⟨(σ g).table.label (Sum.inl j),
          Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩) := ih j _ hredj (hw j)
      exact hih.mono hle
    exact Term.HeightLE.node (V := fun g => Fin ((σ g).table.width + 1)) g ts m hchild

end HomotopyHypothesis.Model
