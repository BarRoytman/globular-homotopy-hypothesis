import HomotopyHypothesis.NormalForm.CellTermsDefs
import HomotopyHypothesis.NormalForm.Cells
import HomotopyHypothesis.NormalForm.Induction
import HomotopyHypothesis.Models.LongLegs
import HomotopyHypothesis.Models.SubmodelMaps
import HomotopyHypothesis.ComplexRestriction.Main

/-!
# Terms of the cells of a relative cell complex: uniqueness of values, and existence

This file formalizes thm:cell-terms (1), the existence half of thm:cell-terms (2), and
lem:reduced-term-old, of the section "Terms of the cells of a relative cell complex"
(`sec:normal-form-cell-terms`, chapter/normalforms/cellterms.tex) of the blueprint chapter "Normal
forms".

Let `Θ` and `D` be globular extensions, and `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g`, numbers
`d_g` and cells `φ_g` (def:presentation-generators). Let `σ = (T_g, c^g)_g` be a family of
globular sum structures on the arities (def:globular-sum-structure), with `m_g` the width of
`T_g`, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex, with index set `A_Q` and attached cells `cell_Q(s)`. The results:

* every term of `Q` has at most one value (thm:cell-terms, part (1), `CellTerm.value_unique`). No
  completion is assumed. At a node, the long components of the two elements agree by induction,
  and the long components determine the element (lem:element-ext-long), since the model `Y` sends
  the colimit cocone `F_*(c^g)` (lem:image-cocone) to a limit (def:model);
* over a completion, a reduced term whose value is an old cell `i(x)` is an old leaf, and the
  element `w` of a reduced node is not of the form `i(x)` (lem:reduced-term-old, parts (1) and
  (2): `IsCompletion.cellTerm_isOldLeaf` and `IsCompletion.cellTerm_node_not_old`). Both come
  from the injectivity of the map of the normal form of cells (thm:normal-form);
* over a completion, every cell of `Y` is the value of a reduced term (thm:cell-terms, part (2),
  existence: `IsCompletion.exists_reduced_cellTerm`), by induction on cells (lem:cell-induction).
  At a generated cell `φ_g^* w`, the node built from reduced terms of the long components of `w`
  has a child that is not an old leaf, since the image of `i` is a submodel of `Y`
  (lem:submodel-image, cor:complex-injective) and lem:amalgamation-closed-long applies.

The uniqueness half of thm:cell-terms (2), the assembled statement, and the heights of terms
(thm:cell-terms-height) are in NormalForm/CellTermsUnique.lean. As for the normal forms
(rem:normal-form-names), the results that assume a completion are properties of `Θ`, declared as
`HomotopyHypothesis.Globular.IsCompletion.…`, so that they read `hΘ.cellTerm_isOldLeaf` for a
proof `hΘ` that `Θ` is a completion. Like lem:cell-induction, they have only this working form,
with no second name in NormalForm/Main.lean.

## Background

Recall from NormalForm/CellTermsDefs.lean the terms of `Q` (`CellTerm P σ Q`, def:cell-term):
old leaves `⌜x⌝` for the cells `x` of `X`, attached leaves `⌜s⌝` for `s ∈ A_Q`, and nodes
`g(t_0, …, t_{m_g})` with one child for each long vertex `L_j` of the zigzag of `T_g`. A term has
the value a cell `y` of `Y` (`CellTerm.HasValue P σ Q t y`) by the least relation such that `⌜x⌝`
has the value `i(x)`, `⌜s⌝` the value `cell_Q(s)` (`Q.cellOf s`), and `g(t_j)_j` the value `φ_g^* w`
whenever every `t_j` has the value `F(c^g_{L_j})^* w`, the long component
`Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w` of `w ∈ Y(F(a_g))`. A term is an old leaf
(`CellTerm.IsOldLeaf`) if it is `⌜x⌝` for a cell `x` of `X`, and it is reduced
(`CellTerm.Reduced`, def:reduced-term) if it is a leaf or a node whose children are reduced and
not all old leaves. Recall from Globular/Completion.lean that `IsCompletion Θ` says that `Θ` is a
globular completion (def:completion). A cell of `Y` of any dimension is a pair `⟨k, y⟩` of a
number `k` and a `k`-cell `y`; `i.app _ x` is `i(x)`, and `Y.val.restrict f w` is `f^* w`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section ValueUnique

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)
  (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g))
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- Terms of the cells of a relative cell complex, part (1) (blueprint thm:cell-terms (1)): every
term has at most one value. Let `Θ` and `D` be
globular extensions, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, whose generators `g` have arities `a_g`, numbers `d_g` and cells
`φ_g`, `σ = (T_g, c^g)_g` a family of globular sum structures on the arities, and `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex. If a term `t`
of `Q` has the value `y` and the value `y'` (def:cell-term), then `y = y'`. No completion is
assumed. Proof: induction on `t`. For a leaf, both values are given by property (a) or property
(b) of def:cell-term, part (3). Let `t = g(t_j)_j` have the values `φ_g^* w` and `φ_g^* w'`, every
child `t_j` having the values `F(c^g_{L_j})^* w` and `F(c^g_{L_j})^* w'`. By induction these are
equal for every `j`. The image `F_*(c^g)` of the cocone of `σ_g` is a colimit cocone with vertex
`F(a_g)` and legs `F(c^g_v)` (lem:image-cocone), so the model `Y` sends it to a limit (def:model),
and `w = w'` by lem:element-ext-long. Hence `φ_g^* w = φ_g^* w'`. -/
theorem CellTerm.value_unique :
    ∀ (t : CellTerm P σ Q) (y y' : Σ k : Nat, Y.val.Cell k),
      CellTerm.HasValue P σ Q t y → CellTerm.HasValue P σ Q t y' → y = y' := by
  intro t
  induction t with
  | leaf l =>
    intro y y' h h'
    cases l with
    | inl x =>
      have hy : y = ⟨x.1, i.app _ x.2⟩ := CellTerm.value_old P σ Q h
      have hy' : y' = ⟨x.1, i.app _ x.2⟩ := CellTerm.value_old P σ Q h'
      exact Eq.trans hy hy'.symm
    | inr s =>
      have hy : y = Q.cellOf s := CellTerm.value_att P σ Q h
      have hy' : y' = Q.cellOf s := CellTerm.value_att P σ Q h'
      exact Eq.trans hy hy'.symm
  | node g t ih =>
    intro y y' h h'
    obtain ⟨w, hy, hw⟩ := CellTerm.value_node P σ Q h
    obtain ⟨w', hy', hw'⟩ := CellTerm.value_node P σ Q h'
    subst hy
    subst hy'
    -- The model `Y` sends the colimit cocone `F_*(c^g)` to a limit.
    have hcolim : IsColimit (F.mapCocone (σ g).cocone) := F.mapCocone_isColimit (σ g).isColimit
    have hlim : Y.val.SendsToLimit (F.mapCocone (σ g).cocone) :=
      Y.property (σ g).table (F.mapCocone (σ g).cocone) hcolim
    -- The long components of `w` and `w'` agree, by induction on the children.
    have hlong : ∀ j : Fin ((σ g).table.width + 1),
        Y.val.restrict ((F.mapCocone (σ g).cocone).leg (Sum.inl j)) w
          = Y.val.restrict ((F.mapCocone (σ g).cocone).leg (Sum.inl j)) w' := by
      intro j
      have hj : (⟨(σ g).table.label (Sum.inl j),
            Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩ : Σ k : Nat, Y.val.Cell k)
          = ⟨(σ g).table.label (Sum.inl j), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w'⟩ :=
        ih j _ _ (hw j) (hw' j)
      have hheq : HEq (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w)
          (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w') := (Sigma.mk.inj hj).right
      exact eq_of_heq hheq
    have hww : w = w' := sendsToLimit_ext_long hlim w w' hlong
    subst hww
    rfl

end ValueUnique

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}
  {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- Old values of reduced terms, part (1) (blueprint lem:reduced-term-old (1)): a reduced term
with an old value is an old leaf. Let `Θ` be a globular completion (def:completion), `F : Θ → D` a
morphism of globular extensions with a presentation `P` as a relative cellular morphism, whose
generators `g` have arities `a_g` and cells `φ_g`, `σ = (T_g, c^g)_g` a family of globular sum
structures on the arities, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex. Let `t` be a reduced term of `Q` (def:reduced-term) and `y` a cell of `Y`
such that `t` has the value `y` (def:cell-term) and `y = i(x)` for a cell `x` of `X`. Then `t` is an
old leaf. Proof: induction on `t`, with `nc_{P,Q}` the normal-form map of cells
(def:normal-cell-map), which is injective (thm:normal-form). An old leaf is one. An attached leaf
`⌜s⌝` has the value `cell_Q(s) = nc_{P,Q}(s)`, while `i(x) = nc_{P,Q}(x)`, and `s` and `x` lie in
different summands of the domain of `nc_{P,Q}`. Let `t = g(t_j)_j` be a reduced node with the value
`φ_g^* w`. Some child `t_{j₀}` is reduced and not an old leaf, so by induction its value
`F(c^g_{L_{j₀}})^* w` is not old. If `w = i(x')`, that value would be the old cell
`i(F(c^g_{L_{j₀}})^* x')`, by the naturality of `i`. So `w` is not in the image of `i`, the value
`φ_g^* w` is `nc_{P,Q}(g, w)`, in the third summand, and it is not old. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellTerm_isOldLeaf
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i) :
    ∀ (t : CellTerm P σ Q) (y : Σ k : Nat, Y.val.Cell k),
      CellTerm.Reduced P σ Q t → CellTerm.HasValue P σ Q t y →
      (∃ x : Σ k : Nat, X.val.Cell k, y = ⟨x.1, i.app _ x.2⟩) → CellTerm.IsOldLeaf P σ Q t := by
  have hinj : Function.Injective (normalCellMap P Q) := (hΘ.normalCellMap_bijective P Q).left
  intro t
  induction t with
  | leaf l =>
    intro y _ h hold
    cases l with
    | inl x => exact ⟨x, rfl⟩
    | inr s =>
      -- An attached cell is not old.
      obtain ⟨x, hx⟩ := hold
      have hy : y = Q.cellOf s := CellTerm.value_att P σ Q h
      have h1 : normalCellMap P Q (Sum.inr (Sum.inl s)) = normalCellMap P Q (Sum.inl x) :=
        Eq.trans hy.symm hx
      exact absurd (hinj h1) Sum.inr_ne_inl
  | node g t ih =>
    intro y hred h hold
    obtain ⟨w, hy, hw⟩ := CellTerm.value_node P σ Q h
    obtain ⟨hred', j₀, hj₀⟩ := CellTerm.reduced_node P σ Q hred
    -- The element `w` is not old, or the value of the child `t_{j₀}` would be the old
    -- cell `i(F(c^g_{L_{j₀}})^* x)`, and `t_{j₀}` an old leaf by induction.
    have hwnot : ¬ ∃ x, i.app _ x = w := by
      intro hx
      obtain ⟨x, hx⟩ := hx
      subst hx
      have hnat : Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) (i.app _ x)
          = i.app _ (X.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) x) :=
        (i.naturality _ x).symm
      have hold₀ : ∃ x' : Σ k : Nat, X.val.Cell k,
          (⟨(σ g).table.label (Sum.inl j₀),
            Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) (i.app _ x)⟩ :
            Σ k : Nat, Y.val.Cell k) = ⟨x'.1, i.app _ x'.2⟩ :=
        ⟨⟨_, X.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) x⟩, congrArg (Sigma.mk _) hnat⟩
      have hleaf : CellTerm.IsOldLeaf P σ Q (t j₀) := ih j₀ _ (hred' j₀) (hw j₀) hold₀
      exact hj₀ hleaf
    -- The value `φ_g^* w = nc(g, w)` is then not old.
    obtain ⟨x, hx⟩ := hold
    have h1 : normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hwnot⟩⟩))
        = normalCellMap P Q (Sum.inl x) := Eq.trans hy.symm hx
    exact absurd (hinj h1) Sum.inr_ne_inl

/-- Old values of reduced terms, part (2) (blueprint lem:reduced-term-old (2)): the element of a
reduced node is not old. Let `Θ` be
a globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, whose generators `g` have arities `a_g`, `σ = (T_g, c^g)_g` a family of
globular sum structures on the arities, with `m_g` the width of `T_g`, and `Q` a presentation of
a morphism of models `i : X → Y` of `D` as a relative cell complex. Let `g(t_j)_{j ≤ m_g}` be a
reduced node of `Q` (def:reduced-term) and `w ∈ Y(F(a_g))` such that every `t_j` has the value
`F(c^g_{L_j})^* w` (def:cell-term). Then `w` is not `i(x)` for any `x ∈ X(F(a_g))`. Proof: some
child `t_{j₀}` is reduced and not an old leaf. If `w = i(x)`, the value `F(c^g_{L_{j₀}})^* w` of
`t_{j₀}` would be the old cell `i(F(c^g_{L_{j₀}})^* x)`, by the naturality of `i`, and `t_{j₀}`
would be an old leaf by part (1). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellTerm_node_not_old
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i)
    {g : P.tower.Gen} {t : Fin ((σ g).table.width + 1) → CellTerm P σ Q}
    (hred : CellTerm.Reduced P σ Q (Term.node g t)) (w : Y.val.obj (F.obj (P.genArity g)))
    (hw : ∀ j, CellTerm.HasValue P σ Q (t j)
      ⟨(σ g).table.label (Sum.inl j), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩) :
    ¬ ∃ x, i.app _ x = w := by
  obtain ⟨hred', j₀, hj₀⟩ := CellTerm.reduced_node P σ Q hred
  intro hx
  obtain ⟨x, hx⟩ := hx
  subst hx
  have hnat : Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) (i.app _ x)
      = i.app _ (X.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) x) :=
    (i.naturality _ x).symm
  have hold₀ : ∃ x' : Σ k : Nat, X.val.Cell k,
      (⟨(σ g).table.label (Sum.inl j₀),
        Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) (i.app _ x)⟩ :
        Σ k : Nat, Y.val.Cell k) = ⟨x'.1, i.app _ x'.2⟩ :=
    ⟨⟨_, X.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) x⟩, congrArg (Sigma.mk _) hnat⟩
  have hleaf : CellTerm.IsOldLeaf P σ Q (t j₀) :=
    hΘ.cellTerm_isOldLeaf P σ Q (t j₀) _ (hred' j₀) (hw j₀) hold₀
  exact hj₀ hleaf

/-- The existence half of blueprint thm:cell-terms (2): every cell is the value of a reduced term.
The node names the assembled statement `IsCompletion.exists_unique_reduced_cellTerm`
(NormalForm/CellTermsUnique.lean). Let `Θ` be a globular completion, `F : Θ → D` a morphism of
globular extensions with a presentation `P` as a relative cellular morphism, whose generators `g`
have arities `a_g` and cells `φ_g`, `σ = (T_g, c^g)_g` a family of globular sum structures on the
arities, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex. Then every cell `y` of `Y`, of any dimension, is the value (def:cell-term) of some reduced
term of `Q` (def:reduced-term). Proof: induction on cells (lem:cell-induction), for the property
"`y` is the value of a reduced term". An old cell `i(x)` is the value of the leaf `⌜x⌝`, and an
attached cell `cell_Q(s)` that of the leaf `⌜s⌝`. Let `φ_g^* w` be a generated cell, with `w` not in
the image of `i`. By hypothesis each long component `F(c^g_{L_j})^* w` is the value of a reduced
term `t_j`, which is chosen; the node `g(t_j)_j` has the value `φ_g^* w` (def:cell-term, part (3),
property (c)), and its children are reduced. One child is not an old leaf: `D` is cellular over `Θ`,
so `i` is injective at every object (cor:complex-injective) and its image is a submodel of `Y`
(lem:submodel-image). That image does not contain `w`, so by lem:amalgamation-closed-long, at the
colimit cocone `F_*(c^g)` (lem:image-cocone), some long component `F(c^g_{L_{j₀}})^* w` is not in
it; an old leaf has an old value, so `t_{j₀}` is not an old leaf. The hypotheses of
lem:cell-induction on the faces of attached and generated cells are not used. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.exists_reduced_cellTerm
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i)
    (y : Σ k : Nat, Y.val.Cell k) :
    ∃ t : CellTerm P σ Q, CellTerm.Reduced P σ Q t ∧ CellTerm.HasValue P σ Q t y := by
  -- The image of `i` is a submodel of `Y` (cor:complex-injective, lem:submodel-image).
  have hD : IsCellular D := ⟨Θ, hΘ, F, ⟨P⟩⟩
  have hinj : ∀ m : Nat, Function.Injective (i.app (D.incl.obj m)) :=
    fun m => relCellComplex_injective_of_isCellular hD Q (D.incl.obj m)
  have hrange : IsClosedUnderAmalgamation Y.val (SubPresheaf.range i) :=
    isClosedUnderAmalgamation_range i hinj
  refine hΘ.cell_induction P Q
    (fun y => ∃ t : CellTerm P σ Q, CellTerm.Reduced P σ Q t ∧ CellTerm.HasValue P σ Q t y)
    ?_ ?_ ?_ y
  · -- An old cell `i(x)` is the value of the old leaf `⌜x⌝`.
    intro k x
    exact ⟨Term.leaf (Sum.inl ⟨k, x⟩), CellTerm.Reduced.leaf _, CellTerm.HasValue.old k x⟩
  · -- An attached cell `cell_Q(s)` is the value of the attached leaf `⌜s⌝`.
    intro s _
    exact ⟨Term.leaf (Sum.inr s), CellTerm.Reduced.leaf _, CellTerm.HasValue.att s⟩
  · -- A generated cell `φ_g^* w`, with `w` not old.
    intro g w hw ih _ _
    -- The reduced terms of the long components of `w`, chosen.
    let t : Fin ((σ g).table.width + 1) → CellTerm P σ Q := fun j =>
      Classical.choose (ih _ ((σ g).leg (Sum.inl j)))
    have ht : ∀ j, CellTerm.Reduced P σ Q (t j) ∧
        CellTerm.HasValue P σ Q (t j)
          ⟨(σ g).table.label (Sum.inl j), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w⟩ :=
      fun j => Classical.choose_spec (ih _ ((σ g).leg (Sum.inl j)))
    -- Some long component of `w` is not old: otherwise `w` would lie in the image of `i`
    -- (lem:amalgamation-closed-long at the colimit cocone `F_*(c^g)`).
    have hlong : ∃ j : Fin ((σ g).table.width + 1),
        ¬ ∃ x, i.app _ x = Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w := by
      refine Classical.byContradiction (fun hno => hw ?_)
      have hcolim : IsColimit (F.mapCocone (σ g).cocone) :=
        F.mapCocone_isColimit (σ g).isColimit
      have hall : ∀ j : Fin ((σ g).table.width + 1),
          ∃ x, i.app _ x = Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w :=
        fun j => Classical.byContradiction (fun hj => hno ⟨j, hj⟩)
      exact hrange.mem_of_long hcolim w hall
    obtain ⟨j₀, hj₀⟩ := hlong
    -- Its term `t_{j₀}` is not an old leaf, since an old leaf has an old value.
    have hnotold : ¬ CellTerm.IsOldLeaf P σ Q (t j₀) := by
      intro hold
      refine hj₀ ?_
      have hleaf : ∃ x : Σ k : Nat, X.val.Cell k, t j₀ = Term.leaf (Sum.inl x) :=
        (CellTerm.isOldLeaf_def P σ Q (t j₀)).mp hold
      obtain ⟨x, hx⟩ := hleaf
      have hval : CellTerm.HasValue P σ Q (Term.leaf (Sum.inl x))
          ⟨(σ g).table.label (Sum.inl j₀), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) w⟩ :=
        Eq.subst (motive := fun s => CellTerm.HasValue P σ Q s
          ⟨(σ g).table.label (Sum.inl j₀), Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) w⟩)
          hx (ht j₀).right
      have h1 : (⟨(σ g).table.label (Sum.inl j₀),
          Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) w⟩ : Σ k : Nat, Y.val.Cell k)
          = ⟨x.1, i.app _ x.2⟩ := CellTerm.value_old P σ Q hval
      have hk : (σ g).table.label (Sum.inl j₀) = x.1 := (Sigma.mk.inj h1).left
      obtain ⟨k, x0⟩ := x
      cases hk
      have hheq : HEq (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) w) (i.app _ x0) :=
        (Sigma.mk.inj h1).right
      have heq : Y.val.restrict (F.cell ((σ g).leg (Sum.inl j₀))) w = i.app _ x0 :=
        eq_of_heq hheq
      exact ⟨x0, heq.symm⟩
    -- The node of the chosen terms is reduced and has the value `φ_g^* w`.
    have hred : CellTerm.Reduced P σ Q (Term.node g t) :=
      CellTerm.Reduced.node g t (fun j => (ht j).left) ⟨j₀, hnotold⟩
    have hval : CellTerm.HasValue P σ Q (Term.node g t)
        ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ :=
      CellTerm.HasValue.node g t w (fun j => (ht j).right)
    exact ⟨Term.node g t, hred, hval⟩

end HomotopyHypothesis.Model
