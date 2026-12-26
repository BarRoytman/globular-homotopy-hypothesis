import HomotopyHypothesis.NormalForm.CellTermsDefs
import HomotopyHypothesis.Models.LongLegs
import HomotopyHypothesis.Supports.Compute

/-!
# Supports and terms

The attached leaves of a term, the support of a cell through any of its terms, and membership in
the submodels on closed sets. Blueprint chapter "Supports and subcomplexes" (`ch:supports`),
section "Supports and terms" (`sec:supports-terms`): `def:term-attached-leaves`,
`thm:support-terms`, `cor:subcomplex-terms`, and the remark `rem:support-terms`.

Let `Θ` and `D` be globular extensions, `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, whose generators `g` have arities `a_g` and
cells `φ_g` (`def:presentation-generators`), `σ = (T_g, c^g)_g` a family of globular sum structures
on the arities (`def:globular-sum-structure`), with `m_g` the width of `T_g`, and `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, with index set
`A_Q` and attached cells `z_s` (`def:presentation-index`). The set `att(t) ⊆ A_Q` of the attached
leaves of a term `t` of `Q` (`CellTerm.attachedLeaves`, `def:term-attached-leaves`) is given by
three equations: `att(⌜x⌝) = ∅` for an old leaf, `att(⌜s⌝) = {s}` for an attached leaf, and
`att(g(t_j)_j) = ⋃_j att(t_j)` for a node. It is defined by structural recursion on the term, and
the three equations hold by definition (`CellTerm.attachedLeaves_old`,
`CellTerm.attachedLeaves_att`, `CellTerm.attachedLeaves_node`). The results, for a globular
completion `Θ`:

* for every term `t` of `Q`, reduced or not, with the value a cell `y` of `Y`:
  `att(t) ⊆ supp_Q(y)`, and `supp_Q(y) ⊆ S` for every closed set `S ⊇ att(t)` (`thm:support-terms`,
  `IsCompletion.support_cellTerm`). Since `supp_Q(y)` is closed (`thm:supports`), it is the least
  closed set containing `att(t)`;
* for such `t` and `y` and every closed set `S`, the cell `y` lies in the submodel `Y_S` if and only
  if `att(t) ⊆ S` (`cor:subcomplex-terms`, `IsCompletion.mem_submodelOn_iff_attachedLeaves`). This
  is `thm:supports` (3) read with the attached leaves of a term in place of the support.

The support is in general not the set of attached leaves: the support of an attached cell `z_s` of
positive dimension contains, besides `s`, the supports of its source and its target
(`thm:support-attached`), while the leaf `⌜s⌝`, a term with the value `z_s`, has the single attached
leaf `s`. The support depends on `Q` alone, while the terms depend on `P` and `σ` as well; the two
results hold for every `P` and `σ` and every term of the cell. Over a completion every cell of `Y`
is the value of a reduced term (`thm:cell-terms`), so the results apply to every cell.

As in Supports/ClosedFor.lean and in the chapter "Normal forms", the two results assume a
completion and are properties of `Θ`, declared as `HomotopyHypothesis.Globular.IsCompletion.…`;
they have only this working form, with no second name in Supports/Main.lean
(`rem:supports-names`). No other declaration of the library uses them. They make precise the
comparison of `rem:support-terms` between the support of a cell and the attached cells occurring
as leaves of its terms.

## Background

Recall from NormalForm/CellTermsDefs.lean the terms of `Q` (`CellTerm P σ Q`, `def:cell-term`): old
leaves `⌜x⌝` (`Term.leaf (Sum.inl x)`) for the cells `x` of `X`, attached leaves `⌜s⌝`
(`Term.leaf (Sum.inr s)`) for the indices `s ∈ A_Q`, and nodes `g(t_0, …, t_{m_g})`
(`Term.node g t`) with one child for each long vertex `L_j` of the zigzag of `T_g`. A term has the
value a cell `y` of `Y` (`CellTerm.HasValue P σ Q t y`) by the least relation such that `⌜x⌝` has
the value `i(x)`, `⌜s⌝` the attached cell `z_s` (`Q.cellOf s`), and `g(t_j)_j` the value
`φ_g^* w` whenever every `t_j` has the value `F(c^g_{L_j})^* w`, the long component
`Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w` of `w ∈ Y(F(a_g))`. A cell of `Y` of any
dimension is a pair `⟨k, y⟩` of a number `k` and a `k`-cell `y`, and its support is that of the
element `y` of `Y(ι(D_k))`, written `Q.support y.2` for the pair `y`.

Recall from Supports/Closed.lean that a set `S ⊆ A_Q` is closed (`Q.IsClosedSet S`,
`def:closed-index-set`) when, for every `s ∈ S` with `z_s` of positive dimension, the source and the
target of `z_s` lie in the submodel on the members of `S` attached at earlier steps; and that the
support `supp_Q(y)` of an element `y` (`Q.support y`, `def:support`) is the set of the indices lying
in every closed `S` with `y ∈ Y_S`. Here `Y_S` (`Q.submodelOn S`, `def:submodel-on`,
Supports/Submodel.lean) is the least sub-presheaf of `Y` closed under amalgamation that contains
`i(x)` for every element `x` of `X` and `z_s` for every `s ∈ S`. Sets of indices are predicates on
`Q.Idx`; "`att(t) ⊆ supp(y)`" is written
`∀ a, CellTerm.attachedLeaves P σ Q t a → Q.support y.2 a`. Recall from Globular/Completion.lean
that `IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section AttachedLeaves

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}

/-- The attached leaves of a term (`def:term-attached-leaves`). Let `Θ` and `D` be globular
extensions, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `σ` a family of globular sum structures on the arities of its generators, and
`Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, with
index set `A_Q`. The set `att(t) ⊆ A_Q` of the attached leaves of a term `t` of `Q`
(`def:cell-term`) is given by three equations: `att(⌜x⌝) = ∅` for an old leaf `⌜x⌝`,
`att(⌜s⌝) = {s}` for an attached leaf `⌜s⌝`, and `att(g(t_j)_j) = ⋃_j att(t_j)` for a node. It
is a predicate on `A_Q`, defined by structural recursion on the term. The recursion through the
family of children is structural, not well-founded, so the three equations
(`attachedLeaves_old`, `attachedLeaves_att`, `attachedLeaves_node`) hold by definition. -/
def CellTerm.attachedLeaves (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g))
    {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i) :
    CellTerm P σ Q → Q.Idx → Prop
  | Term.leaf (Sum.inl _) => fun _ => False
  | Term.leaf (Sum.inr s) => fun a => a = s
  | Term.node _ t => fun a => ∃ j, CellTerm.attachedLeaves P σ Q (t j) a

variable (P : RelCellular F) (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g))
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- An old leaf has no attached leaf: the first equation of `def:term-attached-leaves`, which holds
by definition and has no blueprint node of its own (`rem:supports-names`). For the terms of a
presentation `Q` of a morphism of models `i : X → Y`, a cell `x` of `X` and an index `a ∈ A_Q`,
`a ∈ att(⌜x⌝)` is false; that is, `att(⌜x⌝) = ∅`. -/
theorem CellTerm.attachedLeaves_old (x : Σ k : Nat, X.val.Cell k) (a : Q.Idx) :
    CellTerm.attachedLeaves P σ Q (Term.leaf (Sum.inl x)) a ↔ False := Iff.rfl

/-- The attached leaf of an attached leaf: the second equation of `def:term-attached-leaves`, which
holds by definition and has no blueprint node of its own (`rem:supports-names`). For the terms of a
presentation `Q` of a morphism of models `i : X → Y` and indices `s, a ∈ A_Q`, `a ∈ att(⌜s⌝)` if
and only if `a = s`; that is, `att(⌜s⌝) = {s}`. -/
theorem CellTerm.attachedLeaves_att (s a : Q.Idx) :
    CellTerm.attachedLeaves P σ Q (Term.leaf (Sum.inr s)) a ↔ a = s := Iff.rfl

/-- The attached leaves of a node: the third equation of `def:term-attached-leaves`, which holds by
definition and has no blueprint node of its own (`rem:supports-names`). For the terms of a
presentation `Q` of a morphism of models `i : X → Y`, with `σ_g = (T_g, c^g)` and `m_g` the width
of `T_g`, a node `g(t_j)_{j ≤ m_g}` and an index `a ∈ A_Q`, `a ∈ att(g(t_j)_j)` if and only if
`a ∈ att(t_j)` for some `j ≤ m_g`; that is, `att(g(t_j)_j) = ⋃_j att(t_j)`. -/
theorem CellTerm.attachedLeaves_node (g : P.tower.Gen)
    (t : Fin ((σ g).table.width + 1) → CellTerm P σ Q) (a : Q.Idx) :
    CellTerm.attachedLeaves P σ Q (Term.node g t) a
      ↔ ∃ j, CellTerm.attachedLeaves P σ Q (t j) a := Iff.rfl

end AttachedLeaves

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D}
  {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- The support of a cell through a term (`thm:support-terms`). Let `Θ` be a globular
completion (`def:completion`), `F : Θ → D` a morphism of globular extensions with a presentation `P`
as a relative cellular morphism, whose generators `g` have arities `a_g` and cells `φ_g`,
`σ = (T_g, c^g)_g` a family of globular sum structures on the arities, with `m_g` the width of
`T_g`, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex, with index set `A_Q`. Let `t` be a term of `Q` (`def:cell-term`), reduced or not, and `y` a
cell of `Y` such that `t` has the value `y`. Then (1) `att(t) ⊆ supp_Q(y)`
(`def:term-attached-leaves`, `def:support`), and (2) `supp_Q(y) ⊆ S` for every closed set `S ⊆ A_Q`
(`def:closed-index-set`) with `att(t) ⊆ S`. So `supp_Q(y)`, which is closed (`thm:supports`), is the
least closed set containing `att(t)`. Proof: induction on `t`, for every cell `y`; `D` is
cellular, over `Θ` through `F` (`def:cellular`). An old leaf `⌜x⌝` has no attached leaf, and
`supp(i(x))` is empty (`lem:support-restrict`, part (2)). For an attached leaf `⌜s⌝`:
`s ∈ supp(z_s)` (`thm:support-attached`, part (1)), and `supp(z_s) ⊆ S` for every closed `S`
containing `s` (`thm:closed-iff-support`, part (1)). Let `t = g(t_j)_j` have the value
`y = φ_g^* w`, every `t_j` having the value `F(c^g_{L_j})^* w`. For (1):
`att(t_j) ⊆ supp(F(c^g_{L_j})^* w)` by induction, this lies in `supp(w)` (`lem:support-restrict`,
part (1)), and `supp(w) = supp(φ_g^* w)` (`thm:support-generated`). For (2):
`supp(φ_g^* w) = supp(w)` is the union of the supports of the components `F(c^g_v)^* w` at the
vertices `v` of the zigzag of `T_g` (`thm:support-amalgam` at the colimit cocone `F_*(c^g)`,
`lem:image-cocone`). At a short vertex `S_j`, `F(c^g_{S_j})^* w` is a face of the long component
`F(c^g_{L_j})^* w` (`lem:cocone-short-leg`, read on elements: `restrict_cocone_leg_left`), so its
support lies in that of the long component (`lem:support-restrict`, part (1)). The support of each
long component lies in `S` by induction, since `att(t_j) ⊆ att(t) ⊆ S`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.support_cellTerm
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i) :
    ∀ (t : CellTerm P σ Q) (y : Σ k : Nat, Y.val.Cell k), CellTerm.HasValue P σ Q t y →
      (∀ a, CellTerm.attachedLeaves P σ Q t a → Q.support y.2 a) ∧
      ∀ S : Q.Idx → Prop, Q.IsClosedSet S → (∀ a, CellTerm.attachedLeaves P σ Q t a → S a) →
        ∀ a, Q.support y.2 a → S a := by
  have hD : IsCellular D := ⟨Θ, hΘ, F, ⟨P⟩⟩
  intro t
  induction t with
  | leaf l =>
    intro y h
    cases l with
    | inl x =>
      -- An old leaf `⌜x⌝` has no attached leaf, and `supp(i(x))` is empty.
      have hy : y = ⟨x.1, i.app _ x.2⟩ := CellTerm.value_old P σ Q h
      subst hy
      refine ⟨fun a ha => ?_, fun _ _ _ a ha => ?_⟩
      · have hf : False := (CellTerm.attachedLeaves_old P σ Q x a).mp ha
        exact False.elim hf
      · have hn : ¬ Q.support (i.app _ x.2) a := Q.not_support_base x.2 a
        exact absurd ha hn
    | inr s =>
      -- An attached leaf `⌜s⌝`: `s ∈ supp(z_s)`, and `supp(z_s) ⊆ S` for closed `S ∋ s`.
      have hy : y = Q.cellOf s := CellTerm.value_att P σ Q h
      subst hy
      refine ⟨fun a ha => ?_, fun S hS hL a ha => ?_⟩
      · have has : a = s := (CellTerm.attachedLeaves_att P σ Q s a).mp ha
        subst has
        exact Q.support_cellOf_self hD a
      · have hss : CellTerm.attachedLeaves P σ Q (Term.leaf (Sum.inr s)) s :=
          (CellTerm.attachedLeaves_att P σ Q s s).mpr rfl
        have hs : S s := hL s hss
        have hclosed : ∀ s' : Q.Idx, S s' → ∀ a, Q.support (Q.cellOf s').2 a → S a :=
          (Q.isClosedSet_iff_support hD S).mp hS
        exact hclosed s hs a ha
  | node g ts ih =>
    intro y h
    obtain ⟨w, hy, hw⟩ := CellTerm.value_node P σ Q h
    subst hy
    refine ⟨fun a ha => ?_, fun S hS hL a ha => ?_⟩
    · -- (1) `att(t_j) ⊆ supp(F(c^g_{L_j})^* w) ⊆ supp(w) = supp(φ_g^* w)`.
      obtain ⟨j, hj⟩ := (CellTerm.attachedLeaves_node P σ Q g ts a).mp ha
      have h1 : Q.support (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w) a :=
        (ih j _ (hw j)).left a hj
      have h2 : Q.support w a := Q.support_restrict _ w a h1
      exact (RelCellComplex.support_gen_iff P Q hΘ g w a).mpr h2
    · -- (2) `supp(φ_g^* w) = supp(w)` is the union of the supports of the components of
      -- `w` at the vertices of the zigzag (`thm:support-amalgam` at `F_*(c^g)`).
      have h1 : Q.support w a := (RelCellComplex.support_gen_iff P Q hΘ g w a).mp ha
      have hcolim : IsColimit (F.mapCocone (σ g).cocone) := F.mapCocone_isColimit (σ g).isColimit
      have hleg : ∃ v, Q.support (Y.val.restrict ((F.mapCocone (σ g).cocone).leg v) w) a :=
        (Q.support_iff_leg hD hcolim w a).mp h1
      obtain ⟨v, hv⟩ := hleg
      -- The support of the component at `v` lies in that of a long component.
      have hlong : ∃ j : Fin ((σ g).table.width + 1),
          Q.support (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j))) w) a := by
        cases v with
        | inl j => exact ⟨j, hv⟩
        | inr j =>
          -- At the short vertex `S_j`, the component is a face of the long component at
          -- `L_j` (`lem:cocone-short-leg`, read on elements).
          have hface : Y.val.restrict ((F.mapCocone (σ g).cocone).leg (Sum.inr j)) w
              = Y.val.restrict (D.incl.map ((σ g).table.edgeHom (Zigzag.Edge.left j)))
                  (Y.val.restrict ((F.mapCocone (σ g).cocone).leg (Sum.inl j.castSucc)) w) :=
            restrict_cocone_leg_left Y.val (F.mapCocone (σ g).cocone) j w
          have h2 : Q.support (Y.val.restrict (D.incl.map ((σ g).table.edgeHom
              (Zigzag.Edge.left j))) (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j.castSucc))) w))
              a :=
            Eq.mp (congrArg (fun z => Q.support z a) hface) hv
          have h3 : Q.support (Y.val.restrict (F.cell ((σ g).leg (Sum.inl j.castSucc))) w) a :=
            Q.support_restrict _ _ a h2
          exact ⟨j.castSucc, h3⟩
      obtain ⟨j, hj⟩ := hlong
      -- `supp(F(c^g_{L_j})^* w) ⊆ S` by induction, since `att(t_j) ⊆ att(t) ⊆ S`.
      have hLj : ∀ b, CellTerm.attachedLeaves P σ Q (ts j) b → S b := fun b hb =>
        hL b ((CellTerm.attachedLeaves_node P σ Q g ts b).mpr ⟨j, hb⟩)
      exact (ih j _ (hw j)).right S hS hLj a hj

/-- Membership in subcomplexes through a term (`cor:subcomplex-terms`). Let `Θ` be a globular
completion (`def:completion`), `F : Θ → D` a morphism of globular extensions with a presentation `P`
as a relative cellular morphism, `σ` a family of globular sum structures on the arities of its
generators, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex, with index set `A_Q`. Let `t` be a term of `Q` with the value a `k`-cell `y` of `Y`
(`def:cell-term`), and `S ⊆ A_Q` a closed set (`def:closed-index-set`). Then `y` lies in the
submodel `Y_S` (`def:submodel-on`) if and only if `S` contains every attached leaf of `t`
(`def:term-attached-leaves`). Proof: by `thm:supports`, part (3), `y ∈ Y_S` if and only if
`supp_Q(y) ⊆ S`; by `thm:support-terms`, `supp_Q(y) ⊆ S` if and only if `att(t) ⊆ S`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.mem_submodelOn_iff_attachedLeaves
    (hΘ : IsCompletion Θ) (P : RelCellular F)
    (σ : (g : P.tower.Gen) → GlobularSumOn Θ (P.genArity g)) (Q : RelCellComplex i)
    (t : CellTerm P σ Q) (y : Σ k : Nat, Y.val.Cell k) (h : CellTerm.HasValue P σ Q t y)
    {S : Q.Idx → Prop} (hS : Q.IsClosedSet S) :
    (Q.submodelOn S).mem _ y.2 ↔ ∀ a, CellTerm.attachedLeaves P σ Q t a → S a := by
  have hD : IsCellular D := ⟨Θ, hΘ, F, ⟨P⟩⟩
  have ht : (∀ a, CellTerm.attachedLeaves P σ Q t a → Q.support y.2 a) ∧
      ∀ S : Q.Idx → Prop, Q.IsClosedSet S → (∀ a, CellTerm.attachedLeaves P σ Q t a → S a) →
        ∀ a, Q.support y.2 a → S a :=
    hΘ.support_cellTerm P σ Q t y h
  have hsupp : (Q.submodelOn S).mem _ y.2 ↔ ∀ a, Q.support y.2 a → S a :=
    (Q.support_spec hD y.2).right.right S hS
  refine Iff.trans hsupp ⟨fun hs a ha => ?_, fun hL => ht.right S hS hL⟩
  have hsa : Q.support y.2 a := ht.left a ha
  exact hs a hsa

end HomotopyHypothesis.Model
