import HomotopyHypothesis.Supports.Support

/-!
# Computing the support

Computing the support from the normal form: elements of a stage, attached cells, generated cells
and elements at a globular sum; closedness through supports. Blueprint chapter "Supports and
subcomplexes" (`ch:supports`), section "The support of an element" (`sec:supports-supports`):
`lem:support-stage`, part (2) of `thm:support-attached`, `thm:support-amalgam`,
`thm:closed-iff-support` and `thm:support-generated`; the remark `rem:support-terms` on them is in
the section "Supports and terms" (`sec:supports-terms`).

Let `D` be a cellular globular extension and `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, with index set `A_Q`, attached cells `z_s` and
steps `step(s)`. The support of an element (`def:support`) is computed by rules that follow the
normal form of cells:
* an element of stage `n` of `Q` lies in `Y_{R_{<n}}` for every `R` containing its support
  (`mem_submodelOn_below_of_inStage`), because its support consists of indices of step less
  than `n` (`support_lt_of_inStage`, `lem:support-restrict`, Supports/Closed.lean);
* the support of an attached cell `z_s` consists of `s` and, when `z_s` has positive dimension,
  the supports of the source and the target of `z_s` (`support_cellOf_iff`);
* at the vertex `|c|` of a colimit cocone `c` of a table, the support of `y` is the union of the
  supports of its restrictions `c_v^* y` along the legs (`support_iff_leg`);
* for a presentation `P` of a relative cellular morphism `F : Θ → D` out of a completion and a
  generator `g` of `P`, the support of the generated cell `φ_g^* w` is that of `w`
  (`support_gen_iff`).
With the support of an old cell `i(x)`, which is empty (`lem:support-restrict`), these rules
determine the support of every cell; the finiteness of supports is proved this way
(Supports/Finite.lean). A set `S ⊆ A_Q` is closed if and only if it contains the support of
`z_s` for every `s ∈ S`, and if and only if it contains the supports of the source and the
target of `z_s` for every `s ∈ S` with `z_s` of positive dimension (`isClosedSet_iff_support`,
`isClosedSet_iff_support_faces`): closedness is a condition on the faces of the attached cells,
read with the support.

The support and the leaves of terms (`rem:support-terms`). By the rule for attached cells, the
support of an attached cell `z_s` of positive dimension contains, besides `s`, the supports of its
source and its target, while the term `⌜s⌝` with the value `z_s` has the single attached leaf
`s`; so the support of a cell is not, in general, the set of the attached leaves of a term of the
cell. Over a completion, for every term `t` of `Q` (`CellTerm`, `def:cell-term`) with the value
`y`, the support of `y` contains the attached leaves of `t` and is contained in every closed set
that contains them (`IsCompletion.support_cellTerm`, `thm:support-terms`,
Supports/SupportTerms.lean). The support being closed (`thm:supports`), it is the least closed
set containing the attached leaves of `t`; the library does not state this equation. So the
theorems that compare a support with a closed set read the same with the attached leaves of a term
in place of the support.

## Background

Recall from Models/Complex.lean and Models/ComplexCells.lean: an element `y` of `Y` lies in
stage `n` of `Q` (`Q.InStage n y`, `def:in-stage`) when it is `λ_n(x)` for an element `x` of the
stage `Q_n`; the source and the target of an attached cell of positive dimension lie in the
stage of its step (`RelCellComplex.inStage_src_tgt`, `lem:attached-cell-boundary`); the step of
an index `s` is `s.1`; and `Q.cellOf s = ⟨m + 1, y⟩` says that `z_s` has dimension `m + 1` and is
the cell `y`. The source and the target of an `(m + 1)`-cell `y` are its restrictions along the
two faces of the globe, `Y.val.restrictCell σ y` and `Y.val.restrictCell τ y`
(`def:presheaf-cell-face`). From Globular/Table.lean: a table `T` (`def:table`) has a diagram
`ι ∘ Δ_T` of globes in `D` over the zigzag of `T` (`def:table-diagram`), with vertices
`v : Zigzag.Vert T.width`. From Prerequisites/Colimit.lean: a cocone `c` under it (`def:cocone`)
has a vertex `c.pt = |c|` and legs `c.leg v`, and `IsColimit c` says that it is a colimit
(`def:colimit`). From Supports/Closed.lean: the truncation `R_{<n}` is `Q.below R n`
(`def:index-truncation`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Compute

variable {D : GlobularExtension} {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- Elements of a stage lie in the truncated submodels (`lem:support-stage`). Let `D` be a
cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, `n ≥ 0`, `y ∈ Y(b)` lying in stage `n` of `Q` (`def:in-stage`), and
`R ⊆ A_Q` with `supp(y) ⊆ R`. Then `y ∈ Y_{R_{<n}}(b)`. The indices in `supp(y)` have step less
than `n` (`lem:support-restrict`), so `supp(y) ⊆ R_{<n}`; and `y ∈ Y_{supp(y)}(b)` (`thm:supports`,
`lem:submodel-on-least`). -/
theorem RelCellComplex.mem_submodelOn_below_of_inStage (hD : IsCellular D)
    (Q : RelCellComplex i) {n : Nat} {b : D.cat.Obj} {y : Y.val.obj b} (hy : Q.InStage n y)
    {R : Q.Idx → Prop} (hR : ∀ a, Q.support y a → R a) :
    (Q.submodelOn (Q.below R n)).mem b y :=
  Q.submodelOn_mono (fun a ha => ⟨hR a ha, Q.support_lt_of_inStage hy a ha⟩) b y
    (Q.support_spec hD y).right.left

/-- The support of an attached cell (`thm:support-attached`, part (2)). Let `D` be a
cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `s, a ∈ A_Q`. Then `a ∈ supp(z_s)` if and only if `a = s`, or there
are `m ≥ 0` and an `(m + 1)`-cell `y` of `Y` with `cell_Q(s) = (m + 1, y)` and
`a ∈ supp(src y) ∪ supp(tgt y)`. "Only if": if `z_s` has dimension `0`, the set `{s}` is closed
and its submodel contains `z_s`; if `z_s = y` has dimension `m + 1`, the set
`R = {s} ∪ supp(src y) ∪ supp(tgt y)` is closed and its submodel contains `z_s`; in both cases
`supp(z_s)` lies in that set. The set `R` is closed: at `s`, the source and the target of `y` lie
in stage `step(s)` (`lem:attached-cell-boundary`), hence in `Y_{R_{<step(s)}}`
(`lem:support-stage`); at the other members of `R`, because the supports of the source and the
target are closed (`thm:supports`). "If": part (1), and `lem:support-restrict` for the source and
the target. -/
theorem RelCellComplex.support_cellOf_iff (hD : IsCellular D) (Q : RelCellComplex i)
    (s a : Q.Idx) :
    Q.support (Q.cellOf s).2 a ↔ a = s ∨ ∃ (m : Nat) (y : Y.val.Cell (m + 1)),
      Q.cellOf s = ⟨m + 1, y⟩ ∧ (Q.support (Y.val.src y) a ∨ Q.support (Y.val.tgt y) a) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hgen : (Q.submodelOn (· = s)).mem _ (Q.cellOf s).2 := Q.cellOf_mem_submodelOn rfl
    have hst0 := Q.inStage_src_tgt s
    generalize hz : Q.cellOf s = z at hgen h hst0
    obtain ⟨d, ys⟩ := z
    cases d with
    | zero =>
      -- Dimension `0`: the set `{s}` is closed.
      have hR : Q.IsClosedSet (· = s) := by
        intro a' ha' m y h'
        subst ha'
        exact absurd (Sigma.mk.inj (Eq.trans hz.symm h')).left (Nat.succ_ne_zero m).symm
      exact Or.inl (h _ hR hgen)
    | succ m =>
      -- `R = {s} ∪ supp(src z_s) ∪ supp(tgt z_s)` is closed and its submodel contains `z_s`.
      let R : Q.Idx → Prop := fun a =>
        a = s ∨ (Q.support (Y.val.src ys) a ∨ Q.support (Y.val.tgt ys) a)
      have hst := hst0 m ys rfl
      have hR : Q.IsClosedSet R := by
        intro a ha m' y' h'
        rcases ha with ha | ha | ha
        · subst ha
          have h1 := Eq.trans hz.symm h'
          cases h1
          exact ⟨Q.mem_submodelOn_below_of_inStage hD hst.left (fun a h => Or.inr (Or.inl h)),
            Q.mem_submodelOn_below_of_inStage hD hst.right (fun a h => Or.inr (Or.inr h))⟩
        · have h1 := (Q.support_spec hD (Y.val.src ys)).left a ha m' y' h'
          exact ⟨Q.submodelOn_mono (fun b hb => ⟨Or.inr (Or.inl hb.left), hb.right⟩) _ _ h1.left,
            Q.submodelOn_mono (fun b hb => ⟨Or.inr (Or.inl hb.left), hb.right⟩) _ _ h1.right⟩
        · have h1 := (Q.support_spec hD (Y.val.tgt ys)).left a ha m' y' h'
          exact ⟨Q.submodelOn_mono (fun b hb => ⟨Or.inr (Or.inr hb.left), hb.right⟩) _ _ h1.left,
            Q.submodelOn_mono (fun b hb => ⟨Or.inr (Or.inr hb.left), hb.right⟩) _ _ h1.right⟩
      rcases h R hR (Q.submodelOn_mono (fun a ha => Or.inl ha) _ _ hgen) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨m, ys, rfl, h2⟩
  · rcases h with h | ⟨m, y, hy, h⟩
    · subst h
      exact Q.support_cellOf_self hD a
    · have key : ∀ z : Σ k : Nat, Y.val.Cell k, z = ⟨m + 1, y⟩ → Q.support z.2 a := by
        intro z hz'
        subst hz'
        rcases h with h | h
        · exact Q.support_restrict _ y a h
        · exact Q.support_restrict _ y a h
      exact key _ hy

/-- The support at a globular sum (`thm:support-amalgam`). Let `D` be a cellular globular
extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex, `T` a table (`def:table`), `c` a colimit cocone under the diagram `ι ∘ Δ_T` of `T` in `D`,
with vertex `|c|` and legs `c_v`, `y ∈ Y(|c|)` and `a ∈ A_Q`. Then `a ∈ supp(y)` if and only if
`a ∈ supp(c_v^* y)` for some vertex `v` of the zigzag of `T`; that is,
`supp(y) = ⋃_v supp(c_v^* y)`. "If": `lem:support-restrict`. "Only if": the union `R` of the
supports of the `c_v^* y` is closed (`lem:closed-union-truncation`, `thm:supports`); each `c_v^* y`
lies in `Y_{supp(c_v^* y)} ⊆ Y_R`, so `y ∈ Y_R` by closure under amalgamation at `c`
(`lem:submodel-on-generators`, part (1)); hence `supp(y) ⊆ R`. Any colimit cocone of a table may
be used. -/
theorem RelCellComplex.support_iff_leg (hD : IsCellular D) (Q : RelCellComplex i) {T : Table}
    {c : Cocone (Functor.comp D.incl T.functor)} (hc : IsColimit c) (y : Y.val.obj c.pt)
    (a : Q.Idx) :
    Q.support y a ↔ ∃ v : Zigzag.Vert T.width, Q.support (Y.val.restrict (c.leg v) y) a := by
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => Q.support_restrict _ y a hv⟩
  -- The union of the supports of the restrictions along the legs is closed, and its submodel
  -- contains `y`.
  let R : Q.Idx → Prop := fun a => ∃ v, Q.support (Y.val.restrict (c.leg v) y) a
  have hR : Q.IsClosedSet R :=
    Q.isClosedSet_iUnion _ (fun v => (Q.support_spec hD (Y.val.restrict (c.leg v) y)).left)
  have hmem : (Q.submodelOn R).mem _ y :=
    Q.isClosedUnderAmalgamation_submodelOn R T c hc y (fun v =>
      Q.submodelOn_mono (fun a ha => ⟨v, ha⟩) _ _
        (Q.support_spec hD (Y.val.restrict (c.leg v) y)).right.left)
  exact h R hR hmem

/-- Closedness through supports (`thm:closed-iff-support`, part (1)). Let `D` be a cellular
globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative
cell complex, and `S ⊆ A_Q`. Then `S` is closed if and only if `supp(z_s) ⊆ S` for every
`s ∈ S`. "Only if": `z_s ∈ Y_S` (`lem:submodel-on-generators`). "If": the supports of the source and
the target of `z_s` lie in `supp(z_s)` (`lem:support-restrict`), hence in `S`; the source and the
target lie in stage `step(s)` (`lem:attached-cell-boundary`), hence in `Y_{S_{<step(s)}}`
(`lem:support-stage`). -/
theorem RelCellComplex.isClosedSet_iff_support (hD : IsCellular D) (Q : RelCellComplex i)
    (S : Q.Idx → Prop) :
    Q.IsClosedSet S ↔ ∀ s : Q.Idx, S s → ∀ a, Q.support (Q.cellOf s).2 a → S a := by
  refine ⟨fun hS s hs a ha => ha S hS (Q.cellOf_mem_submodelOn hs), fun h => ?_⟩
  intro s hs m y hy
  have hst := Q.inStage_src_tgt s m y hy
  -- The support of a face of `z_s` lies in the support of `z_s`.
  have hface : ∀ (e : Globe.Face) (a : Q.Idx), Q.support (Y.val.restrictCell e y) a →
      Q.support (Q.cellOf s).2 a := by
    intro e a ha
    have h1 : Q.support y a := Q.support_restrict _ y a ha
    have key : ∀ z : Σ k : Nat, Y.val.Cell k, z = ⟨m + 1, y⟩ → Q.support z.2 a := by
      intro z hz'
      subst hz'
      exact h1
    exact key (Q.cellOf s) hy
  exact ⟨Q.mem_submodelOn_below_of_inStage hD hst.left
      (fun a ha => h s hs a (hface Globe.Face.sigma a ha)),
    Q.mem_submodelOn_below_of_inStage hD hst.right
      (fun a ha => h s hs a (hface Globe.Face.tau a ha))⟩

/-- Closedness through the supports of faces (`thm:closed-iff-support`, part (2)). Let `D`
be a cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D`
as a relative cell complex, and `S ⊆ A_Q`. Then `S` is closed if and only if, for every `s ∈ S`,
every `m ≥ 0` and every `(m + 1)`-cell `y` of `Y` with `cell_Q(s) = (m + 1, y)`:
`supp(src y) ⊆ S` and `supp(tgt y) ⊆ S`. It follows from part (1) and `thm:support-attached`. This
is closedness as a condition on the faces of the attached cells of `S`, read with the support. -/
theorem RelCellComplex.isClosedSet_iff_support_faces (hD : IsCellular D) (Q : RelCellComplex i)
    (S : Q.Idx → Prop) :
    Q.IsClosedSet S ↔ ∀ s : Q.Idx, S s → ∀ (m : Nat) (y : Y.val.Cell (m + 1)),
      Q.cellOf s = ⟨m + 1, y⟩ →
        (∀ a, Q.support (Y.val.src y) a → S a) ∧ (∀ a, Q.support (Y.val.tgt y) a → S a) := by
  refine Iff.trans (Q.isClosedSet_iff_support hD S) ⟨fun h s hs m y hy => ?_, fun h s hs a ha => ?_⟩
  · refine ⟨fun a ha => h s hs a ?_, fun a ha => h s hs a ?_⟩
    · exact (Q.support_cellOf_iff hD s a).mpr (Or.inr ⟨m, y, hy, Or.inl ha⟩)
    · exact (Q.support_cellOf_iff hD s a).mpr (Or.inr ⟨m, y, hy, Or.inr ha⟩)
  · rcases (Q.support_cellOf_iff hD s a).mp ha with h1 | ⟨m, y, hy, h1 | h1⟩
    · subst h1
      exact hs
    · exact (h s hs m y hy).left a h1
    · exact (h s hs m y hy).right a h1

end Compute

section ComputeGen

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- The support of a generated cell (`thm:support-generated`). Let `Θ` be a globular
completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, whose generators `g` have arities `a_g`, numbers `d_g` and cells `φ_g`, `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, `g` a
generator, `w ∈ Y(F(a_g))` and `a ∈ A_Q`. Then `a ∈ supp(φ_g^* w)` if and only if `a ∈ supp(w)`;
that is, `supp(φ_g^* w) = supp(w)`. "Only if": `φ_g^* w` is a restriction of `w`
(`lem:support-restrict`). "If": for a closed `S` with `φ_g^* w ∈ Y_S`, the cell `φ_g^* w` is built
from `S` (`thm:closed-iff-closed-for`, `thm:submodel-on-built`, `lem:built-base`), hence so is the
element `w` (`lem:built-saturation`), so `w ∈ Y_S` (`lem:built-in-submodel`,
`thm:completion-tabular`). Here `D` is cellular over `Θ` through `F`; the statement names `P`
because its generators name the generated cells. -/
theorem RelCellComplex.support_gen_iff (hΘ : IsCompletion Θ) (g : P.tower.Gen)
    (w : Y.val.obj (F.obj (P.genArity g))) (a : Q.Idx) :
    Q.support (Y.val.restrict (P.genSystem.fill g) w) a ↔ Q.support w a := by
  refine ⟨fun h S hS hw => h S hS ((Q.submodelOn S).restrict_mem _ hw), fun h => ?_⟩
  intro S hS hz
  -- The generated cell is built from `S`, hence so is `w` (`lem:built-saturation`), hence
  -- `w ∈ Y_S`.
  have hb := hΘ.submodelOn_le_builtSub P Q (hΘ.isClosedFor_of_isClosedSet P Q hS) _ _ hz
  have hc := cellBuiltFrom_of_mem_builtSub P Q
    (y := ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩) hb
  have hw := hΘ.mem_builtSub_of_gen P Q S g w hc
  exact h S hS (hΘ.isTabular.builtSub_le_submodelOn P Q S _ w hw)

end ComputeGen

end HomotopyHypothesis.Model
