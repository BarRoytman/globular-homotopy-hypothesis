import HomotopyHypothesis.Supports.Compute
import HomotopyHypothesis.Prerequisites.FiniteSets

/-!
# Supports are finite

Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section "The support of an
element" (`sec:supports-supports`): `thm:support-finite`.

Let `D` be a cellular globular extension and `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex. For every object `b` of `D` and every
`y ∈ Y(b)`, the support `supp(y)` is a finite set of indices
(`RelCellComplex.isFinite_support`). The proof follows the computation of the support
(Supports/Compute.lean), by induction on the cells of `Y` (`lem:cell-induction`), for a completion
`Θ` and a presentation `P` of a relative cellular morphism `F : Θ → D`, which exist because `D`
is cellular: an old cell has empty support; the support of an attached cell `z_s` lies in `{s}`
together with the supports of its source and its target; and the support of a generated cell
`φ_g^* w` is that of `w`, the union of the supports of the finitely many restrictions of `w`
along the legs of the image of a colimit cocone of a table with vertex `a_g` in `Θ`. An element
at any object `b` is treated in the same way, at a colimit cocone of a table with vertex `b`. No
finiteness of the cells of `Θ` is assumed or used, only that a zigzag has finitely many
vertices; and `Q` may attach infinitely many cells. The headline form `Model.isFinite_support` is
in Supports/Main.lean.

## Background

Recall from Prerequisites/Free.lean that a set `V` is finite (`IsFinite V`, `def:finite-set`) when
every family of natural numbers indexed by `V` is bounded; "`supp(y)` is finite" is
`IsFinite {a // Q.support y a}`, for the subtype of the indices lying in the support. The
vertices of the zigzag of a table form a finite set (`Zigzag.graph_isFinite`, `lem:zigzag-finite`,
Prerequisites/Zigzag.lean), and finite sets are closed under subsets, unions of two sets and
unions of finite families (Prerequisites/FiniteSets.lean: `lem:finite-set-subsets`,
`lem:finite-set-small`, `lem:finite-set-unions`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Finite

variable {D : GlobularExtension} {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- Supports are finite (`thm:support-finite`). Let `D` be a cellular globular extension,
`Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, `b` an
object of `D` and `y ∈ Y(b)`. Then `supp(y)` is finite. With `D` cellular over a completion `Θ`
through a presentation `P`, by induction on the cells of `Y` (`lem:cell-induction`) for the
property "the support is finite": an old cell has empty support (`lem:support-restrict`,
`lem:finite-set-small`); the support of `z_s` lies in `{s} ∪ supp(src z_s) ∪ supp(tgt z_s)`
(`thm:support-attached`), finite by the induction hypothesis (`lem:finite-set-small`,
`lem:finite-set-unions`); the support of a generated cell `φ_g^* w` is that of `w`
(`thm:support-generated`), the union of the supports of the restrictions `F(c'_v)^* w` along the
image of a colimit cocone `c'` of a table with vertex `a_g` in `Θ` (`thm:completion-tabular`,
`lem:image-cocone`, `thm:support-amalgam`), finite by the induction hypothesis since a zigzag has
finitely many vertices (`lem:zigzag-finite`, `lem:finite-set-unions`). An element at any object `b`
of `D` is handled by `thm:support-amalgam` at a colimit cocone of a table with vertex `b`, `D`
being tabular (`cor:tabular-of-rel-cellular`), and by the case of cells. The headline form is
`Model.isFinite_support` (Supports/Main.lean). -/
theorem RelCellComplex.isFinite_support (hD : IsCellular D) (Q : RelCellComplex i)
    {b : D.cat.Obj} (y : Y.val.obj b) : IsFinite {a : Q.Idx // Q.support y a} := by
  have hD' := hD
  obtain ⟨Θ, hΘ, F, ⟨P⟩⟩ := hD'
  have hDtab : IsTabular D := IsTabular.of_isRelativeCellular ⟨P⟩ hΘ.isTabular
  -- Step 1 of the blueprint proof, at a globular sum: the union over the finitely many legs.
  have hsum : ∀ {T : Table} {c : Cocone (Functor.comp D.incl T.functor)}, IsColimit c →
      ∀ y' : Y.val.obj c.pt,
        (∀ v, IsFinite {a // Q.support (Y.val.restrict (c.leg v) y') a}) →
        IsFinite {a // Q.support y' a} := by
    intro T c hc y' hv
    exact isFinite_subtype_mono
      (isFinite_subtype_exists (Zigzag.graph_isFinite T.width).vert _ hv)
      (fun a ha => (Q.support_iff_leg hD hc y' a).mp ha)
  -- Step 2, at the image `F(b')` of an object of `Θ`: Step 1 at the image of a colimit cocone of a
  -- table with vertex `b'` (`lem:image-cocone`).
  have himg : ∀ (b' : Θ.cat.Obj) (w : Y.val.obj (F.obj b')),
      (∀ (k : Nat) (u : Θ.Cell k b'),
        IsFinite {a // Q.support (Y.val.restrict (F.cell u) w) a}) →
      IsFinite {a // Q.support w a} := by
    intro b' w hw
    obtain ⟨T, c, hc, hpt⟩ := hΘ.isTabular b'
    subst hpt
    exact hsum (F.mapCocone_isColimit hc) w (fun v => hw _ (c.leg v))
  -- Step 3, cells, by induction on the cells of `Y`.
  have hcells : ∀ t : Σ k : Nat, Y.val.Cell k, IsFinite {a // Q.support t.2 a} := by
    refine hΘ.cell_induction P Q _ ?_ ?_ ?_
    · -- An old cell has empty support.
      intro k x
      exact isFinite_subtype_mono isFinite_subtype_false (fun a ha => Q.not_support_base x a ha)
    · -- An attached cell `z_s`: `{s}` and the supports of its source and its target.
      intro s ih
      have hR : IsFinite {a // a = s ∨ ∃ (m : Nat) (y : Y.val.Cell (m + 1)),
          Q.cellOf s = ⟨m + 1, y⟩ ∧ (Q.support (Y.val.src y) a ∨ Q.support (Y.val.tgt y) a)} := by
        refine isFinite_subtype_or (isFinite_subtype_eq s) ?_
        generalize hz : Q.cellOf s = z at ih ⊢
        obtain ⟨d, ys⟩ := z
        cases d with
        | zero =>
          refine isFinite_subtype_mono isFinite_subtype_false (fun a ⟨m, y, h, _⟩ => ?_)
          exact absurd (Sigma.mk.inj h).left (Nat.succ_ne_zero m).symm
        | succ m =>
          obtain ⟨hfs, hft⟩ := ih m ys rfl
          refine isFinite_subtype_mono (isFinite_subtype_or hfs hft)
            (fun a ⟨m', y', h, h'⟩ => ?_)
          cases h
          exact h'
      exact isFinite_subtype_mono hR (fun a ha => (Q.support_cellOf_iff hD s a).mp ha)
    · -- A generated cell `φ_g^* w`: the support of `w`, finite by Step 2 at `a_g`.
      intro g w _ ih _ _
      exact isFinite_subtype_mono (himg (P.genArity g) w ih)
        (fun a ha => (Q.support_gen_iff P hΘ g w a).mp ha)
  -- Step 4, elements: Step 1 at a colimit cocone of a table with vertex `b`, `D` being tabular.
  obtain ⟨T, c, hc, hpt⟩ := hDtab b
  subst hpt
  exact hsum hc y (fun v => hcells ⟨T.label v, _⟩)

end Finite

end HomotopyHypothesis.Model
