import HomotopyHypothesis.Supports.AttachCells
import HomotopyHypothesis.Models.Model

/-!
# The comparison of an attachment with a relative cell complex is injective

Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section "Comparing an attachment
with a relative cell complex" (`sec:supports-comparison`): `lem:attachment-cell-injective` and
`thm:attachment-comparison-injective`.

Let `Θ` be a globular completion, `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, and `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, with index set `A_Q` and attached cells `z_s`. Let
`T ⊆ A_Q`, let `j : V → A` be a morphism of models of `D` that attaches cells `c_a` to `V` along
cell data `K`, and let `u : A → Y` be a morphism of models such that `u ∘ j` is injective at every
object with all its values built from `T`, and such that an injective map `σ` from the indices of
`K` to `A_Q` outside `T` has `(dim a, u(c_a)) = cell_Q(σ(a))` for every `a`. Then two cells of `A`,
of any dimensions, with the same image under `u` are equal
(`IsCompletion.isAttachment_cell_injective`), and `u` is injective at every object
(`IsCompletion.injective_of_isAttachment`). The attachment `A` is arbitrary, given only by its
universal property. The proof of injectivity on cells is an induction on the cells of `A` over
`V`, through the normal form of cells of `A` over `V` (`lem:attachment-cell-cases`) and of `Y` over
`X` (`thm:normal-form`); the images of the cells of `A` that are not old are separated from those
of the old cells by the elements built from `T` (`lem:attachment-outside-built`,
Supports/AttachCells.lean). The blueprint writes `V'` for the model `A` and `S` for the set `T`.

The theorem is the injectivity half of the comparison of an attachment of cells to a submodel
`Y_{S'}` with the submodel `Y_{S''}` (`thm:attach-to-submodel`, Supports/AttachSubmodel.lean),
where `T = S'`.

## Background

Recall from Supports/Built.lean and Supports/BuiltElements.lean: the cells of `Y` built from `T`
(`CellBuiltFrom P Q T`, `def:built-cells`) and the sub-presheaf `Y^P_T` of the elements of `Y` all
of whose cells are built from `T` (`builtSub P Q T`, `def:built-elements`); the elements of the
base `i(x)` lie in `Y^P_T` (`base_mem_builtSub`, `lem:built-base`). From NormalForm/Cells.lean: the
map `normalCellMap P Q` of the normal form of cells (`def:normal-cell-map`), injective and
surjective over a completion (`IsCompletion.normalCellMap_bijective`, `thm:normal-form`), with
summands `Sum.inl` (old cells), `Sum.inr (Sum.inl s)` (attached cells) and `Sum.inr (Sum.inr _)`
(generated cells). From Models/Model.lean: over a tabular extension, a morphism out of a model
that is injective on the cells of every dimension is injective at every object
(`injective_of_injective_globes`, `lem:tabular-injective-cells`); and the target of a relative
cellular morphism out of a tabular extension, such as a completion, is tabular
(`IsTabular.of_isRelativeCellular`, `cor:tabular-of-rel-cellular`; `IsCompletion.isTabular`,
`thm:completion-tabular`). Cells of all dimensions are pairs `⟨k, t⟩`, and
`(⟨k, t⟩ : Σ k, A.val.Cell k) = ⟨k', t'⟩` says that `k = k'` and that `t` and `t'` are the same
cell.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Comparison

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- The comparison is injective on cells (`lem:attachment-cell-injective`). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, `T ⊆ A_Q`, `j : V → A` a morphism of models of `D` that attaches cells
`c_a` to `V` along cell data `K`, and `u : A → Y` a morphism of models such that `u ∘ j` is
injective at every object and `u(j(x))` is built from `T` for every element `x` of `V`. Let `σ` be
an injective map from the indices of `K` to `A_Q` with `σ(a) ∉ T` and
`(dim a, u(c_a)) = cell_Q(σ(a))` for every index `a`. Then any two cells `(k, t)` and `(k', t')`
of `A` with `(k, u(t)) = (k', u(t'))` are equal. By induction on the cell `(k, t)` of `A` over `V`
(`lem:cell-induction`), with the three cases for `(k', t')` (`lem:attachment-cell-cases`): two old
cells, by the injectivity of `u ∘ j`; an old cell and an attached or generated cell, because the
image of an old cell is built from `T` and the images of the others are not (`lem:built-inversion`,
`lem:attachment-outside-built`, `lem:built-saturation`); two attached cells, by the injectivity of
the map of the normal form of `Y` over `X` (`thm:normal-form`), then of `σ`; an attached cell and a
generated cell `φ_g^* w`, by the normal form, the element `u(w)` not being in the image of `i`
(`lem:built-base`); two generated cells `φ_g^* w` and `φ_{g'}^* w'`, by the normal form, which gives
`g = g'` and `u(w) = u(w')`, then the induction hypothesis on the cells `F(θ)^* w` of `w`, which
gives `w = w'` (`lem:image-object-cells`, part (2)). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.isAttachment_cell_injective
    (hΘ : IsCompletion Θ) (T : Q.Idx → Prop) {V A : Mod D} {j : (modelCat D).Hom V A}
    {K : CellData V.val} {c : (a : K.Index) → A.val.Cell (K.dim a)} (hj : IsAttachment j K c)
    (u : (modelCat D).Hom A Y)
    (huj : ∀ b : D.cat.Obj, Function.Injective (fun x : V.val.obj b => u.app b (j.app b x)))
    (hujT : ∀ (b : D.cat.Obj) (x : V.val.obj b), (builtSub P Q T).mem b (u.app b (j.app b x)))
    (σ : K.Index → Q.Idx) (hσ : Function.Injective σ) (hσT : ∀ a : K.Index, ¬ T (σ a))
    (huc : ∀ a : K.Index,
      (⟨K.dim a, u.app _ (c a)⟩ : Σ k : Nat, Y.val.Cell k) = Q.cellOf (σ a)) :
    ∀ (x : Σ k : Nat, A.val.Cell k) (k' : Nat) (y' : A.val.Cell k'),
      (⟨x.1, u.app _ x.2⟩ : Σ k : Nat, Y.val.Cell k) = ⟨k', u.app _ y'⟩ → x = ⟨k', y'⟩ := by
  obtain ⟨hYinj, _⟩ := hΘ.normalCellMap_bijective P Q
  -- The images of the elements of `A` outside the image of `j` are not built from `T`
  -- (`lem:attachment-outside-built`, part (2)).
  have outE := hΘ.not_mem_builtSub_of_isAttachment P Q T hj u σ hσT huc
  have hmemS : ∀ {y y' : Σ k : Nat, Y.val.Cell k}, y = y' → (builtSub P Q T).mem _ y.2 →
      (builtSub P Q T).mem _ y'.2 := fun h hy => by cases h; exact hy
  -- The images of the attached cells and of the generated cells of `A` are not built from `T`:
  -- facts (a) and (b) of the blueprint proof.
  have hcellOf : ∀ {y : Σ k : Nat, Y.val.Cell k}, (builtSub P Q T).mem _ y.2 →
      CellBuiltFrom P Q T y := fun {y} hy =>
    Eq.subst (motive := fun t => CellBuiltFrom P Q T ⟨y.1, t⟩) (Y.val.restrict_id _ _)
      (hy y.1 (D.cat.id _))
  have hatt_out : ∀ a : K.Index, ¬ (builtSub P Q T).mem _ (u.app _ (c a)) := fun a hmem =>
    hσT a ((hΘ.cellBuiltFrom_cellOf_iff P Q T (σ a)).mp
      (Eq.subst (motive := fun t => CellBuiltFrom P Q T t) (huc a)
        (hcellOf (y := ⟨K.dim a, u.app _ (c a)⟩) hmem)))
  have hgen_out : ∀ (g : P.tower.Gen) (w : A.val.obj (F.obj (P.genArity g))),
      (¬ ∃ x0, j.app _ x0 = w) →
      ¬ (builtSub P Q T).mem _ (u.app _ (A.val.restrict (P.genSystem.fill g) w)) := by
    intro g w hw hmem
    refine outE (P.genArity g) w hw (hΘ.mem_builtSub_of_gen P Q T g (u.app _ w) ?_)
    exact Eq.subst (motive := fun t => CellBuiltFrom P Q T ⟨P.genSystem.pairDim g + 1, t⟩)
      (u.naturality (P.genSystem.fill g) w)
      (hcellOf (y := ⟨_, u.app _ (A.val.restrict (P.genSystem.fill g) w)⟩) hmem)
  -- The three cases for the second cell (`lem:attachment-cell-cases`).
  have classify' : ∀ (k : Nat) (y : A.val.Cell k),
      (∃ x0 : V.val.Cell k, j.app _ x0 = y) ∨
      (∃ a : K.Index, (⟨k, y⟩ : Σ k : Nat, A.val.Cell k) = ⟨K.dim a, c a⟩) ∨
      (∃ (g : P.tower.Gen) (w : A.val.obj (F.obj (P.genArity g))), (¬ ∃ x0, j.app _ x0 = w) ∧
        (⟨k, y⟩ : Σ k : Nat, A.val.Cell k) =
          ⟨P.genSystem.pairDim g + 1, A.val.restrict (P.genSystem.fill g) w⟩) :=
    fun k y => hΘ.isAttachment_cell_cases P hj ⟨k, y⟩
  -- Fact (c) of the blueprint proof: the elements of the base of `Y` are built from `T`, so the
  -- image `u(w)` of an element `w` outside the image of `j` is outside the image of `i`.
  have hnoti : ∀ (g : P.tower.Gen) (w : A.val.obj (F.obj (P.genArity g))),
      (¬ ∃ x0, j.app _ x0 = w) → ¬ ∃ x0, i.app _ x0 = u.app _ w := fun g w hw ⟨x0, hx0⟩ =>
    outE (P.genArity g) w hw (Eq.subst (motive := fun t => (builtSub P Q T).mem _ t) hx0
      (base_mem_builtSub P Q T x0))
  -- Injectivity on cells, by induction on the cells of `A` over `V`.
  · refine hΘ.cell_induction P hj.oneStep _ ?_ ?_ ?_
    · -- An old cell `j(x0)`.
      intro k x0 k' y' hxx
      have hin : (builtSub P Q T).mem _ (u.app _ y') := hmemS hxx (hujT _ x0)
      rcases classify' k' y' with ⟨x1, hx1⟩ | ⟨a', ha'⟩ | ⟨g', w', hw', hx'⟩
      · subst hx1
        have h1 := sigma_eq_of_map_eq (fun k (x : V.val.Cell k) => u.app _ (j.app _ x))
          (fun k => huj _) hxx
        cases h1
        rfl
      · cases ha'
        exact absurd hin (hatt_out a')
      · cases hx'
        exact absurd hin (hgen_out g' w' hw')
    · -- An attached cell `c_a`.
      intro s _ k' y' hxx
      obtain ⟨a, ha⟩ := hj.oneStep_cellOf s
      have hxx' : (⟨K.dim a, u.app _ (c a)⟩ : Σ k : Nat, Y.val.Cell k) = ⟨k', u.app _ y'⟩ := by
        have h0 := hxx
        rw [ha] at h0
        exact h0
      refine Eq.trans ha ?_
      rcases classify' k' y' with ⟨x1, hx1⟩ | ⟨a', ha'⟩ | ⟨g', w', hw', hx'⟩
      · subst hx1
        exact absurd (hmemS hxx'.symm (hujT _ x1)) (hatt_out a)
      · cases ha'
        have h1 := Eq.trans (huc a).symm (Eq.trans hxx' (huc a'))
        have h2 : σ a = σ a' := Sum.inl.inj (Sum.inr.inj
          (@hYinj (Sum.inr (Sum.inl (σ a))) (Sum.inr (Sum.inl (σ a'))) h1))
        have h3 := hσ h2
        subst h3
        rfl
      · cases hx'
        have h1 : normalCellMap P Q (Sum.inr (Sum.inl (σ a)))
            = normalCellMap P Q (Sum.inr (Sum.inr ⟨g', ⟨u.app _ w', hnoti g' w' hw'⟩⟩)) :=
          Eq.trans (huc a).symm (Eq.trans hxx'
            (congrArg (fun t => (⟨P.genSystem.pairDim g' + 1, t⟩ : Σ k : Nat, Y.val.Cell k))
              (u.naturality (P.genSystem.fill g') w')))
        exact absurd (Sum.inr.inj (hYinj h1)) Sum.inl_ne_inr
    · -- A generated cell `φ_g^* w`.
      intro g w hw ih _ _ k' y' hxx
      have hu : (⟨P.genSystem.pairDim g + 1, u.app _ (A.val.restrict (P.genSystem.fill g) w)⟩ :
          Σ k : Nat, Y.val.Cell k)
          = normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨u.app _ w, hnoti g w hw⟩⟩)) :=
        congrArg (fun t => (⟨P.genSystem.pairDim g + 1, t⟩ : Σ k : Nat, Y.val.Cell k))
          (u.naturality (P.genSystem.fill g) w)
      rcases classify' k' y' with ⟨x1, hx1⟩ | ⟨a', ha'⟩ | ⟨g', w', hw', hx'⟩
      · subst hx1
        exact absurd (hmemS hxx.symm (hujT _ x1)) (hgen_out g w hw)
      · cases ha'
        have h1 := Eq.trans hu.symm (Eq.trans hxx (huc a'))
        exact absurd (Sum.inr.inj (hYinj h1)) Sum.inr_ne_inl
      · cases hx'
        have hu' : (⟨P.genSystem.pairDim g' + 1,
            u.app _ (A.val.restrict (P.genSystem.fill g') w')⟩ : Σ k : Nat, Y.val.Cell k)
            = normalCellMap P Q (Sum.inr (Sum.inr ⟨g', ⟨u.app _ w', hnoti g' w' hw'⟩⟩)) :=
          congrArg (fun t => (⟨P.genSystem.pairDim g' + 1, t⟩ : Σ k : Nat, Y.val.Cell k))
            (u.naturality (P.genSystem.fill g') w')
        have h1 := Sum.inr.inj (Sum.inr.inj (hYinj (Eq.trans hu.symm (Eq.trans hxx hu'))))
        obtain ⟨hg, hgw⟩ := Sigma.mk.inj h1
        subst hg
        have huw : u.app _ w = u.app _ w' := congrArg Subtype.val (eq_of_heq hgw)
        -- The cells of `w` and `w'` agree, by the induction hypothesis; so `w = w'`
        -- (`lem:image-object-cells`, part (2)).
        have hww : w = w' := by
          refine hΘ.isTabular.eq_of_forall_cell_eq F A _ w w' (fun k c0 => ?_)
          have h2 := ih k c0 k (A.val.restrict (F.cell c0) w') (congrArg
            (fun t => (⟨k, t⟩ : Σ k : Nat, Y.val.Cell k))
            (Eq.trans (u.naturality (F.cell c0) w)
              (Eq.trans (congrArg (Y.val.restrict (F.cell c0)) huw)
                (u.naturality (F.cell c0) w').symm)))
          exact eq_of_heq (Sigma.mk.inj h2).right
        subst hww
        rfl

/-- The comparison of an attachment is injective (`thm:attachment-comparison-injective`). Let `Θ`
be a globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as
a relative cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, `T ⊆ A_Q`, `j : V → A` a morphism of models of `D` that attaches cells `c_a`
to `V` along cell data `K`, and `u : A → Y` a morphism of models such that `u ∘ j` is injective at
every object and `u(j(x))` is built from `T` for every element `x` of `V`. Let `σ` be an injective
map from the indices of `K` to `A_Q` with `σ(a) ∉ T` and `(dim a, u(c_a)) = cell_Q(σ(a))` for every
index `a`. Then `u` is injective at every object of `D`. The extension `D` is tabular
(`thm:completion-tabular`, `cor:tabular-of-rel-cellular`), so it suffices that `u` is injective on
the cells of every dimension (`lem:tabular-injective-cells`), which is
`lem:attachment-cell-injective`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.injective_of_isAttachment
    (hΘ : IsCompletion Θ) (T : Q.Idx → Prop) {V A : Mod D} {j : (modelCat D).Hom V A}
    {K : CellData V.val} {c : (a : K.Index) → A.val.Cell (K.dim a)} (hj : IsAttachment j K c)
    (u : (modelCat D).Hom A Y)
    (huj : ∀ b : D.cat.Obj, Function.Injective (fun x : V.val.obj b => u.app b (j.app b x)))
    (hujT : ∀ (b : D.cat.Obj) (x : V.val.obj b), (builtSub P Q T).mem b (u.app b (j.app b x)))
    (σ : K.Index → Q.Idx) (hσ : Function.Injective σ) (hσT : ∀ a : K.Index, ¬ T (σ a))
    (huc : ∀ a : K.Index,
      (⟨K.dim a, u.app _ (c a)⟩ : Σ k : Nat, Y.val.Cell k) = Q.cellOf (σ a)) :
    ∀ b : D.cat.Obj, Function.Injective (u.app b) := by
  have hDtab : IsTabular D := IsTabular.of_isRelativeCellular ⟨P⟩ hΘ.isTabular
  intro b
  -- `D` is tabular, so injectivity at the globes suffices (`lem:tabular-injective-cells`).
  refine injective_of_injective_globes hDtab u (fun m x x' hxx => ?_) b
  have h := hΘ.isAttachment_cell_injective P Q T hj u huj hujT σ hσ hσT huc ⟨m, x⟩ m x'
    (congrArg (fun t => (⟨m, t⟩ : Σ k : Nat, Y.val.Cell k)) hxx)
  exact eq_of_heq (Sigma.mk.inj h).right

end Comparison

end HomotopyHypothesis.Model
