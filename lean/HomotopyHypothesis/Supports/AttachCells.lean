import HomotopyHypothesis.Supports.BuiltElements
import HomotopyHypothesis.Models.OneStep
import HomotopyHypothesis.ComplexRestriction.Cellular

/-!
# The cells of an attachment over a completion

Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section "Comparing an attachment
with a relative cell complex" (`sec:supports-comparison`): `lem:attachment-cell-cases` and
`lem:attachment-outside-built`.

Let `Θ` be a globular completion and `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, with generators `g`, arities `a_g`, numbers
`d_g` and cells `φ_g`. Let `j : V → A` be a morphism of models of `D` that attaches cells `c_a` to
`V` along cell data `K`; nothing more is assumed of `A`, which is given only by this universal
property. Applied to the one-step presentation of `j` (`def:one-step-presentation`), whose attached
cells are the `c_a` (`lem:one-step-presentation-cells`), the normal form of cells
(`thm:normal-form`) says that every cell of `A` is `j(x)` for a cell `x` of `V`, one of the `c_a`,
or a generated cell `φ_g^* w` with `w ∈ A(F(a_g))` not in the image of `j`
(`IsCompletion.isAttachment_cell_cases`). Now let `Q` be a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, `T ⊆ A_Q`, `u : A → Y` a morphism of models and
`σ` a map from the indices of `K` to `A_Q` outside `T` with `(dim a, u(c_a)) = cell_Q(σ(a))`. Then
`u` sends every cell of `A` not in the image of `j`, and every element of `A` at the image `F(b')`
of an object of `Θ` not in the image of `j`, to an element of `Y` that is not built from `T`
(`IsCompletion.not_mem_builtSub_of_isAttachment_cell`,
`IsCompletion.not_mem_builtSub_of_isAttachment`). The blueprint writes `V'` for the model `A` and
`S` for the set `T`. These lemmas serve the comparison of an attachment with a relative cell
complex in `Supports/Comparison.lean`. The lemmas that assume a completion are declared in the
namespace `HomotopyHypothesis.Globular.IsCompletion`, so that they are applied as `hΘ.lemma` to a
proof `hΘ` that `Θ` is a completion.

## Background

Recall from Models/Attach.lean that `IsAttachment j K c` (`def:is-attachment`) says that the
boundary of each cell `c_a = c a` is the image `j(β_a)` of the boundary datum `β_a` of `K`, and
that morphisms of models out of `A` are exactly the morphisms of models out of `V` together with
fillers of the images of the `β_a`; and from Models/OneStep.lean that `hj.oneStep` is the one-step
presentation of `j` as a relative cell complex. From NormalForm/Cells.lean: the map
`normalCellMap P Q` of the normal form of cells (`def:normal-cell-map`) sends a cell `x` of `X` to
`i(x)`, an index `s` of `Q` to `z_s`, and a pair `(g, w)`, `w ∈ Y(F(a_g))` not in the image of
`i`, to `φ_g^* w`; over a completion it is injective and surjective
(`IsCompletion.normalCellMap_bijective`, `thm:normal-form`). From Supports/Built.lean and
Supports/BuiltElements.lean: the cells of `Y` built from `T` (`CellBuiltFrom P Q T`,
`def:built-cells`) and the sub-presheaf `Y^P_T` of the elements of `Y` all of whose cells are built
from `T` (`builtSub P Q T`, `def:built-elements`). A globular extension is cellular
(`IsCellular`, `def:cellular`) when it has a relative cellular morphism from a globular completion;
over a cellular extension every relative cell complex is injective at every object
(`IsCellular.relCellComplex_injective`, `cor:complex-injective`, ComplexRestriction/Cellular.lean).
Cells of all dimensions are pairs `⟨k, t⟩` of a dimension and a cell.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section AttachCells

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)

/-- The cells of an attachment over a completion (`lem:attachment-cell-cases`). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, with generators `g`, arities `a_g`, numbers `d_g` and cells `φ_g`,
and `j : V → A` a morphism of models of `D` that attaches cells `c_a` to `V` along cell data `K`.
Then every cell `(k, t)` of `A`, of any dimension `k`, is `(k, j(x))` for a `k`-cell `x` of `V`;
or `(dim a, c_a)` for an index `a` of `K`; or `(d_g + 1, φ_g^* w)` for a generator `g` and an
element `w ∈ A(F(a_g))` that is not `j(x)` for any `x`. This is the surjectivity of the map of the
normal form of cells (`thm:normal-form`) for the one-step presentation of `j`
(`def:one-step-presentation`), whose attached cells are the `c_a`
(`lem:one-step-presentation-cells`). The three cases need not exclude one another. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.isAttachment_cell_cases
    (hΘ : IsCompletion Θ) {V A : Mod D} {j : (modelCat D).Hom V A}
    {K : CellData V.val} {c : (a : K.Index) → A.val.Cell (K.dim a)} (hj : IsAttachment j K c)
    (x : Σ k : Nat, A.val.Cell k) :
    (∃ x0 : V.val.Cell x.1, j.app _ x0 = x.2) ∨
    (∃ a : K.Index, x = ⟨K.dim a, c a⟩) ∨
    (∃ (g : P.tower.Gen) (w : A.val.obj (F.obj (P.genArity g))), (¬ ∃ x0, j.app _ x0 = w) ∧
      x = ⟨P.genSystem.pairDim g + 1, A.val.restrict (P.genSystem.fill g) w⟩) := by
  obtain ⟨_, hAsurj⟩ := hΘ.normalCellMap_bijective P hj.oneStep
  obtain ⟨t, ht⟩ := hAsurj x
  subst ht
  match t with
  | Sum.inl ⟨k, x0⟩ => exact Or.inl ⟨x0, rfl⟩
  | Sum.inr (Sum.inl s1) =>
    obtain ⟨a, ha⟩ := hj.oneStep_cellOf s1
    exact Or.inr (Or.inl ⟨a, ha⟩)
  | Sum.inr (Sum.inr ⟨g, ⟨w, hw⟩⟩) => exact Or.inr (Or.inr ⟨g, w, hw, rfl⟩)

variable {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- Images of cells outside the built elements (`lem:attachment-outside-built`, part (1)). Let
`Θ` be a globular completion, `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, `T ⊆ A_Q`, `j : V → A` a morphism of models of `D`
that attaches cells `c_a` to `V` along cell data `K`, `u : A → Y` a morphism of models, and `σ` a
map from the indices of `K` to `A_Q` such that `σ(a) ∉ T` and `(dim a, u(c_a)) = cell_Q(σ(a))`
for every index `a`. Then for every cell `t` of `A`, of any dimension, that is not `j(x)` for
any `x`, the cell `u(t)`, as an element of `Y`, is not built from `T`: it does not lie in
`Y^P_T`. By induction on the cells of `A` over `V` (`lem:cell-induction`, for the one-step
presentation of `j`). An old cell `j(x)` is excluded by the hypothesis on `t`. An attached cell
`c_a` goes to `z_{σ(a)}`, which is not built from `T` since `σ(a) ∉ T` (`lem:built-inversion`). For
a generated cell `φ_g^* w`: the morphism `j` is injective at every object (`cor:complex-injective`),
so its image is a submodel (`lem:submodel-image`) and some cell `F(θ)^* w` of `w`, for a cell `θ` of
`Θ` at `a_g`, is not in the image of `j` (`lem:image-object-cells`); its image under `u` is not
built from `T` by the induction hypothesis, so neither is `u(w)`, since the elements built from
`T` form a sub-presheaf; and then neither is `u(φ_g^* w) = φ_g^* u(w)`, by
`lem:built-saturation`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.not_mem_builtSub_of_isAttachment_cell
    (hΘ : IsCompletion Θ) (T : Q.Idx → Prop) {V A : Mod D} {j : (modelCat D).Hom V A}
    {K : CellData V.val} {c : (a : K.Index) → A.val.Cell (K.dim a)} (hj : IsAttachment j K c)
    (u : (modelCat D).Hom A Y) (σ : K.Index → Q.Idx) (hσT : ∀ a : K.Index, ¬ T (σ a))
    (huc : ∀ a : K.Index,
      (⟨K.dim a, u.app _ (c a)⟩ : Σ k : Nat, Y.val.Cell k) = Q.cellOf (σ a)) :
    ∀ x : Σ k : Nat, A.val.Cell k, (¬ ∃ x0, j.app _ x0 = x.2) →
      ¬ (builtSub P Q T).mem _ (u.app _ x.2) := by
  have hD : IsCellular D := ⟨Θ, hΘ, F, ⟨P⟩⟩
  have hjinj : ∀ b, Function.Injective (j.app b) := hD.relCellComplex_injective hj.oneStep
  -- An element `w` of `A` at `F(a_g)` outside the image of `j` has a cell `F(θ)^* w` outside it:
  -- the image of `j` is a submodel and `Θ` is tabular (`lem:image-object-cells`, part (1)).
  have hcomp : ∀ (g : P.tower.Gen) (w : A.val.obj (F.obj (P.genArity g))),
      (¬ ∃ x, j.app _ x = w) →
      ∃ (k : Nat) (u0 : Θ.Cell k (P.genArity g)),
        ¬ ∃ x, j.app _ x = A.val.restrict (F.cell u0) w := by
    intro g w hw
    refine Classical.byContradiction (fun hno => hw ?_)
    exact hΘ.isTabular.mem_of_forall_cell_mem F
      (isClosedUnderAmalgamation_range j (fun _ => hjinj _)) _ w
      (fun k u0 => Classical.byContradiction (fun hk => hno ⟨k, u0, hk⟩))
  -- Induction on the cells of `A` over `V`, for the one-step presentation of `j`.
  refine hΘ.cell_induction P hj.oneStep _ (fun k x0 h => absurd ⟨x0, rfl⟩ h) ?_ ?_
  · -- An attached cell `c_a` goes to `z_{σ(a)}`, which is not built from `T`.
    intro s _
    obtain ⟨a, ha⟩ := hj.oneStep_cellOf s
    refine Eq.subst (motive := fun x : Σ k : Nat, A.val.Cell k =>
      (¬ ∃ x0, j.app _ x0 = x.2) → ¬ (builtSub P Q T).mem _ (u.app _ x.2)) ha.symm ?_
    intro _ hmem
    have h1 : CellBuiltFrom P Q T ⟨K.dim a, u.app _ (c a)⟩ :=
      Eq.subst (motive := fun t => CellBuiltFrom P Q T ⟨K.dim a, t⟩) (Y.val.restrict_id _ _)
        (hmem (K.dim a) (D.cat.id _))
    exact hσT a ((hΘ.cellBuiltFrom_cellOf_iff P Q T (σ a)).mp
      (Eq.subst (motive := fun t => CellBuiltFrom P Q T t) (huc a) h1))
  · -- A generated cell `φ_g^* w`: some cell of `w` lies outside the image of `j`, and its image
    -- under `u` is not built from `T`.
    intro g w hw ih _ _ _ hmem
    obtain ⟨k, u0, hk⟩ := hcomp g w hw
    refine ih k u0 hk ?_
    have hmemw : (builtSub P Q T).mem _ (u.app _ w) := by
      refine hΘ.mem_builtSub_of_gen P Q T g (u.app _ w) ?_
      refine Eq.subst (motive := fun t => CellBuiltFrom P Q T ⟨_, t⟩) ?_
        (hmem (P.genSystem.pairDim g + 1) (D.cat.id _))
      exact Eq.trans (Y.val.restrict_id _ _) (u.naturality (P.genSystem.fill g) w)
    exact Eq.subst (motive := fun t => (builtSub P Q T).mem _ t)
      (u.naturality (F.cell u0) w).symm ((builtSub P Q T).restrict_mem (F.cell u0) hmemw)

/-- Images of elements outside the built elements (`lem:attachment-outside-built`, part (2)). Let
`Θ` be a globular completion, `F : Θ → D` a
morphism of globular extensions with a presentation `P` as a relative cellular morphism, `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, `T ⊆ A_Q`,
`j : V → A` a morphism of models of `D` that attaches cells `c_a` to `V` along cell data `K`,
`u : A → Y` a morphism of models, and `σ` a map from the indices of `K` to `A_Q` such that
`σ(a) ∉ T` and `(dim a, u(c_a)) = cell_Q(σ(a))` for every index `a`. Then for every object `b'`
of `Θ` and every `w ∈ A(F(b'))` that is not `j(x)` for any `x`, the element `u(w)` is not built
from `T`. The morphism `j` is injective at every object (`cor:complex-injective`), so its image is
a submodel (`lem:submodel-image`) and some cell `F(θ)^* w` of `w`, for a cell `θ` of `Θ` at `b'`,
is not in the image of `j` (`lem:image-object-cells`). Part (1) applies to this cell, whose image
`F(θ)^* u(w)` would be built from `T` if `u(w)` were. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.not_mem_builtSub_of_isAttachment
    (hΘ : IsCompletion Θ) (T : Q.Idx → Prop) {V A : Mod D} {j : (modelCat D).Hom V A}
    {K : CellData V.val} {c : (a : K.Index) → A.val.Cell (K.dim a)} (hj : IsAttachment j K c)
    (u : (modelCat D).Hom A Y) (σ : K.Index → Q.Idx) (hσT : ∀ a : K.Index, ¬ T (σ a))
    (huc : ∀ a : K.Index,
      (⟨K.dim a, u.app _ (c a)⟩ : Σ k : Nat, Y.val.Cell k) = Q.cellOf (σ a))
    (b' : Θ.cat.Obj) (w : A.val.obj (F.obj b')) (hw : ¬ ∃ x, j.app _ x = w) :
    ¬ (builtSub P Q T).mem _ (u.app _ w) := by
  have hD : IsCellular D := ⟨Θ, hΘ, F, ⟨P⟩⟩
  have hjinj : ∀ b, Function.Injective (j.app b) := hD.relCellComplex_injective hj.oneStep
  -- Some cell `F(θ)^* w` of `w` lies outside the image of `j` (`lem:image-object-cells`).
  have hcell : ∃ (k : Nat) (u0 : Θ.Cell k b'),
      ¬ ∃ x, j.app _ x = A.val.restrict (F.cell u0) w := by
    refine Classical.byContradiction (fun hno => hw ?_)
    exact hΘ.isTabular.mem_of_forall_cell_mem F
      (isClosedUnderAmalgamation_range j (fun _ => hjinj _)) _ w
      (fun k u0 => Classical.byContradiction (fun hk => hno ⟨k, u0, hk⟩))
  obtain ⟨k, u0, hk⟩ := hcell
  intro hmem
  exact hΘ.not_mem_builtSub_of_isAttachment_cell P Q T hj u σ hσT huc
    ⟨k, A.val.restrict (F.cell u0) w⟩ hk
    (Eq.subst (motive := fun t => (builtSub P Q T).mem _ t) (u.naturality (F.cell u0) w).symm
      ((builtSub P Q T).restrict_mem (F.cell u0) hmem))

end AttachCells

end HomotopyHypothesis.Model
