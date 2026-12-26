import HomotopyHypothesis.PresentedComplexes.Complexes
import HomotopyHypothesis.Supports.Main
import HomotopyHypothesis.NormalForm.Main

/-!
# Pairs, attached cells, and agreement on a submodel

This file formalizes the second part of the blueprint section "Complexes and pairs"
(sec:presentedcomplexes-complexes). It defines a pair over a globular extension `E` relative to a
model `X`: a complex `Z` relative to `X` with a closed set `S` of indices of its presentation,
whose subcomplex is the submodel `Z_S` on `S` (def:complex-pair, `ComplexPair` and
`ComplexPair.Mem`). A pair of complexes is a pair relative to the empty model, a term of
`ComplexPair E (emptyModel E)`.

Three results about attached cells follow. Over a cellular extension, distinct indices of a complex
relative to `X` have distinct attached cells (lem:complex-attached-cells,
`RelComplex.cellOf_injective`). Over a cellular extension, a set of indices is closed when the
source and the target of each of its attached cells of positive dimension are attached cells with
indices in the set (lem:closed-of-attached-faces, `RelComplex.isClosedSet_of_attached_faces`). Two
morphisms of models out of the top of a relative cell complex that agree on the base and on the
attached cells of a set `S` of indices agree on the submodel on `S` (lem:agree-on-submodel-on,
`RelCellComplex.app_eq_of_mem_submodelOn`); for a complex the condition on the base holds
automatically, since the base is the empty model (cor:complex-agree-on-submodel-on,
`CellComplex.app_eq_of_mem_submodelOn`).

The formalization follows the blueprint proofs. The definition `equalizerSub` and the lemma
`isClosedUnderAmalgamation_equalizerSub` are the two steps of the proof of
lem:agree-on-submodel-on: the elements on which two morphisms agree form a sub-presheaf, closed
under amalgamation when the target is a model. They are not used outside this file.

## Background

A complex over `E` relative to a model `X` (`RelComplex E X`, in
`PresentedComplexes/Complexes.lean`, def:presented-complex) is a model `Z` of `E` with a morphism of
models `Z.base : X → Z` and a presentation `Z.pres` of it as a relative cell complex; a complex
(`CellComplex E`) is a complex relative to the empty model. Such a presentation `Q` of a morphism of
models `i : X → Y` (`RelCellComplex i`, in `Models/Complex.lean`, def:rel-cell-complex) builds `Y`
from `X` by attaching cells in countably many steps. Its indices `Q.Idx` are the pairs `(n, a)` of a
step `n` and a cell `a` attached at step `n` (def:presentation-index), and `Q.cellOf a` is the
attached cell `z_a` of `Y` together with its dimension.

For a set `S` of indices, the submodel `Y_S` on `S` (`RelCellComplex.submodelOn`, in
`Supports/Submodel.lean`, def:submodel-on) is the least sub-presheaf of `Y` that is closed under
amalgamation in `Y` and contains the image of `i` and the cells `z_a` for `a ∈ S`. A sub-presheaf
`P` of a presheaf `X` is closed under amalgamation in `X` (`IsClosedUnderAmalgamation`, in
`Models/Submodel.lean`, def:submodel) if an element of `X` at the vertex of a globular sum lies in
`P` whenever its restrictions along all legs of the sum do. The set `S` is closed
(`RelCellComplex.IsClosedSet`, in `Supports/Closed.lean`, def:closed-index-set) if, for every
`a ∈ S` with `z_a` of positive dimension, the source and the target of `z_a` lie in the submodel on
the indices of `S` of step less than the step of `a`.

A globular extension is cellular (`IsCellular`, in `Cellular/Tower.lean`, def:cellular) if it
admits a relative cellular morphism from a globular completion.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Pairs -/

variable (E) in
/-- **Pairs** (def:complex-pair): for a model `X` of `E`, a pair over `E` relative to `X` is a
complex `Z` over `E` relative to `X`, with presentation `Q` of its base map `i : X → Z`, together
with a closed set `S` of indices of `Q` (def:closed-index-set). Its subcomplex is the submodel
`Z_S` on `S` (def:submodel-on), which contains `i(x)` for every element `x` of `X`. A pair of
complexes is a pair relative to the empty model. The set `S` is a predicate on the indices. -/
structure ComplexPair (X : Mod E) : Type 1 where
  /-- The complex `Z` relative to `X`. -/
  cx : RelComplex E X
  /-- The set `S` of indices. -/
  sub : cx.pres.Idx → Prop
  /-- The set `S` is closed. -/
  closed : cx.pres.IsClosedSet sub

/-- Cells in the subcomplex of a pair (def:complex-pair): an `n`-cell `z` of `Z` lies in the
subcomplex of the pair `(Z, S)` if `z` belongs to the submodel `Z_S` at the globe `ι(D_n)`. -/
def ComplexPair.Mem {X : Mod E} (P : ComplexPair E X) {n : Nat} (z : P.cx.model.val.Cell n) : Prop :=
  (P.cx.pres.submodelOn P.sub).mem _ z

/-- The defining equation of `ComplexPair.Mem`, for rewriting. -/
theorem ComplexPair.mem_def {X : Mod E} (P : ComplexPair E X) {n : Nat} (z : P.cx.model.val.Cell n) :
    P.Mem z ↔ (P.cx.pres.submodelOn P.sub).mem _ z := Iff.rfl

/-! ### Attached cells -/

/-- Distinct indices have distinct attached cells (lem:complex-attached-cells): let `E` be a
cellular globular extension, `X` a model of `E` and `Z` a complex over `E` relative to `X` with
presentation `Q`. For all indices `a` and `b` of `Q`, if `z_a` and `z_b` have the same dimension
and are equal, then `a = b`. The map `Q.cellOf` sends an index `a` to the pair `(k, z_a)` of the
dimension `k` of `z_a` and the cell. -/
theorem RelComplex.cellOf_injective (hE : IsCellular E) {X : Mod E} (Z : RelComplex E X) :
    Function.Injective Z.pres.cellOf := by
  intro a b hab
  -- The normal-form map of a presentation `P` of a relative cellular morphism `F : Θ → E` and of
  -- the presentation of `Z` is injective (thm:normal-form). On its summand of indices it is the
  -- map `a ↦ (k, z_a)`, so `a` and `b`, read in that summand, have the same image.
  refine Exists.elim hE (fun Θ hΘ => ?_)
  refine Exists.elim hΘ.2 (fun F hF => Nonempty.elim hF (fun P => ?_))
  have h : (Sum.inr (Sum.inl a) : Sum (Σ k : Nat, X.val.Cell k)
        (Sum Z.pres.Idx (Σ g : P.tower.Gen,
          {w : Z.model.val.obj (F.obj (P.genArity g)) // ¬ ∃ x, Z.base.app _ x = w})))
      = Sum.inr (Sum.inl b) :=
    (normalCellMap_bijective hΘ.1 P Z.pres).1 hab
  cases h
  rfl

/-- Closedness from attached faces (lem:closed-of-attached-faces): let `E` be a cellular globular
extension, `X` a model of `E`, `Z` a complex over `E` relative to `X` with presentation `Q`, and
`S` a set of indices of `Q`. Suppose
that for every `a ∈ S`, every `m ≥ 0` and every `(m + 1)`-cell `y` of `Z` with `z_a = y` there are
indices `b` and `b'` in `S` such that `z_b` is the `m`-cell `s(y)` and `z_{b'}` is the `m`-cell
`t(y)`. Then `S` is closed (def:closed-index-set). The equations `Q.cellOf a = ⟨m + 1, y⟩` and
`Q.cellOf b = ⟨m, s(y)⟩` compare cells together with their dimensions. -/
theorem RelComplex.isClosedSet_of_attached_faces (hE : IsCellular E) {X : Mod E}
    (Z : RelComplex E X)
    (S : Z.pres.Idx → Prop)
    (h : ∀ a, S a → ∀ (m : Nat) (y : Z.model.val.Cell (m + 1)), Z.pres.cellOf a = ⟨m + 1, y⟩ →
      (∃ b, S b ∧ Z.pres.cellOf b = ⟨m, Z.model.val.src y⟩) ∧
        ∃ b, S b ∧ Z.pres.cellOf b = ⟨m, Z.model.val.tgt y⟩) :
    Z.pres.IsClosedSet S := by
  -- Step 1: an attached cell `z_b` with `b ∈ S` that lies in stage `n` lies in `Z_{S_{<n}}`. The
  -- index `b` lies in the support of `z_b` (thm:support-attached, the one use of cellularity), and
  -- every member of the support of an element of stage `n` has step less than `n`
  -- (lem:support-restrict, part (3)); so `b ∈ S_{<n}` (lem:submodel-on-generators).
  have key : ∀ (n : Nat) (b : Z.pres.Idx), S b → ∀ c : (Σ k : Nat, Z.model.val.Cell k),
      c = Z.pres.cellOf b → Z.pres.InStage n c.2 →
        (Z.pres.submodelOn (Z.pres.below S n)).mem _ c.2 := by
    intro n b hb c hc hn
    subst hc
    have hsupp : Z.pres.support (Z.pres.cellOf b).2 b := Z.pres.support_cellOf_self hE b
    have hlt : b.1 < n := Z.pres.support_lt_of_inStage hn b hsupp
    exact Z.pres.cellOf_mem_submodelOn (S := Z.pres.below S n) ⟨hb, hlt⟩
  intro a ha m y hy
  -- Step 2: the source and the target of `z_a` lie in the stage of the step of `a`
  -- (lem:attached-cell-boundary, part (2)).
  have hst :
      Z.pres.InStage a.1 (Z.model.val.src y) ∧ Z.pres.InStage a.1 (Z.model.val.tgt y) :=
    Z.pres.inStage_src_tgt a m y hy
  -- Step 3: by hypothesis they are attached cells with indices in `S`, so Step 1 applies.
  refine Exists.elim (h a ha m y hy).left (fun b hb => ?_)
  refine Exists.elim (h a ha m y hy).right (fun b' hb' => ?_)
  exact ⟨key a.1 b hb.left ⟨m, Z.model.val.src y⟩ hb.right.symm hst.left,
    key a.1 b' hb'.left ⟨m, Z.model.val.tgt y⟩ hb'.right.symm hst.right⟩

/-! ### Agreement on a submodel -/

/-- The sub-presheaf of the elements of `X` on which two morphisms of presheaves `f, g : X → Y`
agree, a step of the proof of lem:agree-on-submodel-on. It is closed under restriction because `f`
and `g` commute with restriction. -/
def equalizerSub {X Y : Presheaf E.cat} (f g : PresheafHom X Y) : SubPresheaf X where
  mem b x := f.app b x = g.app b x
  restrict_mem h _ hx :=
    Eq.trans (f.naturality h _) (Eq.trans (congrArg (Y.restrict h) hx) (g.naturality h _).symm)

/-- When the target `V` is a model, the elements on which two morphisms `f, g : X → V` agree form a
sub-presheaf closed under amalgamation in `X`, a step of the proof of lem:agree-on-submodel-on: an
element of `V` at the vertex of a globular sum is determined by its restrictions along the legs
(lem:sends-to-limit-ext). -/
theorem isClosedUnderAmalgamation_equalizerSub {X : Presheaf E.cat} {V : Mod E}
    (f g : PresheafHom X V.val) : IsClosedUnderAmalgamation X (equalizerSub f g) :=
  fun T c hc x hx => (V.property T c hc).ext (f.app c.pt x) (g.app c.pt x) (fun v =>
    Eq.trans (f.naturality (c.leg v) x).symm (Eq.trans (hx v) (g.naturality (c.leg v) x)))

/-- Morphisms that agree on the attached cells of a set (lem:agree-on-submodel-on): let `Q` be a
presentation of a morphism of models `i : X → Y` of `E` as a relative cell complex, `S` a set of
indices of `Q`, `V` a model of `E` (written `W` in the blueprint), and `f, g : Y → V` morphisms of
models such that `f ∘ i = g ∘ i` and `f(z_a) = g(z_a)` for every `a ∈ S`. Then `f(y) = g(y)` for
every object `b` of `E` and every `y ∈ Y_S(b)`. -/
theorem RelCellComplex.app_eq_of_mem_submodelOn {X Y V : Mod E} {i : (modelCat E).Hom X Y}
    (Q : RelCellComplex i) (S : Q.Idx → Prop) (f g : (modelCat E).Hom Y V)
    (hX : (modelCat E).comp f i = (modelCat E).comp g i)
    (hS : ∀ a, S a → f.app _ (Q.cellOf a).2 = g.app _ (Q.cellOf a).2) {b : E.cat.Obj}
    {y : Y.val.obj b} (hy : (Q.submodelOn S).mem b y) : f.app b y = g.app b y := by
  exact Q.submodelOn_le (T := equalizerSub f g) (isClosedUnderAmalgamation_equalizerSub f g)
    (fun b x => PresheafHom.congr_app hX b x) hS b y hy

/-- Morphisms out of a complex that agree on the attached cells of a set
(cor:complex-agree-on-submodel-on): let `Z` be a complex over `E` with presentation `Q`, `S` a set
of indices of `Q`, `V` a model of `E` (written `W` in the blueprint), and `f, g : Z → V` morphisms
of models such that `f(z_a) = g(z_a)` for every `a ∈ S`. Then `f(y) = g(y)` for every object `b` of
`E` and every `y ∈ Z_S(b)`. -/
theorem CellComplex.app_eq_of_mem_submodelOn (Z : CellComplex E) (S : Z.pres.Idx → Prop)
    {V : Mod E} (f g : (modelCat E).Hom Z.model V)
    (hS : ∀ a, S a → f.app _ (Z.pres.cellOf a).2 = g.app _ (Z.pres.cellOf a).2) {b : E.cat.Obj}
    {y : Z.model.val.obj b} (hy : (Z.pres.submodelOn S).mem b y) : f.app b y = g.app b y :=
  Z.pres.app_eq_of_mem_submodelOn S f g (Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm) hS hy

end HomotopyHypothesis.Model
