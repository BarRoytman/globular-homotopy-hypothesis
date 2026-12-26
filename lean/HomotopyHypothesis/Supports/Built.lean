import HomotopyHypothesis.NormalForm.Induction
import HomotopyHypothesis.NormalForm.Cells
import HomotopyHypothesis.Supports.Closed

/-!
# Cells built from a set of attached cells

Cells and elements built from a set of attached cells, for a presentation of the extension over a
completion: the auxiliary notion through which the normal form of cells enters the chapter.
Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section "Cells built from a set"
(`sec:supports-built`): `def:built-cells`, `def:built-elements`, `def:closed-for`,
`lem:built-mono`, `lem:built-inversion` and `lem:built-intersection`.

Let `F : Θ → D` be a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and cells
`φ_g : ι(D_{d_g + 1}) → F(a_g)`, and let `Q` be a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, with index set `A_Q` and attached cells `z_s`.
For `S ⊆ A_Q`, the cells of `Y` built from `S` (`CellBuiltFrom P Q S`) form the least set of
cells of `Y`, of all dimensions, that contains the old cells `i(x)`, the attached cells `z_s`
with `s ∈ S`, and every generated cell `φ_g^* w`, `w ∈ Y(F(a_g))`, all of whose cells `F(u)^* w`
are in it. An element `y ∈ Y(b)` is built from `S` when all its cells `h^* y` are; these
elements form a sub-presheaf `Y^P_S` of `Y` (`builtSub P Q S`). The set `S` is closed for `P`
(`IsClosedFor P Q S`) when the source and the target of every `z_s`, `s ∈ S`, of positive
dimension are built from `S`. Being built from `S` is monotone in `S` (`CellBuiltFrom.mono`).
Over a completion `Θ`, the normal form of cells (`thm:normal-form`) inverts the rules: `z_a` is
built from `S` only if `a ∈ S`, and a generated cell `φ_g^* w` only if all the cells `F(u)^* w`
are (`IsCompletion.cellBuiltFrom_cellOf_iff`, `IsCompletion.cellBuiltFrom_gen_iff`); and a cell
built from every member of a family of sets is built from their intersection
(`IsCompletion.cellBuiltFrom_iInter`), by induction on cells (`lem:cell-induction`).

"Built from `S`" is auxiliary. It depends on `P`, while closed sets, supports and subcomplexes
are defined from `Q` alone (`def:closed-index-set`, `def:support`, `def:subcomplex`); it is the
tool for the theorems on closed sets and supports (Supports/ClosedFor.lean, Supports/Support.lean,
Supports/Compute.lean). Nor is it a notion of leaves of terms (`CellTerm`, `def:cell-term`; the
attached leaves of a term are `CellTerm.attachedLeaves`, `def:term-attached-leaves`): its rule for
a generated cell `φ_g^* w` asks every cell `F(u)^* w` of `w` to be built from `S`, not only the
components of `w`, whereas a node of a term has children for the long components of `w` only.
The lemmas that assume a completion are declared in the namespace
`HomotopyHypothesis.Globular.IsCompletion`, so that they are applied as `hΘ.lemma` to a proof `hΘ`
that `Θ` is a completion, as in the chapter "Normal forms".

## Background

Recall from Cellular/Generators.lean the generator system `P.genSystem` of `P`
(`def:presentation-generators`): generators `g` of the tower of `P` (`P.tower.Gen`), with arities
`a_g = P.genArity g`, numbers `d_g = P.genSystem.pairDim g` and cells `φ_g = P.genSystem.fill g`.
For a `k`-cell `c` of `Θ` at `a_g`, `F.cell c` is its image `F(c)` (`def:image-cell`), so
`Y.val.restrict (F.cell c) w` is the cell `F(c)^* w` of `Y`. Recall from NormalForm/Cells.lean
the map `normalCellMap P Q` of the normal form of cells (`def:normal-cell-map`), which sends a cell
`x` of `X` to `i(x)`, an index `s` of `Q` to `z_s`, and a pair `(g, w)`, `w ∈ Y(F(a_g))` not in
the image of `i`, to `φ_g^* w`; over a completion it is injective and surjective
(`thm:normal-form`). Cells of all dimensions are pairs `⟨k, y⟩`, and a family of sets of indices
is `S : J → Q.Idx → Prop`, with intersection `fun a => ∀ j, S j a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Supported

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- The cells built from a set of indices (`def:built-cells`). For a morphism `F : Θ → D` of
globular extensions with a presentation `P` as a relative cellular morphism, a presentation `Q`
of a morphism of models `i : X → Y` of `D` as a relative cell complex and `S ⊆ A_Q`, the least
set of cells of `Y`, of all dimensions, that contains `i(x)` for every cell `x` of `X` (`old`),
contains `z_s` for every `s ∈ S` (`attached`), and contains `φ_g^* w` for every generator `g` and
every `w ∈ Y(F(a_g))` such that `F(u)^* w` belongs to it for every cell `u` of `Θ` at `a_g`
(`generated`). An inductive predicate, whose three constructors are the three rules. The rule
`generated` does not require `w` to lie outside the image of `i`; when `w = i(x)`, the cell
`φ_g^* w = i(φ_g^* x)` is also an old cell. Over a completion, the inversion lemmas
`IsCompletion.cellBuiltFrom_cellOf_iff` and `IsCompletion.cellBuiltFrom_gen_iff` reverse the
rules for attached and generated cells: `z_a` is built from `S` only if `a ∈ S`, and `φ_g^* w`
only if all the cells `F(u)^* w` are. -/
inductive CellBuiltFrom (S : Q.Idx → Prop) : (Σ k : Nat, Y.val.Cell k) → Prop
  | old (k : Nat) (x : X.val.Cell k) : CellBuiltFrom S ⟨k, i.app _ x⟩
  | attached (a : Q.Idx) (ha : S a) : CellBuiltFrom S (Q.cellOf a)
  | generated (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g)))
      (hw : ∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
        CellBuiltFrom S ⟨k, Y.val.restrict (F.cell c) w⟩) :
      CellBuiltFrom S ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩

/-- The elements built from a set of indices (`def:built-elements`). For a morphism
`F : Θ → D` of globular extensions with a presentation `P` as a relative cellular morphism, a
presentation `Q` of a morphism of models `i : X → Y` of `D` as a relative cell complex and
`S ⊆ A_Q`, the sub-presheaf `Y^P_S` of `Y` whose elements at an object `b` are the `y ∈ Y(b)`
such that the cell `h^* y` is built from `S` for every `k` and every `k`-cell `h : ι(D_k) → b` of
`D` (`def:cell`). It is closed under restriction because `h^*(f^* y) = (f ∘ h)^* y`. -/
def builtSub (S : Q.Idx → Prop) : SubPresheaf Y.val where
  mem b y := ∀ (k : Nat) (h : D.Cell k b), CellBuiltFrom P Q S ⟨k, Y.val.restrict h y⟩
  restrict_mem := fun {_ _} f {y} hy k h =>
    Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩) (Y.val.restrict_comp f h y)
      (hy k (D.cat.comp f h))

/-- Sets closed for `P` (`def:closed-for`). For a morphism `F : Θ → D` of globular
extensions with a presentation `P` as a relative cellular morphism and a presentation `Q` of a
morphism of models `i : X → Y` of `D` as a relative cell complex, a set `S ⊆ A_Q` is closed for
`P` if for every `s ∈ S`, every `m ≥ 0` and every `(m + 1)`-cell `y` of `Y` with
`cell_Q(s) = (m + 1, y)`, the source and the target of `y` are built from `S`. Over a completion
these are exactly the closed sets (`thm:closed-iff-closed-for`). -/
def IsClosedFor (S : Q.Idx → Prop) : Prop :=
  ∀ a : Q.Idx, S a → ∀ (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
    CellBuiltFrom P Q S ⟨m, Y.val.src y⟩ ∧ CellBuiltFrom P Q S ⟨m, Y.val.tgt y⟩

variable {P Q}

/-- Monotonicity (`lem:built-mono`). For a morphism `F : Θ → D` of globular extensions with
a presentation `P` as a relative cellular morphism, a presentation `Q` of a morphism of models
`i : X → Y` of `D` as a relative cell complex and sets `S ⊆ S' ⊆ A_Q`, every cell of `Y` built
from `S` is built from `S'`, by induction on the derivation. -/
theorem CellBuiltFrom.mono {S S' : Q.Idx → Prop} (h : ∀ a, S a → S' a)
    {y : Σ k : Nat, Y.val.Cell k} (hy : CellBuiltFrom P Q S y) : CellBuiltFrom P Q S' y := by
  induction hy with
  | old k x => exact CellBuiltFrom.old k x
  | attached a ha => exact CellBuiltFrom.attached a (h a ha)
  | generated g w _ ih => exact CellBuiltFrom.generated g w ih

variable (P Q)

/-- Inversion at an attached cell (`lem:built-inversion`, part (1)). Let `Θ` be a globular
completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative
cell complex, and `S ⊆ A_Q`. For every `a ∈ A_Q`, the cell `z_a` is built from `S` if and only
if `a ∈ S`. The last rule of a derivation of `z_a` is compared with `z_a` through the
injectivity of the map of the normal form of cells (`thm:normal-form`, `def:normal-cell-map`): an
old cell is not an attached cell, nor is a generated cell `φ_g^* w`, which is an old cell
`φ_g^*(i(x)) = i(φ_g^* x)` when `w = i(x)` (`def:presheaf-hom`); and two attached cells are equal
only if their indices are. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellBuiltFrom_cellOf_iff
    (hΘ : IsCompletion Θ) (S : Q.Idx → Prop) (a : Q.Idx) :
    CellBuiltFrom P Q S (Q.cellOf a) ↔ S a := by
  obtain ⟨hinj, _⟩ := hΘ.normalCellMap_bijective P Q
  refine Iff.intro (fun h => ?_) (fun ha => CellBuiltFrom.attached a ha)
  -- Every built cell equal to `z_a` comes from one of the three rules; each rule is compared
  -- with `z_a` through the injectivity of the map of the normal form.
  have key : ∀ y, CellBuiltFrom P Q S y → y = Q.cellOf a → S a := by
    intro y hy
    cases hy with
    | old k x =>
      intro he
      exact absurd (@hinj (Sum.inl ⟨k, x⟩) (Sum.inr (Sum.inl a)) he) Sum.inl_ne_inr
    | attached a' ha' =>
      intro he
      have h' : a' = a :=
        Sum.inl.inj (Sum.inr.inj (@hinj (Sum.inr (Sum.inl a')) (Sum.inr (Sum.inl a)) he))
      exact Eq.subst (motive := fun t => S t) h' ha'
    | generated g w _ =>
      intro he
      by_cases hw' : ∃ x, i.app _ x = w
      · obtain ⟨x, hx⟩ := hw'
        subst hx
        have hold : (⟨P.genSystem.pairDim g + 1,
              Y.val.restrict (P.genSystem.fill g) (i.app _ x)⟩ : Σ k : Nat, Y.val.Cell k) =
            normalCellMap P Q (Sum.inl ⟨_, X.val.restrict (P.genSystem.fill g) x⟩) :=
          congrArg (fun t => (⟨P.genSystem.pairDim g + 1, t⟩ : Σ k : Nat, Y.val.Cell k))
            (i.naturality (P.genSystem.fill g) x).symm
        exact absurd (@hinj (Sum.inl ⟨_, X.val.restrict (P.genSystem.fill g) x⟩)
          (Sum.inr (Sum.inl a)) (Eq.trans hold.symm he)) Sum.inl_ne_inr
      · exact absurd (Sum.inr.inj
          (@hinj (Sum.inr (Sum.inr ⟨g, ⟨w, hw'⟩⟩)) (Sum.inr (Sum.inl a)) he)) Sum.inr_ne_inl
  exact key _ h rfl

/-- Inversion at a generated cell (`lem:built-inversion`, part (2)). Let `Θ` be a globular
completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative
cell complex, and `S ⊆ A_Q`. For every generator `g` and every `w ∈ Y(F(a_g))`: the cell
`φ_g^* w` is built from `S` if and only if `F(u)^* w` is built from `S` for every `k` and every
`k`-cell `u` of `Θ` at `a_g`. If `w = i(x)`, both sides hold: `φ_g^* w = i(φ_g^* x)` and
`F(u)^* w = i(F(u)^* x)` are old cells (`def:presheaf-hom`). Otherwise, by the injectivity of the
map of the normal form of cells, as for part (1): the last rule of a derivation of `φ_g^* w` can
only be the rule for generated cells, with the same `g` and `w`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellBuiltFrom_gen_iff
    (hΘ : IsCompletion Θ) (S : Q.Idx → Prop)
    (g : P.tower.Gen) (w : Y.val.obj (F.obj (P.genArity g))) :
    CellBuiltFrom P Q S ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w⟩ ↔
      ∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
        CellBuiltFrom P Q S ⟨k, Y.val.restrict (F.cell c) w⟩ := by
  by_cases hw : ∃ x, i.app _ x = w
  · -- `w = i(x)`: the cells `F(u)^* w = i(F(u)^* x)` are old cells.
    obtain ⟨x, hx⟩ := hw
    subst hx
    refine ⟨fun _ k c => ?_, fun hc => CellBuiltFrom.generated g _ hc⟩
    exact Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩) (i.naturality (F.cell c) x)
      (CellBuiltFrom.old k (X.val.restrict (F.cell c) x))
  · obtain ⟨hinj, _⟩ := hΘ.normalCellMap_bijective P Q
    refine Iff.intro (fun h => ?_) (fun hc => CellBuiltFrom.generated g w hc)
    have key : ∀ y, CellBuiltFrom P Q S y →
        y = normalCellMap P Q (Sum.inr (Sum.inr ⟨g, ⟨w, hw⟩⟩)) →
        ∀ (k : Nat) (c : Θ.Cell k (P.genArity g)),
          CellBuiltFrom P Q S ⟨k, Y.val.restrict (F.cell c) w⟩ := by
      intro y hy
      cases hy with
      | old k x =>
        intro he
        exact absurd (@hinj (Sum.inl ⟨k, x⟩) _ he) Sum.inl_ne_inr
      | attached a _ =>
        intro he
        exact absurd (Sum.inr.inj (@hinj (Sum.inr (Sum.inl a)) _ he)) Sum.inl_ne_inr
      | generated g' w' hc' =>
        intro he
        by_cases hw' : ∃ x, i.app _ x = w'
        · obtain ⟨x, hx⟩ := hw'
          subst hx
          have hold : (⟨P.genSystem.pairDim g' + 1,
                Y.val.restrict (P.genSystem.fill g') (i.app _ x)⟩ : Σ k : Nat, Y.val.Cell k) =
              normalCellMap P Q (Sum.inl ⟨_, X.val.restrict (P.genSystem.fill g') x⟩) :=
            congrArg (fun t => (⟨P.genSystem.pairDim g' + 1, t⟩ : Σ k : Nat, Y.val.Cell k))
              (i.naturality (P.genSystem.fill g') x).symm
          exact absurd (@hinj (Sum.inl ⟨_, X.val.restrict (P.genSystem.fill g') x⟩) _
            (Eq.trans hold.symm he)) Sum.inl_ne_inr
        · have hgw :=
            Sum.inr.inj (Sum.inr.inj (@hinj (Sum.inr (Sum.inr ⟨g', ⟨w', hw'⟩⟩)) _ he))
          cases hgw
          exact hc'
    exact key _ h rfl

/-- Intersections (`lem:built-intersection`). Let `Θ` be a globular completion, `F : Θ → D`
a morphism of globular extensions with a presentation `P` as a relative cellular morphism, `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex,
`(S_j)_{j ∈ J}` a family of subsets of `A_Q`, and `y` a cell of `Y` built from `S_j` for every
`j`. Then `y` is built from `⋂_j S_j`, which is all of `A_Q` when `J` is empty. By induction on the
cells of `Y` (`lem:cell-induction`), for the property "built from every `S_j` implies built from
`⋂_j S_j`", with the inversions of `lem:built-inversion` at attached and generated cells. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellBuiltFrom_iInter
    (hΘ : IsCompletion Θ) {J : Type} (S : J → Q.Idx → Prop) (y : Σ k : Nat, Y.val.Cell k)
    (hy : ∀ j, CellBuiltFrom P Q (S j) y) :
    CellBuiltFrom P Q (fun a => ∀ j, S j a) y := by
  revert hy
  refine hΘ.cell_induction P Q (fun y => (∀ j, CellBuiltFrom P Q (S j) y) →
    CellBuiltFrom P Q (fun a => ∀ j, S j a) y) ?_ ?_ ?_ y
  · exact fun k x _ => CellBuiltFrom.old k x
  · exact fun a _ h => CellBuiltFrom.attached a
      (fun j => (hΘ.cellBuiltFrom_cellOf_iff P Q (S j) a).mp (h j))
  · exact fun g w _ ih _ _ h => CellBuiltFrom.generated g w (fun k c =>
      ih k c (fun j => (hΘ.cellBuiltFrom_gen_iff P Q (S j) g w).mp (h j) k c))

end Supported

end HomotopyHypothesis.Model
