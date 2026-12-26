import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Models.Model

/-!
# Attaching cells to a model

This file formalizes most of the section "Attaching cells" of the blueprint chapter on models:
def:cell-data, def:is-attachment, lem:attachment-hom-ext, lem:attachment-unique,
def:cell-data-operations, def:cell-data-empty-sum-cells, lem:attachment-empty,
def:attachment-lift, lem:attachment-lift and def:attach-injective. The isomorphism of models
built from bijections and lem:attachment-comp-iso are in `Models/AttachIso.lean`.

Cell data on a model `X` are a family of boundary data in `X`. A morphism of models `i : X → X'`
with a cell `c_a` of `X'` for each index attaches the cells when the boundary of `c_a` is the image
of the `a`-th boundary datum, and morphisms of models out of `X'` are exactly morphisms of models
out of `X` together with fillers in the target of the images of the boundary data: for every
model `Y`, every morphism of models `g : X → Y` and fillers `z_a` there is exactly one morphism of
models `g' : X' → Y` with `g' ∘ i = g` and `g'(c_a) = z_a`. The definition is this universal
property; it does not presuppose boundary models. With boundary models, and when the coproducts
involved exist, it is the universal property of the pushout of a coproduct of boundary
inclusions along the attaching map (rem:model-attachment-pushout, not formalized).

Two attachments of the same cell data are isomorphic under the base by exactly one isomorphism
matching the attached cells (`IsAttachment.exists_iso`).

Cell data are a family of boundary data, and the boundary data of a model are those of its
underlying presheaf (`X.val.Bdry n`, `Globular/PresheafCell.lean`). So cell data are defined on
presheaves (`CellData X` for `X : Presheaf E.cat`), as in the blueprint, and cell data on a model
`X` are `CellData X.val`. Cells, boundaries and their images under a morphism of models are read
on the underlying presheaves in the same way (`X.val.Cell n`, `X.val.bdryOf`,
`Presheaf.Bdry.map`). An attachment, on the other hand, is a notion about models: the base `X`,
the attached object `X'`, the morphism `i` and the test objects `Y` are models and morphisms of
models.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- Cell data on a presheaf `X` on `E` (blueprint def:cell-data): a set `A` (`Index`), a
dimension `dim a` for every `a ∈ A`, and a boundary datum `β_a` of `X` of dimension `dim a`
(`bdry a`). Cell data on a model `X` are cell data on its underlying presheaf, `CellData X.val`. -/
structure CellData (X : Presheaf E.cat) : Type 1 where
  Index : Type
  dim : Index → Nat
  bdry : (a : Index) → X.Bdry (dim a)

/-- Attaching cells (blueprint def:is-attachment). Let `i : X → X'` be a morphism of models of
`E`, `K` cell data on `X` with set `A`, dimensions `dim a` and boundary data `β_a`, and
`c = (c_a)_{a ∈ A}` a family of cells `c_a` of `X'` of dimension `dim a` (`cell a`). Then `i`
attaches the cells `c` to `X` along `K` if
(1) `∂c_a = i(β_a)` for every `a` (`bdry_cell`), and
(2) for every model `Y`, every morphism of models `g : X → Y` and every family of cells `z_a` of
`Y` with `∂z_a = g(β_a)` for every `a`, there is exactly one morphism of models `g' : X' → Y` with
`g' ∘ i = g` and `g'(c_a) = z_a` for every `a` (`universal`). -/
structure IsAttachment {X X' : Mod E} (i : (modelCat E).Hom X X') (K : CellData X.val)
    (cell : (a : K.Index) → X'.val.Cell (K.dim a)) : Prop where
  bdry_cell : ∀ a : K.Index,
    X'.val.bdryOf (K.dim a) (cell a) = Presheaf.Bdry.map i (K.dim a) (K.bdry a)
  universal : ∀ (Y : Mod E) (g : (modelCat E).Hom X Y)
      (z : (a : K.Index) → Y.val.Cell (K.dim a)),
    (∀ a : K.Index, Y.val.bdryOf (K.dim a) (z a) = Presheaf.Bdry.map g (K.dim a) (K.bdry a)) →
      ∃ g' : (modelCat E).Hom X' Y,
        ((modelCat E).comp g' i = g ∧ ∀ a : K.Index, g'.app _ (cell a) = z a) ∧
          ∀ g'' : (modelCat E).Hom X' Y,
            ((modelCat E).comp g'' i = g ∧ ∀ a : K.Index, g''.app _ (cell a) = z a) → g'' = g'

/-- Morphisms out of an attachment are determined by the base and the cells (blueprint
lem:attachment-hom-ext). If `i : X → X'` attaches the cells `c_a` to the model `X` along `K`, and
`g₁, g₂ : X' → Y` are morphisms of models with `g₁ ∘ i = g₂ ∘ i` and `g₁(c_a) = g₂(c_a)` for every
`a`, then `g₁ = g₂`. Both are the unique morphism given by condition (2) for `g₁ ∘ i` and the
cells `g₁(c_a)`, which fill `g₁(i(β_a))` by condition (1). -/
theorem IsAttachment.hom_ext {X X' : Mod E} {i : (modelCat E).Hom X X'}
    {K : CellData X.val} {cell : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K cell) {Y : Mod E} (g₁ g₂ : (modelCat E).Hom X' Y)
    (hbase : (modelCat E).comp g₁ i = (modelCat E).comp g₂ i)
    (hcell : ∀ a : K.Index, g₁.app _ (cell a) = g₂.app _ (cell a)) : g₁ = g₂ := by
  have hz : ∀ a : K.Index, Y.val.bdryOf (K.dim a) (g₁.app _ (cell a))
      = Presheaf.Bdry.map ((modelCat E).comp g₁ i) (K.dim a) (K.bdry a) := by
    intro a
    refine Eq.trans (Presheaf.bdryOf_map g₁ (K.dim a) (cell a)).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map g₁ (K.dim a)) (h.bdry_cell a)) ?_
    exact (Presheaf.Bdry.map_comp g₁ i (K.dim a) (K.bdry a)).symm
  refine Exists.elim (h.universal Y ((modelCat E).comp g₁ i) (fun a => g₁.app _ (cell a)) hz)
    (fun g' hg' => ?_)
  refine Eq.trans (hg'.right g₁ ⟨rfl, fun _ => rfl⟩) ?_
  exact (hg'.right g₂ ⟨hbase.symm, fun a => (hcell a).symm⟩).symm

/-- Attachments are unique up to unique isomorphism (blueprint lem:attachment-unique). If
`i₁ : X → X₁` attaches the cells `c₁ a` and `i₂ : X → X₂` attaches the cells `c₂ a` to the model
`X` along the same cell data `K`, there is exactly one isomorphism of models `e : X₁ ≅ X₂` with
`e ∘ i₁ = i₂` and `e(c₁ a) = c₂ a` for every `a`.

The comparison morphisms `u : X₁ → X₂` and `v : X₂ → X₁` come from condition (2) for each
attachment, applied to the other attachment and its cells, which fill the boundary data by
condition (1). The composites `v ∘ u` and `u ∘ v` are identities by `IsAttachment.hom_ext`.
Another such isomorphism has forward morphism `u`, by the uniqueness in condition (2) for `i₁`,
hence equals the first (`Iso.ext`). The result is used to carry a presentation from one
attachment to another in `ComplexRestriction/StepRestrictCells.lean`. -/
theorem IsAttachment.exists_iso {X X₁ X₂ : Mod E} {K : CellData X.val}
    {i₁ : (modelCat E).Hom X X₁} {i₂ : (modelCat E).Hom X X₂}
    {c₁ : (a : K.Index) → X₁.val.Cell (K.dim a)}
    {c₂ : (a : K.Index) → X₂.val.Cell (K.dim a)}
    (h₁ : IsAttachment i₁ K c₁) (h₂ : IsAttachment i₂ K c₂) :
    ∃ e : Iso (C := modelCat E) X₁ X₂,
      ((modelCat E).comp e.hom i₁ = i₂ ∧ ∀ a : K.Index, e.hom.app _ (c₁ a) = c₂ a) ∧
        ∀ e' : Iso (C := modelCat E) X₁ X₂,
          ((modelCat E).comp e'.hom i₁ = i₂ ∧
            ∀ a : K.Index, e'.hom.app _ (c₁ a) = c₂ a) → e' = e := by
  refine Exists.elim (h₁.universal X₂ i₂ c₂ h₂.bdry_cell) (fun u hu => ?_)
  refine Exists.elim (h₂.universal X₁ i₁ c₁ h₁.bdry_cell) (fun v hv => ?_)
  have hvu : (modelCat E).comp v u = (modelCat E).id X₁ :=
    h₁.hom_ext _ _
      (Eq.trans ((modelCat E).assoc v u i₁)
        (Eq.trans (congrArg ((modelCat E).comp v) hu.left.left)
          (Eq.trans hv.left.left ((modelCat E).id_comp i₁).symm)))
      (fun a => Eq.trans (congrArg (v.app _) (hu.left.right a)) (hv.left.right a))
  have huv : (modelCat E).comp u v = (modelCat E).id X₂ :=
    h₂.hom_ext _ _
      (Eq.trans ((modelCat E).assoc u v i₂)
        (Eq.trans (congrArg ((modelCat E).comp u) hv.left.left)
          (Eq.trans hu.left.left ((modelCat E).id_comp i₂).symm)))
      (fun a => Eq.trans (congrArg (u.app _) (hv.left.right a)) (hu.left.right a))
  refine ⟨⟨u, v, hvu, huv⟩, hu.left, fun e' he' => Iso.ext ?_⟩
  exact hu.right e'.hom he'

/-! ### Operations on cell data -/

/-- The image `g(K)` of cell data `K` on `X` under a morphism of presheaves `g : X → Y` (blueprint
def:cell-data-operations, part (1)): the same set and dimensions, each boundary datum `β_a`
replaced by its image `g(β_a)`. -/
def CellData.map {X Y : Presheaf E.cat} (g : PresheafHom X Y) (K : CellData X) : CellData Y where
  Index := K.Index
  dim := K.dim
  bdry a := Presheaf.Bdry.map g (K.dim a) (K.bdry a)

/-- The sum `K ⊔ L` of two cell data on one presheaf (blueprint def:cell-data-operations,
part (2)), with set the disjoint union `A ⊔ B` of their sets. The dimension and boundary datum of
an index are defined by cases on its summand, so that they reduce to those of `K` or `L` by
definition. -/
def CellData.sum {X : Presheaf E.cat} (K L : CellData X) : CellData X where
  Index := K.Index ⊕ L.Index
  dim
    | Sum.inl a => K.dim a
    | Sum.inr b => L.dim b
  bdry
    | Sum.inl a => K.bdry a
    | Sum.inr b => L.bdry b

/-- The sum `⊔_i K_i` of a family of cell data on one presheaf (blueprint
def:cell-data-operations, part (3)), whose set consists of the pairs `(i, a)` of an index `i` of
the family and an element `a` of the set of `K_i`, with the dimension and boundary datum of `a`
in `K_i`. -/
def CellData.sigma {X : Presheaf E.cat} {I : Type} (K : I → CellData X) : CellData X where
  Index := Σ i : I, (K i).Index
  dim q := (K q.1).dim q.2
  bdry q := (K q.1).bdry q.2

/-- The empty cell data on a presheaf (blueprint def:cell-data-empty-sum-cells, part (1)), with
the empty set. -/
def CellData.empty (X : Presheaf E.cat) : CellData X where
  Index := Empty
  dim a := Empty.elim a
  bdry a := Empty.elim a

/-- The family `z ⊔ z'` of cells of a presheaf `Y` for a sum `K ⊔ L` (blueprint
def:cell-data-empty-sum-cells, part (2)), from a family `z` for `K` and a family `z'` for `L`: it
is `z_a` at an index `a` of `K` and `z'_b` at an index `b` of `L`. -/
def CellData.sumCell {X : Presheaf E.cat} {K L : CellData X} {Y : Presheaf E.cat}
    (c₁ : (a : K.Index) → Y.Cell (K.dim a)) (c₂ : (b : L.Index) → Y.Cell (L.dim b)) :
    (q : (K.sum L).Index) → Y.Cell ((K.sum L).dim q)
  | Sum.inl a => c₁ a
  | Sum.inr b => c₂ b

/-! ### Attachments: two facts and a chosen morphism out of an attachment -/

/-- If `i` attaches the cells `c_a` along `K` and `c_a = c'_a` for every `a`, then `i` attaches
the cells `c'_a`. No blueprint node: on paper the two families are the same. -/
theorem IsAttachment.congr_cell {X X' : Mod E} {i : (modelCat E).Hom X X'} {K : CellData X.val}
    {c c' : (a : K.Index) → X'.val.Cell (K.dim a)} (h : IsAttachment i K c)
    (hc : ∀ a : K.Index, c a = c' a) : IsAttachment i K c' := by
  have he : c = c' := funext hc
  subst he
  exact h

/-- If `i` attaches the cells `c_a` along the cell data with set `A`, dimensions `n_a` and boundary
data `β_a`, and `β_a = β'_a` for every `a`, then `i` attaches the cells `c_a` along the cell data
with set `A`, dimensions `n_a` and boundary data `β'_a`. No blueprint node: on paper the two cell
data are the same. -/
theorem IsAttachment.congr_bdry {X X' : Mod E} {i : (modelCat E).Hom X X'} {A : Type}
    {n : A → Nat} {β β' : (a : A) → X.val.Bdry (n a)} {c : (a : A) → X'.val.Cell (n a)}
    (h : IsAttachment i ⟨A, n, β⟩ c) (hβ : ∀ a : A, β a = β' a) :
    IsAttachment i ⟨A, n, β'⟩ c := by
  have he : β = β' := funext hβ
  subst he
  exact h

/-- The identity attaches no cells (blueprint lem:attachment-empty): the identity of a model `X`
attaches the empty family of cells to `X` along the empty cell data. With no fillers to
prescribe, the morphism out of the identity extending `g` is `g` itself, and it is the only one. -/
theorem isAttachment_id_empty (X : Mod E) :
    IsAttachment ((modelCat E).id X) (CellData.empty X.val) (fun a => Empty.elim a) := by
  refine ⟨fun a => Empty.elim a, fun Y g z _ => ⟨g, ⟨rfl, fun a => Empty.elim a⟩, ?_⟩⟩
  exact fun g'' hg'' => hg''.left

section AttachLift

variable {X X' : Mod E} {i : (modelCat E).Hom X X'} {L : CellData X.val}
  {cell : (a : L.Index) → X'.val.Cell (L.dim a)}

/-- The morphism out of an attachment given by a morphism and fillers (blueprint
def:attachment-lift). Let `i : X → X'` attach the cells `c_a` to `X` along `L`, with boundary data
`β_a`, let `Y` be a model, `g : X → Y` a morphism of models and `z_a` cells of `Y` with
`∂z_a = g(β_a)`. Then `h.lift Y g z hz` is the morphism of models `g' : X' → Y` of condition (2)
of def:is-attachment, the only one with `g' ∘ i = g` and `g'(c_a) = z_a`; the formalization picks
it from the existence statement by choice. -/
noncomputable def IsAttachment.lift (h : IsAttachment i L cell) (Y : Mod E)
    (g : (modelCat E).Hom X Y) (z : (a : L.Index) → Y.val.Cell (L.dim a))
    (hz : ∀ a : L.Index, Y.val.bdryOf (L.dim a) (z a) = Presheaf.Bdry.map g (L.dim a) (L.bdry a)) :
    (modelCat E).Hom X' Y :=
  (h.universal Y g z hz).choose

/-- The morphism out of an attachment extends the given morphism (blueprint lem:attachment-lift,
first part): `lift ∘ i = g`. -/
theorem IsAttachment.lift_comp (h : IsAttachment i L cell) (Y : Mod E)
    (g : (modelCat E).Hom X Y) (z : (a : L.Index) → Y.val.Cell (L.dim a))
    (hz : ∀ a : L.Index, Y.val.bdryOf (L.dim a) (z a) = Presheaf.Bdry.map g (L.dim a) (L.bdry a)) :
    (modelCat E).comp (h.lift Y g z hz) i = g :=
  (h.universal Y g z hz).choose_spec.left.left

/-- The morphism out of an attachment extends the given fillers (blueprint lem:attachment-lift,
second part): `lift(c_a) = z_a` for every `a`. -/
theorem IsAttachment.lift_cell (h : IsAttachment i L cell) (Y : Mod E)
    (g : (modelCat E).Hom X Y) (z : (a : L.Index) → Y.val.Cell (L.dim a))
    (hz : ∀ a : L.Index, Y.val.bdryOf (L.dim a) (z a) = Presheaf.Bdry.map g (L.dim a) (L.bdry a))
    (a : L.Index) : (h.lift Y g z hz).app _ (cell a) = z a :=
  (h.universal Y g z hz).choose_spec.left.right a

end AttachLift

/-! ### Injectivity of attaching cells -/

/-- Attaching cells is injective at an object (blueprint def:attach-injective, first part).
Attaching cells to models of `E` is injective at the object `b` if, for all models `X` and `X'`,
every morphism of models `i : X → X'`, all cell data `K` on `X` and every family of cells `c_a`
such that `i` attaches the cells `c_a` to `X` along `K`, the map `i : X(b) → X'(b)` is
injective. -/
def AttachInjectiveAt (E : GlobularExtension) (b : E.cat.Obj) : Prop :=
  ∀ (X X' : Mod E) (i : (modelCat E).Hom X X') (K : CellData X.val)
    (cell : (a : K.Index) → X'.val.Cell (K.dim a)), IsAttachment i K cell →
      Function.Injective (i.app b)

/-- Attaching cells is injective at the objects receiving a globe (blueprint def:attach-injective,
second part): attaching cells to models of `E` is injective at every object `b` of `E` with a
morphism `ι(D_n) → b` for some `n` (`ReceivesGlobe`, def:receives-globe). It is the hypothesis
on the source of the restriction theorem for relative cellular morphisms (thm:tower-restriction,
rem:attach-injective). -/
def AttachInjectiveAtGlobes (E : GlobularExtension) : Prop :=
  ∀ b : E.cat.Obj, ReceivesGlobe E b → AttachInjectiveAt E b

end HomotopyHypothesis.Model
