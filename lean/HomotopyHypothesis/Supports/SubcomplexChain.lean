import HomotopyHypothesis.Supports.AttachSubmodel
import HomotopyHypothesis.Supports.Support
import HomotopyHypothesis.Globular.PresheafCellSub

/-!
# The chain of the subcomplex on a closed set

The chain of the subcomplex on a closed set, its cell data, and its steps as attachments.
Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section "Subcomplexes are relative
cell complexes" (`sec:supports-subcomplexes`): `lem:closed-boundary-data`, `def:subcomplex-chain`
and `lem:subcomplex-presentation-steps`.

Let `Q` be a presentation of a morphism of models `i : X → Y` of a globular extension as a
relative cell complex, with stages `Q_n`, cell data `K_n` on `Q_n` with indices `a`, dimensions
`dim_n a` and boundary data `β_{n,a}`, legs `λ_n : Q_n → Y`, index set `A_Q` and attached cells
`z_{(n,a)} = λ_{n+1}(c_{n,a})`; and let `S ⊆ A_Q` be closed.
* For `s = (n, a) ∈ S`, the boundary datum `λ_n(β_{n,a}) = ∂z_s` lies in the submodel `Y_{S_{<n}}`
  (`memIn_bdry_of_isClosedSet`): this is what closedness, which looks at earlier steps, provides.
* The chain of `S` (`subcomplexChain`) is `X → Y_{S_{<1}} → Y_{S_{<2}} → ⋯`, whose step `0` is
  the corestriction of `i` and whose step `n ≥ 1` is the inclusion `Y_{S_{<n}} → Y_{S_{<n+1}}`.
  Its cell data at stage `n` (`subcomplexCells`) have as indices the indices `a` of `K_n` with
  `(n, a) ∈ S`, the dimensions `dim_n a`, and the boundary data (`subcomplexBdry`) `β_{0,a}` for
  `n = 0` and `λ_n(β_{n,a})` read in `Y_{S_{<n}}` for `n ≥ 1`.
* Over a cellular extension, step `n` of the chain attaches the cells `z_{(n,a)}`, `(n, a) ∈ S`,
  read in `Y_{S_{<n+1}}`, along the cell data at stage `n` (`subcomplexAttach`). It is the theorem
  on attaching cells to the submodel on a closed set (`thm:attach-to-submodel`) for the closed set
  `S_{<n}` (`lem:closed-union-truncation`) inside `S_{<n+1}`, with the index map `a ↦ (n, a)`. For
  `n = 0`, the morphism `i` is injective (`cor:complex-injective`) with image `Y_{S_{<0}}`
  (`lem:submodel-on-empty`); for `n ≥ 1`, the inclusion `Y_{S_{<n}} → Y` is injective with image
  `Y_{S_{<n}}`.
The three facts on the index map used there (it is injective, it lands in the members of
`S_{<n+1}` not in `S_{<n}`, and it reaches all of them) are `subcomplexIndex_facts`, which has no
blueprint node (`rem:supports-names`): the blueprint proof of `lem:subcomplex-presentation-steps`
states them inline. Stage `n + 1` of the chain is the model `Y_{S_{<n+1}}`; the steps and the
boundary data are defined by cases on `n`, while the index sets and the dimensions are uniform in
`n`, so that the presentation of Supports/Subcomplex.lean attaches its cells as `Q` does, with no
transport.

## Background

Recall from Prerequisites/Chain.lean: a chain `X = X_0 → X_1 → ⋯` in a category (`ChainFrom`,
`def:chain`) is given by its objects `next n = X_{n+1}` and its steps `step n : X_n → X_{n+1}`, with
`obj n = X_n`. From Models/Complex.lean and Models/ComplexCells.lean: `Q.cells n` are the cell
data `K_n`, `Q.cellAt n a` is the attached cell `z_{(n,a)}`, `Q.cocone.leg n` is the leg `λ_n`,
and `∂z_{(n,a)} = λ_n(β_{n,a})` (`RelCellComplex.bdryOf_cellAt`, `lem:attached-cell-boundary`). From
Globular/PresheafCellSub.lean: a boundary datum `β` of `Y` lies in a sub-presheaf `T`
(`Presheaf.Bdry.MemIn T n β`, `def:bdry-in-sub-presheaf`) when it is of dimension `0`, or when both
members of the parallel pair `β` lie in `T`; then `Presheaf.Bdry.corestrict T n β h` is `β` read
in `T`, and the inclusion carries it back to `β` (`Presheaf.Bdry.map_incl_corestrict`,
`lem:bdry-corestrict`). From Prerequisites/SubPresheafMaps.lean: for sub-presheaves `T ⊆ T'` of
`Y`, `SubPresheaf.inclOfLe h` is the inclusion `T → T'`, `t ↦ t`, and `SubPresheaf.incl T` the
inclusion `T → Y` (`def:sub-presheaf-corestrict`). From Supports/Submodel.lean and
Supports/Closed.lean: the submodel `Y_S = Q.submodelOn S` regarded as a model,
`Q.submodelOnModel S`; `Q.submodelOnLift` and `Q.submodelOnCellMk`, which read a morphism of
models and a cell of `Y` into `Y_S` (`def:submodel-on-read`); and the truncation
`S_{<n} = Q.below S n` (`def:index-truncation`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section SubcomplexChain

variable {D : GlobularExtension} {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- The boundary data of a closed set (`lem:closed-boundary-data`). Let `Q` be a
presentation of a morphism of models `i : X → Y` of a globular extension `D` as a relative cell
complex, `S ⊆ A_Q` closed and `s = (n, a) ∈ S`. Then the boundary datum `λ_n(β_{n,a})` lies in
the submodel `Y_{S_{<n}}` (`def:bdry-in-sub-presheaf`). It is `∂z_s` (`lem:attached-cell-boundary`),
whose members, when `z_s` has positive dimension, are the source and the target of `z_s`, which
lie in `Y_{S_{<n}}` because `S` is closed; so `∂z_s` lies there (`lem:bdry-corestrict`, part (2),
which asks nothing in dimension `0`). Only the condition of closedness at `s` is used. -/
theorem RelCellComplex.memIn_bdry_of_isClosedSet (Q : RelCellComplex i) {S : Q.Idx → Prop}
    (hS : Q.IsClosedSet S) (s : Q.Idx) (hs : S s) :
    Presheaf.Bdry.MemIn (Q.submodelOn (Q.below S s.1)) _
      (Presheaf.Bdry.map (Q.cocone.leg s.1) _ ((Q.cells s.1).bdry s.2)) :=
  Eq.subst (motive := fun t => Presheaf.Bdry.MemIn (Q.submodelOn (Q.below S s.1)) _ t)
    (Q.bdryOf_cellAt s.1 s.2) (Presheaf.memIn_bdryOf _ _ (fun k y' h => hS s hs k y' h))

/-- The chain of the subcomplex on a set of indices (`def:subcomplex-chain`). For a
presentation `Q` of a morphism of models `i : X → Y` of a globular extension `D` as a relative
cell complex and `S ⊆ A_Q`, the chain of models `X → Y_{S_{<1}} → Y_{S_{<2}} → ⋯` whose stage
`n + 1` is the model `Y_{S_{<n+1}}`, whose step `0` is `i` read in `Y_{S_{<1}}`
(`def:submodel-on-read`) and whose step `n ≥ 1` is the inclusion `Y_{S_{<n}} → Y_{S_{<n+1}}` of
sub-presheaves (`def:sub-presheaf-corestrict`), which exists since `S_{<n} ⊆ S_{<n+1}`
(`lem:submodel-on-least`). -/
def RelCellComplex.subcomplexChain (Q : RelCellComplex i) (S : Q.Idx → Prop) :
    ChainFrom (modelCat D) X where
  next := fun n => Q.submodelOnModel (Q.below S (n + 1))
  step := fun n => match n with
    | 0 => Q.submodelOnLift _ i (fun _ x => Q.base_mem_submodelOn _ x)
    | _ + 1 => SubPresheaf.inclOfLe
        (Q.submodelOn_mono (fun _ ha => ⟨ha.left, Nat.lt_succ_of_lt ha.right⟩))

/-- The boundary data of the cell data of the chain (`def:subcomplex-chain`). For a
presentation `Q` of a morphism of models `i : X → Y` of a globular extension `D` as a relative
cell complex, a closed set `S ⊆ A_Q`, `n ≥ 0` and an index `a` of `K_n` with `(n, a) ∈ S`, the
boundary datum, on stage `n` of the chain of `S`, of the cell `z_{(n,a)}`: `β_{0,a}` on `X` for
`n = 0`, and for `n ≥ 1` the datum `λ_n(β_{n,a})` read in `Y_{S_{<n}}`, where it lies by
`lem:closed-boundary-data` (`def:bdry-in-sub-presheaf`). -/
noncomputable def RelCellComplex.subcomplexBdry (Q : RelCellComplex i) {S : Q.Idx → Prop}
    (hS : Q.IsClosedSet S) :
    (n : Nat) → (a : {a : (Q.cells n).Index // S ⟨n, a⟩}) →
      ((Q.subcomplexChain S).obj n).val.Bdry ((Q.cells n).dim a.val)
  | 0, a => (Q.cells 0).bdry a.val
  | m + 1, a => Presheaf.Bdry.corestrict (Q.submodelOn (Q.below S (m + 1))) _
      (Presheaf.Bdry.map (Q.cocone.leg (m + 1)) _ ((Q.cells (m + 1)).bdry a.val))
      (Q.memIn_bdry_of_isClosedSet hS ⟨m + 1, a.val⟩ a.property)

/-- The cell data of the chain at stage `n` (`def:subcomplex-chain`). For a presentation `Q`
of a morphism of models `i : X → Y` of a globular extension `D` as a relative cell complex, a
closed set `S ⊆ A_Q` and `n ≥ 0`, the cell data on stage `n` of the chain of `S` whose indices
are the indices `a` of `K_n` with `(n, a) ∈ S` (pairs of an index and a proof), with the
dimensions `dim_n a` and the boundary data `subcomplexBdry`. -/
noncomputable def RelCellComplex.subcomplexCells (Q : RelCellComplex i) {S : Q.Idx → Prop}
    (hS : Q.IsClosedSet S) (n : Nat) : CellData ((Q.subcomplexChain S).obj n).val where
  Index := {a : (Q.cells n).Index // S ⟨n, a⟩}
  dim := fun a => (Q.cells n).dim a.val
  bdry := Q.subcomplexBdry hS n

/-- The indices of step `n`, with no blueprint node of their own (they are stated inline in the
proof of `lem:subcomplex-presentation-steps`). For a presentation `Q` of `i : X → Y`, `S ⊆ A_Q`
and `n ≥ 0`, the map `a ↦ (n, a)` from the indices of the cell data of
the chain at stage `n` to `A_Q` is injective, lands in the members of `S_{<n+1}` not in `S_{<n}`,
and reaches every such member. -/
theorem RelCellComplex.subcomplexIndex_facts (Q : RelCellComplex i) (S : Q.Idx → Prop)
    (n : Nat) :
    Function.Injective (fun a : {a : (Q.cells n).Index // S ⟨n, a⟩} => (⟨n, a.val⟩ : Q.Idx)) ∧
    (∀ a : {a : (Q.cells n).Index // S ⟨n, a⟩},
      Q.below S (n + 1) ⟨n, a.val⟩ ∧ ¬ Q.below S n ⟨n, a.val⟩) ∧
    (∀ c : Q.Idx, Q.below S (n + 1) c → ¬ Q.below S n c →
      ∃ a : {a : (Q.cells n).Index // S ⟨n, a⟩}, (⟨n, a.val⟩ : Q.Idx) = c) := by
  refine ⟨fun a a' h => Subtype.ext (eq_of_heq (Sigma.mk.inj h).right),
    fun a => ⟨⟨a.property, Nat.lt_succ_self n⟩, fun h => Nat.lt_irrefl n h.right⟩,
    fun c hc hc' => ?_⟩
  obtain ⟨c1, c2⟩ := c
  have h1 : c1 = n := Nat.le_antisymm (Nat.le_of_lt_succ hc.right)
    (Nat.not_lt.mp (fun h => hc' ⟨hc.left, h⟩))
  subst h1
  exact ⟨⟨c2, hc.left⟩, rfl⟩

/-- The steps of the chain are attachments (`lem:subcomplex-presentation-steps`). Let `D` be
a cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `S ⊆ A_Q` closed. For every `n ≥ 0`, step `n` of the chain of `S`
attaches the cells `z_{(n,a)}`, `(n, a) ∈ S`, read in `Y_{S_{<n+1}}` (the cells
`cell_{S_{<n+1}}(n, a)` of `def:submodel-on-model`), along the cell data of the chain at stage `n`.
It is `thm:attach-to-submodel` for `S_{<n} ⊆ S_{<n+1}`, the set `S_{<n}` being closed
(`lem:closed-union-truncation`, part (2)), with the index map `a ↦ (n, a)`. For `n = 0`: `V = X` and
`v = i`, injective (`cor:complex-injective`) with image `Y_{S_{<0}}` (`lem:submodel-on-empty`), and
`∂z_{(0,a)} = λ_0(β_{0,a}) = i(β_{0,a})` (`lem:attached-cell-boundary`). For `n ≥ 1`:
`V = Y_{S_{<n}}` and `v` its inclusion into `Y`, and `∂z_{(n,a)} = λ_n(β_{n,a})` is the image of
its reading in `Y_{S_{<n}}` (`lem:attached-cell-boundary`, `lem:bdry-corestrict`). -/
theorem RelCellComplex.subcomplexAttach (hD : IsCellular D) (Q : RelCellComplex i)
    {S : Q.Idx → Prop} (hS : Q.IsClosedSet S) : ∀ n : Nat,
    IsAttachment ((Q.subcomplexChain S).step n) (Q.subcomplexCells hS n)
      (fun a => (Q.submodelOnCell (Q.below S (n + 1))
        ⟨⟨n, a.val⟩, ⟨a.property, Nat.lt_succ_self n⟩⟩).2)
  | 0 =>
    Q.isAttachment_submodelOn hD (S' := Q.below S 0) (S'' := Q.below S (0 + 1)) (hS.below 0)
      (fun _ ha => ⟨ha.left, Nat.lt_succ_of_lt ha.right⟩)
      i (hD.relCellComplex_injective Q)
      (fun _ y => Q.mem_submodelOn_empty_iff (fun _ => hD.relCellComplex_injective Q _)
        (fun _ ha => Nat.not_lt_zero _ ha.right) y)
      (Q.subcomplexCells hS 0) _ (Q.subcomplexIndex_facts S 0).left
      (Q.subcomplexIndex_facts S 0).right.left
      (Q.subcomplexIndex_facts S 0).right.right (fun a => Q.cellAt 0 a.val) (fun _ => rfl)
      (fun a => Eq.trans (Q.bdryOf_cellAt 0 a.val)
        (congrArg (fun t => Presheaf.Bdry.map t _ ((Q.cells 0).bdry a.val)) Q.leg_zero))
  | m + 1 =>
    Q.isAttachment_submodelOn hD (S' := Q.below S (m + 1))
      (S'' := Q.below S (m + 1 + 1)) (hS.below (m + 1))
      (fun _ ha => ⟨ha.left, Nat.lt_succ_of_lt ha.right⟩)
      (V := Q.submodelOnModel (Q.below S (m + 1)))
      (show (modelCat D).Hom (Q.submodelOnModel (Q.below S (m + 1))) Y from
        SubPresheaf.incl (Q.submodelOn (Q.below S (m + 1))))
      (fun _ _ _ h => Subtype.ext h)
      (fun b y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨x, hx⟩ =>
        Eq.subst (motive := fun t => (Q.submodelOn (Q.below S (m + 1))).mem b t) hx
          x.property⟩)
      (Q.subcomplexCells hS (m + 1)) _ (Q.subcomplexIndex_facts S (m + 1)).left
      (Q.subcomplexIndex_facts S (m + 1)).right.left
      (Q.subcomplexIndex_facts S (m + 1)).right.right
      (fun a => Q.cellAt (m + 1) a.val) (fun _ => rfl)
      (fun a => Eq.trans (Q.bdryOf_cellAt (m + 1) a.val)
        (Presheaf.Bdry.map_incl_corestrict _ _ _ _).symm)

end SubcomplexChain

end HomotopyHypothesis.Model
