import HomotopyHypothesis.Supports.SubcomplexChain
import HomotopyHypothesis.Supports.Compute
import HomotopyHypothesis.Supports.Finite
import HomotopyHypothesis.Models.ChainUnion

/-!
# Subcomplexes are relative cell complexes

The presentation of the submodel on a closed set as a relative cell complex, which attaches
exactly the cells of the set; the generated subcomplex of an element, the least subcomplex
containing it, with finitely many cells. Blueprint chapter "Supports and subcomplexes"
(`ch:supports`), section "Subcomplexes are relative cell complexes" (`sec:supports-subcomplexes`):
`def:subcomplex-presentation`, `thm:subcomplex-complex`, `thm:generated-subcomplex`,
`cor:generated-subcomplex-presentation`, and the remark `rem:subcomplex-stage-clause`.

Let `D` be a cellular globular extension and `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, with index set `A_Q`, attached cells `z_s` and steps
`step(s)`.
* For a closed set `S ⊆ A_Q`, the presentation of the base map `i_S : X → Y_S` as a relative cell
  complex (`subcomplexPresentation`) consists of the chain of `S`, its cell data, the cells
  `z_{(n,a)}`, `(n, a) ∈ S`, read in `Y_{S_{<n+1}}`, the attachments of
  `lem:subcomplex-presentation-steps` (Supports/SubcomplexChain.lean), and the cocone with the
  legs `i_S` and the inclusions `Y_{S_{<n+1}} → Y_S`. The cocone is a colimit because its legs
  are injective and jointly surjective (`lem:model-chain-union`).
* Subcomplexes are relative cell complexes (`subcomplexPresentation_attachesExactly`,
  `thm:subcomplex-complex`): this presentation attaches exactly the cells `cell_S(s)`, `s ∈ S`,
  each at the step `step(s)` at which `Q` attaches it.
* The generated subcomplex (`generatedSubcomplex_isLeast`, `thm:generated-subcomplex`): for
  `y ∈ Y(b)`, the submodel `Y_{supp(y)}` is a subcomplex of `Y`, it contains `y`, and it is
  contained in every subcomplex of `Y` that contains `y`. Its presentation attaches exactly the
  cells of the support, and its index set is finite (`generatedSubcomplex_presentation`,
  `cor:generated-subcomplex-presentation`).
`isClosedSet_support` is part (1) of `thm:supports` under its own name, with no blueprint node of
its own; it supplies the proof that `supp(y)` is closed in the statement on the presentation of
the generated subcomplex. The three theorems are
restated, with the same statements, in the front file Supports/Main.lean, under the names
`Model.subcomplexPresentation_attachesExactly`, `Model.generatedSubcomplex_isLeast` and
`Model.generatedSubcomplex_presentation` (`rem:supports-names`).

The stage clause (`rem:subcomplex-stage-clause`). The presentation of `i_S` attaches each cell at
the step at which `Q` attaches it, and its stages are `X` and the submodels `Y_{S_{<n+1}}`. In the
statement, the stage clause takes an element `s` of `S` and a step `n` to the equation
`n = step(s)`; it holds by definition, since the index sets, the dimensions and the cells of the
chain of `S` are those of `Q`, cut down to `S`, and are given by one formula for every `n`.

## Background

Recall from Models/Complex.lean: a presentation `Q'` of a morphism of models as a relative cell
complex (`RelCellComplex`, `def:rel-cell-complex`) consists of a chain (`chain`), cell data on its
stages (`cells`), the attached cells (`newCell`), the attachments of the steps (`attach`), and a
colimit cocone (`cocone`, `isColimit`) whose leg at stage `0` is the morphism presented
(`leg_zero`); its index set is `Q'.Idx`. `Q'.AttachesExactly cell stage` (`def:attaches-exactly`)
says that there is a bijection `e` from `Q'.Idx` onto the type of the indices of `cell` with
`cell (e s) = Q'.cellOf s` and `stage (e s) n` for every index `s` of `Q'`, `n` being its step. An
element `y` of `Y` lies in some stage `n` of `Q` (`RelCellComplex.exists_inStage`,
`lem:model-chain-elt`). From Supports/Submodel.lean: `Q.submodelOnBase S` is the base map
`i_S : X → Y_S`, and `Q.submodelOnCell S` sends an element `s` of `S` to `cell_S(s)`, the attached
cell `z_s` read in `Y_S`, with its dimension (`def:submodel-on-model`). From Supports/Closed.lean:
subcomplexes (`Q.IsSubcomplex T`, `def:subcomplex`), the sub-presheaves `T = Y_S` with `S` closed,
the equality written as two inclusions; and the generated subcomplex
`Q.generatedSubcomplex y = Y_{supp(y)}` (`def:generated-subcomplex`). Finiteness is `IsFinite`
(`def:finite-set`), here of the index type of a presentation.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Subcomplex

variable {D : GlobularExtension} {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- The cocone of the presentation of the subcomplex on a closed set
(`def:subcomplex-presentation`, part (3)). For a presentation `Q` of a morphism of models
`i : X → Y` of a globular extension `D` as a relative cell complex and `S ⊆ A_Q`, the cocone under
the chain of `S` (`def:subcomplex-chain`) with vertex the model `Y_S` whose legs are `i_S` at stage
`0` and the inclusions `Y_{S_{<n+1}} → Y_S` of sub-presheaves at stage `n + 1`
(`def:sub-presheaf-corestrict`), which exist since `S_{<n+1} ⊆ S` (`lem:submodel-on-least`). Every
morphism involved sends an element of `X` to its value under `i` and an element of a submodel to
itself, so the legs commute with the steps. -/
def RelCellComplex.subcomplexCocone (Q : RelCellComplex i) (S : Q.Idx → Prop) :
    (Q.subcomplexChain S).CoconeAt (Q.submodelOnModel S) where
  leg := fun n => match n with
    | 0 => Q.submodelOnBase S
    | _ + 1 => SubPresheaf.inclOfLe (Q.submodelOn_mono (fun _ ha => ha.left))
  leg_step := fun n => match n with
    | 0 => PresheafHom.ext (fun _ _ => Subtype.ext rfl)
    | _ + 1 => PresheafHom.ext (fun _ _ => Subtype.ext rfl)

/-- The presentation of the subcomplex on a closed set (`def:subcomplex-presentation`). Let `D` be
a cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `S ⊆ A_Q` closed. The presentation of the base map `i_S : X → Y_S` as a
relative cell complex whose chain is the chain of `S`, with its cell data (`def:subcomplex-chain`),
whose cells at step `n` are the `z_{(n,a)}`, `(n, a) ∈ S`, read in `Y_{S_{<n+1}}` (the cells
`cell_{S_{<n+1}}(n, a)` of `def:submodel-on-model`), attached as in
`lem:subcomplex-presentation-steps`, and whose cocone is `subcomplexCocone`, with the legs `i_S` at
stage `0` and the inclusions `Y_{S_{<n+1}} → Y_S` of sub-presheaves at stage `n + 1`. The
definition contains a proof: the cocone is a colimit by `lem:model-chain-union`. Its legs are
injective, `i_S` because `i` is (`cor:complex-injective`) and the inclusions trivially; and they
are jointly surjective: an element of `Y_S` lies in some stage `N` of `Q` (`lem:model-chain-elt`),
its support lies in `S` (`thm:supports`), so it lies in `Y_{S_{<N}}` (`lem:support-stage`), hence
in `Y_{S_{<N+1}}`. -/
noncomputable def RelCellComplex.subcomplexPresentation (hD : IsCellular D)
    (Q : RelCellComplex i) {S : Q.Idx → Prop} (hS : Q.IsClosedSet S) :
    RelCellComplex (Q.submodelOnBase S) where
  chain := Q.subcomplexChain S
  cells := Q.subcomplexCells hS
  newCell := fun n a => (Q.submodelOnCell (Q.below S (n + 1))
    ⟨⟨n, a.val⟩, ⟨a.property, Nat.lt_succ_self n⟩⟩).2
  attach := Q.subcomplexAttach hD hS
  cocone := Q.subcomplexCocone S
  leg_zero := rfl
  isColimit := isColimit_of_injective_of_surjective _
    (fun n b => match n with
      | 0 => fun x x' h => by
        have h' := congrArg Subtype.val h
        exact hD.relCellComplex_injective Q b h'
      | _ + 1 => fun x x' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h')
    (fun b z => by
      -- An element of `Y_S` lies in some stage `N` of `Q` (`lem:model-chain-elt`), and its support
      -- lies in `S` (`thm:supports`), hence it lies in `Y_{S_{<N}}` (`lem:support-stage`).
      obtain ⟨N, hN⟩ := Q.exists_inStage z.val
      have h3 : (Q.submodelOn (Q.below S (N + 1))).mem b z.val :=
        Q.submodelOn_mono (fun a ha => ⟨ha.left, Nat.lt_succ_of_lt ha.right⟩) b _
          (Q.mem_submodelOn_below_of_inStage hD hN
            (((Q.support_spec hD z.val).right.right S hS).mp z.property))
      exact ⟨N + 1, ⟨z.val, h3⟩, Subtype.ext rfl⟩)

/-- Subcomplexes are relative cell complexes (`thm:subcomplex-complex`). Let `D` be a
cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `S ⊆ A_Q` closed. Then the presentation of `i_S : X → Y_S` of
`def:subcomplex-presentation` attaches exactly the cells `cell_S(s)`, `s ∈ S`, the cell of `s` at
step `step(s)` (`def:attaches-exactly`). The bijection from its index set onto `S` is
`(n, (a, h)) ↦ ((n, a), h)`; the cells and the stage clause hold by definition. -/
theorem RelCellComplex.subcomplexPresentation_attachesExactly (hD : IsCellular D)
    (Q : RelCellComplex i) {S : Q.Idx → Prop} (hS : Q.IsClosedSet S) :
    (Q.subcomplexPresentation hD hS).AttachesExactly (Q.submodelOnCell S)
      (fun s n => n = Q.step s.1) := by
  refine ⟨fun t => ⟨⟨t.1, t.2.val⟩, t.2.property⟩, fun t t' h => ?_, fun s => ?_,
    fun t => ⟨?_, rfl⟩⟩
  · obtain ⟨n, a⟩ := t
    obtain ⟨n', a'⟩ := t'
    have h1 := Sigma.mk.inj (congrArg Subtype.val h)
    obtain ⟨hn, ha⟩ := h1
    subst hn
    exact congrArg (Sigma.mk n) (Subtype.ext (eq_of_heq ha))
  · exact ⟨⟨s.1.1, ⟨s.1.2, s.2⟩⟩, rfl⟩
  · obtain ⟨n, a⟩ := t
    rfl

/-- The generated subcomplex (`thm:generated-subcomplex`). Let `D` be a cellular globular
extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative cell
complex, `b` an object of `D` and `y ∈ Y(b)`. Then the generated subcomplex `Y_{supp(y)}` is a
subcomplex of `Y` (`def:subcomplex`), it contains `y`, and it is contained in every subcomplex of
`Y` that contains `y`. The support is closed and its submodel contains `y` (`thm:supports`); and if
`T = Y_S` with `S` closed and `y ∈ T`, then `supp(y) ⊆ S` (`thm:supports`), so
`Y_{supp(y)} ⊆ Y_S = T` (`lem:submodel-on-least`). -/
theorem RelCellComplex.generatedSubcomplex_isLeast (hD : IsCellular D) (Q : RelCellComplex i)
    {b : D.cat.Obj} (y : Y.val.obj b) :
    Q.IsSubcomplex (Q.generatedSubcomplex y) ∧ (Q.generatedSubcomplex y).mem b y ∧
      ∀ T : SubPresheaf Y.val, Q.IsSubcomplex T → T.mem b y →
        (Q.generatedSubcomplex y).Le T := by
  have hsp := Q.support_spec hD y
  refine ⟨⟨Q.support y, hsp.left, fun _ _ h => h, fun _ _ h => h⟩, hsp.right.left, ?_⟩
  intro T ⟨S, hS, hTS, hST⟩ hy b' y' hy'
  exact hST b' y' (Q.submodelOn_mono ((hsp.right.right S hS).mp (hTS b y hy)) b' y' hy')

/-- The support is closed: part (1) of `thm:supports` under its own name, with no blueprint node
of its own. For a cellular globular extension `D`, a presentation `Q` of a
morphism of models `i : X → Y` of `D` as a relative cell complex and `y ∈ Y(b)`, the support
`supp(y)` is closed. It supplies the closedness of `supp(y)` to the presentation of the generated
subcomplex (`generatedSubcomplex_presentation`). -/
theorem RelCellComplex.isClosedSet_support (hD : IsCellular D) (Q : RelCellComplex i)
    {b : D.cat.Obj} (y : Y.val.obj b) : Q.IsClosedSet (Q.support y) :=
  (Q.support_spec hD y).left

/-- The presentation of the generated subcomplex (`cor:generated-subcomplex-presentation`). Let `D`
be a cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as
a relative cell complex, `b` an object of `D` and `y ∈ Y(b)`. The presentation of `X → Y_{supp(y)}`
of `def:subcomplex-presentation`, for the closed set `supp(y)` (`thm:supports`), attaches exactly
the cells `cell_{supp(y)}(s)`, `s ∈ supp(y)`, each at step `step(s)`, and its index set is finite.
The bijection of `thm:subcomplex-complex` is injective into the set `supp(y)`, which is finite
(`thm:support-finite`), so the index set is finite (`lem:finite-set-subsets`). -/
theorem RelCellComplex.generatedSubcomplex_presentation (hD : IsCellular D)
    (Q : RelCellComplex i) {b : D.cat.Obj} (y : Y.val.obj b) :
    (Q.subcomplexPresentation hD (Q.isClosedSet_support hD y)).AttachesExactly
        (Q.submodelOnCell (Q.support y)) (fun s n => n = Q.step s.1) ∧
      IsFinite (Q.subcomplexPresentation hD (Q.isClosedSet_support hD y)).Idx := by
  have h := Q.subcomplexPresentation_attachesExactly hD (Q.isClosedSet_support hD y)
  refine ⟨h, ?_⟩
  obtain ⟨e, he, _, _⟩ := h
  exact IsFinite.of_injective (Q.isFinite_support hD y) e he

end Subcomplex

end HomotopyHypothesis.Model
