import HomotopyHypothesis.Restriction.ModelOfEnd
import HomotopyHypothesis.Globular.PairBoundary
import HomotopyHypothesis.Cellular.Filling

/-!
# Operations, and the models of a filling extension

This file formalizes the first part of the blueprint section "Models of a filling extension"
(`sec:filling-models`, chapter/restriction/operations.tex) of the chapter "Restriction and free
models": `def:operations`, `lem:operations-boundary`, `def:operations-of-boundary`,
`def:operations-fillers`, `def:filler-operations`, `lem:restrict-commutes-operations`,
`def:filling-model` and `thm:filling-model-objects`. The morphisms are in
Restriction/OperationsHom.lean, and the existence form `exists_model_of_operations` of
`thm:filling-model-objects` is in Restriction/Main.lean.

Operations. Let `X` be a presheaf on a globular extension `E` and `(p_j)_{j ∈ I}` a family of
parallel pairs `p_j = (a_j, b_j)` of `n_j`-cells of `E` at objects `S_j`. Operations `θ` on `X`
for the family (`Operations X pair`) are functions `θ_j : X(S_j) → X_{n_j + 1}` such that
`θ_j(w)` has source `a_j^* w` and target `b_j^* w` for every `w ∈ X(S_j)`; equivalently, the
boundary datum of `θ_j(w)` is the boundary datum `∂_{p_j} w` of `w` at the pair
(`Operations.bdryOf_op`, and the constructor `Operations.ofBdry` from that form). A morphism
of presheaves `β : X₁ → X₂` commutes with operations `θ` on `X₁` and `θ'` on `X₂` when
`β(θ_j(w)) = θ'_j(β(w))` for all `j` and `w` (`CommutesWithOps`). Operations are defined on
presheaves, as cell data are; on a model they are the operations of
`thm:filling-model-objects`.

Let `F : E → E'` be a morphism of globular extensions and `K = (I, p, h)` filler data over
`F`: parallel pairs `p_j` of `E` and fillers `h_j` in `E'` of their images. For a model `X` of
`E`, operations on `X` for the pairs of `K` are the same as families of fillers for `K` along
`X̂ : E → End(X)`: the same functions, satisfying the same equations (`Operations.toFillers`,
`Operations.ofFillers`). For a presheaf `Y` on `E'`, the fillers act on `F^*Y` by restriction:
the operations `h^Y` of the fillers are `h^Y_j(w) = h_j^* w`, read as a cell of `F^*Y`
(`fillerOpsOf`), and the restriction of a morphism of models of `E'` commutes with these
operations (`restrictModelHom_commutesWithOps`).

The model. If `F` adjoins exactly the fillers of `K`, a model `X` of `E` with operations `θ`
for the pairs of `K` is, up to an isomorphism carrying `θ` to the operations of the fillers, the
restriction of a model of `E'` (`thm:filling-model-objects`). The universal property of `F`,
applied to `X̂ : E → End(X)` with the fillers `θ`, gives `U : E' → End(X)` with `U ∘ F = X̂`
carrying `h_j` to `θ_j` (`extendOps`, chosen once). The model is `X^θ = ev_X ∘ U` (`modelOfOps`,
by `def:model-of-end`), with the isomorphism `e_θ : X ≅ F^*(X^θ)` given by restriction along the
transports of `U(F a) = a` (`modelOfOpsIso`), and the filler clause of `U` is the
compatibility of that isomorphism with the operations (`modelOfOpsIso_commutesWithOps`). The
model is a definition, not an existence statement. It is unique up to a unique isomorphism
compatible with the operations (`cor:filling-model-iso`, Restriction/OperationsHom.lean).

In the Lean statements the operations `θ` are an argument named `h`, whose value `h.op j w` is
`θ_j(w)`, and the filler `h_j` of `K` is `K.filler j`; the docstrings use the blueprint's letters.

Later files compute with two definitions as they stand: `(fillerOpsOf K Y).op j w` is
`Y.cellToRestrict F (Y.restrict (K.filler j).cell w)` (`fillerOpsOf_op`), and
`(Operations.ofBdry op hop).op` is `op`, both by definition. In the proof of
`modelOfOpsIso_commutesWithOps` every transport of `End(X)` is written as a restriction along
a transport of `E` (`endExt_eqToHom`), by an explicit chain of equations.

## Background

Recall from Cellular/Filling.lean that filler data `K : FillerData F` consist of parallel
pairs `K.pair j` of `E` and fillers `K.filler j` in `E'` of their images; that a family of
fillers for `K` along `G : E → W` (`FillerFamily K G`) is a filler in `W` of the image under
`G` of each pair; that `U : E' → W` extends `G` along `F` carrying the fillers of `K` to `k`
(`Extends K k U`) when `U ∘ F = G` and `U` sends each `h_j` to `k_j`, through the
identification of objects given by that equation; and that `F` adjoins exactly the fillers of
`K` (`IsFillingBy K`) when every `G` with a family `k` has exactly one such extension. Recall
from Globular/PairBoundary.lean that `X.pairBdry p w` is the boundary datum `∂_p w` of
`w ∈ X(S)` at a parallel pair `p = (a, b)` at `S`, the parallel pair `(a^* w, b^* w)`, and
from Globular/RestrictCell.lean that `Y.cellToRestrict F` reads an `n`-cell of a presheaf `Y`
on `E'` as an `n`-cell of `F^*Y`, by restriction along the identification `F(ι(Dₙ)) = ι(Dₙ)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Ops

variable {E : GlobularExtension}

/-- **Operations** (blueprint `def:operations`). Operations on a presheaf `X` on `E` for a
family of parallel pairs `p_j = (a_j, b_j)` of `n_j`-cells of `E` at objects `S_j` are functions
`θ_j` (the field `op`) that assign to each `w ∈ X(S_j)` an `(n_j + 1)`-cell `θ_j(w)` of `X` with
source `a_j^* w` and target `b_j^* w`. -/
structure Operations (X : Presheaf E.cat) {I : Type} (pair : I → ParallelPair E) : Type where
  op : (j : I) → X.obj (pair j).obj → X.Cell ((pair j).dim + 1)
  src_op : ∀ (j : I) (w : X.obj (pair j).obj), X.src (op j w) = X.restrict (pair j).src w
  tgt_op : ∀ (j : I) (w : X.obj (pair j).obj), X.tgt (op j w) = X.restrict (pair j).tgt w

/-- **Morphisms commuting with operations** (blueprint `def:operations`). A morphism of
presheaves `β : X₁ → X₂` commutes with operations `θ` on `X₁` and `θ'` on `X₂` for the same
pairs if `β(θ_j(w)) = θ'_j(β(w))` for every index `j` and every `w ∈ X₁(S_j)`. -/
def CommutesWithOps {X₁ X₂ : Presheaf E.cat} {I : Type} {pair : I → ParallelPair E}
    (β : PresheafHom X₁ X₂) (h₁ : Operations X₁ pair) (h₂ : Operations X₂ pair) : Prop :=
  ∀ (j : I) (w : X₁.obj (pair j).obj), β.app _ (h₁.op j w) = h₂.op j (β.app _ w)

/-- The defining equivalence of `CommutesWithOps` (no blueprint node of its own). -/
theorem commutesWithOps_def {X₁ X₂ : Presheaf E.cat} {I : Type} {pair : I → ParallelPair E}
    (β : PresheafHom X₁ X₂) (h₁ : Operations X₁ pair) (h₂ : Operations X₂ pair) :
    CommutesWithOps β h₁ h₂ ↔
      ∀ (j : I) (w : X₁.obj (pair j).obj), β.app _ (h₁.op j w) = h₂.op j (β.app _ w) :=
  Iff.rfl

/-- **The boundary of a value of an operation** (blueprint `lem:operations-boundary`). For
operations `θ` on `X` for pairs `p_j` and `w ∈ X(S_j)`, the boundary datum of the cell `θ_j(w)`
is the boundary datum `∂_{p_j} w` of `w` at the pair, the parallel pair `(a_j^* w, b_j^* w)`. -/
theorem Operations.bdryOf_op {X : Presheaf E.cat} {I : Type} {pair : I → ParallelPair E}
    (h : Operations X pair) (j : I) (w : X.obj (pair j).obj) :
    X.bdryOf ((pair j).dim + 1) (h.op j w) = X.pairBdry (pair j) w :=
  Presheaf.PairOf.ext (h.src_op j w) (h.tgt_op j w)

/-- **Operations from boundaries** (blueprint `def:operations-of-boundary`). Functions
`θ_j : X(S_j) → X_{n_j + 1}` such that the boundary datum of `θ_j(w)` is `∂_{p_j} w` for every `w`
are operations for the pairs `p_j`, whose functions are the `θ_j` by definition. -/
def Operations.ofBdry {X : Presheaf E.cat} {I : Type} {pair : I → ParallelPair E}
    (op : (j : I) → X.obj (pair j).obj → X.Cell ((pair j).dim + 1))
    (hop : ∀ (j : I) (w : X.obj (pair j).obj),
      X.bdryOf ((pair j).dim + 1) (op j w) = X.pairBdry (pair j) w) :
    Operations X pair where
  op := op
  src_op j w := congrArg Presheaf.PairOf.src (hop j w)
  tgt_op j w := congrArg Presheaf.PairOf.tgt (hop j w)

end Ops

section Filling

variable {E E' : GlobularExtension} {F : GlobularFunctor E E'}

/-- **Operations as fillers among restriction functions** (blueprint
`def:operations-fillers`). Operations on a model `X` of `E` for the pairs of filler data `K` over
`F` are fillers in `End(X)` of the images of the pairs under `X̂ : E → End(X)`: the same functions
`θ_j : X(S_j) → X_{n_j + 1}`, and the boundary conditions are the same equations. -/
def Operations.toFillers {K : FillerData F} {X : Mod E} (h : Operations X.val K.pair) :
    FillerFamily K (endGlobular X) :=
  fun j => ⟨h.op j, ⟨funext (h.src_op j), funext (h.tgt_op j)⟩⟩

/-- **Fillers among restriction functions as operations** (blueprint
`def:operations-fillers`). Conversely, fillers for the pairs of `K` along `X̂ : E → End(X)` are
operations on `X`. -/
def Operations.ofFillers {K : FillerData F} {X : Mod E} (k : FillerFamily K (endGlobular X)) :
    Operations X.val K.pair where
  op j := (k j).cell
  src_op j w := congrFun (k j).is_filler.left w
  tgt_op j w := congrFun (k j).is_filler.right w

/-- **The operations of the fillers** (blueprint `def:filler-operations`). For filler data
`K = (I, p, h)` over `F` and a presheaf `Y` on `E'`, the operations `h^Y` on the restriction
`F^*Y` given by `h^Y_j(w) = h_j^* w` for `w ∈ Y(F(S_j))`, a cell of `Y` read as a cell of `F^*Y`.
The source of `h^Y_j(w)` is `a_j^* w`: the source of `h_j^* w` is `F(a_j)^* w`, since `h_j` fills
the image of the pair, and this is `a_j^* w` read in `F^*Y`
(`lem:cell-to-restrict-restrict-cell`); the same holds for the target. -/
def fillerOpsOf (K : FillerData F) (Y : Presheaf E'.cat) :
    Operations (Y.restrictAlong F.functor) K.pair where
  op j w := Y.cellToRestrict F (Y.restrict (K.filler j).cell w)
  src_op j w := by
    refine Eq.trans (Y.cellToRestrict_src F _) ?_
    refine Eq.trans (congrArg (Y.cellToRestrict F)
      (Y.restrict_comp (K.filler j).cell (E'.globeFace _ Globe.Face.sigma) w).symm) ?_
    refine Eq.trans (congrArg (fun t => Y.cellToRestrict F (Y.restrict t w))
      (K.filler j).is_filler.left) ?_
    exact Presheaf.cellToRestrict_restrict_cell F Y (K.pair j).src w
  tgt_op j w := by
    refine Eq.trans (Y.cellToRestrict_tgt F _) ?_
    refine Eq.trans (congrArg (Y.cellToRestrict F)
      (Y.restrict_comp (K.filler j).cell (E'.globeFace _ Globe.Face.tau) w).symm) ?_
    refine Eq.trans (congrArg (fun t => Y.cellToRestrict F (Y.restrict t w))
      (K.filler j).is_filler.right) ?_
    exact Presheaf.cellToRestrict_restrict_cell F Y (K.pair j).tgt w

/-- The operation `h^Y_j(w)` of the fillers is `h_j^* w` read in `F^*Y`. It holds by definition
and has no blueprint node of its own. -/
theorem fillerOpsOf_op (K : FillerData F) (Y : Presheaf E'.cat) (j : K.Index)
    (w : Y.obj (F.obj (K.pair j).obj)) :
    (fillerOpsOf K Y).op j w = Y.cellToRestrict F (Y.restrict (K.filler j).cell w) := rfl

/-- **Restricted morphisms commute with the operations of the fillers** (blueprint
`lem:restrict-commutes-operations`). For filler data `K` over `F : E → E'` and a morphism of
models `α : Y₁ → Y₂` of `E'`, the restriction `F^*α` commutes with the operations `h^{Y₁}` and
`h^{Y₂}` of the fillers: `α` commutes with restriction along `h_j` and with the reading of cells
in the restriction, both by naturality. -/
theorem restrictModelHom_commutesWithOps (K : FillerData F) {Y₁ Y₂ : Mod E'}
    (α : (modelCat E').Hom Y₁ Y₂) :
    CommutesWithOps (restrictModelHom F α) (fillerOpsOf K Y₁.val) (fillerOpsOf K Y₂.val) := by
  intro j w
  refine Eq.trans (Presheaf.cellToRestrict_map F α _) ?_
  exact congrArg (Y₂.val.cellToRestrict F) (α.naturality (K.filler j).cell w)

variable {K : FillerData F}

/-- **The extension given by operations** (blueprint `def:filling-model`). The morphism
`U : E' → End(X)` extending `X̂ : E → End(X)` along `F` and carrying the fillers `h_j` of `K` to
the operations `θ_j`, given by the universal property of `F` and chosen once. -/
noncomputable def extendOps (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair) :
    GlobularFunctor E' (endExt X) :=
  Classical.choose (hK (endExt X) (endGlobular X) h.toFillers).left

/-- The morphism `U` extends `X̂` along `F`, carrying the fillers of `K` to the operations `θ`
(the defining property in `def:filling-model`; no blueprint node of its own). -/
theorem extendOps_extends (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair) :
    Extends K h.toFillers (extendOps hK X h) :=
  Classical.choose_spec (hK (endExt X) (endGlobular X) h.toFillers).left

/-- The equation `U ∘ F = X̂` of functors (no blueprint node of its own). -/
theorem extendOps_comp (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair) :
    Functor.comp (extendOps hK X h).functor F.functor = endFunctor X.val :=
  Exists.elim (extendOps_extends hK X h) (fun hf _ => hf)

/-- The equation `U(F a) = a` for every object `a` of `E` (no blueprint node of its own). -/
theorem extendOps_obj (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair)
    (a : E.cat.Obj) : (extendOps hK X h).obj (F.obj a) = a :=
  Functor.obj_eq_of_eq (extendOps_comp hK X h) a

/-- **The model given by operations** (blueprint `def:filling-model`). For a morphism `F`
that adjoins exactly the fillers of filler data `K`, a model `X` of `E` and operations `θ` on `X`
for the pairs of `K`, the model `X^θ = ev_X ∘ U` of `E'` of the extension `U` of `X̂` that carries
the fillers to `θ` (`def:model-of-end`). -/
noncomputable def modelOfOps (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair) :
    Mod E' :=
  modelOfEnd F (extendOps hK X h) (extendOps_comp hK X h)

/-- **The isomorphism of the model given by operations** (blueprint `def:filling-model`). The
isomorphism of models `e_θ = e_U : X ≅ F^*(X^θ)` of `def:model-of-end`, whose component at `a` is
restriction along the transport morphism of `U(F a) = a`. -/
noncomputable def modelOfOpsIso (hK : IsFillingBy K) (X : Mod E) (h : Operations X.val K.pair) :
    Iso (C := modelCat E) X (restrictModel F (modelOfOps hK X h)) :=
  modelOfEndIso F (extendOps hK X h) (extendOps_comp hK X h)

/-- **The models of a filling extension: objects** (blueprint `thm:filling-model-objects`).
Let `F : E → E'` adjoin exactly the fillers of filler data `K` (`def:is-filling-by`), let `X` be
a model of `E` and `θ` operations on `X` for the pairs of `K`, and let `X^θ` be the model of `E'`
given by the operations. Then the isomorphism `e_θ : X ≅ F^*(X^θ)` carries the operations `θ` to
the operations `h^{X^θ}` of the fillers: `e_θ(θ_j(w)) = h^{X^θ}_j(e_θ(w))` for all `j` and `w`.
This is the filler clause of `U` at `j`, read at `w`, with the transport morphisms of `End(X)`
written as restriction maps along transport morphisms of `E`. The existence form is
`exists_model_of_operations` (Restriction/Main.lean). -/
theorem modelOfOpsIso_commutesWithOps (hK : IsFillingBy K) (X : Mod E)
    (h : Operations X.val K.pair) :
    CommutesWithOps (modelOfOpsIso hK X h).hom h (fillerOpsOf K (modelOfOps hK X h).val) := by
  intro j w
  refine Exists.elim (extendOps_extends hK X h) (fun _ hfill => ?_)
  -- the filler clause of `U` at `j`, read at `w`, with the transports of `End(X)` written as
  -- restrictions along transports of `E`
  have h1 : eqToHom (C := (endExt X).cat) (extendOps_obj hK X h (K.pair j).obj) w
      = X.val.restrict (eqToHom (C := E.cat) (extendOps_obj hK X h (K.pair j).obj)) w :=
    congrFun (endExt_eqToHom X _) w
  have hw : X.val.restrict (eqToHom (C := E.cat)
        ((extendOps hK X h).obj_incl ((K.pair j).dim + 1)).symm)
      ((extendOps hK X h).functor.map (K.filler j).cell
        (X.val.restrict (eqToHom (C := E.cat) (extendOps_obj hK X h (K.pair j).obj)) w))
      = h.op j w :=
    Eq.trans (Eq.trans (congrFun (endExt_eqToHom X _) _).symm
      (congrArg (fun v => eqToHom (C := (endExt X).cat)
          ((extendOps hK X h).obj_incl ((K.pair j).dim + 1)).symm
          ((extendOps hK X h).functor.map (K.filler j).cell v)) h1.symm))
      (congrFun (hfill j) w)
  have hmap := congrFun (Functor.map_eqToHom (extendOps hK X h).functor
    (F.obj_incl ((K.pair j).dim + 1)))
    ((extendOps hK X h).functor.map (K.filler j).cell
      (X.val.restrict (eqToHom (C := E.cat) (extendOps_obj hK X h (K.pair j).obj)) w))
  show X.val.restrict (eqToHom (C := E.cat)
      (extendOps_obj hK X h (E.incl.obj ((K.pair j).dim + 1)))) (h.op j w)
    = (extendOps hK X h).functor.map (eqToHom (F.obj_incl ((K.pair j).dim + 1)))
        ((extendOps hK X h).functor.map (K.filler j).cell
          (X.val.restrict (eqToHom (C := E.cat) (extendOps_obj hK X h (K.pair j).obj)) w))
  refine Eq.trans (congrArg (X.val.restrict (eqToHom (C := E.cat)
    (extendOps_obj hK X h (E.incl.obj ((K.pair j).dim + 1))))) hw.symm) ?_
  refine Eq.trans (X.val.restrict_comp _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => X.val.restrict t _) (eqToHom_trans _ _)) ?_
  refine Eq.trans ?_ hmap.symm
  exact (congrFun (endExt_eqToHom X _) _).symm

end Filling

end HomotopyHypothesis.Model
