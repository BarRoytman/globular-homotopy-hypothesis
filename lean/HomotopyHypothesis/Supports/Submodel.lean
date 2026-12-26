import HomotopyHypothesis.Models.SubmodelMaps
import HomotopyHypothesis.Models.Complex

/-!
# The submodel on a set of attached cells

The submodel on a set of attached cells of a relative cell complex. Blueprint chapter "Supports
and subcomplexes" (`ch:supports`), section "Submodels on sets of attached cells"
(`sec:supports-submodels`): `def:submodel-on`, `lem:submodel-on-generators`,
`lem:submodel-on-least`, `def:submodel-on-model`, `def:submodel-on-read` and
`lem:submodel-on-empty`.

Let `Q` be a presentation of a morphism of models `i : X → Y` of a globular extension `E` as a
relative cell complex, with index set `A_Q` and attached cells `z_s`, `s ∈ A_Q`. For a set
`S ⊆ A_Q` of indices, the submodel on `S` (`Q.submodelOn S`), written `Y_S`, is the least
sub-presheaf of `Y` closed under amalgamation that contains `i(x)` for every element `x` of `X`
and `z_s` for every `s ∈ S`: the intersection of all such sub-presheaves. It is a submodel of
`Y` containing these generators (`isClosedUnderAmalgamation_submodelOn`, `base_mem_submodelOn`,
`cellOf_mem_submodelOn`), it is contained in every sub-presheaf closed under amalgamation that
contains them (`submodelOn_le`), and it grows with `S` (`submodelOn_mono`). Regarded as a model
it is `Q.submodelOnModel S`, with the corestriction `i_S : X → Y_S` of `i`
(`Q.submodelOnBase S`) and, for `s ∈ S`, the attached cell `z_s` read in `Y_S` together with its
dimension, `cell_S(s)` (`Q.submodelOnCell S s`). When `i` is injective on the cells of every
dimension, the submodel on a set with no element is the image of `i`
(`mem_submodelOn_empty_iff`). Every definition and lemma here holds over any globular extension
and depends on `Q` only. The name "subcomplex" is kept for the `Y_S` with `S` closed
(`def:subcomplex`, Supports/Closed.lean).

A morphism of models into `Y` whose values lie in `Y_S` is read as a morphism into the model
`Y_S` (`submodelOnLift`), and a cell of `Y` lying in `Y_S` as a cell of the model `Y_S`
(`submodelOnCellMk`) (`def:submodel-on-read`).

## Background

Recall from Models/Complex.lean: a presentation `Q` of `i` as a relative cell complex
(`RelCellComplex i`, `def:rel-cell-complex`) has stages `Q_n`, with `Q_0 = X`, steps
`x_n : Q_n → Q_{n+1}` attaching cells `c_{n,a}` along cell data `K_n`, and colimit legs
`λ_n : Q_n → Y` with `λ_0 = i`. Its index set `Q.Idx` consists of the pairs `s = (n, a)`, and
`Q.cellOf s` is the pair `cell_Q(s) = (dim_n a, z_s)` of the dimension of the attached cell
`z_s = λ_{n+1}(c_{n,a})` and the cell itself (`def:presentation-index`); so `z_s` is
`(Q.cellOf s).2`. A set of indices is a predicate `S : Q.Idx → Prop`, and an element of it a
pair `⟨s, h⟩` of an index and a proof of `S s`. Recall from Models/Submodel.lean that a
sub-presheaf of `Y` is closed under amalgamation in `Y` (`IsClosedUnderAmalgamation`,
`def:submodel`) when an element at the vertex of a colimit cocone of a table diagram lies in it as
soon as its restrictions along the legs do; on the model `Y` such a sub-presheaf is a submodel.
From Models/SubmodelMaps.lean: `subModel T hT` is a submodel `T` regarded as a model
(`def:submodel-as-model`), and the image of a morphism of models injective on the cells of every
dimension, that is, at the globes `ι(D_m) = E.incl.obj m`, is a submodel
(`isClosedUnderAmalgamation_range`, `lem:submodel-image`). The corestriction
`PresheafHom.corestrict` is that of `def:sub-presheaf-corestrict`
(Prerequisites/SubPresheafMaps.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X Y : Mod E} {i : (modelCat E).Hom X Y}

/-- The submodel on a set of indices (`def:submodel-on`). For a presentation `Q` of a
morphism of models `i : X → Y` of `E` as a relative cell complex and a set `S ⊆ A_Q` of indices,
the sub-presheaf `Y_S` of `Y` whose elements are those lying in every sub-presheaf `T` of `Y`
that is closed under amalgamation in `Y` and contains `i(x)` for every element `x` of `X` and
`z_s` for every `s ∈ S`: the intersection of all such `T`. -/
def RelCellComplex.submodelOn (Q : RelCellComplex i) (S : Q.Idx → Prop) :
    SubPresheaf Y.val where
  mem b y := ∀ T : SubPresheaf Y.val, IsClosedUnderAmalgamation Y.val T →
    (∀ (b' : E.cat.Obj) (x : X.val.obj b'), T.mem b' (i.app b' x)) →
    (∀ a : Q.Idx, S a → T.mem _ (Q.cellOf a).2) → T.mem b y
  restrict_mem := fun {_ _} f {_} hy T hT hX hS => T.restrict_mem f (hy T hT hX hS)

/-- The submodel on `S` is a submodel (`lem:submodel-on-generators`, part (1)). For a presentation
`Q` of a morphism of models `i : X → Y` of `E` as a relative cell complex and every `S ⊆ A_Q`, the
sub-presheaf `Y_S` is closed under amalgamation in `Y`, as an intersection of sub-presheaves
that are. -/
theorem RelCellComplex.isClosedUnderAmalgamation_submodelOn (Q : RelCellComplex i)
    (S : Q.Idx → Prop) : IsClosedUnderAmalgamation Y.val (Q.submodelOn S) :=
  fun T c hc z hz U hU hX hS => hU T c hc z (fun v => hz v U hU hX hS)

/-- The submodel on `S` contains the base (`lem:submodel-on-generators`, part (2)). For a
presentation `Q` of a morphism of models `i : X → Y` of `E` as a relative cell complex, every
`S ⊆ A_Q`, every object `b` and every `x ∈ X(b)`, the element `i(x)` lies in `Y_S(b)`. -/
theorem RelCellComplex.base_mem_submodelOn (Q : RelCellComplex i) (S : Q.Idx → Prop)
    {b : E.cat.Obj} (x : X.val.obj b) : (Q.submodelOn S).mem b (i.app b x) :=
  fun _ _ hX _ => hX b x

/-- The submodel on `S` contains the attached cells of `S` (`lem:submodel-on-generators`, part
(3)). For a presentation `Q` of a morphism of models `i : X → Y` of `E` as a relative cell complex,
every `S ⊆ A_Q` and every `a ∈ S`, the attached cell `z_a` lies in `Y_S`. -/
theorem RelCellComplex.cellOf_mem_submodelOn (Q : RelCellComplex i) {S : Q.Idx → Prop}
    {a : Q.Idx} (ha : S a) : (Q.submodelOn S).mem _ (Q.cellOf a).2 :=
  fun _ _ _ hS => hS a ha

/-- The submodel on `S` is the least such (`lem:submodel-on-least`, part (1)). For a
presentation `Q` of a morphism of models `i : X → Y` of `E` as a relative cell complex, a set
`S ⊆ A_Q` and a sub-presheaf `T` of `Y` closed under amalgamation in `Y` that contains `i(x)`
for every element `x` of `X` and `z_s` for every `s ∈ S`: `Y_S ⊆ T`. -/
theorem RelCellComplex.submodelOn_le (Q : RelCellComplex i) {S : Q.Idx → Prop}
    {T : SubPresheaf Y.val} (hT : IsClosedUnderAmalgamation Y.val T)
    (hX : ∀ (b : E.cat.Obj) (x : X.val.obj b), T.mem b (i.app b x))
    (hS : ∀ a : Q.Idx, S a → T.mem _ (Q.cellOf a).2) : (Q.submodelOn S).Le T :=
  fun _ _ hy => hy T hT hX hS

/-- Monotonicity (`lem:submodel-on-least`, part (2)). For a presentation `Q` of a morphism
of models `i : X → Y` of `E` as a relative cell complex and sets `S ⊆ S' ⊆ A_Q`:
`Y_S ⊆ Y_{S'}`. It is part (1) for `T = Y_{S'}`, which is a submodel and contains the base and
the cells `z_s`, `s ∈ S'` (`lem:submodel-on-generators`). -/
theorem RelCellComplex.submodelOn_mono (Q : RelCellComplex i) {S S' : Q.Idx → Prop}
    (h : ∀ a, S a → S' a) : (Q.submodelOn S).Le (Q.submodelOn S') :=
  Q.submodelOn_le (Q.isClosedUnderAmalgamation_submodelOn S')
    (fun _ x => Q.base_mem_submodelOn S' x) (fun _ ha => Q.cellOf_mem_submodelOn (h _ ha))

/-- The model `Y_S` (`def:submodel-on-model`, part (1)). For a presentation `Q` of a morphism of
models `i : X → Y` of `E` as a relative cell complex and `S ⊆ A_Q`, the submodel `Y_S` regarded
as a model (`def:submodel-as-model`), written `Y_S` again. -/
def RelCellComplex.submodelOnModel (Q : RelCellComplex i) (S : Q.Idx → Prop) : Mod E :=
  subModel (Q.submodelOn S) (Q.isClosedUnderAmalgamation_submodelOn S)

/-- The base map of `Y_S` (`def:submodel-on-model`, part (2)). For a presentation `Q` of a morphism
of models `i : X → Y` of `E` as a relative cell complex and `S ⊆ A_Q`, the morphism of models
`i_S : X → Y_S`, the corestriction of `i` to `Y_S` (`def:sub-presheaf-corestrict`), which contains
every `i(x)` (`lem:submodel-on-generators`). -/
def RelCellComplex.submodelOnBase (Q : RelCellComplex i) (S : Q.Idx → Prop) :
    (modelCat E).Hom X (Q.submodelOnModel S) :=
  PresheafHom.corestrict i (Q.submodelOn S) (fun _ x => Q.base_mem_submodelOn S x)

/-- A morphism of models into `Y` with values in `Y_S`, read as a morphism into the model
`Y_S` (`def:submodel-on-read`, part (1)). For a presentation `Q` of `i : X → Y`,
`S ⊆ A_Q`, a model `V` of `E` and a morphism of models `v : V → Y` with `v(x) ∈ Y_S` for every
element `x` of `V` (the hypothesis `h`), the corestriction `V → Y_S` of `v`
(`def:sub-presheaf-corestrict`). -/
def RelCellComplex.submodelOnLift (Q : RelCellComplex i) (S : Q.Idx → Prop) {V : Mod E}
    (v : (modelCat E).Hom V Y)
    (h : ∀ (b : E.cat.Obj) (x : V.val.obj b), (Q.submodelOn S).mem b (v.app b x)) :
    (modelCat E).Hom V (Q.submodelOnModel S) :=
  PresheafHom.corestrict v (Q.submodelOn S) h

/-- A cell of `Y` lying in `Y_S`, read as a cell of the model `Y_S` (`def:submodel-on-read`,
part (2)). For a presentation `Q` of `i : X → Y`, `S ⊆ A_Q` and a `k`-cell `y` of `Y` with
`y ∈ Y_S` (the hypothesis `h`), the `k`-cell `y` of the model `Y_S`. -/
def RelCellComplex.submodelOnCellMk (Q : RelCellComplex i) (S : Q.Idx → Prop) {k : Nat}
    (y : Y.val.Cell k) (h : (Q.submodelOn S).mem _ y) : (Q.submodelOnModel S).val.Cell k :=
  ⟨y, h⟩

/-- The attached cells of `S`, read in `Y_S` (`def:submodel-on-model`, part (3)). For a presentation
`Q` of a morphism of models `i : X → Y` of `E` as a relative cell complex, `S ⊆ A_Q` and an
element `s` of `S`, the pair `cell_S(s)` of the dimension of the attached cell `z_s` and `z_s`
read as a cell of the model `Y_S`, which contains it (`lem:submodel-on-generators`). So
`cell_S(s)` is `cell_Q(s)` read in `Y_S`. -/
def RelCellComplex.submodelOnCell (Q : RelCellComplex i) (S : Q.Idx → Prop)
    (s : {a : Q.Idx // S a}) : Σ k : Nat, (Q.submodelOnModel S).val.Cell k :=
  ⟨(Q.cellOf s.1).1, ⟨(Q.cellOf s.1).2, Q.cellOf_mem_submodelOn s.2⟩⟩

/-- The submodel on no index (`lem:submodel-on-empty`). For a presentation `Q` of a morphism
of models `i : X → Y` of `E` as a relative cell complex such that `i` is injective on the cells
of every dimension (at the globe `ι(D_m)` for every `m ≥ 0`), a set `S ⊆ A_Q` with no element,
an object `b` and `y ∈ Y(b)`: `y ∈ Y_S(b)` if and only if `y = i(x)` for some `x ∈ X(b)`. "Only
if": the image of `i` is a submodel, since `i` is injective on cells (`lem:submodel-image`); it
contains the base, and every `z_s` with `s ∈ S` since there is none, so it contains `Y_S`
(`lem:submodel-on-least`). "If": `lem:submodel-on-generators`. The injectivity of `i` is used for
"only if" only. -/
theorem RelCellComplex.mem_submodelOn_empty_iff (Q : RelCellComplex i)
    (hi : ∀ m : Nat, Function.Injective (α := X.val.Cell m) (β := Y.val.Cell m)
      (i.app (E.incl.obj m)))
    {S : Q.Idx → Prop} (hS : ∀ a, ¬ S a) {b : E.cat.Obj} (y : Y.val.obj b) :
    (Q.submodelOn S).mem b y ↔ ∃ x : X.val.obj b, i.app b x = y :=
  ⟨fun h => Q.submodelOn_le (isClosedUnderAmalgamation_range i hi)
      (fun _ x => ⟨x, rfl⟩) (fun a ha => absurd ha (hS a)) b y h,
    fun ⟨x, hx⟩ => Eq.subst (motive := fun t => (Q.submodelOn S).mem b t) hx
      (Q.base_mem_submodelOn S x)⟩

end HomotopyHypothesis.Model
