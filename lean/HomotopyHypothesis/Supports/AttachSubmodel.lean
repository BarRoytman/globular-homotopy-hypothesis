import HomotopyHypothesis.Supports.Comparison
import HomotopyHypothesis.Supports.ClosedFor
import HomotopyHypothesis.Models.AttachIso
import HomotopyHypothesis.Models.AttachExists

/-!
# Attaching cells to the submodel on a closed set

The submodel on a larger set is obtained from the submodel on a closed set by attaching the
remaining cells. Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section
"Subcomplexes are relative cell complexes" (`sec:supports-subcomplexes`): `thm:attach-to-submodel`
and `rem:subcomplex-route`.

Let `D` be a cellular globular extension and `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, with index set `A_Q` and attached cells `z_s`, and
let `S' ⊆ S'' ⊆ A_Q` with `S'` closed. Let `v : V → Y` be a morphism of models, injective at every
object, whose image is the submodel `Y_{S'}`, let `K` be cell data on `V`, and let `σ` be an
injective map from the indices of `K` onto the set of the members of `S''` not in `S'`, such that
the cell `z'_a = z_{σ(a)}` has dimension `dim a` and boundary `v(β_a)`. Then the corestriction
`V → Y_{S''}` of `v` attaches the cells `z'_a`, read in `Y_{S''}`, to `V` along `K`
(`RelCellComplex.isAttachment_submodelOn`). The set `S''` need not be closed. Applied to the
truncations `S_{<n} ⊆ S_{<n+1}` of a closed set `S`, this is the step of the presentation of the
subcomplex on `S` (`lem:subcomplex-presentation-steps`, Supports/SubcomplexChain.lean).

The route of the proof (`rem:subcomplex-route`). The statement is the universal property of the
submodel `Y_{S''}`, which is defined from `Q` alone. The proof compares `Y_{S''}` with the
attachment of the cells of `K` to `V` constructed in `def:attach-model` (`attachModel`), which
attaches these cells by `thm:attachment-exists`, through the morphism `u` of its universal property
with base `v` and fillers `z'_a` (`lem:attachment-lift`). The morphism `u` is injective at every
object (`thm:attachment-comparison-injective`, with `T = S'`): `S'` is closed for a presentation of
`D` over a completion (`thm:closed-iff-closed-for`), so the elements of `Y_{S'}` are built from `S'`
(`thm:submodel-on-built`). Its image is `Y_{S''}`. So `u`, read into `Y_{S''}`, is an isomorphism of
models (`def:model-iso-of-bijective`), along which the attachment is carried
(`lem:attachment-comp-iso`). The attachment constructed by the library enters this proof only: the
lemmas of the comparison (Supports/AttachCells.lean, Supports/Comparison.lean) are stated for an
arbitrary attachment, given by its universal property.

## Background

Recall from Supports/Submodel.lean: `Q.submodelOn S` is the submodel `Y_S` on a set `S ⊆ A_Q`
(`def:submodel-on`), and `Q.submodelOnModel S` is `Y_S` regarded as a model; for a morphism of
models `v : V → Y` with values in `Y_S`, `Q.submodelOnLift S v h` is `v` read as a morphism into
the model `Y_S` (the corestriction of `def:sub-presheaf-corestrict`); and for a cell `y` of `Y`
lying in `Y_S`, `Q.submodelOnCellMk S y h` is `y` read as a cell of the model `Y_S`
(`def:submodel-on-read`). From Models/Attach.lean: `IsAttachment j K c` (`def:is-attachment`) says
that the boundary of each `c_a` is the image `j(β_a)` of the boundary datum `β_a` of `K`, and
that morphisms of models out of the target are exactly the morphisms out of `V` together with
fillers of the images of the `β_a`. From Globular/PresheafCell.lean: `Y.val.bdryOf n y` is the
boundary datum `∂y` of an `n`-cell `y` (`def:presheaf-bdry-of`), and `Presheaf.Bdry.map v n β` the
image `v(β)` of a boundary datum (`def:presheaf-bdry-map`). A globular extension is cellular
(`IsCellular D`, `def:cellular`) when it has a relative cellular morphism from a globular
completion; the proof unpacks it into a completion `Θ`, a morphism `F : Θ → D` and a presentation
`P` of `F`. The equation `(⟨K.dim a, z a⟩ : Σ k, Y.val.Cell k) = Q.cellOf (σ a)` says that
`z_{σ(a)}` has dimension `dim a` and is the cell `z'_a`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section AttachSubmodel

variable {D : GlobularExtension} {X Y : Mod D} {i : (modelCat D).Hom X Y}

/-- Attaching cells to the submodel on a closed set (`thm:attach-to-submodel`). Let `D` be a
cellular globular extension, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `S' ⊆ S'' ⊆ A_Q` with `S'` closed. Let `V` be a model of `D` and
`v : V → Y` a morphism of models, injective at every object, whose image is `Y_{S'}`: for every
object `b` and every `y ∈ Y(b)`, `y ∈ Y_{S'}(b)` if and only if `y = v(x)` for some `x ∈ V(b)`.
Let `K` be cell data on `V`, with indices `a`, dimensions `dim a` and boundary data `β_a`; let `σ`
be an injective map from the indices of `K` to `A_Q` with `σ(a) ∈ S''` and `σ(a) ∉ S'` for every
`a`, and with every member of `S''` not in `S'` of the form `σ(a)`; and for every `a` let `z'_a` be
a `(dim a)`-cell of `Y` with `(dim a, z'_a) = cell_Q(σ(a))` and `∂z'_a = v(β_a)`. Then the
corestriction `V → Y_{S''}` of `v` (`def:sub-presheaf-corestrict`) attaches the cells `z'_a`, read
in `Y_{S''}`, to `V` along `K`.

The proof: let `j : V → A` be the constructed attachment of the cells of `K` to `V`
(`def:attach-model`, `thm:attachment-exists`) and `u : A → Y` the morphism with `u ∘ j = v` and
`u(c_a) = z'_a` (`lem:attachment-lift`). It is injective at every object
(`thm:attachment-comparison-injective` for `T = S'`, with `thm:closed-iff-closed-for` and
`thm:submodel-on-built`). Its image is contained in `Y_{S''}`, since the preimage under `u` of the
submodel `Y_{S''}` (`lem:submodel-on-generators`) is closed under amalgamation
(`lem:submodel-preimage`) and contains the base and the cells of the attachment
(`lem:attachment-generated`); and it contains `Y_{S''}`, since it is a submodel
(`lem:submodel-image`) that contains the base and the cells `z_s`, `s ∈ S''`
(`lem:submodel-on-least`): those with `s ∈ S'` through `Y_{S'} = im v`, the others through the
cells `c_a`. So `u`, read into `Y_{S''}`, is bijective at every object, hence an isomorphism of
models (`def:model-iso-of-bijective`), and the attachment `j` followed by it is the corestriction
of `v`, attaching the cells `z'_a` (`lem:attachment-comp-iso`). -/
theorem RelCellComplex.isAttachment_submodelOn (hD : IsCellular D) (Q : RelCellComplex i)
    {S' S'' : Q.Idx → Prop} (hS' : Q.IsClosedSet S') (hle : ∀ a, S' a → S'' a) {V : Mod D}
    (v : (modelCat D).Hom V Y)
    (hv : ∀ b : D.cat.Obj, Function.Injective (v.app b))
    (hvS : ∀ (b : D.cat.Obj) (y : Y.val.obj b), (Q.submodelOn S').mem b y ↔ ∃ x, v.app b x = y)
    (K : CellData V.val) (σ : K.Index → Q.Idx) (hσ : Function.Injective σ)
    (hσS : ∀ a : K.Index, S'' (σ a) ∧ ¬ S' (σ a))
    (hσsurj : ∀ c : Q.Idx, S'' c → ¬ S' c → ∃ a : K.Index, σ a = c)
    (z : (a : K.Index) → Y.val.Cell (K.dim a))
    (hz : ∀ a : K.Index, (⟨K.dim a, z a⟩ : Σ k : Nat, Y.val.Cell k) = Q.cellOf (σ a))
    (hbd : ∀ a : K.Index, Y.val.bdryOf (K.dim a) (z a) = Presheaf.Bdry.map v (K.dim a) (K.bdry a)) :
    IsAttachment (X' := Q.submodelOnModel S'')
      (PresheafHom.corestrict v (Q.submodelOn S'')
        (fun b x => Q.submodelOn_mono hle b _ ((hvS b _).mpr ⟨x, rfl⟩)))
      K (fun a => Q.submodelOnCellMk S'' (z a)
        (Eq.subst (motive := fun t : Σ k : Nat, Y.val.Cell k =>
          (Q.submodelOn S'').mem (D.incl.obj t.1) t.2) (hz a).symm
          (Q.cellOf_mem_submodelOn (hσS a).left))) := by
  have hD' := hD
  obtain ⟨Θ, hΘ, F, ⟨P⟩⟩ := hD'
  have hmemS : ∀ (T : SubPresheaf Y.val) {t t' : Σ k : Nat, Y.val.Cell k}, t = t' →
      T.mem _ t.2 → T.mem _ t'.2 := fun T t t' h ht => by
    cases h
    exact ht
  -- The constructed attachment `A` of the cells of `K` to `V`, and the morphism `u : A → Y` of its
  -- universal property, with base `v` and fillers `z'_a`.
  have hA := isAttachment_attachIncl V K
  let u : (modelCat D).Hom (attachModel V K) Y := hA.lift Y v z hbd
  have hu_base : ∀ (b : D.cat.Obj) (x : V.val.obj b),
      u.app b ((attachIncl V K).app b x) = v.app b x :=
    fun b x => PresheafHom.congr_app (hA.lift_comp Y v z hbd) b x
  have hu_cell : ∀ a : K.Index, u.app _ (attachCell V K a) = z a := hA.lift_cell Y v z hbd
  -- `u` is injective at every object (`thm:attachment-comparison-injective` with `T = S'`): the
  -- elements of `Y_{S'}` are built from `S'`, since `S'` is closed for `P`.
  have hS'P := hΘ.isClosedFor_of_isClosedSet P Q hS'
  have hu_inj := hΘ.injective_of_isAttachment P Q S' hA u
    (fun b x x' h => hv b (Eq.trans (hu_base b x).symm (Eq.trans h (hu_base b x'))))
    (fun b x => Eq.subst (motive := fun t => (builtSub P Q S').mem b t) (hu_base b x).symm
      (hΘ.submodelOn_le_builtSub P Q hS'P b _ ((hvS b _).mpr ⟨x, rfl⟩)))
    σ hσ (fun a => (hσS a).right)
    (fun a => Eq.trans (congrArg (fun t => (⟨K.dim a, t⟩ : Σ k : Nat, Y.val.Cell k)) (hu_cell a))
      (hz a))
  -- The image of `u` is `Y_{S''}`.
  have hu_im : ∀ (b : D.cat.Obj) (y : Y.val.obj b),
      (Q.submodelOn S'').mem b y ↔ ∃ x, u.app b x = y := by
    intro b y
    refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩
    · refine Q.submodelOn_le (isClosedUnderAmalgamation_range u (fun _ => hu_inj _))
        (fun b' x => ?_) (fun c hc => ?_) b y hy
      · obtain ⟨x', hx'⟩ := (hvS b' _).mp (Q.base_mem_submodelOn S' x)
        exact ⟨(attachIncl V K).app b' x', Eq.trans (hu_base b' x') hx'⟩
      · by_cases hc' : S' c
        · obtain ⟨x', hx'⟩ := (hvS _ _).mp (Q.cellOf_mem_submodelOn hc')
          exact ⟨(attachIncl V K).app _ x', Eq.trans (hu_base _ x') hx'⟩
        · obtain ⟨a, ha⟩ := hσsurj c hc hc'
          subst ha
          exact hmemS (SubPresheaf.range u) (hz a) ⟨attachCell V K a, hu_cell a⟩
    · subst hx
      refine hA.mem_of_isClosedUnderAmalgamation (T := (Q.submodelOn S'').preimage u)
        (isClosedUnderAmalgamation_preimage u (Q.isClosedUnderAmalgamation_submodelOn S''))
        (fun b' x' => ?_) (fun a => ?_) b x
      · show (Q.submodelOn S'').mem b' (u.app b' ((attachIncl V K).app b' x'))
        rw [hu_base b' x']
        exact Q.submodelOn_mono hle b' _ ((hvS b' _).mpr ⟨x', rfl⟩)
      · show (Q.submodelOn S'').mem _ (u.app _ (attachCell V K a))
        rw [hu_cell a]
        exact hmemS (Q.submodelOn S'') (hz a).symm (Q.cellOf_mem_submodelOn (hσS a).left)
  -- `u`, read into `Y_{S''}`, is an isomorphism of models; the attachment is carried along it
  -- (`lem:attachment-comp-iso`).
  let u' : (modelCat D).Hom (attachModel V K) (Q.submodelOnModel S'') :=
    Q.submodelOnLift S'' u (fun b x => (hu_im b _).mpr ⟨x, rfl⟩)
  have hbij : ∀ b : D.cat.Obj, Function.Injective (u'.app b) ∧ Function.Surjective (u'.app b) :=
    fun b => ⟨fun x x' h => hu_inj b (congrArg Subtype.val h), fun y' =>
      Exists.elim ((hu_im b y'.val).mp y'.property) (fun x hx => ⟨x, Subtype.ext hx⟩)⟩
  have h1 := hA.comp_iso (isoOfBijective u' hbij)
  have hmor : (modelCat D).comp (isoOfBijective u' hbij).hom (attachIncl V K)
      = PresheafHom.corestrict v (Q.submodelOn S'')
          (fun b x => Q.submodelOn_mono hle b _ ((hvS b _).mpr ⟨x, rfl⟩)) :=
    PresheafHom.ext (fun b x => Subtype.ext (hu_base b x))
  refine (Eq.subst (motive := fun t => IsAttachment t K
    (fun a => (isoOfBijective u' hbij).hom.app _ (attachCell V K a))) hmor h1).congr_cell
    (fun a => Subtype.ext (hu_cell a))

end AttachSubmodel

end HomotopyHypothesis.Model
