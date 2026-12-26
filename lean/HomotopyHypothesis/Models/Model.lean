import HomotopyHypothesis.Prerequisites.FullSub
import HomotopyHypothesis.Prerequisites.PresheafLimit
import HomotopyHypothesis.Prerequisites.CoconeData
import HomotopyHypothesis.Globular.Extension
import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Globular.Comparison

/-!
# Models of a globular extension

This file formalizes the section "Models" of the blueprint chapter on models: def:model,
lem:model-of-one, def:chosen-cocone-data, lem:chosen-cocone-data-finite,
lem:model-iff-sends-to-limits, def:model-cat, lem:yoneda-model (its second form,
`isModel_representable`, is in `Models/Main.lean`), def:representable-model, def:globe-model,
lem:empty-presheaf-model, def:empty-model and lem:tabular-injective-cells. The empty presheaf and
its initiality (def:empty-presheaf, lem:empty-presheaf-initial) belong to the Prerequisites
chapter and are `emptyPresheaf` and `emptyPresheaf_initial` of `Prerequisites/Presheaf.lean`;
lem:element-ext-long is `sendsToLimit_ext_long` in `Models/LongLegs.lean`.

A presheaf `X` on a globular extension `E` is a model if it sends every colimit cocone under a
table diagram `ι ∘ Δ_T` to a limit of sets: every compatible family of elements over the globes
of the table comes from exactly one element at the vertex. One colimit cocone per table suffices
(`isModel_of_one`): two colimit cocones under the same diagram are isomorphic compatibly with
the legs, and being sent to a limit survives such an isomorphism. Hence the models are the
presheaves sending to limits the chosen colimit cocones `chosenCocone E T` of
`Globular/Comparison.lean` (`isModel_iff_sendsAllToLimits`). These cocones form cocone data in
`E`, in the sense of `Prerequisites/CoconeData.lean`, indexed by the tables (`tableCoconeData`),
and the cocone data are finite, since the diagram of a table is indexed by a zigzag category, the
free category on a finite graph (`tableCoconeData_isFinite`). Through this the reflection into
models (`Models/Reflect.lean`) and the colimits of chains of models (`Models/ChainColimit.lean`)
are cases of results about arbitrary finite cocone data in a small category
(`Prerequisites/Reflect.lean`, `Prerequisites/ChainAmalgam.lean`).

The models form the full subcategory `modelCat E` of the category of presheaves; `Mod E` is its
collection of objects, and a morphism of models is a morphism of the underlying presheaves.
Representable presheaves are models; the `n`-globe model is the representable presheaf on the
image of the `n`-globe; the empty presheaf on `E` is a model. The empty presheaf on a small
category is initial among the presheaves on it, so the empty model is initial among models
(rem:empty-model-initial); the formalization states no separate result for models and applies
`emptyPresheaf_initial` to the underlying presheaves.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- Models of a globular extension (blueprint def:model). A presheaf `X` on `E` is a model of `E`
if, for every table `T` and every colimit cocone `c` under the diagram `ι ∘ Δ_T` of `T` in `E`
(`Functor.comp E.incl T.functor`), `X` sends `c` to a limit of sets. -/
def IsModel (E : GlobularExtension) (X : Presheaf E.cat) : Prop :=
  ∀ (T : Table) (c : Cocone (Functor.comp E.incl T.functor)), IsColimit c → X.SendsToLimit c

/-- The defining property of a model, as an equivalence that holds by definition; for rewriting.
No blueprint node. -/
theorem isModel_def (E : GlobularExtension) (X : Presheaf E.cat) :
    IsModel E X ↔ ∀ (T : Table) (c : Cocone (Functor.comp E.incl T.functor)),
      IsColimit c → X.SendsToLimit c := Iff.rfl

/-- One colimit cocone for each table suffices (blueprint lem:model-of-one). Let `X` be a
presheaf on `E` such that, for every table `T`, some colimit cocone under `ι ∘ Δ_T` is sent by `X`
to a limit. Then `X` is a model of `E`. Given another colimit cocone `c'` under the same diagram,
`IsColimit.exists_iso_leg` gives an isomorphism of vertices compatible with the legs, and
`Presheaf.SendsToLimit.of_iso` carries the limit property across it. -/
theorem isModel_of_one (E : GlobularExtension) (X : Presheaf E.cat)
    (h : ∀ T : Table, ∃ c : Cocone (Functor.comp E.incl T.functor),
      IsColimit c ∧ X.SendsToLimit c) : IsModel E X := by
  intro T c' hc'
  refine Exists.elim (h T) (fun c hc => ?_)
  refine Exists.elim (IsColimit.exists_iso_leg hc.left hc') (fun e he => ?_)
  exact hc.right.of_iso e he

/-- The cocone data of a globular extension (blueprint def:chosen-cocone-data): the cocone data
in `E` indexed by the tables `T`, whose entry at `T` consists of the zigzag graph of the width of
`T` (whose free category is the zigzag category of that width), the diagram `ι ∘ Δ_T` of `T` in
`E`, and the chosen colimit cocone `chosenCocone E T` under it (blueprint def:chosen-cocone,
`Globular/Comparison.lean`). -/
noncomputable def tableCoconeData (E : GlobularExtension) : CoconeData E.cat where
  Index := Table
  graph T := Zigzag.graph T.width
  diagram T := Functor.comp E.incl T.functor
  cocone T := chosenCocone E T

/-- The cocone data of `E` are indexed by the tables; an unfolding equation, for rewriting. No
blueprint node. -/
theorem tableCoconeData_Index (E : GlobularExtension) : (tableCoconeData E).Index = Table := rfl

/-- The graph of the cocone data of `E` at a table `T` is the zigzag graph of the width of `T`; an
unfolding equation, for rewriting. No blueprint node. -/
theorem tableCoconeData_graph (E : GlobularExtension) (T : Table) :
    (tableCoconeData E).graph T = Zigzag.graph T.width := rfl

/-- The diagram of the cocone data of `E` at a table `T` is the diagram `ι ∘ Δ_T` of `T` in `E`;
an unfolding equation, for rewriting. No blueprint node. -/
theorem tableCoconeData_diagram (E : GlobularExtension) (T : Table) :
    (tableCoconeData E).diagram T = Functor.comp E.incl T.functor := rfl

/-- The cocone of the cocone data of `E` at a table `T` is the chosen cocone `chosenCocone E T`;
an unfolding equation, for rewriting. No blueprint node. -/
theorem tableCoconeData_cocone (E : GlobularExtension) (T : Table) :
    (tableCoconeData E).cocone T = chosenCocone E T := rfl

/-- The cocone data of a globular extension are finite (blueprint
lem:chosen-cocone-data-finite): their graphs are zigzag graphs, which have finitely many vertices
and edges (`Zigzag.graph_isFinite`, blueprint lem:zigzag-finite). -/
theorem tableCoconeData_isFinite (E : GlobularExtension) : (tableCoconeData E).IsFinite :=
  fun T => Zigzag.graph_isFinite T.width

/-- Models are the presheaves sending the chosen cocones to limits (blueprint
lem:model-iff-sends-to-limits). A presheaf `X` on `E` is a model of `E` if and only if `X` sends
the cocone data `tableCoconeData E` to limits, that is, sends the chosen cocone `chosenCocone E T`
to a limit for every table `T`. The forward direction holds because each chosen cocone is a
colimit cocone (`chosenCocone_isColimit`); the converse is `isModel_of_one`, applied to the chosen
cocone of every table. -/
theorem isModel_iff_sendsAllToLimits (E : GlobularExtension) (X : Presheaf E.cat) :
    IsModel E X ↔ X.SendsAllToLimits (tableCoconeData E) :=
  Iff.intro (fun h T => h T (chosenCocone E T) (chosenCocone_isColimit E T))
    (fun h => isModel_of_one E X (fun T => ⟨chosenCocone E T, chosenCocone_isColimit E T, h T⟩))

/-- The category of models (blueprint def:model-cat): the full subcategory of the category of
presheaves on `E` on the models of `E`. -/
def modelCat (E : GlobularExtension) : LargeCategory :=
  fullSub (presheafCat E.cat) (IsModel E)

/-- The models of `E`, the collection of objects of the category of models (blueprint
def:model-cat). A model is a pair of a presheaf `X.val` and a proof `X.property` that it is a
model. -/
abbrev Mod (E : GlobularExtension) : Type 1 := (modelCat E).Obj

/-- A morphism of models is a morphism of the underlying presheaves; an equation that holds by
definition (`rfl`), so that every statement about morphisms of presheaves applies to morphisms of
models. No blueprint node. -/
theorem modelCat_Hom (E : GlobularExtension) (X Y : Mod E) :
    (modelCat E).Hom X Y = PresheafHom X.val Y.val := rfl

/-- A composite in the category of models is the composite of the underlying morphisms of
presheaves; an equation that holds by definition (`rfl`). So results about composites of morphisms
of presheaves, such as `Presheaf.Bdry.map_comp`, apply to a composite in `modelCat E`. No blueprint
node. -/
theorem modelCat_comp (E : GlobularExtension) {X Y Z : Mod E} (g : (modelCat E).Hom Y Z)
    (f : (modelCat E).Hom X Y) : (modelCat E).comp g f = PresheafHom.comp g f := rfl

/-- A composite `g ∘ f` in the category of models, applied to an element `x ∈ X(a)`, is
`g(f(x))`; an equation that holds by definition (`rfl`). No blueprint node. -/
theorem modelCat_comp_app (E : GlobularExtension) {X Y Z : Mod E} (g : (modelCat E).Hom Y Z)
    (f : (modelCat E).Hom X Y) (a : E.cat.Obj) (x : X.val.obj a) :
    ((modelCat E).comp g f).app a x = g.app a (f.app a x) := rfl

/-- Representable presheaves are models (blueprint lem:yoneda-model): for every object `a` of `E`,
the representable presheaf `yoneda a` is a model of `E`. A representable presheaf sends every
colimit cocone to a limit (`yoneda_sendsToLimit`). -/
theorem isModel_yoneda (E : GlobularExtension) (a : E.cat.Obj) : IsModel E (yoneda a) :=
  fun _ _ hc => yoneda_sendsToLimit hc a

/-- The representable model on an object `a` of `E` (blueprint def:representable-model): the
representable presheaf `yoneda a`, as an object of the category of models. -/
def yonedaModel (E : GlobularExtension) (a : E.cat.Obj) : Mod E :=
  ⟨yoneda a, isModel_yoneda E a⟩

/-- The `n`-globe model `D^n = y(ι(D_n))` (blueprint def:globe-model): the representable model on
the image in `E` of the `n`-globe. -/
def globeModel (E : GlobularExtension) (n : Nat) : Mod E :=
  yonedaModel E (E.incl.obj n)

/-- The empty presheaf is a model (blueprint lem:empty-presheaf-model): the empty presheaf
`emptyPresheaf E.cat` on the underlying small category of `E` (`Prerequisites/Presheaf.lean`) is a
model of `E`. A compatible family over a table diagram contains an element at the long vertex `0`
of the zigzag, and the empty presheaf has none, so there is no such family to check. -/
theorem isModel_emptyPresheaf (E : GlobularExtension) : IsModel E (emptyPresheaf E.cat) :=
  fun _ _ _ s _ => Empty.elim (s (Sum.inl ⟨0, Nat.zero_lt_succ _⟩))

/-- The empty model (blueprint def:empty-model): the empty presheaf on `E`, as an object of the
category of models. It is initial in `modelCat E` (rem:empty-model-initial): a morphism of models
out of it is a morphism of presheaves out of the empty presheaf (`modelCat_Hom`), and there is
exactly one of those to every presheaf (`emptyPresheaf_initial`). -/
def emptyModel (E : GlobularExtension) : Mod E :=
  ⟨emptyPresheaf E.cat, isModel_emptyPresheaf E⟩

/-- For an isomorphism of models `e : X ≅ Y`, every object `b` of `E` and every `x ∈ X(b)`,
`e⁻¹(e(x)) = x`: the equation `e⁻¹ ∘ e = id` read at an element. No blueprint node. -/
theorem Iso.inv_hom_app {E : GlobularExtension} {X Y : Mod E} (e : Iso (C := modelCat E) X Y)
    (b : E.cat.Obj) (x : X.val.obj b) : e.inv.app b (e.hom.app b x) = x :=
  congrArg (fun t : (modelCat E).Hom X X => t.app b x) e.inv_hom

/-- For an isomorphism of models `e : X ≅ Y`, every object `b` of `E` and every `y ∈ Y(b)`,
`e(e⁻¹(y)) = y`: the equation `e ∘ e⁻¹ = id` read at an element. No blueprint node. -/
theorem Iso.hom_inv_app {E : GlobularExtension} {X Y : Mod E} (e : Iso (C := modelCat E) X Y)
    (b : E.cat.Obj) (y : Y.val.obj b) : e.hom.app b (e.inv.app b y) = y :=
  congrArg (fun t : (modelCat E).Hom Y Y => t.app b y) e.hom_inv

/-- Over a tabular extension, injectivity on cells gives injectivity (blueprint
lem:tabular-injective-cells). Let `E` be a tabular globular extension, `X` a model of `E`, `Y` a
presheaf on `E` and `f : X → Y` a morphism of presheaves such that `f` is injective from the
`n`-cells of `X` to the `n`-cells of `Y` for every `n ≥ 0`. Then `f : X(b) → Y(b)` is injective
for every object `b` of `E`. Only `X` is assumed to be a model.

Since `E` is tabular, `b` is the vertex of a colimit cocone `c` under the diagram of a table `T`.
The model `X` sends `c` to a limit, so an element of `X(b)` is determined by its restrictions
along the legs of `c`, which are cells. By naturality of `f`, the restrictions of `f(x)` are the
images under `f` of the restrictions of `x`, and injectivity on cells concludes. -/
theorem injective_of_injective_globes {E : GlobularExtension} (hE : IsTabular E) {X : Mod E}
    {Y : Presheaf E.cat} (f : PresheafHom X.val Y)
    (hf : ∀ n : Nat,
      Function.Injective (α := X.val.Cell n) (β := Y.Cell n) (f.app (E.incl.obj n)))
    (b : E.cat.Obj) :
    Function.Injective (f.app b) := by
  refine Exists.elim (hE b) (fun T hT => Exists.elim hT (fun c hc => ?_))
  have hpt := hc.right
  subst hpt
  intro x x' hxx
  refine (X.property T c hc.left).ext x x' (fun v => hf (T.label v) ?_)
  refine Eq.trans (f.naturality (c.leg v) x) ?_
  refine Eq.trans (congrArg (Y.restrict (c.leg v)) hxx) ?_
  exact (f.naturality (c.leg v) x').symm

end HomotopyHypothesis.Model
