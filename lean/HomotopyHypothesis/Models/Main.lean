import HomotopyHypothesis.Models.Model
import HomotopyHypothesis.Models.LongLegs
import HomotopyHypothesis.Models.Attach
import HomotopyHypothesis.Models.AttachIso
import HomotopyHypothesis.Models.Complex
import HomotopyHypothesis.Models.OneStep
import HomotopyHypothesis.Models.ComplexCells
import HomotopyHypothesis.Models.Boundary
import HomotopyHypothesis.Models.Submodel
import HomotopyHypothesis.Models.SubmodelMaps
import HomotopyHypothesis.Models.ChainColimit
import HomotopyHypothesis.Models.ChainUnion
import HomotopyHypothesis.Models.ChainColimitOfSteps
import HomotopyHypothesis.Models.ChainColimitEventually
import HomotopyHypothesis.Models.NewElements
import HomotopyHypothesis.Models.Reflection
import HomotopyHypothesis.Models.Reflect
import HomotopyHypothesis.Models.FormalCells
import HomotopyHypothesis.Models.AttachExists
import HomotopyHypothesis.Models.BoundaryExists
import HomotopyHypothesis.Models.BoundaryComplex
import HomotopyHypothesis.Models.Enlargement
import HomotopyHypothesis.Models.EnlargementUnion
import HomotopyHypothesis.Models.EnlargementUnionAttach
import HomotopyHypothesis.Models.EnlargementUnionColimit
import HomotopyHypothesis.Models.EnlargementInsert
import HomotopyHypothesis.Models.EnlargementInsertCocone
import HomotopyHypothesis.Models.EnlargementSchedule
import HomotopyHypothesis.Models.Flatten
import HomotopyHypothesis.Models.FlattenCells
import HomotopyHypothesis.Models.Nerve
import HomotopyHypothesis.Models.CompletionFormal
import HomotopyHypothesis.Models.CompletionAttach
import HomotopyHypothesis.Models.CompletionGenerated
import HomotopyHypothesis.Models.CompletionComplex
import HomotopyHypothesis.Models.Limits
import HomotopyHypothesis.Models.DirectedColimit
import HomotopyHypothesis.Models.DirectedCells
import HomotopyHypothesis.Models.Colimits
import HomotopyHypothesis.Models.Presentable
import HomotopyHypothesis.Models.PresentedStages
import HomotopyHypothesis.Models.PresentedColimit

/-!
# Models

The front file of the blueprint chapter on models (`ch:models`). It imports the files of the
chapter and states its headline results.

Principal definitions: models `IsModel` and the category `modelCat`; the chosen colimit cocones of
the table diagrams as finite cocone data `tableCoconeData`, whose presheaves sending them to limits
are the models (`isModel_iff_sendsAllToLimits`); globe models `globeModel`; cell data `CellData`
(on a model, cell data on its underlying presheaf, whose cells and boundary data are those of
`Globular/PresheafCell.lean`) and attachments `IsAttachment` of cells to a model; injectivity of
attaching cells at an object `AttachInjectiveAt` and at the objects receiving a globe
`AttachInjectiveAtGlobes`; relative cell complexes `RelCellComplex`, `IsRelCellComplex`,
`IsCellComplex`, with the index set `RelCellComplex.Idx` of a presentation, its stages
`RelCellComplex.InStage`, the stage rank of an element `RelCellComplex.stageRank`, and the cells
it attaches exactly `RelCellComplex.AttachesExactly`; the one-step presentation of an attachment
`IsAttachment.oneStep`; boundary models `IsBoundaryModel` and boundary inclusions `bdryIncl`;
sub-presheaves closed under amalgamation `IsClosedUnderAmalgamation` (on a model, its submodels)
and the closure under amalgamation of an element `amalgamationClosure`; a submodel regarded as a
model `subModel`; the isomorphism of models whose forward morphism is a morphism of models
bijective at every object `isoOfBijective`; the objectwise colimit of a chain of models
`modelChainColim`, and of a chain given by its stages and steps `chainColimModel`; the map from
the new elements of the stages of a chain to its colimit `newEltMap`; reflections into models
`IsReflection`, and the reflection `reflectModel` of a presheaf with its unit `reflectUnit`; the
attachment `attachModel` of cells to a model, the reflection into models of the auxiliary presheaf
`formalCellPresheaf` of formal cells; the boundary models `bdryModel`; enlargements of a
presentation `RelCellComplex.Enlargement`, the trivial presentation of an identity
`trivialComplex`, finite families of elements `EltFamily`, the composite of two presentations
`compExt`, and the flattened presentation of a chain of presentations `flatComplex` with the
labels of its cells `flatLabel`; the nerve of a globular set `nerve` with its unit `nerveUnit`,
the test model of an attachment over a globular completion `formalCellNerve`, base cells and
attached cells `IsBaseOrAttached`, and over a completion the model they generate
`baseOrAttachedModel`; the terminal model `terminalModel`; models presented by a finite system of
generators and relations `IsPresentedBy`. The reflection and the colimits of
models over a directed set, among them those of chains, are cases, at `tableCoconeData`, of
results about arbitrary finite cocone data in a small category (`CoconeData.exists_reflection`,
`Prerequisites/Reflect.lean`; `IsColimit.presheaf_sendsAllToLimits`,
`Prerequisites/DirectedAmalgam.lean`), and the construction lives there.

Headline results, restated here with one-line proofs; the blueprint's `\lean` tags for them point
at these names. With no hypothesis on the globular extension: every presheaf has a reflection
into models (`exists_reflection`); cells can be attached to every model along any cell data
(`exists_attachment`); boundary models exist in every dimension (`exists_boundaryModel`); every
chain of models has a colimit in models, and every colimit of it is computed objectwise
(`exists_chain_colimit`); the category of models is complete (`modelCat_isComplete`, thm:model-limits)
and cocomplete (`modelCat_isCocomplete`, thm:model-colimits), and locally finitely presentable
(`modelCat_isLocallyFinitelyPresentable`, thm:models-lfp). The witnesses are the named
constructions above, so later statements can be about them. Over a globular completion: attaching cells to a model is injective at every
object (`attachment_injective_of_isCompletion`), and so is every relative cell complex
(`relCellComplex_injective_of_isCompletion`); every cell of the target of a relative cell complex
is exactly one base cell or one attached cell (`baseOrAttached_bijective_of_isCompletion`). The
flattening theorem (`exists_flatten`, thm:flatten) is in `Models/FlattenCells.lean`, with no
restatement here.

Further results, in their files with no restatement here: an attachment followed by an
isomorphism of its target is an attachment of the image cells (`IsAttachment.comp_iso`,
lem:attachment-comp-iso, `Models/AttachIso.lean`); an attachment is a relative cell complex,
presented by its one-step presentation, whose attached cells are the cells attached by the
attachment (`IsAttachment.isRelCellComplex`, `IsAttachment.oneStep_cellOf`, `Models/OneStep.lean`);
a cocone under a chain of models whose legs are injective at every object and jointly surjective
is a colimit (`isColimit_of_injective_of_surjective`, lem:model-chain-union,
`Models/ChainUnion.lean`); in a colimit cocone of a chain of models given by its stages and steps,
two elements of a stage with the same image agree at a later stage (`IsChainColimit.eq_eventually`,
lem:model-chain-steps-eventually, `Models/ChainColimitEventually.lean`); and the image of a
morphism of models injective on the cells of every dimension is a submodel
(`isClosedUnderAmalgamation_range`, lem:submodel-image, `Models/SubmodelMaps.lean`). At the vertex
of a cocone under the diagram of a table, the restrictions of an element along the long legs
suffice: if a presheaf sends the cocone to a limit, two elements with the same restrictions along
the long legs are equal (`sendsToLimit_ext_long`, lem:element-ext-long), and if the cocone is a
colimit, an element lies in a sub-presheaf closed under amalgamation as soon as its restrictions
along the long legs do (`IsClosedUnderAmalgamation.mem_of_long`, lem:amalgamation-closed-long),
both in `Models/LongLegs.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open HomotopyHypothesis.CategoryTheory HomotopyHypothesis.Globular

/-- Representable presheaves are models (blueprint lem:yoneda-model): for every object `a` of `E`,
the representable presheaf `yoneda a` is a model of `E`. A restatement of `isModel_yoneda`
(`Models/Model.lean`). -/
theorem isModel_representable (E : GlobularExtension) (a : E.cat.Obj) :
    IsModel E (HomotopyHypothesis.CategoryTheory.yoneda a) :=
  isModel_yoneda E a

/-- Submodels are models (blueprint lem:submodel-model): if `X` is a model of `E` and `P` a
sub-presheaf of `X` closed under amalgamation in `X` (a submodel of `X`), then `P`, regarded as a
presheaf on `E`, is a model. A restatement of `isModel_of_isClosedUnderAmalgamation`
(`Models/Submodel.lean`). -/
theorem isModel_submodel {E : GlobularExtension} {X : Mod E}
    {P : HomotopyHypothesis.CategoryTheory.SubPresheaf X.val}
    (hP : IsClosedUnderAmalgamation X.val P) : IsModel E P.toPresheaf :=
  isModel_of_isClosedUnderAmalgamation hP

/-- Every presheaf has a reflection into models (blueprint thm:reflection, second statement): for
every globular extension `E` and every presheaf `X` on `E` there are a model `L` and a morphism of
presheaves `η : X → L` such that every morphism from `X` to a model `Y` is `g' ∘ η` for exactly one
morphism of models `g' : L → Y`. The witnesses are `reflectModel E X` and `reflectUnit E X`
(`Models/Reflect.lean`). It is the case of the chosen colimit cocones of the table diagrams
(`tableCoconeData E`) of the reflection into the presheaves sending finite cocone data to limits
(`CoconeData.exists_reflection`, `Prerequisites/Reflect.lean`). -/
theorem exists_reflection (E : GlobularExtension) (X : Presheaf E.cat) :
    ∃ (L : Mod E) (η : PresheafHom X L.val), IsReflection η :=
  ⟨reflectModel E X, reflectUnit E X, isReflection_reflectUnit E X⟩

/-- Cells can be attached to every model (blueprint thm:attachment-exists, second statement): for
every globular extension `E`, every model `X` of `E` and all cell data `K` on `X`, there are a
model `X'`, a morphism of models `i : X → X'` and cells `c_a` of `X'` of dimension `dim a` such
that `i` attaches the cells `c_a` to `X` along `K`. The witnesses are `attachModel X K`,
`attachIncl X K` and `attachCell X K` (`Models/AttachExists.lean`): the reflection into models of
the presheaf of formal cells of `K` (`Models/FormalCells.lean`). -/
theorem exists_attachment {E : GlobularExtension} (X : Mod E) (K : CellData X.val) :
    ∃ (X' : Mod E) (i : (modelCat E).Hom X X')
      (cell : (a : K.Index) → X'.val.Cell (K.dim a)), IsAttachment i K cell :=
  ⟨attachModel X K, attachIncl X K, attachCell X K, isAttachment_attachIncl X K⟩

/-- Boundary models exist (blueprint thm:boundary-model-exists, second statement): for every
globular extension `E` and every `n` there are a model `S` and a boundary datum `u ∈ ∂_n S` such
that every boundary datum of dimension `n` in a model `Y` is the image of `u` under exactly one
morphism of models `S → Y`. The witnesses are `bdryModel E n` and `bdryModelBdry E n`
(`Models/BoundaryExists.lean`). -/
theorem exists_boundaryModel (E : GlobularExtension) (n : Nat) :
    ∃ (S : Mod E) (u : S.val.Bdry n), IsBoundaryModel S n u :=
  ⟨bdryModel E n, bdryModelBdry E n, isBoundaryModel_bdryModel E n⟩

/-- Chains of models have colimits, computed objectwise (blueprint thm:model-chain-objectwise).
Let `X = X^{(0)} → X^{(1)} → ⋯` be a chain of models of a globular extension `E`, with steps
`i_k`.
(1) There are a model `Z` and a colimit cocone under the chain with vertex `Z`; the witnesses are
the objectwise colimit `modelChainColim c` and its cocone of legs `modelChainCocone c`
(`modelChainCocone_isColimit`, `Models/ChainColimit.lean`).
(2) For every colimit cocone `γ` with vertex `Z` and every object `a` of `E`: every element of
`Z(a)` is `γ_n(x)` for some `n` and some `x ∈ X^{(n)}(a)` (`exists_stage_elt`), and if
`γ_n(x) = γ_n(x')` then `i_{n,m}(x) = i_{n,m}(x')` for some `m ≥ n`, the composite `i_{n,m}` of
the steps taken in the category of models (`stage_elt_eq_eventually`).
Part (2) says that `Z(a)` is the colimit of the sets `X^{(n)}(a)`; the formalization has no
category of sets, so it states the two conditions themselves (rem:model-chain-objectwise). -/
theorem exists_chain_colimit {E : GlobularExtension} {X : Mod E}
    (c : ChainFrom (modelCat E) X) :
    (∃ (Z : Mod E) (d : c.CoconeAt Z), d.IsColimit) ∧
      ∀ (Z : Mod E) (d : c.CoconeAt Z), d.IsColimit → ∀ a : E.cat.Obj,
        (∀ y : Z.val.obj a, ∃ (n : Nat) (x : (c.obj n).val.obj a), (d.leg n).app a x = y) ∧
          ∀ (n : Nat) (x x' : (c.obj n).val.obj a), (d.leg n).app a x = (d.leg n).app a x' →
            ∃ (m : Nat) (hm : n ≤ m),
              (chainUp (C := modelCat E) c.obj c.step hm).app a x
                = (chainUp (C := modelCat E) c.obj c.step hm).app a x' :=
  ⟨⟨modelChainColim c, modelChainCocone c, modelChainCocone_isColimit c⟩,
    fun _ _ hd a => ⟨exists_stage_elt hd a, fun _ x x' h => stage_elt_eq_eventually hd a x x' h⟩⟩

/-- Over a completion, attaching cells is injective (blueprint thm:completion-attach-injective,
part (1)): for a globular completion `Θ`, a model `X` of `Θ`, cell data `K` on `X` and a morphism
of models `i : X → X'` attaching cells `c_a` to `X` along `K`, the map `i : X(b) → X'(b)` is
injective for every object `b` of `Θ`. A restatement of `IsAttachment.injective_of_isCompletion`
(`Models/CompletionAttach.lean`). -/
theorem attachment_injective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {X X' : Mod Θ} {i : (modelCat Θ).Hom X X'} {K : CellData X.val}
    {cell : (a : K.Index) → X'.val.Cell (K.dim a)} (h : IsAttachment i K cell) (b : Θ.cat.Obj) :
    Function.Injective (i.app b) :=
  h.injective_of_isCompletion hΘ b

/-- Over a completion, relative cell complexes are injective (blueprint
thm:completion-complex-injective, second statement): for a globular completion `Θ` and a morphism
of models `i : X → X'` of `Θ` with a presentation `Q` as a relative cell complex, the map
`i : X(b) → X'(b)` is injective for every object `b` of `Θ`. -/
theorem relCellComplex_injective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {X X' : Mod Θ} {i : (modelCat Θ).Hom X X'} (Q : RelCellComplex i) (b : Θ.cat.Obj) :
    Function.Injective (i.app b) :=
  Q.injective_of_isCompletion hΘ b

/-- Over a completion, the cells of a relative cell complex (blueprint
thm:completion-complex-cells): for a globular completion `Θ` and a presentation `Q` of a morphism
of models `i : X → X'` of `Θ` as a relative cell complex, with cells `c_{n,a}` attached at step `n`
and legs `λ_n`, every cell of `X'` is exactly one of: `i(x)` for a unique cell `x` of `X`, or
`λ_{n+1}(c_{n,a})` for a unique index `(n, a)` of `Q`. That is, the map `ba_Q` of
def:base-or-attached-map (`RelCellComplex.baseOrAttached`) is injective and surjective. -/
theorem baseOrAttached_bijective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {X X' : Mod Θ} {i : (modelCat Θ).Hom X X'} (Q : RelCellComplex i) :
    Function.Injective Q.baseOrAttached ∧ Function.Surjective Q.baseOrAttached :=
  ⟨Q.baseOrAttached_injective hΘ, Q.baseOrAttached_surjective hΘ⟩

/-- The category of models is complete (blueprint thm:model-limits, part (2)): for every globular
extension `E`, every functor from a small category to the category of models of `E` has a limit
cone. A restatement of `isComplete_modelCat` (`Models/Limits.lean`). -/
theorem modelCat_isComplete (E : GlobularExtension) : IsComplete (modelCat E) :=
  isComplete_modelCat E

/-- The category of models is cocomplete (blueprint thm:model-colimits): for every globular
extension `E`, every functor from a small category to the category of models of `E` has a colimit
cocone. A restatement of `isCocomplete_modelCat` (`Models/Colimits.lean`). -/
theorem modelCat_isCocomplete (E : GlobularExtension) : IsCocomplete (modelCat E) :=
  isCocomplete_modelCat E

/-- The category of models is locally finitely presentable (blueprint thm:models-lfp): for every
globular extension `E`, the category of models of `E` is cocomplete and there are a set `A` and a
family `(P_a)_{a ∈ A}` of finitely presentable models such that every model is the vertex of a
colimit cocone, in models, under a functor from the category of a directed set whose objects are
all among the `P_a`. A restatement of `isLocallyFinitelyPresentable_modelCat`
(`Models/PresentedColimit.lean`). -/
theorem modelCat_isLocallyFinitelyPresentable (E : GlobularExtension) :
    IsLocallyFinitelyPresentable (modelCat E) :=
  isLocallyFinitelyPresentable_modelCat E

end HomotopyHypothesis.Model
