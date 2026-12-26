import HomotopyHypothesis.RelativeCylinder.Functors
import HomotopyHypothesis.RelativeCylinder.BaseChangeFree
import HomotopyHypothesis.PresentedComplexes.Enlarge

/-!
# Relative cylinder functors along a retraction

This file formalizes the section "Relative cylinder functors along a retraction" of the blueprint
(`sec:coheratorcylinders-functors`). Let `σ : C → E'` and `ρ : E' → C` be morphisms of globular extensions with
`ρ ∘ σ = id_C`, let `O'` and `O` be composition operations on `E'` and on `C` with `ρ_♯O' = O`, and let `F` be a
relative cylinder functor on `(E', O')` for the chosen relative cylinders `J^{E'}_{T,S}`, with morphisms `Cyl(u)`. For
markings `S` of a table `T` and `S'` of a table `T'` and a morphism of models `w : D^{T'}_C → D^T_C` with
`S' = w^{-1}⟨⟨S⟩⟩`, the morphism along `ρ` at `w` is the unique morphism of models `Cyl^ρ(w) : J_{T',S'} → J_{T,S}`
between the chosen relative cylinders over `(C, O)` with

  `ρ^*(Cyl^ρ(w)) ∘ ζ̄^ρ_{S'} = ζ̄^ρ_S ∘ Cyl(σ_!w)`

(`RelCylFunctor.alongRetractionMap` and `RelCylFunctor.alongRetractionMap_spec`, blueprint
`def:functor-along-retraction`). It exists and is unique because the comparison `ζ̄^ρ_{S'}` exhibits `J_{T',S'}` as a
free model of `C` on `J^{E'}_{T',S'}` along `ρ` (`thm:relative-cylinder-free`). The morphisms `Cyl^ρ(w)` satisfy the
conditions of a relative cylinder functor (`thm:functor-along-retraction`), so they form the relative cylinder functor
along `ρ` on `(C, O)` (`RelCylFunctor.alongRetraction`, `def:relative-cylinder-functor-along`). The file
`CoheratorCylinders/Coherators.lean` applies this with `E'` the vertical extension of `C`, `σ` the inclusion of `C` into
it and `ρ` the retraction of the vertical extension for a global contraction.

The three conditions of `thm:functor-along-retraction` are the theorems `RelCylFunctor.alongRetractionMap_bot` and
`RelCylFunctor.alongRetractionMap_top` (condition (i)), `RelCylFunctor.alongRetractionMap_id` and
`RelCylFunctor.alongRetractionMap_comp` (condition (ii)), and `RelCylFunctor.alongRetractionMap_mid` (condition
(iii)); `CoheratorCylinders/Main.lean` restates the definition `RelCylFunctor.alongRetraction` as
`CoheratorCylinders.relCylFunctorAlong`. The formalization departs from the blueprint in one point: the markings and a
proof of each equation `S' = w^{-1}⟨⟨S⟩⟩` are arguments, as in `RelativeCylinder/Functors.lean`
(`rem:functor-along-retraction-markings`). The proof of the equation
over `E'` that `Cyl(σ_!w)` needs is `markingEq_repImage`. The congruence lemma `RelCylFunctor.map_congr` lets the
proofs replace `σ_!(id)`, `σ_!(w ∘ w')` and `σ_!⟨v⟩` by the identity, by `σ_!w ∘ σ_!w'` and by `⟨v⟩` over `E'`.
Two further lemmas carry steps that the blueprint proves inside the proof of `thm:functor-along-retraction`:
`repImage_repImage_of_retraction` is the equation `ρ_!(σ_!w) = w` of Step 1, and `repImage_globeMap_tableGen` is the
equation `σ_!⟨v⟩ = ⟨v⟩` of Step 4. Otherwise the proofs follow the steps of the blueprint proof.

The main declarations are `RelCylFunctor.alongRetractionMap`, `RelCylFunctor.alongRetractionMap_spec`, the five
condition theorems and `RelCylFunctor.alongRetraction`.

## Background

For a table `T`, `D^T_C` (`tableRep C T`, in `PresentedComplexes/Representables.lean`, blueprint
`def:table-representable`) is the representable model of `T` over `C`, and the generating cell of a `k`-cell `e` of
`[T]` is `(tableGen C T).app k e`. The restriction of models and of morphisms of models along `ρ` is `ρ^*`
(`restrictModel`, `restrictModelHom`, in `Restriction/Restrict.lean`, `def:restrict-model`). A morphism of models
`η : X → ρ^*Z` exhibits `Z` as a free model of `C` on `X` along `ρ` (`IsFreeModel ρ η`, in `Restriction/FreeModel.lean`,
`def:free-model`) if every morphism of models `f : X → ρ^*W` is `ρ^*u ∘ η` for exactly one morphism of models
`u : Z → W`; that `u` is `IsFreeModel.lift` (`def:free-model-lift`). For a morphism of globular extensions `τ`, the
comparison morphism `ζ^τ_T : D^T → τ^*D^T` (`repCompare τ T`, in `PresentedComplexes/BaseChange.lean`) exhibits the
representable over the target of `τ` as a free model on the representable over its source
(`thm:representable-comparison-free`). The image `τ_!u` of a morphism of models `u : D^{T'} → D^T` over the source
(`repImage τ u`, in `PresentedComplexes/RepImage.lean`, `def:representable-image`) is the unique morphism of models
over the target with `τ^*(τ_!u) ∘ ζ^τ_{T'} = ζ^τ_T ∘ u`.

Composition operations on a globular extension (`CompositionOps`, in `Coherator/CompositionOps.lean`,
`def:composition-operations`) are chosen cells computing whiskerings, reversals and identity cells; their image `τ_♯O`
along `τ` (`O.image τ`, in `AraCoherator/Images.lean`, `def:ops-image`) consists of the images under `τ` of the
operations of `O`.

A *marking* `S` of a table `T` (`Table.Marking`, `def:table-marking`) is a sub-presheaf `S.cells` of `[T]` that
misses some cell; its *marks* are the cells outside it (`S.IsMark v`). For `w : D^{T'} → D^T`, the sub-presheaf
`w^{-1}⟨⟨S⟩⟩` of `[T']` (`tablePreimage w (tableSubmodel _ T S.cells)`, `def:table-preimage` and
`def:table-generated-submodel`) consists of the cells whose generating cells `w` sends into the submodel `⟨⟨S⟩⟩` of
`D^T` generated by `S`. The point table `⟨k⟩` (`Table.point k`) has one globe, of dimension `k`, and `ι_k`
(`Table.pointDisk k`) is its main disk. For a `k`-cell `v` of `[T]`, the morphism of models `⟨v⟩ : D^{⟨k⟩} → D^T`
(`globeMap (tableRep _ T) ((tableGen _ T).app k v)`, `def:family-morphism`) sends the main disk to the generating cell
of `v`.

The chosen relative cylinder `J_{T,S}` of a marking `S` over a globular extension with composition operations `O`
(`relCyl O S`, in `RelativeCylinder/MarkingCylinderExists.lean`, `def:chosen-relative-cylinder`) has model
`(relCyl O S).cx.model` and datum `(β, θ, μ)`: the bottom and the top `β, θ : D^T → J_{T,S}` (`datum.bot`, `datum.top`)
and the middle cell `μ_v` (`datum.mid v hv`) at every mark `v`. The comparison `ζ̄^ρ_S : J^{E'}_{T,S} → ρ^*J_{T,S}`
(`relCylCompare O' ρ hO S`, in `RelativeCylinder/BaseChange.lean`, `def:relative-cylinder-comparison`) is the morphism
of models that carries `(β', θ', μ')` to the restriction along `ρ` of `(β, θ, μ)`:
`ζ̄^ρ_S ∘ β' = ρ^*β ∘ ζ^ρ_T`, `ζ̄^ρ_S ∘ θ' = ρ^*θ ∘ ζ^ρ_T` and `ζ̄^ρ_S(μ'_v) = μ_v` read in `ρ^*J_{T,S}`
(`relCylCompare_carries`). A relative cylinder functor (`RelCylFunctor`, in `RelativeCylinder/Functors.lean`,
`def:relative-cylinder-functor`) assigns to every `w : D^{T'} → D^T` with `S' = w^{-1}⟨⟨S⟩⟩` a morphism of models
`Cyl(w) : J_{T',S'} → J_{T,S}` (`F.map S S' w hw`) that commutes with the bottoms and the tops, preserves identities and
composites, and sends the middle cell at `ι_k` to `μ_v` at `⟨v⟩`. Throughout, `(modelCat _).comp f g` is `f ∘ g`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C E' : GlobularExtension}

/-- The image along a retraction of an image (Step 1 of the proof of `thm:functor-along-retraction`, without a node
of its own). Let `σ : C → E'` and `ρ : E' → C` be morphisms of globular extensions with `ρ ∘ σ = id_C`, `T` and `T'`
tables, and `w : D^{T'}_C → D^T_C` a morphism of models of `C`. Then `ρ_!(σ_!w) = w`. It follows from
`(ρ ∘ σ)_!w = ρ_!(σ_!w)` (`lem:representable-image` (c)) and `(id_C)_!w = w` (`lem:representable-image-id` (b)). -/
theorem repImage_repImage_of_retraction {σ : GlobularFunctor C E'} {ρ : GlobularFunctor E' C}
    (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C) {T T' : Table}
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T)) : repImage ρ (repImage σ w) = w := by
  have h : repImage (GlobularFunctor.comp ρ σ) w = repImage ρ (repImage σ w) := repImage_compFunctor σ ρ w
  rw [hρσ, repImage_idFunctor] at h
  exact h.symm

/-- The image of the morphism of models named by a cell (first part of Step 4 of the proof of
`thm:functor-along-retraction`, without a node of its own). Let `σ : C → E'` be a morphism of globular extensions,
`T` a table and `v` a `k`-cell of `[T]`. Then the image along `σ` of `⟨v⟩ : D^{⟨k⟩}_C → D^T_C` is
`⟨v⟩ : D^{⟨k⟩}_{E'} → D^T_{E'}`, where each `⟨v⟩` is the morphism of models named by the generating cell of `v` over
`C` and over `E'` respectively. -/
theorem repImage_globeMap_tableGen (σ : GlobularFunctor C E') (T : Table) {k : Nat} (v : T.Cells k) :
    repImage σ (globeMap (tableRep C T) ((tableGen C T).app k v))
      = globeMap (tableRep E' T) ((tableGen E' T).app k v) := by
  -- A morphism out of `D^{⟨k⟩}_{E'}` is determined by its value at the main disk (`lem:family-morphism-point` (b)),
  -- which is the generating cell of `ι_k` (`lem:table-cell-leg`).
  refine Eq.trans (eq_globeMap _) (congrArg (globeMap (tableRep E' T)) ?_)
  have h₁ : (tableGen E' (Table.point k)).app k (Table.pointDisk k)
      = tableDisk E' (Table.point k) ⟨0, Nat.zero_lt_succ 0⟩ :=
    tableGen_disk (Table.point k) ⟨0, Nat.zero_lt_succ 0⟩
  have h₂ : (tableGen C (Table.point k)).app k (Table.pointDisk k)
      = tableDisk C (Table.point k) ⟨0, Nat.zero_lt_succ 0⟩ :=
    tableGen_disk (Table.point k) ⟨0, Nat.zero_lt_succ 0⟩
  -- The image sends that cell to `ζ^σ_T` of the value of `⟨v⟩` over `C` (`lem:representable-image` (a)); the value
  -- is the generating cell of `v` (`lem:family-morphism-point` (a)), which `ζ^σ_T` sends to the generating cell of `v`
  -- over `E'` (`thm:representable-comparison-free` (a)), and reading back in `D^T_{E'}` returns it
  -- (`lem:cell-to-restrict-inv`).
  refine Eq.trans (congrArg ((repImage σ (globeMap (tableRep C T) ((tableGen C T).app k v))).app _) h₁.symm) ?_
  refine Eq.trans (repImage_tableGen σ _ (Table.pointDisk k)) ?_
  have h₃ : (globeMap (tableRep C T) ((tableGen C T).app k v)).app _
      ((tableGen C (Table.point k)).app k (Table.pointDisk k)) = (tableGen C T).app k v :=
    Eq.trans (congrArg ((globeMap (tableRep C T) ((tableGen C T).app k v)).app _) h₂) (globeMap_disk _ _)
  refine Eq.trans (congrArg (fun t => Presheaf.cellOfRestrict σ (tableRep E' T).val ((repCompare σ T).app _ t)) h₃) ?_
  refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ (tableRep E' T).val) (repCompare_tableGen σ T v)) ?_
  exact Presheaf.cellOfRestrict_cellToRestrict σ (tableRep E' T).val _

/-- Congruence for relative cylinder functors (`rem:functor-along-retraction-markings`). The morphisms `Cyl(w)` and
`Cyl(w')` of a relative cylinder functor at equal morphisms of models `w = w'` are equal, whatever proofs `hw` and
`hw'` of the equations `S' = w^{-1}⟨⟨S⟩⟩` and `S' = w'^{-1}⟨⟨S⟩⟩` they are given. It is used to replace an image
along `σ` by an equal morphism. -/
theorem RelCylFunctor.map_congr {E : GlobularExtension} {O : CompositionOps E}
    {R : (T : Table) → (S : T.Marking) → RelCylinder O S} (F : RelCylFunctor O R) {T T' : Table}
    (S : T.Marking) (S' : T'.Marking) {w w' : (modelCat E).Hom (tableRep E T') (tableRep E T)} (h : w = w')
    (hw : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel E T S.cells)).mem k e)
    (hw' : ∀ (k : Nat) (e : T'.Cells k),
      S'.cells.mem k e ↔ (tablePreimage w' (tableSubmodel E T S.cells)).mem k e) :
    F.map S S' w hw = F.map S S' w' hw' := by
  subst h
  rfl

variable {O' : CompositionOps E'}

/-- The equation between markings along `σ` (first claim of `def:functor-along-retraction`). Let `σ : C → E'` and
`ρ : E' → C` be morphisms of globular extensions with `ρ ∘ σ = id_C`, `S` a marking of a table `T`, `S'` a marking of
a table `T'`, and `w : D^{T'}_C → D^T_C` a morphism of models with `S' = w^{-1}⟨⟨S⟩⟩`, the submodel `⟨⟨S⟩⟩` taken in
`D^T_C`. Then `S' = (σ_!w)^{-1}⟨⟨S⟩⟩`, the submodel taken in `D^T_{E'}`. It follows from `lem:enlarge-section` (b).
The equality of sub-presheaves of `[T']` is stated cell by cell: the conclusion is its instance at a `k`-cell `e`.
-/
theorem markingEq_repImage {σ : GlobularFunctor C E'} {ρ : GlobularFunctor E' C}
    (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C) {T T' : Table} (S : T.Marking) (S' : T'.Marking)
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e)
    (k : Nat) (e : T'.Cells k) :
    S'.cells.mem k e ↔ (tablePreimage (repImage σ w) (tableSubmodel E' T S.cells)).mem k e :=
  Iff.trans (hw k e) (tablePreimage_repImage_of_retraction hρσ w S.cells k e).symm

/-- **The morphism along a retraction** (blueprint `def:functor-along-retraction`). Let `σ : C → E'` and
`ρ : E' → C` be morphisms of globular extensions with `ρ ∘ σ = id_C`, let `O'` and `O` be composition operations on
`E'` and on `C` with `ρ_♯O' = O`, and let `F` be a relative cylinder functor on `(E', O')` for the chosen relative
cylinders `J^{E'}_{T,S}`, with morphisms `Cyl(u)`. Let `S` be a marking of a table `T`, `S'` a marking of a table
`T'`, and `w : D^{T'}_C → D^T_C` a morphism of models of `C` with `S' = w^{-1}⟨⟨S⟩⟩`. The morphism along `ρ` at `w`
is the morphism of models of `C`

  `Cyl^ρ(w) : J_{T',S'} → J_{T,S}`

that factors `ζ̄^ρ_S ∘ Cyl(σ_!w) : J^{E'}_{T',S'} → ρ^*J_{T,S}` through the comparison `ζ̄^ρ_{S'}`, which exhibits
`J_{T',S'}` as a free model of `C` on `J^{E'}_{T',S'}` along `ρ` (`thm:relative-cylinder-free`). Its defining equation
is `RelCylFunctor.alongRetractionMap_spec`. -/
noncomputable def RelCylFunctor.alongRetractionMap (F : RelCylFunctor O' (fun _ S => relCyl O' S))
    (σ : GlobularFunctor C E') (ρ : GlobularFunctor E' C) (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C)
    (O : CompositionOps C) (hO : O'.image ρ = O) {T T' : Table} (S : T.Marking) (S' : T'.Marking)
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e) :
    (modelCat C).Hom (relCyl O S').cx.model (relCyl O S).cx.model :=
  (isFreeModel_relCylCompare O' ρ hO S').lift (relCyl O S).cx.model
    ((modelCat E').comp (relCylCompare O' ρ hO S) (F.map S S' (repImage σ w) (markingEq_repImage hρσ S S' w hw)))

/-- The defining equation of the morphism along a retraction (blueprint `def:functor-along-retraction`). Under the
hypotheses of `RelCylFunctor.alongRetractionMap`,

  `ρ^*(Cyl^ρ(w)) ∘ ζ̄^ρ_{S'} = ζ̄^ρ_S ∘ Cyl(σ_!w)`

as morphisms of models of `E'` from `J^{E'}_{T',S'}` to `ρ^*J_{T,S}`. It is `lem:free-model-lift` (1) for the free
model `ζ̄^ρ_{S'}`; by `lem:free-model-lift` (2), `Cyl^ρ(w)` is the only morphism with this property. -/
theorem RelCylFunctor.alongRetractionMap_spec (F : RelCylFunctor O' (fun _ S => relCyl O' S))
    (σ : GlobularFunctor C E') (ρ : GlobularFunctor E' C) (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C)
    (O : CompositionOps C) (hO : O'.image ρ = O) {T T' : Table} (S : T.Marking) (S' : T'.Marking)
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e) :
    (modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw)) (relCylCompare O' ρ hO S')
      = (modelCat E').comp (relCylCompare O' ρ hO S) (F.map S S' (repImage σ w) (markingEq_repImage hρσ S S' w hw)) :=
  (isFreeModel_relCylCompare O' ρ hO S').lift_unit _ _


section Fields

variable (F : RelCylFunctor O' (fun _ S => relCyl O' S)) (σ : GlobularFunctor C E') (ρ : GlobularFunctor E' C)
  (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C) (O : CompositionOps C) (hO : O'.image ρ = O)

/-- Condition (i) of `thm:functor-along-retraction` for the bottoms. Under the hypotheses of
`RelCylFunctor.alongRetractionMap`, `Cyl^ρ(w) ∘ β = β ∘ w`, where `β` is the bottom of `J_{T',S'}` on the left and of
`J_{T,S}` on the right. -/
theorem RelCylFunctor.alongRetractionMap_bot {T T' : Table} (S : T.Marking) (S' : T'.Marking)
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e) :
    (modelCat C).comp (F.alongRetractionMap σ ρ hρσ O hO S S' w hw) (relCyl O S').datum.bot
      = (modelCat C).comp (relCyl O S).datum.bot w := by
  -- Step 2 of the blueprint proof: compare both sides after restriction along `ρ` and composition with `ζ^ρ_{T'}`
  -- (`thm:representable-comparison-free` (b), `lem:free-model-lift` (3)).
  refine (isFreeModel_repCompare ρ T').hom_ext _ _ ?_
  have h₁ := (relCylCompare_carries O' ρ hO S').1
  have h₂ := F.alongRetractionMap_spec σ ρ hρσ O hO S S' w hw
  have h₃ := F.map_bot S S' (repImage σ w) (markingEq_repImage hρσ S S' w hw)
  have h₄ := (relCylCompare_carries O' ρ hO S).1
  -- Step 1: since `ρ_!(σ_!w) = w`, the defining equation of the image along `ρ` of `σ_!w` reads
  -- `ρ^*w ∘ ζ^ρ_{T'} = ζ^ρ_T ∘ σ_!w`.
  have h₅ : (modelCat E').comp (restrictModelHom ρ w) (repCompare ρ T')
      = (modelCat E').comp (repCompare ρ T) (repImage σ w) := by
    have h := repImage_spec ρ (repImage σ w)
    rw [repImage_repImage_of_retraction hρσ w] at h
    exact h
  -- The chain of equations of Step 2: the comparisons carry the bottoms, the defining equation of `Cyl^ρ(w)`, and
  -- condition (i) for `Cyl(σ_!w)`.
  show (modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw))
      ((modelCat E').comp (restrictModelHom ρ (relCyl O S').datum.bot) (repCompare ρ T'))
    = (modelCat E').comp (restrictModelHom ρ (relCyl O S).datum.bot)
      ((modelCat E').comp (restrictModelHom ρ w) (repCompare ρ T'))
  rw [h₅]
  refine Eq.trans (congrArg ((modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw)))
    h₁.symm) ?_
  refine Eq.trans (congrArg (fun t => (modelCat E').comp t (relCyl O' S').datum.bot) h₂) ?_
  refine Eq.trans (congrArg ((modelCat E').comp (relCylCompare O' ρ hO S)) h₃) ?_
  exact congrArg (fun t => (modelCat E').comp t (repImage σ w)) h₄

/-- Condition (i) of `thm:functor-along-retraction` for the tops. Under the hypotheses of
`RelCylFunctor.alongRetractionMap`, `Cyl^ρ(w) ∘ θ = θ ∘ w`, where `θ` is the top of `J_{T',S'}` on the left and of
`J_{T,S}` on the right. The proof is that of `RelCylFunctor.alongRetractionMap_bot` with the tops in place of the
bottoms. -/
theorem RelCylFunctor.alongRetractionMap_top {T T' : Table} (S : T.Marking) (S' : T'.Marking)
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e) :
    (modelCat C).comp (F.alongRetractionMap σ ρ hρσ O hO S S' w hw) (relCyl O S').datum.top
      = (modelCat C).comp (relCyl O S).datum.top w := by
  refine (isFreeModel_repCompare ρ T').hom_ext _ _ ?_
  have h₁ := (relCylCompare_carries O' ρ hO S').2.1
  have h₂ := F.alongRetractionMap_spec σ ρ hρσ O hO S S' w hw
  have h₃ := F.map_top S S' (repImage σ w) (markingEq_repImage hρσ S S' w hw)
  have h₄ := (relCylCompare_carries O' ρ hO S).2.1
  have h₅ : (modelCat E').comp (restrictModelHom ρ w) (repCompare ρ T')
      = (modelCat E').comp (repCompare ρ T) (repImage σ w) := by
    have h := repImage_spec ρ (repImage σ w)
    rw [repImage_repImage_of_retraction hρσ w] at h
    exact h
  show (modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw))
      ((modelCat E').comp (restrictModelHom ρ (relCyl O S').datum.top) (repCompare ρ T'))
    = (modelCat E').comp (restrictModelHom ρ (relCyl O S).datum.top)
      ((modelCat E').comp (restrictModelHom ρ w) (repCompare ρ T'))
  rw [h₅]
  refine Eq.trans (congrArg ((modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw)))
    h₁.symm) ?_
  refine Eq.trans (congrArg (fun t => (modelCat E').comp t (relCyl O' S').datum.top) h₂) ?_
  refine Eq.trans (congrArg ((modelCat E').comp (relCylCompare O' ρ hO S)) h₃) ?_
  exact congrArg (fun t => (modelCat E').comp t (repImage σ w)) h₄

/-- Condition (ii) of `thm:functor-along-retraction` for identities. Under the hypotheses of
`RelCylFunctor.alongRetractionMap` on `σ`, `ρ`, `O'`, `O` and `F`, let `S` be a marking of a table `T` with
`S = id^{-1}⟨⟨S⟩⟩` for the identity `id` of `D^T_C`. Then `Cyl^ρ(id)` is the identity of `J_{T,S}`. -/
theorem RelCylFunctor.alongRetractionMap_id {T : Table} (S : T.Marking)
    (hw : ∀ (k : Nat) (e : T.Cells k),
      S.cells.mem k e ↔ (tablePreimage ((modelCat C).id (tableRep C T)) (tableSubmodel C T S.cells)).mem k e) :
    F.alongRetractionMap σ ρ hρσ O hO S S ((modelCat C).id _) hw = (modelCat C).id _ := by
  -- Step 3 of the blueprint proof: compare after restriction along `ρ` and composition with `ζ̄^ρ_S`
  -- (`lem:free-model-lift` (3)); `σ_!(id) = id` (`lem:representable-image-id` (a)), so `Cyl(σ_!(id))` is the
  -- identity by condition (ii) for `F`.
  refine (isFreeModel_relCylCompare O' ρ hO S).hom_ext _ _ ?_
  refine Eq.trans (F.alongRetractionMap_spec σ ρ hρσ O hO S S _ hw) ?_
  have h₁ : F.map S S (repImage σ ((modelCat C).id (tableRep C T))) (markingEq_repImage hρσ S S _ hw)
      = F.map S S ((modelCat E').id (tableRep E' T)) (fun k e =>
          Eq.mpr (congrArg (fun t => S.cells.mem k e ↔ (tablePreimage t (tableSubmodel E' T S.cells)).mem k e)
            (repImage_id σ T).symm) (markingEq_repImage hρσ S S _ hw k e)) :=
    F.map_congr S S (repImage_id σ T) _ _
  rw [h₁, F.map_id]
  rfl

/-- Condition (ii) of `thm:functor-along-retraction` for composites. Under the hypotheses of
`RelCylFunctor.alongRetractionMap` on `σ`, `ρ`, `O'`, `O` and `F`, let `S`, `S'` and `S''` be markings of tables `T`,
`T'` and `T''`, and `w : D^{T'}_C → D^T_C` and `w' : D^{T''}_C → D^{T'}_C` morphisms of models with
`S' = w^{-1}⟨⟨S⟩⟩`, `S'' = w'^{-1}⟨⟨S'⟩⟩` and `S'' = (w ∘ w')^{-1}⟨⟨S⟩⟩`. Then
`Cyl^ρ(w ∘ w') = Cyl^ρ(w) ∘ Cyl^ρ(w')`. -/
theorem RelCylFunctor.alongRetractionMap_comp {T T' T'' : Table} (S : T.Marking) (S' : T'.Marking)
    (S'' : T''.Marking) (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (w' : (modelCat C).Hom (tableRep C T'') (tableRep C T'))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e)
    (hw' : ∀ (k : Nat) (e : T''.Cells k),
      S''.cells.mem k e ↔ (tablePreimage w' (tableSubmodel C T' S'.cells)).mem k e)
    (hw'' : ∀ (k : Nat) (e : T''.Cells k),
      S''.cells.mem k e ↔ (tablePreimage ((modelCat C).comp w w') (tableSubmodel C T S.cells)).mem k e) :
    F.alongRetractionMap σ ρ hρσ O hO S S'' ((modelCat C).comp w w') hw''
      = (modelCat C).comp (F.alongRetractionMap σ ρ hρσ O hO S S' w hw)
          (F.alongRetractionMap σ ρ hρσ O hO S' S'' w' hw') := by
  -- Step 3 of the blueprint proof: compare after restriction along `ρ` and composition with `ζ̄^ρ_{S''}`
  -- (`lem:free-model-lift` (3)); `σ_!(w ∘ w') = σ_!w ∘ σ_!w'` (`lem:representable-image` (b)) and condition (ii)
  -- for `F`, then the defining equations of `Cyl^ρ(w')` and of `Cyl^ρ(w)`.
  refine (isFreeModel_relCylCompare O' ρ hO S'').hom_ext _ _ ?_
  refine Eq.trans (F.alongRetractionMap_spec σ ρ hρσ O hO S S'' _ hw'') ?_
  have h₁ : F.map S S'' (repImage σ ((modelCat C).comp w w')) (markingEq_repImage hρσ S S'' _ hw'')
      = F.map S S'' ((modelCat E').comp (repImage σ w) (repImage σ w')) (fun k e =>
          Eq.mpr (congrArg (fun t => S''.cells.mem k e ↔ (tablePreimage t (tableSubmodel E' T S.cells)).mem k e)
            (repImage_comp σ w w').symm) (markingEq_repImage hρσ S S'' _ hw'' k e)) :=
    F.map_congr S S'' (repImage_comp σ w w') _ _
  rw [h₁, F.map_comp S S' S'' (repImage σ w) (repImage σ w') (markingEq_repImage hρσ S S' w hw)
    (markingEq_repImage hρσ S' S'' w' hw')]
  have h₂ := F.alongRetractionMap_spec σ ρ hρσ O hO S S' w hw
  have h₃ := F.alongRetractionMap_spec σ ρ hρσ O hO S' S'' w' hw'
  show _ = (modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw))
    ((modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S' S'' w' hw'))
      (relCylCompare O' ρ hO S''))
  rw [h₃]
  show _ = (modelCat E').comp ((modelCat E').comp (restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' w hw))
    (relCylCompare O' ρ hO S')) _
  rw [h₂]
  rfl

/-- Condition (iii) of `thm:functor-along-retraction`. Under the hypotheses of `RelCylFunctor.alongRetractionMap` on
`σ`, `ρ`, `O'`, `O` and `F`, let `S` be a marking of a table `T`, `v` a mark of `S` of dimension `k`, and `S'` a
marking of the point table `⟨k⟩` with `S' = ⟨v⟩^{-1}⟨⟨S⟩⟩`, where `⟨v⟩ : D^{⟨k⟩}_C → D^T_C`, such that `ι_k` is a mark
of `S'`. Then `Cyl^ρ(⟨v⟩)` sends the middle cell of `J_{⟨k⟩,S'}` at `ι_k` to the middle cell `μ_v` of `J_{T,S}`. -/
theorem RelCylFunctor.alongRetractionMap_mid {T : Table} (S : T.Marking) {k : Nat} (v : T.Cells k)
    (hv : S.IsMark v) (S' : (Table.point k).Marking)
    (hw : ∀ (i : Nat) (e : (Table.point k).Cells i), S'.cells.mem i e ↔
      (tablePreimage (globeMap (tableRep C T) ((tableGen C T).app k v)) (tableSubmodel C T S.cells)).mem i e)
    (hι : S'.IsMark (Table.pointDisk k)) :
    (F.alongRetractionMap σ ρ hρσ O hO S S' (globeMap (tableRep C T) ((tableGen C T).app k v)) hw).app _
        ((relCyl O S').datum.mid (Table.pointDisk k) hι)
      = (relCyl O S).datum.mid v hv := by
  -- Step 4 of the blueprint proof: compare both sides read in `ρ^*J_{T,S}` (`lem:cell-to-restrict-inv`). The left side
  -- read there is `ρ^*(Cyl^ρ(⟨v⟩))` at `ζ̄^ρ_{S'}(μ'_{ι_k})` (`lem:cell-to-restrict-map` (1) and the comparison
  -- carrying the middle cells), which the defining equation of `Cyl^ρ(⟨v⟩)` turns into `ζ̄^ρ_S(Cyl(σ_!⟨v⟩)(μ'_{ι_k}))`.
  refine Presheaf.cellToRestrict_injective ρ (relCyl O S).cx.model.val ?_
  refine Eq.trans (Presheaf.cellToRestrict_map ρ _ _).symm ?_
  have h₁ := (relCylCompare_carries O' ρ hO S').2.2 (Table.pointDisk k) hι
  refine Eq.trans (congrArg ((restrictModelHom ρ (F.alongRetractionMap σ ρ hρσ O hO S S' _ hw)).app _) h₁.symm) ?_
  refine Eq.trans (PresheafHom.congr_app (F.alongRetractionMap_spec σ ρ hρσ O hO S S' _ hw) _ _) ?_
  -- Since `σ_!⟨v⟩ = ⟨v⟩` over `E'` (`repImage_globeMap_tableGen`), condition (iii) for `F` gives
  -- `Cyl(σ_!⟨v⟩)(μ'_{ι_k}) = μ'_v`, and `ζ̄^ρ_S(μ'_v)` is `μ_v` read in `ρ^*J_{T,S}`.
  have h₂ : F.map S S' (repImage σ (globeMap (tableRep C T) ((tableGen C T).app k v)))
        (markingEq_repImage hρσ S S' _ hw)
      = F.map S S' (globeMap (tableRep E' T) ((tableGen E' T).app k v)) (fun i e =>
          Eq.mpr (congrArg (fun t => S'.cells.mem i e ↔ (tablePreimage t (tableSubmodel E' T S.cells)).mem i e)
            (repImage_globeMap_tableGen σ T v).symm) (markingEq_repImage hρσ S S' _ hw i e)) :=
    F.map_congr S S' (repImage_globeMap_tableGen σ T v) _ _
  have h₃ := F.map_mid S v hv S' (fun i e =>
          Eq.mpr (congrArg (fun t => S'.cells.mem i e ↔ (tablePreimage t (tableSubmodel E' T S.cells)).mem i e)
            (repImage_globeMap_tableGen σ T v).symm) (markingEq_repImage hρσ S S' _ hw i e)) hι
  show (relCylCompare O' ρ hO S).app _ ((F.map S S' _ _).app _ ((relCyl O' S').datum.mid (Table.pointDisk k) hι)) = _
  rw [h₂, h₃]
  exact (relCylCompare_carries O' ρ hO S).2.2 v hv

end Fields

/-- **The relative cylinder functor along a retraction** (blueprint `def:relative-cylinder-functor-along`). Let
`σ : C → E'` and `ρ : E' → C` be morphisms of globular extensions with `ρ ∘ σ = id_C`, let `O'` and `O` be composition
operations on `E'` and on `C` with `ρ_♯O' = O`, and let `F` be a relative cylinder functor on `(E', O')` for the chosen
relative cylinders `J^{E'}_{T,S}`. The relative cylinder functor along `ρ` is the relative cylinder functor on `(C, O)`
for the chosen relative cylinders `J_{T,S}` whose morphism at `w` is the morphism `Cyl^ρ(w)` of
`def:functor-along-retraction`. Its conditions (i), (ii) and (iii) are `thm:functor-along-retraction`:
`RelCylFunctor.alongRetractionMap_bot`, `RelCylFunctor.alongRetractionMap_top`, `RelCylFunctor.alongRetractionMap_id`,
`RelCylFunctor.alongRetractionMap_comp` and `RelCylFunctor.alongRetractionMap_mid`. -/
noncomputable def RelCylFunctor.alongRetraction (F : RelCylFunctor O' (fun _ S => relCyl O' S))
    (σ : GlobularFunctor C E') (ρ : GlobularFunctor E' C) (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C)
    (O : CompositionOps C) (hO : O'.image ρ = O) : RelCylFunctor O (fun _ S => relCyl O S) where
  map S S' w hw := F.alongRetractionMap σ ρ hρσ O hO S S' w hw
  map_bot S S' w hw := F.alongRetractionMap_bot σ ρ hρσ O hO S S' w hw
  map_top S S' w hw := F.alongRetractionMap_top σ ρ hρσ O hO S S' w hw
  map_id S hw := F.alongRetractionMap_id σ ρ hρσ O hO S hw
  map_comp S S' S'' w w' hw hw' hw'' := F.alongRetractionMap_comp σ ρ hρσ O hO S S' S'' w w' hw hw' hw''
  map_mid S _ v hv S' hw hι := F.alongRetractionMap_mid σ ρ hρσ O hO S v hv S' hw hι

/-- The morphisms of the relative cylinder functor along a retraction (blueprint `def:relative-cylinder-functor-along`).
Under the hypotheses of `RelCylFunctor.alongRetractionMap`, the morphism at `w` of the relative cylinder functor
`RelCylFunctor.alongRetraction` is `Cyl^ρ(w)`; the equation holds by definition. -/
theorem RelCylFunctor.alongRetraction_map (F : RelCylFunctor O' (fun _ S => relCyl O' S))
    (σ : GlobularFunctor C E') (ρ : GlobularFunctor E' C) (hρσ : GlobularFunctor.comp ρ σ = GlobularFunctor.id C)
    (O : CompositionOps C) (hO : O'.image ρ = O) {T T' : Table} (S : T.Marking) (S' : T'.Marking)
    (w : (modelCat C).Hom (tableRep C T') (tableRep C T))
    (hw : ∀ (k : Nat) (e : T'.Cells k), S'.cells.mem k e ↔ (tablePreimage w (tableSubmodel C T S.cells)).mem k e) :
    (F.alongRetraction σ ρ hρσ O hO).map S S' w hw = F.alongRetractionMap σ ρ hρσ O hO S S' w hw := rfl

end HomotopyHypothesis.Model
