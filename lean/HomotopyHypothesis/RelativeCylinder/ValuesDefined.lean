import HomotopyHypothesis.RelativeCylinder.ValuesPullback

/-!
# Compatibility at a generated cell, and when values are defined

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a consistent filler set on `E` for `O`, `B` a model of `E`, `(Z, A)`
a pair over `E` relative to `B` with base map `i : B → Z`, `Y` a model of `E` and `d` a cylinder
datum for `(Z, A)` in `Y`. This file proves the two results of the subsection "When values are
defined" of the section `sec:relcylinders-values`.

The first is `isCompatibleAtFaces_generated` (blueprint `lem:values-generated-compatible`): at a
generated cell `z = X[u]` outside `Z_A`, with `S = u^{-1} Z_A`, if `Φ` is defined at `(X, S)` and
`d` is compatible at every member `u(e)`, `e` a mark of `S`, and its faces, then `d` is compatible
at `z` and its faces. The proof does not compute the faces and the source of `d̂(z)`. Since `Φ` is
consistent, `x = Φ(X, S)` is a filler of `(X, S)` relative to `Φ` (`def:filler-relative`), and the
canonical cell of `J_S` at the output `φ_X` is `x` (`lem:canonical-cell-output` (c)). So the datum
`δ_{J_S}` of `J_S` is compatible at `φ_X` and its faces, and `lem:values-pullback` (b) carries this
compatibility to `u(φ_X) = z`. The results `lem:conjugate-natural`, `lem:conjugate-transport`,
`lem:conjugate-congr` and `thm:membership-preimage` enter only through `lem:values-pullback`. The
same step is the generated case of the induction in `lem:filler-set-defined-everywhere` (c)
(`Functors.lean`).

The second is the theorem `thm:values-defined`, for a datum `d` compatible relative to `Φ`, which
determines the cells at which the value `d̂(z)` of `d` relative to `Φ` is defined. Its condition is
named first: `Φ` is defined at the occurrences of `z` (`DefinedAtOccurrences`,
`def:defined-at-occurrences`) if `Φ` is defined at `(X, u^{-1} Z_A)` for every generated cell `X[u]`
that is a subterm of `z` and lies outside `Z_A`. Part (a) is `isSome_value_iff`: for a cell `z` of
`Z` outside `Z_A`, the value `d̂(z)` is defined if and only if `Φ` is defined at the occurrences of
`z`. Part (b) is `isCompatibleAtFaces_of_isSome`: if `d̂(z)` is defined, then `d` is
compatible at `z` and its faces. The generator written `X` in the blueprint is `W` in the Lean
statements.

The proof is the blueprint proof. Part (b) is proved before part (a), by its own induction on the
cells of `Z` over the base (`isCompatibleAtFaces_of_isSome_sigma`), whose generated case is
`isCompatibleAtFaces_generated`; part (a) is proved afterwards by a second such induction, which
applies part (b) at the members of a generated cell. At an old cell `i(b)`, which lies in `Z_A`,
there is no value. That no generated cell is a subterm of an attached cell is taken from
`cor:subterm-over` (b) rather than from `lem:subterm-basic` (b) and the normal form. A generated
cell `X[u]` outside `Z_A` has `u` not factoring through `i`
(`ComplexPair.not_factors_of_generated_not_mem`), which `lem:subterm-basic` (c) asks for.

The main declarations are `isCompatibleAtFaces_generated`, `DefinedAtOccurrences`, `isSome_value_iff`
and `isCompatibleAtFaces_of_isSome`. Two facts without a blueprint node of their own, used for every
pair, are also here: a datum is compatible at every cell of `Z_A` and its faces
(`isCompatibleAtFaces_of_mem`), and compatibility at a cell and its faces passes to its faces
(`isCompatibleAtFaces_cellFace`, `lem:iterated-face-face`). The three facts on optional values that the proofs use
(`exists_eq_some_of_isSome`, `isSome_of_eq_some`, `not_isSome_of_eq_none`) are in
`Prerequisites/Elementary.lean`.

## Background

A partial family of cells is a function with values in `Option`, the value `none` marking the
cells where it is undefined; for an optional cell `o`, `o.isSome` says that `o` is defined.

A *pair* `(Z, A)` relative to `B` (`ComplexPair E.ext B`, in `PresentedComplexes/Pairs.lean`,
`def:complex-pair`) is a complex `Z` (`P.cx`) over `E` relative to `B`, with base map `P.cx.base`,
and a closed set `A` (`P.sub`) of indices of its presentation; `P.Mem z` says that the cell `z` lies
in the subcomplex `Z_A`, which contains the old cells, and `P.cx.pres.cellOf a` is the attached cell
`z_a` with its dimension. A *cylinder datum* `d = (f₀, f₁, x)` for `(Z, A)` in `Y`
(`PairCylDatum P Y`, in `RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) consists of
morphisms of models `f₀, f₁ : Z → Y` and a component `x_a` for every index `a ∉ A`.

A *filler set* `Φ` (`FillerSet E O`, in `RelativeCylinder/FillerSets.lean`, `def:filler-set`)
assigns to a generator `X ∈ Gen_{T,n}` and a marking `S` of `T` an optional `(n+2)`-cell
`Φ.val X S` of the chosen relative cylinder `J_{T,S}`. It is *consistent* (`IsConsistent`, in
`RelativeCylinder/Fillers.lean`, `def:consistent-filler-set`) if each value `Φ(X, S)` is a filler
of `(X, S)` relative to `Φ`.

The *values* `value hΘ Φ d z` (`RelativeCylinder/Values.lean`, `def:pair-values`) form the partial
family `z ↦ d̂(z)` defined by recursion on the rank relative to the base: undefined on `Z_A`, equal
to `x_a` at an attached cell `z_a` with `a ∉ A`, and equal to `Cyl(u)(Φ(X, u^{-1} Z_A))` at a
generated cell `X[u]` outside `Z_A` when `Φ` is defined at `(X, u^{-1} Z_A)` and the values are
compatible with `d` at every member `u(e)`, `e` a mark. The datum `d` is *compatible at `z` and its
faces* (`IsCompatibleAtFaces`, same file, `def:pair-compatible` (1)) if the values are compatible
with `d` at `z` when `z` lies outside `Z_A`, and at every proper face of `z` outside `Z_A`; it is
*compatible* (`IsCompatible`, `def:pair-compatible` (2)) if it is compatible at `z_a` and its faces
for every index `a ∉ A`.

A cell `y` is a *subterm* of a cell `z` (`E.IsSubterm y z`, in `PresentedComplexes/Subterms.lean`,
`def:subterm`) if it is `z`, or a subterm of a member `f(e)` of a generated cell `X[f]` that is a
subterm of `z`; cells are written there together with their dimension, the generated cell
`X[u] = u(φ_X)` (`E.generated W u`, `def:generated-cell`) as `⟨n + 1, E.generated W u⟩`. For a
morphism of models `u : D^T → Z` with `X[u]` outside `Z_A`, `E.preimageMarking hΘ P W u hout`
(`RelativeCylinder/Values.lean`) is the marking `u^{-1} Z_A` of `T` (`def:table-preimage`): its
marks are the cells `e` of `[T]` such that `u(e)` lies outside `Z_A`. It is formed with the proof
`hout` that `X[u]` lies outside `Z_A`, which guarantees a mark (`rem:values-defined-encoding`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Compatibility at a generated cell** (blueprint `lem:values-generated-compatible`). Let `Θ`
be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on its
globular extension, `Φ` a consistent filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair
over `E` relative to `B`, `Y` a model of `E` and `d` a cylinder datum for `(Z, A)` in `Y`. Let `T` be
a table, `n ≥ 0`, `W ∈ Gen_{T,n}` and `u : D^T → Z` a morphism of models such that `W[u]` lies
outside `Z_A` (`hout`), and let `S = u^{-1} Z_A` be its marking. Suppose that `Φ` is defined at
`(W, S)` (`hΦW`) and that `d` is compatible relative to `Φ` at `u(e)` and its faces for every mark
`e` of `S` (`hc`). Then `d` is compatible relative to `Φ` at `W[u]` and its faces. -/
theorem isCompatibleAtFaces_generated (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext}
    (d : PairCylDatum P Y) {T : Table} {n : Nat} (W : E.Gen T n)
    (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model) (hout : ¬ P.Mem (E.generated W u))
    (hΦW : (Φ.val W (E.preimageMarking hΘ P W u hout)).isSome)
    (hc : ∀ {k : Nat} (e : T.Cells k), (E.preimageMarking hΘ P W u hout).IsMark e →
      IsCompatibleAtFaces hΘ Φ d (u.app _ ((tableGen E.ext T).app k e))) :
    IsCompatibleAtFaces hΘ Φ d (E.generated W u) := by
  refine Exists.elim (exists_eq_some_of_isSome hΦW) (fun x hx => ?_)
  -- Since `Φ` is consistent, `x = Φ(W, S)` is a filler of `(W, S)`, and the canonical cell of
  -- `J_S` at `φ_W` is `x` (`lem:canonical-cell-output` (c)). So the datum `δ_{J_S}` is compatible at
  -- `φ_W`, because `x` runs from `ξ_S(φ_W)` to `θ(φ_W)`, and at the proper faces of `φ_W` outside
  -- `⟨⟨S⟩⟩`, by clause (i) of `def:filler-relative`.
  have hfill := hΦ W (E.preimageMarking hΘ P W u hout) x hx
  have hcan := canonicalCell_output hΘ Φ W (E.preimageMarking hΘ P W u hout) x hx
  have hy : IsCompatibleAtFaces hΘ Φ (relCyl O (E.preimageMarking hΘ P W u hout)).pairDatum
      (E.output W) := by
    refine ⟨fun _ => ⟨x, hcan, ?_, ?_⟩, fun i hi ε hy => (hfill.1 i hi ε hy).1 hy⟩
    · exact Eq.trans (congrArg (fun t => (relCyl O _).cx.model.val.src (Option.getD t _)) hcan)
        hfill.2.1
    · exact Eq.trans (congrArg (fun t => (relCyl O _).cx.model.val.tgt (Option.getD t _)) hcan)
        hfill.2.2
  -- `lem:values-pullback` (b) at `φ_W` carries this compatibility to `u(φ_W) = W[u]`.
  exact isCompatibleAtFaces_app hΘ Φ d u _ (fun _ _ => Iff.rfl) hc (E.output W) hy

/-- Part (b) of `thm:values-defined` for a cell `z` given together with its dimension, the form on
which the induction on the cells over the base (`lem:relative-cell-induction`) runs; it is proved
before part (a), which uses it at the members of a generated cell. -/
theorem isCompatibleAtFaces_of_isSome_sigma (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext}
    (d : PairCylDatum P Y) (hd : IsCompatible hΘ Φ d) (z : Σ k : Nat, P.cx.model.val.Cell k)
    (h : (value hΘ Φ d z.2).isSome) : IsCompatibleAtFaces hΘ Φ d z.2 := by
  -- Induction on the cells over the base (`lem:relative-cell-induction`).
  revert h
  refine E.rel_cell_induction hΘ P.cx.pres
    (fun z => (value hΘ Φ d z.2).isSome → IsCompatibleAtFaces hΘ Φ d z.2)
    (fun _ b h => ?_) (fun a _ h => ?_) (fun T n W u _ hmem _ _ h => ?_) z
  · -- An old cell `i(b)` lies in `Z_A` and has no value (`lem:pair-values-unfold` (a)).
    exact absurd h (not_isSome_of_eq_none
      (value_of_mem hΘ Φ d (P.cx.pres.base_mem_submodelOn P.sub b)))
  · -- Step 1: an attached cell `z_a`. If `a ∈ A`, then `z_a` lies in `Z_A`
    -- (`lem:submodel-on-generators` (3)) and has no value (`lem:pair-values-unfold` (a)); so
    -- `a ∉ A`, and the compatibility of `d` at `z_a` and its faces is part of the hypothesis that
    -- `d` is compatible.
    by_cases ha : P.sub a
    · have hm : P.Mem (P.cx.pres.cellOf a).2 := P.cx.pres.cellOf_mem_submodelOn ha
      exact absurd h (not_isSome_of_eq_none (value_of_mem hΘ Φ d hm))
    · exact hd a ha
  · -- Step 2: a generated cell `W[u]`. It lies outside `Z_A`, since its value is defined; by
    -- `lem:pair-values-unfold` (c), with `S = u^{-1} Z_A`, the filler set is defined at `(W, S)`
    -- and the values are compatible with `d` at `u(e)` for every mark `e` of `S`. So the values
    -- at the members `u(e)`, `e` a mark of `S`, are defined, and by the induction hypothesis `d`
    -- is compatible at each `u(e)` and its faces; `lem:values-generated-compatible` concludes.
    have hout : ¬ P.Mem (E.generated W u) := fun hm =>
      not_isSome_of_eq_none (value_of_mem hΘ Φ d hm) h
    refine Exists.elim (exists_eq_some_of_isSome h) (fun v hv => ?_)
    refine Exists.elim ((value_generated hΘ Φ d W u hout v).mp hv) (fun x hx' => ?_)
    refine Exists.elim hx' (fun hx hrest => Exists.elim hrest (fun hV _ => ?_))
    exact isCompatibleAtFaces_generated hΘ Φ hΦ d W u hout (isSome_of_eq_some hx)
      (fun e he => hmem _ e (Exists.elim (hV e he) (fun w hw => isSome_of_eq_some hw.1)))

/-- A cylinder datum for a pair `(Z, A)` is compatible relative to `Φ` at every cell `z` of `Z_A`
and its faces: the condition is vacuous, since the faces of `z` lie in `Z_A` too. -/
theorem isCompatibleAtFaces_of_mem (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B}
    {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat} {z : P.cx.model.val.Cell k} (hz : P.Mem z) :
    IsCompatibleAtFaces hΘ Φ d z :=
  ⟨fun hn => absurd hz hn, fun j hj ε hy =>
    absurd ((P.cx.pres.submodelOn P.sub).restrict_mem (E.ext.incl.map (Globe.face j k hj ε)) hz) hy⟩

/-- If a cylinder datum for a pair is compatible relative to `Φ` at a cell `z` and its faces, it is
compatible at every proper face of `z` and its faces, since a face of a face of `z` is a face of `z`
(`lem:iterated-face-face`). -/
theorem isCompatibleAtFaces_cellFace (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B}
    {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat} {z : P.cx.model.val.Cell k}
    (h : IsCompatibleAtFaces hΘ Φ d z) {i : Nat} (hi : i < k) (ε : Globe.Face) :
    IsCompatibleAtFaces hΘ Φ d (cellFace _ hi ε z) := by
  refine ⟨fun hz => h.2 i hi ε hz, fun j hj ε' hy => ?_⟩
  have heq := cellFace_cellFace P.cx.model.val hj hi ε' ε z
  have hy' : ¬ P.Mem (cellFace P.cx.model.val (Nat.lt_trans hj hi) ε' z) :=
    fun hm => hy (Eq.mpr (congrArg P.Mem heq) hm)
  exact PairCylDatum.isCompatibleAt_of_eq O d _ heq hy hy' (h.2 _ _ ε' hy')

/-- **Filler sets defined at the occurrences of a cell** (blueprint `def:defined-at-occurrences`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a filler set on `E` for `O`, `(Z, A)` a pair over `E` relative to a
model `B` and `z` a cell of `Z`. The filler set `Φ` is defined at the occurrences of `z` if, for
every table `T`, every `n ≥ 0`, every generator `W ∈ Gen_{T,n}` and every morphism of models
`u : D^T → Z` such that `(W, u)` is an occurrence of `z` and `W[u]` lies outside `Z_A`, the filler
set `Φ` is defined at the marked generator `(W, u^{-1}Z_A)`. For a consistent filler set and a
compatible cylinder datum, this is the condition of `thm:values-defined` (a)
(`rem:defined-at-occurrences`). -/
def DefinedAtOccurrences (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    (P : ComplexPair E.ext B) {k : Nat} (z : P.cx.model.val.Cell k) : Prop :=
  ∀ {T : Table} {n : Nat} (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model)
    (_ : E.IsSubterm ⟨n + 1, E.generated W u⟩ ⟨k, z⟩) (hout : ¬ P.Mem (E.generated W u)),
    (Φ.val W (E.preimageMarking hΘ P W u hout)).isSome

/-- The unfolding equation of `DefinedAtOccurrences` (blueprint `def:defined-at-occurrences`,
`rem:defined-at-occurrences`). With `Θ`, `E`, `O`, `Φ`, `(Z, A)` and `z` as there, `Φ` is defined at
the occurrences of `z` if and only if the condition of the definition holds. It holds by definition
and is stated for rewriting. -/
theorem definedAtOccurrences_def (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    (P : ComplexPair E.ext B) {k : Nat} (z : P.cx.model.val.Cell k) :
    DefinedAtOccurrences hΘ Φ P z ↔
      ∀ {T : Table} {n : Nat} (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model)
        (_ : E.IsSubterm ⟨n + 1, E.generated W u⟩ ⟨k, z⟩) (hout : ¬ P.Mem (E.generated W u)),
        (Φ.val W (E.preimageMarking hΘ P W u hout)).isSome := Iff.rfl

/-- **When values are defined**, part (a) (blueprint `thm:values-defined` (a)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a consistent filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E`
relative to `B`, `Y` a model of `E` and `d` a cylinder datum for `(Z, A)` in `Y` that is compatible
relative to `Φ`. Let `z` be a `k`-cell of `Z` outside `Z_A`. Then the value `d̂(z)` relative to `Φ`
is defined if and only if `Φ` is defined at the occurrences of `z` (`def:defined-at-occurrences`):
for every table `T`, every `n ≥ 0`, every generator `W ∈ Gen_{T,n}` and every morphism of models
`u : D^T → Z` such that `W[u]` is a subterm of `z` and lies outside `Z_A`, the filler set `Φ` is
defined at `(W, u^{-1} Z_A)`. -/
theorem isSome_value_iff (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    (hd : IsCompatible hΘ Φ d)
    {k : Nat} (z : P.cx.model.val.Cell k) (hz : ¬ P.Mem z) :
    (value hΘ Φ d z).isSome ↔ DefinedAtOccurrences hΘ Φ P z := by
  -- The statement for every cell given with its dimension, by induction on the cells over the base
  -- (`lem:relative-cell-induction`); that the cell lies outside `Z_A` is part of the predicate.
  suffices hall : ∀ z' : Σ k : Nat, P.cx.model.val.Cell k, ¬ P.Mem z'.2 →
      ((value hΘ Φ d z'.2).isSome ↔
        ∀ {T : Table} {n : Nat} (W : E.Gen T n)
          (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model)
          (_ : E.IsSubterm ⟨n + 1, E.generated W u⟩ z') (hout : ¬ P.Mem (E.generated W u)),
          (Φ.val W (E.preimageMarking hΘ P W u hout)).isSome) from hall ⟨k, z⟩ hz
  refine E.rel_cell_induction hΘ P.cx.pres _ (fun _ b hz' => ?_) (fun a _ hz' => ?_)
    (fun T n W u hu hmem _ _ hz' => ?_)
  · -- An old cell `i(b)` lies in `Z_A`.
    exact absurd (P.cx.pres.base_mem_submodelOn P.sub b) hz'
  · -- Step 1: an attached cell `z_a` outside `Z_A`, so `a ∉ A`. Its value is the component `x_a`
    -- (`lem:pair-values-unfold` (b)), and no generated cell is a subterm of it
    -- (`cor:subterm-over` (b)); so both sides hold.
    have ha : ¬ P.sub a := fun ha => hz' (P.cx.pres.cellOf_mem_submodelOn ha)
    refine ⟨fun _ T' n' W' u' hsub _ => ?_, fun _ => isSome_of_eq_some (value_cellOf hΘ Φ d a ha)⟩
    exact False.elim (E.isOver_cellOf hΘ P.cx a (fun _ _ _ => False) T' n' W' u' hsub)
  · -- Step 2: a generated cell `W[u]` outside `Z_A`, with `u` not factoring through `i`; let
    -- `S = u^{-1} Z_A`.
    constructor
    · -- Step 3, "only if". By `lem:pair-values-unfold` (c), `Φ` is defined at `(W, S)` and the
      -- values are compatible with `d` at `u(e)` for every mark `e` of `S`. A generated subterm of
      -- `W[u]` is `W[u]` itself or a subterm of a member `u(e)` (`lem:subterm-basic` (c)).
      intro h T' n' W' u' hsub hout'
      refine Exists.elim (exists_eq_some_of_isSome h) (fun v hv => ?_)
      refine Exists.elim ((value_generated hΘ Φ d W u hz' v).mp hv) (fun x hx' => ?_)
      refine Exists.elim hx' (fun hx hrest => Exists.elim hrest (fun hV _ => ?_))
      cases (E.isSubterm_generated_iff hΘ P.cx W u hu _).1 hsub with
      | inl heq =>
        -- The subterm is `W[u]` itself: by the uniqueness of the normal form relative to the base
        -- (`thm:relative-normal-form` (a)), its generator is `W` and its morphism `u`.
        cases E.eq_of_generated_eq hΘ P.cx.pres W u hu W' u' heq
        exact isSome_of_eq_some hx
      | inr hm =>
        -- The subterm is a subterm of a member `u(e)`. If `u(e)` lay in `Z_A`, so would all its
        -- subterms (`thm:membership` (1) and transitivity of the subterm relation), against the
        -- hypothesis that the subterm lies outside `Z_A`. So `e` is a mark of `S`, the value at
        -- `u(e)` is defined, and the induction hypothesis at `u(e)` applies.
        refine Exists.elim hm (fun k' hk => Exists.elim hk (fun e he => ?_))
        by_cases hme : P.Mem (u.app _ ((tableGen E.ext T).app k' e))
        · have hin : P.Mem (E.generated W' u') :=
            (E.mem_iff_attachedSubterms hΘ P ⟨n' + 1, E.generated W' u'⟩).mpr (fun a ha =>
              (E.mem_iff_attachedSubterms hΘ P ⟨k', u.app _ ((tableGen E.ext T).app k' e)⟩).mp hme
                a (ha.trans he))
          exact absurd hin hout'
        · have hsome : (value hΘ Φ d (u.app _ ((tableGen E.ext T).app k' e))).isSome :=
            Exists.elim (hV e hme) (fun w hw => isSome_of_eq_some hw.1)
          exact (hmem k' e hme).mp hsome W' u' he hout'
    · -- Step 4, "if". The subterm `W[u]` of itself gives that `Φ` is defined at `(W, S)`. At a mark
      -- `e` of `S`, every generated subterm of `u(e)` is a subterm of `W[u]`, so by the induction
      -- hypothesis the value at `u(e)` is defined, and by part (b) it is compatible with `d` there.
      -- Then `lem:pair-values-unfold` (c) gives the value at `W[u]`.
      intro hocc
      have hΦW := hocc W u (PresentedExt.IsSubterm.refl _) hz'
      refine Exists.elim (exists_eq_some_of_isSome hΦW) (fun x hx => ?_)
      have hV : ∀ {k' : Nat} (e : T.Cells k') (he : (E.preimageMarking hΘ P W u hz').IsMark e),
          d.IsCompatibleAt O (value hΘ Φ d) (u.app _ ((tableGen E.ext T).app k' e)) he := by
        intro k' e he
        have hsome : (value hΘ Φ d (u.app _ ((tableGen E.ext T).app k' e))).isSome :=
          (hmem k' e he).mpr (fun W' u' hsub hout' => hocc W' u'
            (hsub.trans (PresentedExt.IsSubterm.member W u (PresentedExt.IsSubterm.refl _) e)) hout')
        exact (isCompatibleAtFaces_of_isSome_sigma hΘ Φ hΦ d hd
          ⟨k', u.app _ ((tableGen E.ext T).app k' e)⟩ hsome).1 he
      exact isSome_of_eq_some ((value_generated hΘ Φ d W u hz' _).mpr ⟨x, hx, @hV, rfl⟩)

/-- **When values are defined**, part (b) (blueprint `thm:values-defined` (b)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a consistent filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E`
relative to `B`, `Y` a model of `E` and `d` a cylinder datum for `(Z, A)` in `Y` that is compatible
relative to `Φ`. Let `z` be a `k`-cell of `Z`. If the value `d̂(z)` relative to `Φ` is defined, then `d` is compatible at
`z` and its faces relative to `Φ`. -/
theorem isCompatibleAtFaces_of_isSome (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext}
    (d : PairCylDatum P Y) (hd : IsCompatible hΘ Φ d) {k : Nat} (z : P.cx.model.val.Cell k)
    (h : (value hΘ Φ d z).isSome) : IsCompatibleAtFaces hΘ Φ d z := by
  exact isCompatibleAtFaces_of_isSome_sigma hΘ Φ hΦ d hd ⟨k, z⟩ h

end HomotopyHypothesis.Globular.FillerSet
