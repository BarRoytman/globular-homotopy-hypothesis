import HomotopyHypothesis.VerticalExtension.StepSound
import HomotopyHypothesis.VerticalExtension.FormalStructure
import HomotopyHypothesis.CoheratorFillers.FillerHypotheses

/-!
# What a filler reads

This file formalizes the subsection "What a filler reads" of the blueprint section `sec:verticalext-order`:
`lem:partial-ends-defined` (`definedAtFaces_partialEnds`), `def:filler-reads` (the reads of the three kinds
`IsFaceRead`, `IsConjugateRead`, `IsEnlargedRead`, and the reads `IsRead`), `def:defined-at-reads` (the property
`DefinedAtReads` with its unfolding equation `definedAtReads_def`), `lem:defined-at-reads` (its characterization by
kinds, `definedAtReads_iff`) and the three parts
(a), (b), (c) of `lem:filler-reads` (`Stage.facesCompatible_of_reads`, `Stage.next_verticalFiller_isSome`,
`Stage.next_fillers_isSome`). Throughout, `Θ` is a globular completion, `𝓐` a presented extension over `Θ` and `χ` an
admissible contraction of `𝓐`; the morphism of presented extensions `𝓐 → E` that the blueprint writes `υ` is the Lean
variable `ι`, and `𝒪^υ` (`extensionOps χ ι`) denotes the composition operations on `E` along it. For a marking `S` of
a table `T`, `J_S` (`relCyl O S` with `O = 𝒪^υ`) is the chosen relative cylinder of `S` over `(E, 𝒪^υ)`, and for a
generator `X ∈ Gen_{T,n}` the output `φ_X` is an `(n+1)`-cell of `D^T`.

The three parts of `lem:filler-reads` are used in `Totality.lean`, and `DefinedAtReads` in `ReadsLater.lean`. The
main result is `Stage.next_fillers_isSome`: in a sound stage, if the filler set is defined at the reads of a marked
generator `(X, S)` with `X` not a formal coherence, then the filler set of the next stage is defined at `(σX, S)`.

The proofs are the blueprint's. In the proof of part (c), the hypotheses of `prop:filler-through` are established in
the order (ii), (i), (iii), (iv), (v). For hypothesis (iii), `lem:persist-canonical` (b) asks for compatibility at
every proper face of `φ_X`; at the faces lying in `⟨⟨S⟩⟩` it holds because a cylinder datum is compatible at every
cell of the subcomplex and at its faces. Chapter 6 has a lemma with the same last component,
`AraCoherator.definedAtFaces_partialEnds` (`lem:coherator-filler-hypotheses` (b)); it concerns `𝓐` itself and assumes
a bound on keys, whereas the lemma of this file assumes that the filler set is defined at the marked formal
coherences.

## Background

Recall from chapter 4 that a filler set `Φ` on `E` for `𝒪^υ` (`FillerSet`) assigns to some marked generators `(X, S)`,
with `X ∈ Gen_{T,n}` and `S` a marking of `T`, an `(n+2)`-cell `Φ(X, S)` of `J_S`; it is defined at `(X, S)` when
`(Φ.val X S).isSome` holds. It is consistent (`FillerSet.IsConsistent`, `def:consistent-filler-set`) if every value
`Φ(X, S)` is a filler of `(X, S)` relative to `Φ`. The formal coherences of `E` (`AraCoherator.FormalGen ι`,
`def:formal-coherences-of-extension`) are the generators `υ X₀` with `X₀` a generator of `𝓐`.

Let `(Z, A)` be a pair of complexes over `E`, that is, a complex `Z` with a closed set `A` of indices and the
subcomplex `Z_A` on it. For a cell `z` of `Z`, the filler set `Φ` is defined at the occurrences of `z`
(`FillerSet.DefinedAtOccurrences`, in `RelativeCylinder/ValuesDefined.lean`, `def:defined-at-occurrences`) if it is
defined at `(W, u^{-1}Z_A)` for every occurrence `(W, u)` of `z` such that `W[u]` lies outside `Z_A`. It is defined
at the faces of `(Z, A)` (`FillerSet.DefinedAtFaces`, in `RelativeCylinder/PairCylinderStages.lean`,
`def:defined-at-faces`) if it is defined, in the same sense, at the occurrences of every proper face of every attached
cell `z_a` with `a ∉ A`. Two pairs occur here. The pair `(D^T, indices(S))` (`tableSubmodelPair E.ext T S.cells`) is the
representable complex of `T` with the indices of the generating cells of the cells of `S`; its subcomplex is the
generated submodel `⟨⟨S⟩⟩`. The pair of partial ends `(J_S, E^L_S)` (`RelCylinder.partialEndsPair`, in
`RelativeCylinder/PartialEnds.lean`, `def:partial-ends`) is `J_S` with the indices of the attached cells `β e`, for `e`
a cell of `[T]`, and `θ u`, for `u` a lowest mark of `S`; forming it uses that `E` is cellular
(`E.isCellular hΘ`, `lem:presented-cellular`). The canonical conjugate `ξ_S(φ_X)` (`FillerSet.canonicalConj`,
`def:canonical-cells` (2)) is the conjugate of `β(φ_X)` by the canonical cells of `J_S` relative to `Φ`.

A marking `S` has a higher mark (`Table.Marking.HasHigherMark`, `def:higher-mark`) if some mark of `S` has dimension
greater than the least dimension `ℓ(S)` of its marks; then the enlarged set `B_S` is a marking, the enlarged marking
(`Table.Marking.enlargedMarking`, `def:marking-enlarged-marking`). The datum of `J_S` is compatible at the faces of
`φ_X` relative to `Φ` (`VerticalExt.FacesCompatible`, in `Stage.lean`, `def:output-faces-compatible`) if, for every
`i ≤ n`, the datum `δ_{J_S}` is compatible relative to `Φ` at each of the cells `s_i(φ_X)` and `t_i(φ_X)` that lies
outside `⟨⟨S⟩⟩`, and at its faces.

A stage for vertical fillers (`VerticalExt.Stage`, in `Stage.lean`, `def:vertical-stage`) is a quadruple `(E, υ, Φ, V)`
with `V` a partial assignment of vertical fillers; its next stage `(E', υ', Φ', V')` (`Stage.next`,
`def:vertical-step-components`, `def:vertical-step`) is formed along the step `σ : E → E'` (`Stage.nextHom`), and `σ_!Φ`
(`Stage.readFillers`) is `Φ` read along `σ`. A stage is sound (`Stage.IsSound`, in `StepSound.lean`, `def:sound-stage`)
if `Φ` is consistent, `Φ` is defined at every marked formal coherence, and at every marked generator where `V` is
defined the datum of `J_S` is compatible at the faces of `φ_X` and the output of the vertical filler fills the vertical
pair.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

/-- **Filler sets at the faces of the partial ends** (blueprint `lem:partial-ends-defined`). Let `Θ` be a
globular completion, `𝓐` and `E` presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a
morphism of presented extensions (the argument `ι`) and `Φ` a filler set on `E` for `𝒪^υ`. Suppose that `Φ` is defined
at every marked formal coherence: for every table `T'`, every `n ≥ 0`, every generator `X₀ ∈ Gen^𝓐_{T',n}` and every
marking `S'` of `T'`, the filler set `Φ` is defined at `(υ X₀, S')` (the hypothesis `hF`). Then, for every table `T`
and every marking `S` of `T`, the filler set `Φ` is defined at the faces of the pair of partial ends `(J_S, E^L_S)`.

This is the condition of `thm:pair-cylinder-exists` for the pair of partial ends. The consistency of `Φ` is not
assumed. -/
theorem definedAtFaces_partialEnds (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Φ : FillerSet E (AraCoherator.extensionOps χ ι))
    (hF : ∀ {T : Table} {n : Nat} (X₀ : 𝓐.Gen T n) (S' : T.Marking),
      (Φ.val (ι.gen X₀) S').isSome) {T : Table} (S : T.Marking) :
    FillerSet.DefinedAtFaces hΘ Φ ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)) := by
  -- `J_S` has formal faces (`lem:formal-structure` (a)), so the generator of an occurrence of a proper face of an
  -- attached cell is a formal coherence `υ X₀`, where `Φ` is defined by the hypothesis.
  intro a _ i hi ε T' n W u hsub _
  obtain ⟨X₀, hX₀⟩ := VerticalExt.hasFormalFaces_relCyl hΘ χ ι S a i hi ε T' n W u hsub
  subst hX₀
  exact hF X₀ _

/-- **Reads of kind (i)** (blueprint `def:filler-reads` (i)). Let `Θ` be a globular completion, `E` a presented
extension over `Θ`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of `T`. A marked generator `(W, S')` of
`E`, with `W ∈ Gen_{T',n'}`, is read at `(X, S)` with kind (i) if there are `i ≤ n`, a label `ε` and an occurrence
`(W, f)` of the face of `φ_X` in dimension `i` with label `ε` (the cell `s_i(φ_X)` or `t_i(φ_X)`) such that `W[f]`
lies outside `⟨⟨S⟩⟩` and `S' = f^{-1}⟨⟨S⟩⟩`, the preimage read as a marking. In Lean `i ≤ n` is `i < n + 1`. -/
def IsFaceRead (hΘ : IsCompletion Θ) {E : PresentedExt Θ} {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
    {T' : Table} {n' : Nat} (W : E.Gen T' n') (S' : T'.Marking) : Prop :=
  ∃ (i : Nat) (hi : i < n + 1) (ε : Globe.Face) (f : (modelCat E.ext).Hom (tableRep E.ext T') (tableRep E.ext T))
    (_ : E.IsSubterm ⟨n' + 1, E.generated W f⟩ ⟨i, cellFace (tableRep E.ext T).val hi ε (E.output X)⟩)
    (hout : ¬ (tableSubmodelPair E.ext T S.cells).Mem (E.generated W f)),
    S' = E.preimageMarking hΘ (tableSubmodelPair E.ext T S.cells) W f hout

/-- **Reads of kind (ii)** (blueprint `def:filler-reads` (ii)). Let `Θ` be a globular completion, `𝓐` and `E`
presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a morphism of presented extensions
(the argument `ι`), `Φ` a filler set on `E` for `𝒪^υ`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of
`T`, and let `ξ = ξ_S(φ_X)` be the canonical conjugate relative to `Φ`. A marked generator `(W, S')` of `E` is read at
`(X, S)` with kind (ii) if there is an occurrence `(W, f)` of `ξ` such that `W[f]` lies outside the partial ends of
`J_S` and `S' = f^{-1}(J_S)_{E^L_S}`, the preimage read as a marking. -/
def IsConjugateRead (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} {n : Nat}
    (X : E.Gen T n) (S : T.Marking) {T' : Table} {n' : Nat} (W : E.Gen T' n') (S' : T'.Marking) : Prop :=
  ∃ (f : (modelCat E.ext).Hom (tableRep E.ext T') (relCyl (AraCoherator.extensionOps χ ι) S).cx.model)
    (_ : E.IsSubterm ⟨n' + 1, E.generated W f⟩ ⟨n + 1, FillerSet.canonicalConj hΘ Φ S (E.output X)⟩)
    (hout : ¬ ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem (E.generated W f)),
    S' = E.preimageMarking hΘ ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)) W f hout

/-- **Reads of kind (iii)** (blueprint `def:filler-reads` (iii)). Let `Θ` be a globular extension, `E` a
presented extension over `Θ`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of `T`. A marked generator
`(W, S')` of `E` is read at `(X, S)` with kind (iii) if `S` has a higher mark `h` and `(W, S') = (X, B_S)` for the
enlarged marking `B_S`. The equation is one of marked generators of arbitrary arity table and dimension. -/
def IsEnlargedRead {E : PresentedExt Θ} {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking) {T' : Table}
    {n' : Nat} (W : E.Gen T' n') (S' : T'.Marking) : Prop :=
  ∃ h : S.HasHigherMark,
    (⟨T', n', W, S'⟩ : Σ T' : Table, Σ n' : Nat, E.Gen T' n' × T'.Marking) = ⟨T, n, X, S.enlargedMarking h⟩

/-- **The marked generators read at a marked generator** (blueprint `def:filler-reads`). Let `Θ`, `𝓐`, `E`,
`χ`, `υ` (the argument `ι`), `Φ`, `T`, `n`, `X` and `S` be as in `IsConjugateRead`. A marked generator `(W, S')` of
`E` is read at `(X, S)` relative to `Φ` if it is read with kind (i), (ii) or (iii). -/
def IsRead (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
    {T' : Table} {n' : Nat} (W : E.Gen T' n') (S' : T'.Marking) : Prop :=
  IsFaceRead hΘ X S W S' ∨ IsConjugateRead hΘ χ ι Φ X S W S' ∨ IsEnlargedRead X S W S'

/-- **The filler set is defined at the reads of a marked generator** (blueprint `def:defined-at-reads`). With `Θ`,
`𝓐`, `E`, `χ`, `υ`, `Φ`, `X` and `S` as in `IsRead`, the filler set `Φ` is defined at the reads of `(X, S)` if it is
defined at every marked generator read at `(X, S)` relative to `Φ`. The three conditions of the blueprint that are
equivalent to it are `definedAtReads_iff` (`lem:defined-at-reads`). -/
def DefinedAtReads (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} {n : Nat}
    (X : E.Gen T n) (S : T.Marking) : Prop :=
  ∀ {T' : Table} {n' : Nat} (W : E.Gen T' n') (S' : T'.Marking), IsRead hΘ χ ι Φ X S W S' → (Φ.val W S').isSome

/-- The unfolding equation of `DefinedAtReads` (blueprint `def:defined-at-reads`), stated for rewriting. -/
theorem definedAtReads_def (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Φ : FillerSet E (AraCoherator.extensionOps χ ι))
    {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking) :
    DefinedAtReads hΘ χ ι Φ X S ↔
      ∀ {T' : Table} {n' : Nat} (W : E.Gen T' n') (S' : T'.Marking), IsRead hΘ χ ι Φ X S W S' →
        (Φ.val W S').isSome := Iff.rfl

/-- **Defined at the reads, kind by kind** (blueprint `lem:defined-at-reads`). With `Θ`, `𝓐`,
`E`, `χ`, `υ`, `Φ`, `T`, `n`, `X` and `S` as in `IsRead`, the filler set `Φ` is defined at the reads of `(X, S)` if
and only if the following three conditions hold.

(a) For every `i ≤ n`, the filler set `Φ` is defined at the occurrences of `s_i(φ_X)` and at the occurrences of
`t_i(φ_X)` relative to the pair `(D^T, indices(S))`.

(b) The filler set `Φ` is defined at the occurrences of `ξ = ξ_S(φ_X)` relative to the pair of partial ends
`(J_S, E^L_S)`.

(c) If `S` has a higher mark, then `Φ` is defined at `(X, B_S)` for the enlarged marking `B_S`.

It is `def:defined-at-occurrences` read for the reads of each kind. In Lean the enlarged marking is formed from a proof
that `S` has a higher mark, so condition (c) quantifies over such proofs. -/
theorem definedAtReads_iff (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Φ : FillerSet E (AraCoherator.extensionOps χ ι))
    {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking) :
    DefinedAtReads hΘ χ ι Φ X S ↔
      ((∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
        FillerSet.DefinedAtOccurrences hΘ Φ (tableSubmodelPair E.ext T S.cells) (cellFace _ hi ε (E.output X))) ∧
      FillerSet.DefinedAtOccurrences hΘ Φ
        ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
        (FillerSet.canonicalConj hΘ Φ S (E.output X)) ∧
      ∀ h : S.HasHigherMark, (Φ.val X (S.enlargedMarking h)).isSome) := by
  constructor
  · intro h
    refine ⟨fun i hi ε {_} {_} W f hsub hout => h W _ (Or.inl ⟨i, hi, ε, f, hsub, hout, rfl⟩),
      fun {_} {_} W f hsub hout => h W _ (Or.inr (Or.inl ⟨f, hsub, hout, rfl⟩)),
      fun hS => h X _ (Or.inr (Or.inr ⟨hS, rfl⟩))⟩
  · intro h T' n' W S' hr
    cases hr with
    | inl hr =>
      obtain ⟨i, hi, ε, f, hsub, hout, hS'⟩ := hr
      subst hS'
      exact h.1 i hi ε W f hsub hout
    | inr hr =>
      cases hr with
      | inl hr =>
        obtain ⟨f, hsub, hout, hS'⟩ := hr
        subst hS'
        exact h.2.1 W f hsub hout
      | inr hr =>
        obtain ⟨hS, he⟩ := hr
        cases he
        exact h.2.2 hS

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  {χ : AdmissibleContraction 𝓐.ext}

namespace Stage

/-- **What the next stage gains from the reads**, part (a) (blueprint `lem:filler-reads` (a)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ`, `χ` an admissible contraction of `𝓐`, `E` a presented
extension over `Θ`, `υ : 𝓐 → E` a morphism of presented extensions (the argument `ι`), `Φ` a consistent filler set on
`E` for `𝒪^υ`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of `T`. Suppose that `Φ` is defined at the
reads of `(X, S)` of kind (i): for every `i ≤ n`, the filler set `Φ` is defined at the occurrences of `s_i(φ_X)` and
of `t_i(φ_X)` relative to the pair `(D^T, indices(S))`. Then the datum of `J_S` is compatible at the faces of `φ_X`
relative to `Φ`. -/
theorem facesCompatible_of_reads (hΘ : IsCompletion Θ) {E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (Φ : FillerSet E (AraCoherator.extensionOps χ ι))
    (hΦ : FillerSet.IsConsistent hΘ Φ) {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (h : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      FillerSet.DefinedAtOccurrences hΘ Φ (tableSubmodelPair E.ext T S.cells) (cellFace _ hi ε (E.output X))) :
    FacesCompatible hΘ χ ι Φ X S := by
  -- `thm:values-defined` (b) reduces compatibility at a face outside `⟨⟨S⟩⟩` to the value of `δ_{J_S}` there being
  -- defined, and `thm:values-defined` (a) reduces that to the reads of kind (i).
  intro i hi ε hout
  refine FillerSet.isCompatibleAtFaces_of_isSome hΘ Φ hΦ _ (FillerSet.isCompatible_pairDatum hΘ Φ S) _ ?_
  refine (FillerSet.isSome_value_iff hΘ Φ hΦ _ (FillerSet.isCompatible_pairDatum hΘ Φ S) _ hout).mpr ?_
  intro T' n' W u hsub hout'
  exact h i hi ε W u hsub hout'

/-- **What the next stage gains from the reads**, part (b) (blueprint `lem:filler-reads` (b)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐` and `(E, υ, Φ, V)` a stage for vertical fillers over `(𝓐, χ)` (the argument `st`), with
next stage `(E', υ', Φ', V')` and step `σ : E → E'`. Let `T` be a table, `n ≥ 0`, `X ∈ Gen_{T,n}` a generator that is
not a formal coherence and `S` a marking of `T`. If the datum of `J_S` is compatible at the faces of `φ_X` relative to
`Φ`, then `V'` is defined at `(σX, S)`.

The stage need not be sound. The generator `σX` is `st.nextHom.gen X`. -/
theorem next_verticalFiller_isSome (st : Stage χ) {T : Table} {n : Nat} (X : st.ext.Gen T n)
    (hX : ¬ AraCoherator.FormalGen st.fromCoherator T n X) (S : T.Marking)
    (h : FacesCompatible hΘ χ st.fromCoherator st.fillers X S) :
    ((st.next hΘ hA).verticalFiller ((st.nextHom hΘ hA).gen X) S).isSome := by
  -- Case split on whether `V` is defined at `(X, S)`; in both cases `lem:vertical-step-vertical` (a) gives the value.
  cases hv : st.verticalFiller X S with
  | some V =>
    -- `V'(σX, S) = σ(V(X, S))`.
    exact CategoryTheory.isSome_of_eq_some
      ((next_verticalFiller_gen hΘ hA st X S ((st.nextHom hΘ hA).gen V)).2 (Or.inl ⟨V, hv, rfl⟩))
  | none =>
    -- `(X, S)` is due for a vertical filler, and `V'(σX, S)` is the new generator `V_new(X, S)`.
    exact CategoryTheory.isSome_of_eq_some
      ((next_verticalFiller_gen hΘ hA st X S (st.newVertical hΘ hA ⟨T, n, X, S, ⟨hX, hv, h⟩⟩)).2 (Or.inr ⟨⟨hX, hv, h⟩,
          rfl⟩))

/-- **What the next stage gains from the reads**, part (c) (blueprint `lem:filler-reads` (c)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐` and `(E, υ, Φ, V)` a sound stage for vertical fillers over `(𝓐, χ)` (the arguments `st`
and `hs`), with next stage `(E', υ', Φ', V')` and step `σ : E → E'`. Let `T` be a table, `n ≥ 0`, `X ∈ Gen_{T,n}` a
generator that is not a formal coherence and `S` a marking of `T`. If `Φ` is defined at the reads of `(X, S)`, then
`Φ'` is defined at `(σX, S)`. -/
theorem next_fillers_isSome (st : Stage χ) (hs : st.IsSound hΘ hA) {T : Table} {n : Nat} (X : st.ext.Gen T n)
    (hX : ¬ AraCoherator.FormalGen st.fromCoherator T n X) (S : T.Marking)
    (h : DefinedAtReads hΘ χ st.fromCoherator st.fillers X S) :
    ((st.next hΘ hA).fillers.val ((st.nextHom hΘ hA).gen X) S).isSome := by
  replace h := (definedAtReads_iff hΘ χ st.fromCoherator st.fillers X S).1 h
  cases hr : (st.readFillers hΘ hA).val ((st.nextHom hΘ hA).gen X) S with
  | some x =>
    -- First case: `σ_!Φ` is defined at `(σX, S)`, and `σ_!Φ ≤ Φ'` (`lem:vertical-step` (b)).
    exact CategoryTheory.isSome_of_eq_some (readFillers_le hΘ hA st _ S x hr)
  | none =>
    -- Second case: by `lem:vertical-step` (b) it suffices that the filler through `φ_{V'(σX, S)}` is a filler of
    -- `(σX, S)` relative to `σ_!Φ`. This follows from `prop:filler-through` over `E'` along `υ'`.
    obtain ⟨h₁, h₂, h₃⟩ := h
    -- Parts (a) and (b): the datum of `J_S` is compatible at the faces of `φ_X` relative to `Φ`, so `V'(σX, S)` is
    -- defined. Hypothesis (ii) of `prop:filler-through`: the compatibility carries over to the faces of `φ_{σX}`
    -- relative to `σ_!Φ` (`lem:output-faces-compatible` (b)).
    have hc : FacesCompatible hΘ χ st.fromCoherator st.fillers X S :=
      facesCompatible_of_reads hΘ st.fromCoherator st.fillers hs.consistent X S h₁
    have hcr : FacesCompatible hΘ χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) ((st.nextHom hΘ hA).gen X) S :=
      FacesCompatible.compare (st.nextHom hΘ hA).toHom (readFillers_extends hΘ hA st) hc
    obtain ⟨V', hV'⟩ := CategoryTheory.exists_eq_some_of_isSome (next_verticalFiller_isSome hΘ hA st X hX S hc)
    -- Hypothesis (i): `σ_!Φ` is consistent (`lem:persist-fillers` (b)) and defined at every marked formal
    -- coherence of `E'` (soundness (ii) read along `σ`), so `lem:partial-ends-defined` over `E'` applies.
    have hΦ : FillerSet.IsConsistent hΘ (st.readFillers hΘ hA) :=
      FillerSet.isConsistent_read hΘ (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) hs.consistent
    have hF : ∀ {T₀ : Table} {n₀ : Nat} (X₀ : 𝓐.Gen T₀ n₀) (S' : T₀.Marking),
        ((st.readFillers hΘ hA).val ((st.nextFrom hΘ hA).gen X₀) S').isSome := by
      intro T₀ n₀ X₀ S'
      obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome (hs.formal X₀ S')
      exact CategoryTheory.isSome_of_eq_some (readFillers_extends hΘ hA st (st.fromCoherator.gen X₀) S' x hx)
    have hdef := definedAtFaces_partialEnds hΘ χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) hF S
    -- Hypothesis (iii): the canonical conjugate of `φ_{σX}` relative to `σ_!Φ` is the image of `ξ_S(φ_X)`
    -- (`lem:persist-canonical` (b), which asks for compatibility at every proper face of `φ_X`; at the faces in
    -- `⟨⟨S⟩⟩` it holds by membership). The comparison is a matching of the pairs of partial ends, and
    -- `lem:matching-occurrences` (b) carries the reads of kind (ii) along it.
    have hcAll : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face), FillerSet.IsCompatibleAtFaces hΘ st.fillers
        (relCyl (AraCoherator.extensionOps χ st.fromCoherator) S).pairDatum
        (cellFace _ hi ε (st.ext.output X)) := fun i hi ε =>
      Classical.byCases (fun hm => FillerSet.isCompatibleAtFaces_of_mem hΘ st.fillers _ hm) (fun hm => hc i hi ε hm)
    have hconj := FillerSet.canonicalConj_compare hΘ (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA
        st) (readFillers_extends hΘ hA st) S
      (st.ext.output X) hcAll
    have hout : (st.nextExt hΘ hA).output ((st.nextHom hΘ hA).gen X) = repCompareCell (st.nextHom hΘ
        hA).map T (st.ext.output X) :=
      (st.nextHom hΘ hA).toHom.output_gen X
    have hocc : FillerSet.DefinedAtOccurrences hΘ (st.readFillers hΘ hA)
        ((relCyl (AraCoherator.extensionOps χ (st.nextFrom hΘ hA)) S).partialEndsPair ((st.nextExt hΘ hA).isCellular
            hΘ))
        (FillerSet.canonicalConj hΘ (st.readFillers hΘ hA) S ((st.nextExt hΘ hA).output ((st.nextHom hΘ hA).gen
            X))) := by
      rw [hout, ← hconj]
      exact definedAtOccurrences_of_matching hΘ (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) (readFillers_extends
          hΘ hA st)
        (Model.RelCylinder.partialEndsMatching hΘ (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) S)
        (FillerSet.canonicalConj hΘ st.fillers S (st.ext.output X)) h₂
    -- Hypothesis (iv): the read of kind (iii), carried along `σ` since `σ_!Φ` extends `Φ`.
    have hB : ∀ h : S.HasHigherMark, ((st.readFillers hΘ hA).val ((st.nextHom hΘ hA).gen X) (S.enlargedMarking
        h)).isSome := by
      intro hh
      obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome (h₃ hh)
      exact CategoryTheory.isSome_of_eq_some (readFillers_extends hΘ hA st X _ x hx)
    -- Hypothesis (v): the next stage is sound (`prop:vertical-step-sound`), so the output of `V'(σX, S)` fills the
    -- vertical pair relative to `Φ'`, which is the vertical pair relative to `σ_!Φ` (`lem:vertical-pair-mono`).
    have hfill := (IsSound.next_vertical hΘ hA hs ((st.nextHom hΘ hA).gen X) S V' hV').2
    have hmono := FillerSet.verticalPair_mono hΘ hA χ (st.nextFrom hΘ hA) (readFillers_le hΘ hA st) ((st.nextHom hΘ
        hA).gen X) S hcr
    have hw : FillerSet.FillsVerticalPair hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) ((st.nextHom hΘ hA).gen
        X) S
        ((st.nextExt hΘ hA).output V') :=
      ⟨Eq.trans hfill.1 (congrArg Prod.fst hmono), Eq.trans hfill.2 (congrArg Prod.snd hmono)⟩
    -- `prop:filler-through`: the filler through the output of `V'(σX, S)` is a filler relative to `σ_!Φ`, hence it
    -- is the value of `Φ'` at `(σX, S)`.
    have hfiller := FillerSet.isFiller_fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) hΦ ((st.nextHom
        hΘ hA).gen X) S hdef hcr
      (fun _ => hocc) hB ((st.nextExt hΘ hA).output V') hw
    exact CategoryTheory.isSome_of_eq_some ((next_fillers_eq_some hΘ hA st ((st.nextHom hΘ hA).gen X) S _).2
      (Or.inr ⟨hr, V', hV', hfiller, rfl⟩))

end Stage

end VerticalExt

end HomotopyHypothesis.Globular
