import HomotopyHypothesis.VerticalExtension.StepProperties
import HomotopyHypothesis.RelativeCylinder.PartialEndsMatching
import HomotopyHypothesis.RelativeCylinder.PartialEndsCells
import HomotopyHypothesis.RelativeCylinder.PersistenceFillers
import HomotopyHypothesis.VerticalTable.VerticalCompare
import HomotopyHypothesis.RelativeCylinder.ValuesMono

/-!
# Sound stages for vertical fillers

This file formalizes the subsection on sound stages of the blueprint section `sec:verticalext-step`.
Throughout, `Θ` is a globular completion, `𝓐` a presented extension over `Θ` and `χ` an admissible contraction of `𝓐`;
the morphism of presented extensions `𝓐 → E` that the blueprint writes `υ` is the Lean variable `ι`, and `𝒪^ι` denotes
the composition operations on `E` along it.

The definition is `Stage.IsSound` (`def:sound-stage`). The main result is `Stage.IsSound.next`
(`prop:vertical-step-sound`): the next stage of a sound stage is sound. Its proof uses
`FacesCompatible.mono` and `FacesCompatible.compare` (`lem:output-faces-compatible` (a) and (b)) and
`FillerSet.verticalPair_mono` (`lem:vertical-pair-mono`), which carry the compatibility at the faces
of an output and the vertical pair from one filler set to a larger one and along a morphism of
presented extensions.

The proof of `prop:vertical-step-sound` is the blueprint's, with its three conditions proved
separately as `Stage.IsSound.next_consistent`, `Stage.IsSound.next_formal` and
`Stage.IsSound.next_vertical`. The proof of `FacesCompatible.compare` repeats the argument for
condition (i) in the proof of `FillerSet.IsFiller.compare` (`lem:persist-fillers` (a)).

## Background

A stage for vertical fillers (`VerticalExt.Stage`, in `Stage.lean`, blueprint `def:vertical-stage`) is a quadruple
`(E, ι, Φ, V)` of a presented extension `E` over `Θ`, a morphism of presented extensions `ι : 𝓐 → E`, a filler set `Φ`
on `E` for `𝒪^ι`, and an assignment `V` that sends some marked generators `(X, S)`, with `X ∈ Gen_{T,n}`, to a
generator `V(X, S)` of arity table `U_S` (the vertical table of `S`) and dimension `n + 1`. Its next stage
`(E', ι', Φ', V')` (`Stage.next`, `def:vertical-step-components`, `def:vertical-step`) is formed along the cellular
morphism `σ : E → E'` (`Stage.nextHom`) that adjoins a filler of the vertical pair of each marked generator due for a
vertical filler. Here
`ι' = σ ∘ ι` (`Stage.nextFrom`), `σ_!Φ` (`Stage.readFillers`) is `Φ` read along `σ`, and `σ_!Φ ≤ Φ'` by
`lem:vertical-step` (b) (`Stage.readFillers_le`).

For filler sets on `E`, `Φ ≤ Φ'` (`FillerSet.Le`) means that `Φ'` is defined, with the same value,
wherever `Φ` is defined. A filler set `Φ` is consistent (`FillerSet.IsConsistent`,
`def:consistent-filler-set`) if every value `Φ(X, S)` is a filler of `(X, S)` relative to `Φ`. A
filler set `Φ'` on `E'` extends `Φ` along a morphism `σ : E → E'` with map of generators `γ`
(`FillerSet.Extends`, `def:filler-set-read` (2)) if `Φ'(γ(X), S) = ζ̄^σ_S(Φ(X, S))` wherever `Φ` is
defined.

The datum of `J_S` is compatible at the faces of `φ_X` relative to `Φ` (`VerticalExt.FacesCompatible`,
in `Stage.lean`, `def:output-faces-compatible`) if, for every `i ≤ n`, the datum `δ_{J_S}` is
compatible relative to `Φ` at each of the cells `s_i(φ_X)` and `t_i(φ_X)` that lies outside
`⟨⟨S⟩⟩`, and at its faces. The vertical pair of `(X, S)` relative to `Φ` (`FillerSet.verticalPair`,
in `VerticalTable/VerticalPair.lean`, `def:vertical-pair`) is the pair of `(n+1)`-cells
`(Γ(ξ_S(φ_X)), Γ(θ(φ_X)))` of `D^{U_S}`, where `ξ_S(φ_X)` is the canonical conjugate relative to
`Φ`, `θ` is the top of the datum of `J_S` and `Γ : J_S → D^{U_S}` is the unfolding map. An
`(n+2)`-cell `w` of `D^{U_S}` fills the vertical pair (`FillerSet.FillsVerticalPair`) if its source
and target are the two cells of the pair.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The vertical pair does not change when the filler set grows** (blueprint `lem:vertical-pair-mono`). Let
`Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `E` a
presented extension over `Θ`, `χ` an admissible contraction of `𝓐`, `ι : 𝓐 → E` a morphism of presented
extensions, `Φ ≤ Φ'` filler sets on `E` for `𝒪^ι`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of `T`. If
the datum of `J_S` is compatible at the faces of `φ_X` relative to `Φ`, then the vertical pair of `(X, S)` relative to
`Φ'` is the vertical pair of `(X, S)` relative to `Φ`. -/
theorem FillerSet.verticalPair_mono (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    {Φ Φ' : FillerSet E (AraCoherator.extensionOps χ ι)} (hle : Φ.Le Φ') {T : Table} {n : Nat}
    (X : E.Gen T n) (S : T.Marking) (hc : VerticalExt.FacesCompatible hΘ χ ι Φ X S) :
    FillerSet.verticalPair hΘ hA χ ι Φ' X S = FillerSet.verticalPair hΘ hA χ ι Φ X S := by
  -- The canonical conjugates relative to `Φ` and to `Φ'` agree (`lem:conjugate-congr`): at a proper
  -- face of `φ_X` outside `⟨⟨S⟩⟩` the value relative to `Φ` is defined by the hypothesis, and the
  -- value relative to `Φ'` equals it (`lem:values-mono` (a)).
  have hconj : FillerSet.canonicalConj hΘ Φ S (E.output X) = FillerSet.canonicalConj hΘ Φ' S (E.output X) := by
    show FillerSet.conjByValues hΘ Φ (relCyl _ S).pairDatum (Nat.le_refl (n + 1)) (E.output X) _ (n + 1)
        (Nat.le_refl (n + 1))
      = FillerSet.conjByValues hΘ Φ' (relCyl _ S).pairDatum (Nat.le_refl (n + 1)) (E.output X) _ (n + 1)
        (Nat.le_refl (n + 1))
    refine conjugateUpTo_congr (O := AraCoherator.extensionOps χ ι) (W := globCells (tableRep E.ext T).val)
      (A := globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
        (tableSubmodelPair E.ext T S.cells).sub)) _ (Nat.le_refl (n + 1)) (E.output X) _
      (fun k hk ε hv => ?_) _ _
    refine Exists.elim ((hc k hk ε hv).1 hv) (fun v hval => ?_)
    have h' := FillerSet.value_mono hΘ hle (relCyl _ S).pairDatum hval.1
    exact Eq.trans (congrArg (fun t => Option.getD t _) hval.1)
      (congrArg (fun t => Option.getD t _) h').symm
  -- The second cell of the vertical pair does not involve the filler set.
  show ((VerticalTable.unfold hΘ hA χ ι S).app _ (FillerSet.canonicalConj hΘ Φ' S (E.output X)), _) =
    ((VerticalTable.unfold hΘ hA χ ι S).app _ (FillerSet.canonicalConj hΘ Φ S (E.output X)), _)
  rw [hconj]

namespace VerticalExt

/-- **Compatibility at the faces of an output grows with the filler set** (blueprint
`lem:output-faces-compatible` (a)). Let `Θ` be a globular completion, `𝓐` and `E` presented extensions over `Θ`, `χ`
an admissible contraction of `𝓐`, `ι : 𝓐 → E` a morphism of presented extensions, `Φ ≤ Φ'` filler sets on `E` for
`𝒪^ι`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of `T`. If the datum of `J_S` is compatible at the
faces of `φ_X` relative to `Φ`, then it is compatible at the faces of `φ_X` relative to `Φ'`. The proof applies
`lem:values-mono` (b) at each face. -/
theorem FacesCompatible.mono {hΘ : IsCompletion Θ} {𝓐 E : PresentedExt Θ} {χ : AdmissibleContraction 𝓐.ext}
    {ι : PresentedExt.Hom 𝓐 E}
    {Φ Φ' : FillerSet E (AraCoherator.extensionOps χ ι)} (hle : Φ.Le Φ') {T : Table} {n : Nat}
    {X : E.Gen T n} {S : T.Marking} (h : FacesCompatible hΘ χ ι Φ X S) : FacesCompatible hΘ χ ι Φ' X S :=
  fun i hi ε hn => FillerSet.isCompatibleAtFaces_mono hΘ hle _ (h i hi ε hn)

/-- **Compatibility at the faces of an output persists along a morphism** (blueprint
`lem:output-faces-compatible` (b)). Let `Θ` be a globular completion, `𝓐`, `E` and `E'` presented extensions over `Θ`,
`χ` an admissible contraction of `𝓐`, `ι : 𝓐 → E` and `σ : E → E'` morphisms of presented extensions, `Φ` a filler set
on `E` for `𝒪^ι`, and `Φ'` a filler set on `E'` for `𝒪^{σ∘ι}` that extends `Φ` along `σ`. Let `T` be a table, `n ≥ 0`,
`X ∈ Gen_{T,n}` and `S` a marking of `T`. If the datum of `J^E_S` is compatible at the faces of `φ_X` relative to `Φ`,
then the datum of `J^{E'}_S` is compatible at the faces of `φ_{σX}` relative to `Φ'`. Here `σX` is `σ.gen X`, and
`Extends` is stated for the equation `𝒪^{σ∘ι} = σ_♯𝒪^ι` of `extensionOps_comp`. -/
theorem FacesCompatible.compare {hΘ : IsCompletion Θ} {𝓐 E E' : PresentedExt Θ} {χ : AdmissibleContraction 𝓐.ext}
    {ι : PresentedExt.Hom 𝓐 E} (σ : PresentedExt.Hom E E')
    {Φ : FillerSet E (AraCoherator.extensionOps χ ι)}
    {Φ' : FillerSet E' (AraCoherator.extensionOps χ (PresentedExt.Hom.comp σ ι))}
    (hext : FillerSet.Extends σ (AraCoherator.extensionOps_comp χ ι σ).symm Φ Φ') {T : Table} {n : Nat}
    {X : E.Gen T n} {S : T.Marking} (h : FacesCompatible hΘ χ ι Φ X S) :
    FacesCompatible hΘ χ (PresentedExt.Hom.comp σ ι) Φ' (σ.gen X) S := by
  have hout : E'.output (σ.gen X) = repCompareCell σ.map T (E.output X) := σ.output_gen X
  intro i hi ε hnot
  rw [hout] at hnot ⊢
  -- A face of `φ_{σX} = σ(φ_X)` outside `⟨⟨S⟩⟩` is `σ(y)` for the face `y` of `φ_X` with the same
  -- dimension and label (`lem:repcell-image-faces` (a)), and `y` lies outside `⟨⟨S⟩⟩` by the matching
  -- of the representable pairs (`lem:matching-subcomplexes`); then `lem:persist-canonical` (c) applies.
  have hface := repCompareCell_cellFace σ.map T hi ε (E.output X)
  rw [← hface] at hnot
  have hnot' : ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) :=
    fun hm => hnot ((FillerSet.mem_iff_of_matching hΘ σ (FillerSet.tableSubmodelMatching σ T S.cells) _).mp hm)
  exact Eq.mp (congrArg (fun t => FillerSet.IsCompatibleAtFaces hΘ Φ'
      (relCyl (AraCoherator.extensionOps χ (PresentedExt.Hom.comp σ ι)) S).pairDatum t) hface)
    (FillerSet.isCompatibleAtFaces_compare hΘ σ _ hext S _ (h i hi ε hnot'))

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  {χ : AdmissibleContraction 𝓐.ext}

namespace Stage

/-- **Sound stages** (blueprint `def:sound-stage`). Let `Θ` be a globular completion, `𝓐` a presented extension
over `Θ` whose generators have the dimension property and `χ` an admissible contraction of `𝓐`. A stage for vertical
fillers `(E, ι, Φ, V)` over `(𝓐, χ)` is sound if (i) the filler set `Φ` is consistent; (ii) for every table `T`, every
`n ≥ 0`, every generator `X₀ ∈ Gen^𝓐_{T,n}` and every marking `S` of `T`, the filler set `Φ` is defined at the marked
formal coherence `(ι X₀, S)`; and (iii) for every marked generator `(X, S)` of `E` at which `V` is defined, the datum
of `J_S` is compatible at the faces of `φ_X` relative to `Φ`, and the output of the vertical filler `V(X, S)` fills
the vertical pair of `(X, S)` relative to `Φ`. -/
structure IsSound (st : Stage χ) : Prop where
  /-- Condition (i): the filler set `Φ` is consistent. -/
  consistent : FillerSet.IsConsistent hΘ st.fillers
  /-- Condition (ii): `Φ` is defined at every marked formal coherence `(ι X₀, S)`; the generator
  `ι X₀` is `st.fromCoherator.gen X₀`. -/
  formal : ∀ {T : Table} {n : Nat} (X₀ : 𝓐.Gen T n) (S : T.Marking),
    (st.fillers.val (st.fromCoherator.gen X₀) S).isSome
  /-- Condition (iii): at every marked generator `(X, S)` with `V(X, S) = V`, the datum of `J_S` is
  compatible at the faces of `φ_X` relative to `Φ`, and the output `φ_V` fills the vertical pair of
  `(X, S)` relative to `Φ`. -/
  vertical : ∀ {T : Table} {n : Nat} (X : st.ext.Gen T n) (S : T.Marking)
    (V : st.ext.Gen S.verticalTable (n + 1)), st.verticalFiller X S = some V →
      FacesCompatible hΘ χ st.fromCoherator st.fillers X S ∧
        FillerSet.FillsVerticalPair hΘ hA χ st.fromCoherator st.fillers X S (st.ext.output V)

/-- The filler set `σ_!Φ` read along the step `σ : E → E'` extends `Φ` along `σ`: the case of the
step of `lem:filler-set-read-extends`, stated once for use in the proofs below. -/
theorem readFillers_extends (st : Stage χ) :
    FillerSet.Extends (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) st.fillers (st.readFillers hΘ hA) :=
  st.fillers.read_extends (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st)

/-- Condition (i) of `prop:vertical-step-sound`: the filler set `Φ'` of the next stage of a sound
stage is consistent. The reading `σ_!Φ` is consistent (`lem:persist-fillers` (b)); a value of `Φ'`
where `σ_!Φ` is undefined is a filler relative to `σ_!Φ` (`lem:vertical-step` (b)), hence relative
to `Φ'` (`cor:filler-mono` (a)); and `cor:filler-mono` (b) concludes. -/
theorem IsSound.next_consistent {st : Stage χ} (h : st.IsSound hΘ hA) : FillerSet.IsConsistent hΘ (st.next hΘ
    hA).fillers := by
  refine FillerSet.isConsistent_of_le hΘ (readFillers_le hΘ hA st)
    (FillerSet.isConsistent_read hΘ (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) h.consistent) ?_
  intro T n X' S x hx hnone
  cases (next_fillers_eq_some hΘ hA st X' S x).1 hx with
  | inl hr =>
    rw [hnone] at hr
    exact absurd hr.symm (Option.some_ne_none x)
  | inr hr =>
    obtain ⟨_, V, _, hf, hxe⟩ := hr
    rw [hxe]
    exact FillerSet.IsFiller.mono hΘ (readFillers_le hΘ hA st) hf

/-- Condition (ii) of `prop:vertical-step-sound`: the filler set `Φ'` of the next stage of a sound
stage is defined at every marked formal coherence `(σ(ι X₀), S)`, because `σ_!Φ` is defined there
and `σ_!Φ ≤ Φ'`. -/
theorem IsSound.next_formal {st : Stage χ} (h : st.IsSound hΘ hA) {T : Table} {n : Nat}
    (X₀ : 𝓐.Gen T n) (S : T.Marking) :
    ((st.next hΘ hA).fillers.val ((st.next hΘ hA).fromCoherator.gen X₀) S).isSome := by
  obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome (h.formal X₀ S)
  have hr := readFillers_extends hΘ hA st (st.fromCoherator.gen X₀) S x hx
  exact CategoryTheory.isSome_of_eq_some (readFillers_le hΘ hA st _ S _ hr)

/-- Condition (iii) of `prop:vertical-step-sound`: for every marked generator `(X', S)` of the next
stage of a sound stage with `V'(X', S) = V'`, the datum of `J_S` is compatible at the faces of
`φ_{X'}` relative to `Φ'`, and the output of `V'` fills the vertical pair of `(X', S)` relative to
`Φ'`. -/
theorem IsSound.next_vertical {st : Stage χ} (h : st.IsSound hΘ hA) {T : Table} {n : Nat} (X' : (st.next hΘ hA).ext.Gen
    T n)
    (S : T.Marking) (V' : (st.next hΘ hA).ext.Gen S.verticalTable (n + 1)) (hV : (st.next hΘ hA).verticalFiller X' S =
        some V') :
    FacesCompatible hΘ χ (st.next hΘ hA).fromCoherator (st.next hΘ hA).fillers X' S ∧
      FillerSet.FillsVerticalPair hΘ hA χ (st.next hΘ hA).fromCoherator (st.next hΘ hA).fillers X' S ((st.next hΘ
          hA).ext.output V') := by
  -- A new generator of `E'` carries no vertical filler (`lem:vertical-step-vertical` (b)), so `X' = σX`.
  cases X' with
  | new i => exact absurd hV.symm (Option.some_ne_none V')
  | old X =>
    -- First, by the two cases of `lem:vertical-step-vertical` (a): the datum is compatible at the
    -- faces of `φ_X` relative to `Φ` (condition (iii) of soundness, or condition (iii) of being due),
    -- and the source and target of the output of `V'` are the images under `σ` of the two cells of
    -- the vertical pair of `(X, S)` relative to `Φ`.
    have key : FacesCompatible hΘ χ st.fromCoherator st.fillers X S ∧
        (tableRep (st.nextExt hΘ hA).ext S.verticalTable).val.src ((st.nextExt hΘ hA).output V')
          = repCompareCell (st.nextHom hΘ hA).map _ (FillerSet.verticalPair hΘ hA χ st.fromCoherator st.fillers X S).1 ∧
        (tableRep (st.nextExt hΘ hA).ext S.verticalTable).val.tgt ((st.nextExt hΘ hA).output V')
          = repCompareCell (st.nextHom hΘ hA).map _ (FillerSet.verticalPair hΘ hA χ st.fromCoherator st.fillers X
              S).2 := by
      cases (next_verticalFiller_gen hΘ hA st X S V').1 hV with
      | inl ha =>
        obtain ⟨V, hV₀, hVV⟩ := ha
        subst hVV
        obtain ⟨hc, hfill⟩ := h.vertical X S V hV₀
        have hout : (st.nextExt hΘ hA).output ((st.nextHom hΘ hA).gen V) = repCompareCell (st.nextHom hΘ
            hA).map _ (st.ext.output V) :=
          (st.nextHom hΘ hA).output_gen V
        refine ⟨hc, ?_, ?_⟩
        · rw [hout, ← repCompareCell_src, hfill.1]
        · rw [hout, ← repCompareCell_tgt, hfill.2]
      | inr hb =>
        obtain ⟨hd, hVV⟩ := hb
        subst hVV
        exact ⟨hd.2.2, src_output_new hΘ hA st ⟨T, n, X, S, hd⟩, tgt_output_new hΘ hA st ⟨T, n, X, S, hd⟩⟩
    obtain ⟨hc, hsrc, htgt⟩ := key
    -- Then both facts move from `Φ` to `σ_!Φ` along the step (`lem:output-faces-compatible` (b),
    -- `lem:vertical-compare`) and from `σ_!Φ` to `Φ' ≥ σ_!Φ` (`lem:output-faces-compatible` (a),
    -- `lem:vertical-pair-mono`).
    have hcr : FacesCompatible hΘ χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) ((st.nextHom hΘ hA).gen X) S :=
      FacesCompatible.compare (st.nextHom hΘ hA).toHom (readFillers_extends hΘ hA st) hc
    have hcmp := FillerSet.verticalPair_compare hΘ hA χ st.fromCoherator (st.nextHom hΘ
        hA).toHom st.fillers (st.readFillers hΘ hA)
      (readFillers_extends hΘ hA st) X S hc
    have hmono := FillerSet.verticalPair_mono hΘ hA χ (st.nextFrom hΘ hA) (readFillers_le hΘ hA st) ((st.nextHom hΘ
        hA).gen X) S hcr
    refine ⟨FacesCompatible.mono (readFillers_le hΘ hA st) hcr, ?_, ?_⟩
    · exact Eq.trans hsrc (Eq.trans hcmp.1 (congrArg Prod.fst hmono).symm)
    · exact Eq.trans htgt (Eq.trans hcmp.2 (congrArg Prod.snd hmono).symm)

/-- **The next stage of a sound stage is sound** (blueprint `prop:vertical-step-sound`). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐` and `(E, ι, Φ, V)` a sound stage for vertical fillers over `(𝓐, χ)`. Then its next stage
`(E', ι', Φ', V')` is sound. -/
theorem IsSound.next {st : Stage χ} (h : st.IsSound hΘ hA) : (st.next hΘ hA).IsSound hΘ hA where
  consistent := h.next_consistent
  formal := h.next_formal
  vertical := h.next_vertical

end Stage

end VerticalExt

end HomotopyHypothesis.Globular
