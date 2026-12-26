import HomotopyHypothesis.JSigma.AttachmentDatum
import HomotopyHypothesis.RelativeCylinder.Functors
import HomotopyHypothesis.SourceAttachments.Complexes
import HomotopyHypothesis.WeakEquivalences.Chains

/-!
# Attachments along sources and relative J_σ-cell complexes are weak equivalences

This file formalizes the section "Attachments along sources are weak equivalences"
(`sec:jsigma-weq`) of the blueprint chapter "Relative J_σ-cell complexes are weak equivalences"
(`ch:jsigma`). Over a presented extension `E` on a globular completion, with composition operations `O` that have left-inverse cells
and a consistent filler set `Φ` defined at every marked generator, every morphism of models that
attaches cells along source data is a weak equivalence (`AttachesAlongSources.isWeakEquivalence`,
`thm:source-attachment-weq`), and so is every relative J_σ-cell complex
(`IsSourceComplex.isWeakEquivalence`, `thm:source-complex-weq-presented`). Both are restated in
`Main.lean`, whose restatements the blueprint tags.

The formalization follows the blueprint. The proof of the first theorem checks one half of the
lifting criterion and obtains the other by reversal (`lem:weq-one-side` (1)). The lemma
`cellFace_mem_range_of_bdryOf_eq` (every proper face of a cell whose boundary is the image of a
boundary datum under `i` lies in `im i`) is Step 4 of that proof and has no blueprint node of its
own.

## Background

`IsWeakEquivalence f` (`WeakEquivalences/Definition.lean`, `def:weak-equivalence`) is the lifting
criterion: for every `n`, every boundary datum `β` of `X` of dimension `n` and every `n`-cell `b`
of `Y` with `∂b = f(β)`, there are an `n`-cell `a` of `X` with `∂a = β` and `(n+1)`-cells of `Y`
from `b` to `f(a)` and from `f(a)` to `b`. `FillerSet.IsConsistent hΘ Φ`
(`RelativeCylinder/Fillers.lean`, `def:consistent-filler-set`) says that `Φ` is consistent. The
value `Φ.val W S` of a filler set at a generator `W : E.Gen T n` and a marking `S : T.Marking` of its
table is an optional cell, and `Φ.IsTotal` (`RelativeCylinder/FillerSets.lean`,
`def:filler-set-defined-everywhere`) says that `Φ` is defined at every marked generator.
`IsSourceComplex f` (`SourceAttachments/Complexes.lean`, `def:source-complex`) says that `f` has a
presentation as a relative J_σ-cell complex: a chain `P.chain` starting at the source of `f` whose
steps `P.chain.step n` attach cells along source data (`P.attach n`), and a colimit cocone
`P.cocone` with leg `f` at `0` (`P.leg_zero`). `SubPresheaf.range i` is the image `im i`
(`def:sub-presheaf-preimage` (2)). Source data, attachments along them, the pair `(Q(i; i₀), ∅)`
of an attachment, its cylinder datum, the values of a cylinder datum and data compatible at their
attached cells are recalled in `AttachmentDatum.lean`. `FillerSet.IsCompatibleAtFaces hΘ Φ d z`
(`RelativeCylinder/Values.lean`, `def:pair-compatible` (1)) says that the values of `d` are
compatible with `d` at the cell `z` and at its proper faces, where these lie outside the
subcomplex.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section General

variable {E : GlobularExtension}

/-- Let `i : X → Y` be a morphism of models of `E`, `b` an `n`-cell of `Y` and `β` a boundary datum
of `X` of dimension `n` with `∂b = i(β)`. Then every face `ε_{j,n}^* b` with `j < n` lies in `im i`:
the source and the target of `b` lie in `im i`, and the faces below `n - 1` are faces of the
source (`lem:iterated-face-face` (1)). No blueprint node of its own. -/
theorem cellFace_mem_range_of_bdryOf_eq {X Y : Mod E} (i : (modelCat E).Hom X Y) :
    ∀ (n : Nat) (b : Y.val.Cell n) (β : X.val.Bdry n),
      Y.val.bdryOf n b = Presheaf.Bdry.map i n β →
      ∀ (j : Nat) (hj : j < n) (ε : Globe.Face), (SubPresheaf.range i).mem _ (cellFace Y.val hj ε b)
  | 0, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, b, β, hb, j, hj, ε => by
    have hst := Presheaf.exists_src_tgt_of_bdryOf_eq i (m + 1) b β hb m b rfl
    have hsrc : (SubPresheaf.range i).mem _ (Y.val.src b) :=
      Exists.elim hst.1 (fun s hs => ⟨s, hs⟩)
    have htgt : (SubPresheaf.range i).mem _ (Y.val.tgt b) :=
      Exists.elim hst.2 (fun t ht => ⟨t, ht⟩)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hjm => exact cellFace_mem_of_src_mem (SubPresheaf.range i) b hsrc hjm ε
    | inr hjm =>
      subst hjm
      cases ε with
      | sigma => exact hsrc
      | tau => exact htgt

end General

section Presented

variable {Θ : GlobularExtension} {E : PresentedExt Θ}

/-- **Attachments along sources are weak equivalences** (blueprint `thm:source-attachment-weq`).
Let `Θ` be a globular completion (`hΘ`), `E` a presented extension over `Θ`, `O` composition
operations on `E` with left-inverse cells (`hO`), and `Φ` a consistent filler set on `E` for `O`
(`hΦ`) that is defined at every marked generator of `E` (`htot`). Then every morphism of models
`i : X → X'` of `E` that attaches cells `c_a` along source data `K` (`h`) is a weak equivalence. -/
theorem AttachesAlongSources.isWeakEquivalence (hΘ : IsCompletion Θ) {O : CompositionOps E.ext}
    (hO : O.HasLeftInverseCells) (Φ : FillerSet E O) (hΦ : FillerSet.IsConsistent hΘ Φ)
    (htot : Φ.IsTotal)
    {X X' : Mod E.ext} {i : (modelCat E.ext).Hom X X'} {K : SourceData X.val}
    {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)} (h : AttachesAlongSources i K c) :
    IsWeakEquivalence i := by
  -- Step 1: an attachment `i₀` of cells along `∂K` (`thm:attachment-exists`), the cylinder datum
  -- `d_{i,i₀}` for the pair `(Q(i; i₀), ∅)`, compatible at its attached cells relative to `Φ`
  -- (`lem:attachment-datum-compatible`), and the injectivity of `i` on cells, since `E` is
  -- cellular (`lem:presented-cellular`, `cor:complex-injective`).
  refine Exists.elim (exists_attachment X K.bdryData) (fun X₁ hX => ?_)
  refine Exists.elim hX (fun i₀ hi => Exists.elim hi (fun t h₀ => ?_))
  have hd := h.isCompatibleAtAttached_attachmentCylDatum hΘ hO Φ h₀
  have hinj : ∀ m : Nat, Function.Injective (fun x : X.val.Cell m => i.app _ x) :=
    fun m => (E.isCellular hΘ).relCellComplex_injective (h.twoStep h₀) _
  -- Step 2: one half of the lifting criterion suffices (`lem:weq-one-side` (1)).
  refine isWeakEquivalence_of_cells_to_image O i (fun n β b hb => ?_)
  by_cases hmem : (SubPresheaf.range i).mem _ b
  · -- Step 3: `b = i(a)` lies in `im i`. Then `i(∂a) = ∂b = i(β)` (`lem:presheaf-bdry-of-map`),
    -- so `∂a = β`, since `i` is injective on boundary data (`lem:presheaf-bdry-map-injective`); the
    -- identity cell `1_b` runs from `b` to `i(a)` (`lem:ops-identity-faces` (1)).
    refine Exists.elim hmem (fun a ha => ?_)
    subst ha
    refine ⟨a, Presheaf.Bdry.map_injective i hinj n
      (Eq.trans (Presheaf.bdryOf_map i n a) hb), O.identity X' (i.app _ a),
      (O.identity_src_tgt X' _).1, (O.identity_src_tgt X' _).2⟩
  · -- Step 4: `b` lies outside `im i`, which is the subcomplex `Z_∅` of the pair, since `i` is
    -- injective on cells (`lem:submodel-on-empty`). The value `V(b)` of `d_{i,i₀}` is defined and
    -- runs from the conjugate of `b` along `b` to `i(r(b))`
    -- (`lem:filler-set-defined-everywhere` (c)); every proper face of `b` lies in `im i`, so in
    -- `Z_∅`, and the conjugate is `b` (`lem:conjugate-faces-in-sub`). Put `a = r(b)`:
    -- `∂a = r(∂b) = r(i(β)) = β` (`lem:presheaf-bdry-of-map`, `lem:presheaf-bdry-map-comp`,
    -- `lem:canonical-retraction-target` (1)).
    have hout : ¬ (h.sourcePair h₀).Mem b := fun hm =>
      hmem (((h.twoStep h₀).mem_submodelOn_empty_iff hinj (fun _ hf => hf) b).mp hm)
    refine Exists.elim ((FillerSet.isCompatibleAtFaces_of_total hΘ Φ hΦ htot _ hd b).1 hout)
      (fun v hv => ?_)
    have hget : (FillerSet.value hΘ Φ (h.attachmentCylDatum O hO h₀) b).getD
        (O.identity X' ((h.attachmentCylDatum O hO h₀).bot.app _ b)) = v :=
      congrArg (fun t => Option.getD t _) hv.1
    refine ⟨(h.retraction O).app _ b, ?_, v, ?_, ?_⟩
    · refine Eq.trans (Presheaf.bdryOf_map (h.retraction O) n b).symm ?_
      refine Eq.trans (congrArg (Presheaf.Bdry.map (h.retraction O) n) hb) ?_
      refine Eq.trans (Presheaf.Bdry.map_comp (h.retraction O) i n β).symm ?_
      refine Eq.trans (congrArg (fun g => Presheaf.Bdry.map g n β) (h.retraction_comp O)) ?_
      exact Presheaf.Bdry.map_id X.val n β
    · refine Eq.trans (congrArg X'.val.src hget).symm (Eq.trans hv.2.1 ?_)
      exact conjugateUpTo_of_faces_mem O (globCells X'.val)
        (globSub ((h.twoStep h₀).submodelOn (fun _ => False))) X' (Nat.le_refl n) (Nat.le_refl n)
        (fun j hj _ ε => Exists.elim (cellFace_mem_range_of_bdryOf_eq i n b β hb j hj ε)
          (fun x hx => Eq.subst (motive := fun y => ((h.twoStep h₀).submodelOn (fun _ => False)).mem _ y)
            hx ((h.twoStep h₀).base_mem_submodelOn (fun _ => False) x))) _ _
    · exact Eq.trans (congrArg X'.val.tgt hget).symm hv.2.2

/-- **Relative J_σ-cell complexes are weak equivalences over a presented extension** (blueprint
`thm:source-complex-weq-presented`). Let `Θ` be a globular completion (`hΘ`), `E` a presented
extension over `Θ`, `O` composition operations on `E` with left-inverse cells (`hO`), and `Φ` a
consistent filler set on `E` for `O` (`hΦ`) that is defined at every marked generator of `E`
(`htot`). Then every relative J_σ-cell complex `f : X → Y` of models of `E` (`hf`) is a weak
equivalence. -/
theorem IsSourceComplex.isWeakEquivalence (hΘ : IsCompletion Θ) {O : CompositionOps E.ext}
    (hO : O.HasLeftInverseCells) (Φ : FillerSet E O) (hΦ : FillerSet.IsConsistent hΘ Φ)
    (htot : Φ.IsTotal)
    {X Y : Mod E.ext} {f : (modelCat E.ext).Hom X Y} (hf : IsSourceComplex f) :
    IsWeakEquivalence f := by
  refine Nonempty.elim hf (fun P => ?_)
  -- Every step attaches cells along source data, so it is a weak equivalence
  -- (`thm:source-attachment-weq`). The cocone is a colimit cocone of the stages and steps
  -- (`lem:chain-colimit-unbundled`), so its leg at `0`, which is `f`, is a weak equivalence
  -- (`lem:weq-chain`).
  have hstep : ∀ n : Nat, IsWeakEquivalence (P.chain.step n) :=
    fun n => (P.attach n).isWeakEquivalence hΘ hO Φ hΦ htot
  have hcol := (isChainColimit_iff P.cocone).mp P.isColimit
  have h₀ := isWeakEquivalence_chain_leg_zero O hstep hcol
  rw [P.leg_zero] at h₀
  exact h₀

end Presented

end HomotopyHypothesis.Model
