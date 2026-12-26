import HomotopyHypothesis.VerticalExtension.BelowFillerThrough

/-!
# The bounds hold at every stage

This file proves `prop:vertical-bounds`: for the level function `g ↦ lev(g)` on `𝓜` and every `r ≥ 0`,
`α_r` has bounded faces for `υ_r`, and `Φ_r` has formal and bounded fillers for `α_r` (`def:bounds`). From the
stage `0` (`bounds_start`, `lem:vertical-bounds-start`) and the step `bounds_step` (`lem:vertical-bounds-step`),
`stage_bounds` proves the record `StageBounds` of the three bounds (`def:stage-bounds`) by induction on `r`
(`rem:vertical-bounds`);
parts (a) to (c) are `stage_boundedFaces`, `stage_hasFormalFillers` and `stage_boundedFillers`. The proof of
`lem:vertical-bounds-step` is split into lemmas the blueprint does not state separately: three for every presented
extension `E` with `υ : 𝓐 → E`, an ancestry and a filler set, which bound a generated cell `X[f]` with `f` formal,
the vertical pair (Step 2) and the filler through a generator of the vertical table (Step 4), in
`BelowFillerThrough.lean`; and five for every stage with an ancestry, of which `Stage.next_hasFormalFillers`
assumes the stage sound and `Stage.next_boundedFillers` assumes the conclusion of `lem:vertical-ancestry-filler`
at the next stage. The Lean variables `lv`, `A`, `ι` and `base` are `ρ`, `α`, `υ` and `λ`;
`A.ancestor W = some ⟨T₀, n₀, g⟩` says that `W` has the ancestor `g ∈ Gen^𝓜_{T₀,n₀}`.

## Background

An ancestry `α` of `E` over `𝓜` (`Ancestry`, `def:ancestry`) gives every generator of `E` an ancestor, a generator of
`𝓜` or none, and a generation, a natural number. A cell is below `(g, h)` (`Ancestry.IsBelow`, `def:below`) if every
occurrence `(W, f)` of it has `W` a formal coherence, or an ancestor of level less than `ρ(g)`, or the ancestor `g`, a
generation less than `h` and `f` formal (`VerticalExt.IsFormalHom`: attached cells go to cells over the formal
coherences). In `def:bounds` (BelowAlong.lean), `α` has bounded faces if the proper faces of `φ_W` are below
`(g, generation(W))` for every `W` with ancestor `g`; `Φ` has formal fillers if its values at marked formal coherences
are over the formal coherences; and `Φ` has bounded fillers if `Φ(W, S)` is below `(g, generation(W) + 2)` for every `W`
with ancestor `g`. A stage `(E, υ, Φ, V)` (`Stage`, `def:vertical-stage`) has the next stage `(E', υ', Φ', V')`
(`def:vertical-step-components`, `def:vertical-step`): the step `σ : E → E'` adjoins a generator `V_new(X, S)` for every
marked generator `(X, S)` due for a vertical filler (`Stage.DueIndex`), `υ' = σ ∘ υ`, and `Φ'` extends the filler set
`σ_!Φ` read along `σ`. The next ancestry `α'` (`Stage.nextAncestry`, `def:vertical-step-ancestry`) has `α'(σW) = α(W)`
and `α'(V_new(X, S)) = (ancestor(X), generation(X) + 1)`. The stages `(𝓝_r, υ_r, Φ_r, V_r)` (`stage`) and the ancestries
`α_r` (`stageAncestry`) are defined by recursion on `r`; `lev(g)` (`PresentedExt.RelCellularGen.level`,
`def:generator-level`) is the level of the generator of `P` that `g` comes from.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

/-! ### The step -/

section Step

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  {χ : AdmissibleContraction 𝓐.ext} {𝓜 : PresentedExt Θ} (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)

/-- For a stage `(E, υ, Φ, V)` with step `σ : E → E'`, an ancestry `α` of `E` over `𝓜` with bounded faces for `υ` and a
generator `W ∈ Gen_{T,n}` of `E` with ancestor `g`, every proper face of `φ_{σW}` is below `(g, generation(W))` for
the next ancestry `α'` and `υ' = σ ∘ υ` (Step 1 of the proof of `lem:vertical-bounds-step`). -/
theorem Stage.isBelow_next_face_old (st : Stage χ) (A : Ancestry 𝓜 st.ext)
    (hFaces : A.BoundedFaces lv st.fromCoherator) {T : Table} {n : Nat} (W : st.ext.Gen T n) {T₀ : Table}
    {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (hg : A.ancestor W = some ⟨T₀, n₀, g⟩) (k : Nat) (hk : k < n + 1)
    (ε : Globe.Face) :
    (st.nextAncestry hΘ hA A).IsBelow lv (st.nextFrom hΘ hA) g (A.generation W)
      ⟨k, cellFace (tableRep (st.nextExt hΘ hA).ext T).val hk ε ((st.nextExt hΘ hA).output ((st.nextHom hΘ hA).gen
          W))⟩ := by
  -- Step 1: `φ_{σW}` is the image of `φ_W` under `ζ^σ_T` (`def:presented-hom` (1)), which commutes with faces.
  have hout : (st.nextExt hΘ hA).output ((st.nextHom hΘ hA).gen W) = repCompareCell (st.nextHom hΘ
      hA).map T (st.ext.output W) :=
    (st.nextHom hΘ hA).toHom.output_gen_eq W
  have hface : cellFace (tableRep (st.nextExt hΘ hA).ext T).val hk ε ((st.nextExt hΘ hA).output ((st.nextHom hΘ hA).gen
      W))
      = repCompareCell (st.nextHom hΘ hA).map T (cellFace (tableRep st.ext.ext T).val hk ε (st.ext.output W)) := by
    rw [hout]
    exact (repCompareCell_cellFace (st.nextHom hΘ hA).map T hk ε (st.ext.output W)).symm
  rw [hface]
  -- Step 2: `lem:below-along` (b) along `ζ^σ_T` (`thm:representable-comparison-free` (a)); `α'(σW) = α(W)`.
  exact (Ancestry.isBelow_map_iff hΘ lv st.fromCoherator (st.nextHom hΘ hA).toHom A (st.nextAncestry hΘ hA A)
    (fun _ => ⟨rfl, rfl⟩) (tableRepComplex st.ext.ext T) (tableRepComplex (st.nextExt hΘ hA).ext T)
    (repCompare (st.nextHom hΘ hA).map T) (exists_cellOf_repCompare (st.nextHom hΘ hA).map T)
    ⟨k, cellFace (tableRep st.ext.ext T).val hk ε (st.ext.output W)⟩ g (A.generation W)).2
    (hFaces W g hg k hk ε)

/-- For a stage `(E, υ, Φ, V)` and an ancestry `α` with bounded faces for `υ` such that `Φ` has formal and bounded
fillers, and a marked generator `(X, S)` due for a vertical filler (the index `i`), with `X ∈ Gen_{T,n}` of ancestor
`g`, every proper face of `φ_{V_new(X, S)}` is below `(g, generation(X) + 1)` for `α'` and `υ'` (Step 2 of the proof
of `lem:vertical-bounds-step`). -/
theorem Stage.isBelow_next_face_new (st : Stage χ) (A : Ancestry 𝓜 st.ext)
    (hFaces : A.BoundedFaces lv st.fromCoherator)
    (hF : VerticalExt.HasFormalFillers χ st.fromCoherator st.fillers)
    (hFillers : A.BoundedFillers lv χ st.fromCoherator st.fillers) (i : st.DueIndex hΘ) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (hg : A.ancestor i.gen = some ⟨T₀, n₀, g⟩) (k : Nat) (hk : k < i.dim + 1 + 1)
    (ε : Globe.Face) :
    (st.nextAncestry hΘ hA A).IsBelow lv (st.nextFrom hΘ hA) g (A.generation i.gen + 1)
      ⟨k, cellFace (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val hk ε
        ((st.nextExt hΘ hA).output (st.newVertical hΘ hA i))⟩ := by
  have hpair := Ancestry.isBelow_verticalPair hΘ lv A hA χ st.fromCoherator hFaces st.fillers hF hFillers i.gen g hg i.marking
  -- Step 1: it suffices that the face is the image under `ζ^σ_{U_S}` of a cell below the bound (`lem:below-along` (b)).
  suffices hz : ∃ z : (tableRep st.ext.ext i.marking.verticalTable).val.Cell k,
      A.IsBelow lv st.fromCoherator g (A.generation i.gen + 1) ⟨k, z⟩ ∧
        cellFace (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val hk ε ((st.nextExt hΘ hA).output
            (st.newVertical hΘ hA i))
          = repCompareCell (st.nextHom hΘ hA).map i.marking.verticalTable z by
    refine Exists.elim hz (fun z hzz => ?_)
    rw [hzz.2]
    exact (Ancestry.isBelow_map_iff hΘ lv st.fromCoherator (st.nextHom hΘ hA).toHom A (st.nextAncestry hΘ hA A)
      (fun _ => ⟨rfl, rfl⟩) (tableRepComplex st.ext.ext i.marking.verticalTable)
      (tableRepComplex (st.nextExt hΘ hA).ext i.marking.verticalTable) (repCompare (st.nextHom hΘ hA).map
          i.marking.verticalTable)
      (exists_cellOf_repCompare (st.nextHom hΘ hA).map i.marking.verticalTable) ⟨k, z⟩ g _).2 hzz.1
  cases Nat.lt_or_ge k (i.dim + 1) with
  | inl hlt =>
    -- Step 2: a face of dimension at most `n` is a face of the source (`lem:vertical-step` (a), `lem:below-faces` (b)).
    refine ⟨cellFace _ hlt ε (FillerSet.verticalPair hΘ hA χ st.fromCoherator st.fillers i.gen i.marking).1,
      Ancestry.isBelow_face hΘ lv A st.fromCoherator hFaces (tableRepComplex st.ext.ext i.marking.verticalTable)
        (VerticalExt.hasFormalFaces_tableRep hΘ st.fromCoherator _) _ g _ hpair.1 hlt ε, ?_⟩
    have h1 : cellFace (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val hk ε
          ((st.nextExt hΘ hA).output (st.newVertical hΘ hA i))
        = cellFace (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val hlt ε
          (cellFace (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val (Nat.lt_succ_self _) Globe.Face.sigma
            ((st.nextExt hΘ hA).output (st.newVertical hΘ hA i))) :=
      (cellFace_cellFace _ hlt (Nat.lt_succ_self _) ε Globe.Face.sigma _).symm
    have h2 : cellFace (tableRep (st.nextExt hΘ hA).ext i.marking.verticalTable).val (Nat.lt_succ_self
        _) Globe.Face.sigma
          ((st.nextExt hΘ hA).output (st.newVertical hΘ hA i))
        = repCompareCell (st.nextHom hΘ hA).map _ (FillerSet.verticalPair hΘ hA χ st.fromCoherator st.fillers i.gen
            i.marking).1 :=
      (st.src_output_new hΘ hA) i
    rw [h1, h2]
    exact (repCompareCell_cellFace (st.nextHom hΘ hA).map _ hlt ε _).symm
  | inr hge =>
    -- Step 3: a face of dimension `n + 1` is the source or the target (`lem:vertical-step` (a)).
    have hkm : k = i.dim + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
    subst hkm
    cases ε with
    | sigma => exact ⟨_, hpair.1, (st.src_output_new hΘ hA) i⟩
    | tau => exact ⟨_, hpair.2, (st.tgt_output_new hΘ hA) i⟩

/-- For a stage `(E, υ, Φ, V)` with step `σ` and an ancestry `α` of `E` over `𝓜` with bounded faces for `υ` such that
`Φ` has formal fillers and bounded fillers for `α`, the next ancestry `α'` has bounded faces for `υ' = σ ∘ υ`: Steps 1
and 2 of the proof of `lem:vertical-bounds-step`, by cases on whether a generator of `E'` is `σW` or new. -/
theorem Stage.next_boundedFaces (st : Stage χ) (A : Ancestry 𝓜 st.ext)
    (hFaces : A.BoundedFaces lv st.fromCoherator)
    (hF : VerticalExt.HasFormalFillers χ st.fromCoherator st.fillers)
    (hFillers : A.BoundedFillers lv χ st.fromCoherator st.fillers) :
    (st.nextAncestry hΘ hA A).BoundedFaces lv (st.next hΘ hA).fromCoherator := by
  intro T n W T₀ n₀ g hg k hk ε
  cases W with
  | old W => exact st.isBelow_next_face_old hΘ hA lv A hFaces W g hg k hk ε
  | new i => exact st.isBelow_next_face_new hΘ hA lv A hFaces hF hFillers i g hg k hk ε

/-- For a stage `(E, υ, Φ, V)` with step `σ` whose filler set `Φ` has formal fillers, the filler set `σ_!Φ` has formal
fillers for `υ' = σ ∘ υ`: the first half of Step 3 of the proof of `lem:vertical-bounds-step`. -/
theorem Stage.readFillers_hasFormalFillers (st : Stage χ)
    (hF : VerticalExt.HasFormalFillers χ st.fromCoherator st.fillers) :
    VerticalExt.HasFormalFillers χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) := by
  intro T n X₀ S x hx
  refine Exists.elim (FillerSet.exists_of_read_eq_some st.fillers (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) hx)
    (fun X h₁ => Exists.elim h₁ (fun y h₂ => ?_))
  -- Step 1: the value at `(σ(υX₀), S)` is read from `υX₀`, the map of generators of `σ` being injective.
  have hX : PresentedExt.AdjoinGen.old X = PresentedExt.AdjoinGen.old (st.fromCoherator.gen X₀) := h₂.1
  have hX' : X = st.fromCoherator.gen X₀ := PresentedExt.AdjoinGen.old.inj hX
  subst hX'
  rw [← h₂.2.2]
  -- Step 2: `lem:below-along` (a) along `ζ̄^σ_S`, which sends attached cells to attached cells
  -- (`rem:matching-instances`).
  exact (VerticalExt.isOverFormal_map_iff hΘ st.fromCoherator (st.nextHom hΘ hA).toHom
    (relCyl (AraCoherator.extensionOps χ st.fromCoherator) S).cx
    (relCyl (AraCoherator.extensionOps χ (st.nextFrom hΘ hA)) S).cx
    (relCylCompare _ (st.nextHom hΘ hA).map (nextFrom_ops hΘ hA st) S)
    (fun a => ⟨Model.RelCylinder.partialEndsIdxMap _ _ S a,
      Model.RelCylinder.partialEndsIdxMap_cellOf (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) S a⟩) ⟨n + 2, y⟩).2
    (hF X₀ S y h₂.2.1)

/-- For a stage `(E, υ, Φ, V)` with step `σ` and an ancestry `α` for which `Φ` has bounded fillers, `σ_!Φ` has bounded
fillers for `α'` and `υ' = σ ∘ υ`: the second half of Step 3 of the proof of `lem:vertical-bounds-step`, a value of
`σ_!Φ` being the image under `ζ̄^σ_S` of a value of `Φ` (`lem:below-along` (b)). -/
theorem Stage.boundedFillers_readFillers (st : Stage χ) (A : Ancestry 𝓜 st.ext)
    (hFillers : A.BoundedFillers lv χ st.fromCoherator st.fillers) :
    (st.nextAncestry hΘ hA A).BoundedFillers lv χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) := by
  intro T n X' S x T₀ n₀ g hx hg
  refine Exists.elim (FillerSet.exists_of_read_eq_some st.fillers (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) hx)
    (fun X h₁ => Exists.elim h₁ (fun y h₂ => ?_))
  have hX : (st.nextHom hΘ hA).toHom.gen X = X' := h₂.1
  subst hX
  rw [← h₂.2.2]
  exact (Ancestry.isBelow_map_iff hΘ lv st.fromCoherator (st.nextHom hΘ hA).toHom A (st.nextAncestry hΘ hA A)
    (fun _ => ⟨rfl, rfl⟩) (relCyl (AraCoherator.extensionOps χ st.fromCoherator) S).cx
    (relCyl (AraCoherator.extensionOps χ (st.nextFrom hΘ hA)) S).cx
    (relCylCompare _ (st.nextHom hΘ hA).map (nextFrom_ops hΘ hA st) S)
    (fun a => ⟨Model.RelCylinder.partialEndsIdxMap _ _ S a,
      Model.RelCylinder.partialEndsIdxMap_cellOf (st.nextHom hΘ hA).toHom (nextFrom_ops hΘ hA st) S a⟩)
    ⟨n + 2, y⟩ g (A.generation X + 2)).2 (hFillers X S y g h₂.2.1 hg)

/-- For a sound stage `(E, υ, Φ, V)` (`def:sound-stage`) whose filler set `Φ` has formal fillers, the filler set `Φ'` of
the next stage has formal fillers; its values at marked formal coherences are values of `σ_!Φ`, as in Step 4 of the
proof of `lem:vertical-bounds-step`. -/
theorem Stage.next_hasFormalFillers (st : Stage χ) (hs : st.IsSound hΘ hA)
    (hF : VerticalExt.HasFormalFillers χ st.fromCoherator st.fillers) :
    VerticalExt.HasFormalFillers χ (st.next hΘ hA).fromCoherator (st.next hΘ hA).fillers := by
  intro T n X₀ S x hx
  cases (st.next_fillers_eq_some hΘ hA _ S x).1 hx with
  | inl hr => exact st.readFillers_hasFormalFillers hΘ hA hF X₀ S x hr
  | inr hn =>
    -- No new value: `σ_!Φ` is defined at `(σ(υX₀), S)` (`def:sound-stage` (ii), `lem:filler-set-read-extends`).
    refine Exists.elim (CategoryTheory.exists_eq_some_of_isSome (hs.formal X₀ S)) (fun y hy => ?_)
    have hr := readFillers_extends hΘ hA st (st.fromCoherator.gen X₀) S y hy
    exact absurd (Eq.trans hn.1.symm hr) (fun h => Option.some_ne_none _ h.symm)

/-- Let `(E, υ, Φ, V)` be a stage with next stage `(E', υ', Φ', V')` and `α` an ancestry with bounded faces for `υ` such
that `Φ` has formal and bounded fillers. If every vertical filler `V'(X', S)` has for `α'` the ancestor of `X'` and the
generation `generation(X') + 1` (`lem:vertical-ancestry-filler` at the next stage), then `Φ'` has bounded fillers for
`α'` and `υ'`: Step 4 of the proof of `lem:vertical-bounds-step`. -/
theorem Stage.next_boundedFillers (st : Stage χ) (A : Ancestry 𝓜 st.ext)
    (hFaces : A.BoundedFaces lv st.fromCoherator)
    (hF : VerticalExt.HasFormalFillers χ st.fromCoherator st.fillers)
    (hFillers : A.BoundedFillers lv χ st.fromCoherator st.fillers)
    (hVA : ∀ {T : Table} {n : Nat} (X' : (st.next hΘ hA).ext.Gen T n) (S : T.Marking)
      (V' : (st.next hΘ hA).ext.Gen S.verticalTable (n + 1)), (st.next hΘ hA).verticalFiller X' S = some V' →
        (st.nextAncestry hΘ hA A).ancestor V' = (st.nextAncestry hΘ hA A).ancestor X' ∧
          (st.nextAncestry hΘ hA A).generation V' = (st.nextAncestry hΘ hA A).generation X' + 1) :
    (st.nextAncestry hΘ hA A).BoundedFillers lv χ (st.next hΘ hA).fromCoherator (st.next hΘ hA).fillers := by
  -- Step 1: the three bounds for `α'`, `υ'` and `σ_!Φ` (Steps 1 to 3 of the blueprint proof).
  have hFaces' : (st.nextAncestry hΘ hA A).BoundedFaces lv (st.nextFrom hΘ
      hA) := st.next_boundedFaces hΘ hA lv A hFaces hF hFillers
  have hF' : VerticalExt.HasFormalFillers χ (st.nextFrom hΘ hA) (st.readFillers hΘ
      hA) := st.readFillers_hasFormalFillers hΘ hA hF
  have hFillers' : (st.nextAncestry hΘ hA A).BoundedFillers lv χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) :=
    st.boundedFillers_readFillers hΘ hA lv A hFillers
  intro T n X' S x T₀ n₀ g hx hg
  cases (st.next_fillers_eq_some hΘ hA X' S x).1 hx with
  | inl hr => exact hFillers' X' S x g hr hg
  | inr hn =>
    -- Step 2: a value of `Φ'` that `σ_!Φ` lacks is `F_{σ_!Φ}(X', S; φ_{V'(X', S)})` (`lem:vertical-step` (b)).
    refine Exists.elim hn.2 (fun V hV => ?_)
    have hxe : x = FillerSet.fillerThrough hΘ hA χ (st.nextFrom hΘ hA) (st.readFillers hΘ hA) X' S ((st.nextExt hΘ
        hA).output V) := hV.2.2
    subst hxe
    have hVA' := hVA X' S V hV.1
    exact Ancestry.isBelow_fillerThrough hΘ lv (st.nextAncestry hΘ hA A) hA χ (st.nextFrom hΘ hA) hFaces' (st.readFillers
        hΘ hA) hF' hFillers' X' g hg
      S V (Eq.trans hVA'.1 hg) hVA'.2

end Step

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **The bounds pass to the next stage** (blueprint `lem:vertical-bounds-step`). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `λ : Θ → M` (the argument `base`) a morphism of globular extensions with a presentation `P` by a
cellular tower, `s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented
extension of `(P, s)`, with the level function `g ↦ lev(g)`. Let `r ≥ 0`, and suppose that `α_r` has bounded faces for
`υ_r` and that `Φ_r` has formal fillers and bounded fillers for `α_r`. Then `α_{r+1}` has bounded faces for `υ_{r+1}`,
and `Φ_{r+1}` has formal fillers and bounded fillers for `α_{r+1}`; `StageBounds r` collects the bounds at the stage
`r`. -/
theorem bounds_step (r : Nat) (h : StageBounds hΘ hA χ P s r) : StageBounds hΘ hA χ P s (r + 1) := by
  -- The stage `r` is sound (`thm:vertical-extension` (a)).
  have hs : ((stage hΘ hA χ P s r).IsSound hΘ hA) := stage_isSound hΘ hA χ P s r
  -- Step 1: bounded faces (Steps 1 and 2 of the blueprint proof).
  have hfaces : ((stage hΘ hA χ P s r).nextAncestry hΘ hA (stageAncestry hΘ hA χ P s r)).BoundedFaces
      (@PresentedExt.RelCellularGen.level Θ M base P s) ((stage hΘ hA χ P s r).next hΘ hA).fromCoherator :=
    (stage hΘ hA χ P s r).next_boundedFaces hΘ hA (@PresentedExt.RelCellularGen.level Θ M base P s) (stageAncestry hΘ
        hA χ P s r)
      h.faces h.formal h.fillers
  -- Step 2: formal fillers (Step 3 and the soundness argument of Step 4).
  have hformal : VerticalExt.HasFormalFillers χ ((stage hΘ hA χ P s r).next hΘ hA).fromCoherator
      ((stage hΘ hA χ P s r).next hΘ hA).fillers :=
    (stage hΘ hA χ P s r).next_hasFormalFillers hΘ hA hs h.formal
  -- Step 3: bounded fillers (Steps 3 and 4), with `lem:vertical-ancestry-filler` at the stage `r + 1`.
  have hfillers : ((stage hΘ hA χ P s r).nextAncestry hΘ hA (stageAncestry hΘ hA χ P s
      r)).BoundedFillers (@PresentedExt.RelCellularGen.level Θ M base P s) χ ((stage hΘ hA χ P s
      r).next hΘ hA).fromCoherator
      ((stage hΘ hA χ P s r).next hΘ hA).fillers :=
    (stage hΘ hA χ P s r).next_boundedFillers hΘ hA (@PresentedExt.RelCellularGen.level Θ M base P s) (stageAncestry hΘ
        hA χ P s r)
      h.faces h.formal h.fillers (stageAncestry_verticalFiller hΘ hA χ P s (r + 1))
  exact ⟨hfaces, hformal, hfillers⟩

/-- The record `StageBounds r` holds for every `r ≥ 0`, by induction on `r`: the proof of `prop:vertical-bounds`. -/
theorem stage_bounds : ∀ r : Nat, StageBounds hΘ hA χ P s r
  | 0 => bounds_start hΘ hA χ P s
  | r + 1 => bounds_step hΘ hA χ P s r (stage_bounds r)

/-- **The bounds hold at every stage**, part (a) (blueprint `prop:vertical-bounds` (a)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `λ : Θ → M` (the argument `base`) a morphism of globular extensions with a presentation `P` by a
cellular tower, `s` a family of globular sum structures on the arities of the generators of `P`, and `𝓜` the presented
extension of `(P, s)`. For every `r ≥ 0`, `α_r` has bounded faces for `υ_r` and the level function `g ↦ lev(g)`. -/
theorem stage_boundedFaces (r : Nat) :
    (stageAncestry hΘ hA χ P s r).BoundedFaces (@PresentedExt.RelCellularGen.level Θ M base P s)
      (stage hΘ hA χ P s r).fromCoherator :=
  (stage_bounds hΘ hA χ P s r).faces

/-- **The bounds hold at every stage**, part (b) (blueprint `prop:vertical-bounds` (b)). For `Θ`, `λ`, `P` and `s` as
in `stage_boundedFaces` and every `r ≥ 0`, the filler set `Φ_r` of the stage `r` has formal fillers. -/
theorem stage_hasFormalFillers (r : Nat) :
    VerticalExt.HasFormalFillers χ (stage hΘ hA χ P s r).fromCoherator (stage hΘ hA χ P s r).fillers :=
  (stage_bounds hΘ hA χ P s r).formal

/-- **The bounds hold at every stage**, part (c) (blueprint `prop:vertical-bounds` (c)). For `Θ`, `λ`, `P`, `s`, `𝓜` and
`g ↦ lev(g)` as in `stage_boundedFaces` and every `r ≥ 0`, the filler set `Φ_r` has bounded fillers for `α_r`. -/
theorem stage_boundedFillers (r : Nat) :
    (stageAncestry hΘ hA χ P s r).BoundedFillers (@PresentedExt.RelCellularGen.level Θ M base P s) χ
      (stage hΘ hA χ P s r).fromCoherator (stage hΘ hA χ P s r).fillers :=
  (stage_bounds hΘ hA χ P s r).fillers

end VerticalExt

end HomotopyHypothesis.Globular
