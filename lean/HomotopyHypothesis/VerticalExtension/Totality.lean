import HomotopyHypothesis.VerticalExtension.Descent
import HomotopyHypothesis.VerticalExtension.ReadsLater

/-!
# Every marked generator of the vertical extension receives a filler

This file formalizes the theorem of the section "Every marked generator receives a filler" of the chapter "The
vertical extension" (`sec:verticalext-totality`), `thm:vertical-total`. Part (a), `fillers_isSome`, states that the
filler set `Φ_∞` of the vertical extension `𝓝(𝓜)` is defined at every marked generator of `𝓝(𝓜)`. Part (b),
`exists_verticalFiller`, states that for every generator `X` of a stage `𝓝_r` that is not a formal coherence and every
marking `S` of its arity table, some stage `𝓝_m` has a generator `X'` with `ϖ_{m,∞} X' = ϖ_{r,∞} X` at which the
vertical filler `V_m(X', S)` is defined.

The proof is the induction on keys of the blueprint proof. The claim `C(q)` of that proof is the separate theorem
`eventually_defined`, proved by `keyLt_induction` (`lem:vertical-key-induction`), and both parts of the theorem are
read off from it; the four steps of the blueprint proof are marked by comments in its proof. The facts (F1) and (F2)
of the blueprint proof are `formalGen_of_stageLeg_eq` and `key_eq_of_stageLeg_eq`.

The formalization departs from the blueprint in one point, recorded in `rem:reads-later-legs`: part (b) and the claim
`C(q)` name a stage `m` and a generator `X'` of `𝓝_m` through the legs, by the equation `ϖ_{m,∞} X' = ϖ_{r,∞} X`,
rather than the generator `ϖ_{r,r+k} X` of the stage `r + k`. In Lean the stages of index `(r + k) + k'` and of index
`r + (k + k')` agree only after the index is rewritten, and statements through the legs need no such rewriting. For
the same reason the proof of (F2) compares the images of the two generators at the stages of index `m + r` and
`r + m`, and `key_eq_of_stageIdx` passes between these two indices.

The main declarations are `fillers_isSome`, `exists_verticalFiller` and `eventually_defined`. The theorems
`key_stageHom`, `formalGen_of_stageLeg_eq`, `key_eq_of_stageIdx` and `key_eq_of_stageLeg_eq` have no blueprint node
of their own.

## Background

Throughout, `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`), `P : RelCellular base`
is a presentation of `λ = base : Θ → M` as a relative cellular morphism by a cellular tower (`def:rel-cellular`), `s`
assigns a globular sum structure to the arity of every generator of `P`, and `𝓜` is the presented extension of
`(P, s)` (`def:presented-of-relcellular`).

From `Stages.lean` (`def:vertical-stages`, `def:vertical-step-composites`, `def:vertical-extension`):
`stage hΘ hA χ P s r` is the stage `(𝓝_r, υ_r, Φ_r, V_r)` of the vertical extension, a stage for vertical fillers
(`Stage`, `Stage.lean`, `def:vertical-stage`) whose four components are the fields `ext`, `fromCoherator`, `fillers` and
`verticalFiller`. The value `Φ_r.val X S` of the filler set and the vertical filler `V_r(X, S)` are elements of
`Option`, equal to `none` where they are not defined, so that "defined" is written `isSome`; that a filler set `Φ` is
defined at every marked generator is written `Φ.IsTotal` (`FillerSet.IsTotal`, RelativeCylinder/FillerSets.lean,
`def:filler-set-defined-everywhere`). The morphism
`stageStep hΘ hA χ P s r` is the step `ϖ_r : 𝓝_r → 𝓝_{r+1}`, and `stageHom hΘ hA χ P s r k` is the composite
`ϖ_{r,r+k} : 𝓝_r → 𝓝_{r+k}` of the steps. The vertical extension `𝓝(𝓜) = extension hΘ hA χ P s` is the chosen colimit of
the stages, with legs `ϖ_{r,∞} = stageLeg hΘ hA χ P s r : 𝓝_r → 𝓝(𝓜)`, which are injective on generators
(`stageLeg_gen_injective`).

From `UnionFillers.lean` (`def:vertical-fillers`): `fillers hΘ hA χ P s` is the filler set `Φ_∞` of `𝓝(𝓜)` for the
operations `𝒪^{υ_∞}`. It is defined at a marked generator `(Y, S)` exactly when there are a natural number `m` and a
generator `X''` of `𝓝_m` with `ϖ_{m,∞} X'' = Y` at which `Φ_m` is defined (`fillers_isSome_iff`,
`lem:vertical-fillers` (c)).

From `AraCoherator/Generators.lean` (`def:formal-coherences-of-extension`): a generator of `𝓝_r` is a formal
coherence (`AraCoherator.FormalGen υ_r`) if it is `υ_r X₀` for a generator `X₀` of `𝓐`.

From `Ancestry.lean` (`def:vertical-ancestry`) and `Key.lean` (`def:vertical-key`): `stageAncestry hΘ hA χ P s r` is
the ancestry `α_r` of `𝓝_r` over `𝓜`, which assigns to every generator `W` of `𝓝_r` an ancestor, a generator of `𝓜` or
none, and a generation `generation(W)`. The key `key_{α_r}(W, S) = (stageAncestry hΘ hA χ P s r).key lev W S` of a
marked generator `(W, S)` is the triple `(0, 0, 0)` if `W` has no ancestor, and
`(lev(g) + 1, generation(W), dim T_g + generation(W) - ℓ(S))` if `W` has the ancestor `g` of arity table `T_g`. Here
`lev = PresentedExt.RelCellularGen.level` (`ExtendedStages.lean`) gives the level `lev(g)` of a generator `g` of `𝓜`,
the level in the tower of the generator of `P` from which `g` is made, and `ℓ(S)` is the least mark dimension of `S`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- The steps keep keys: for `r, k ≥ 0`, a generator `X` of `𝓝_r` and a marking `S` of its arity table,
`key_{α_{r+k}}(ϖ_{r,r+k} X, S) = key_{α_r}(X, S)`, because the steps keep ancestors and generations
(`stageAncestry_stageHom`, `lem:vertical-ancestry` (b)). It serves the proof of (F2), `key_eq_of_stageLeg_eq`. -/
theorem key_stageHom (r k : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n) (S : T.Marking) :
    (stageAncestry hΘ hA χ P s (r + k)).key (@PresentedExt.RelCellularGen.level Θ M base P s) ((stageHom hΘ hA χ P s r
        k).gen X) S
      = (stageAncestry hΘ hA χ P s r).key (@PresentedExt.RelCellularGen.level Θ M base P s) X S := by
  obtain ⟨ha, hg⟩ := stageAncestry_stageHom hΘ hA χ P s r k X
  unfold Ancestry.key
  rw [ha, hg]

/-- Fact (F1) of the proof of `thm:vertical-total`: if a generator `X` of `𝓝_r` and a generator `X'` of `𝓝_m` satisfy
`ϖ_{m,∞} X' = ϖ_{r,∞} X` and `X'` is a formal coherence of `𝓝_m`, then `X` is a formal coherence of `𝓝_r`. The proof
uses the equations `ϖ_{r,∞} ∘ υ_r = υ_∞` (`stageLeg_comp_fromCoherator`, `lem:vertical-legs` (c)) and the injectivity of
`ϖ_{r,∞}` on generators. -/
theorem formalGen_of_stageLeg_eq {r m : Nat} {T : Table} {n : Nat} {X : (stage hΘ hA χ P s r).ext.Gen T n}
    {X' : (stage hΘ hA χ P s m).ext.Gen T n} (h : (stageLeg hΘ hA χ P s m).gen X' = (stageLeg hΘ hA χ P s r).gen X)
    (hf : AraCoherator.FormalGen (stage hΘ hA χ P s m).fromCoherator T n X') :
    AraCoherator.FormalGen (stage hΘ hA χ P s r).fromCoherator T n X := by
  obtain ⟨X₀, hX₀⟩ := hf
  have hm := congrArg (fun σ : PresentedExt.Hom 𝓐 (extension hΘ hA χ P s) => σ.gen X₀)
    (stageLeg_comp_fromCoherator hΘ hA χ P s m)
  have hr := congrArg (fun σ : PresentedExt.Hom 𝓐 (extension hΘ hA χ P s) => σ.gen X₀)
    (stageLeg_comp_fromCoherator hΘ hA χ P s r)
  have hm' : (stageLeg hΘ hA χ P s m).gen ((stage hΘ hA χ P s m).fromCoherator.gen X₀) = (fromCoherator hΘ hA χ P
      s).gen X₀ := hm
  have hr' : (stageLeg hΘ hA χ P s r).gen ((stage hΘ hA χ P s r).fromCoherator.gen X₀) = (fromCoherator hΘ hA χ P
      s).gen X₀ := hr
  rw [hX₀] at hm'
  exact ⟨X₀, stageLeg_gen_injective hΘ hA χ P s r (Eq.trans hr' (Eq.trans hm'.symm h))⟩

/-- For natural numbers `a = b`, a generator of `𝓝_a` and a generator of `𝓝_b` with the same image in `𝓝(𝓜)` have
the same key for every marking. It passes between the stages of index `m + r` and `r + m` in the proof of
`key_eq_of_stageLeg_eq`, which are equal only after the index is rewritten. -/
theorem key_eq_of_stageIdx : ∀ (a b : Nat) (_ : a = b) {T : Table} {n : Nat} (A' : (stage hΘ hA χ P s a).ext.Gen T n)
    (B : (stage hΘ hA χ P s b).ext.Gen T n) (S : T.Marking),
    (stageLeg hΘ hA χ P s a).gen A' = (stageLeg hΘ hA χ P s b).gen B →
      (stageAncestry hΘ hA χ P s a).key (@PresentedExt.RelCellularGen.level Θ M base P s) A' S
        = (stageAncestry hΘ hA χ P s b).key (@PresentedExt.RelCellularGen.level Θ M base P s) B S := by
  intro a b hab T n A' B S h
  subst hab
  have hAB : A' = B := stageLeg_gen_injective hΘ hA χ P s a h
  subst hAB
  rfl

/-- Fact (F2) of the proof of `thm:vertical-total`: if a generator `X` of `𝓝_r` and a generator `X'` of `𝓝_m` satisfy
`ϖ_{m,∞} X' = ϖ_{r,∞} X`, then `key_{α_m}(X', S) = key_{α_r}(X, S)` for every marking `S` of their arity table. By
`key_stageHom` both keys are keys of the images `ϖ_{m,m+r} X'` and `ϖ_{r,r+m} X`. These images have the same image in
`𝓝(𝓜)` (`lem:vertical-legs` (b)), so their keys agree by `key_eq_of_stageIdx`. -/
theorem key_eq_of_stageLeg_eq {r m : Nat} {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n)
    (X' : (stage hΘ hA χ P s m).ext.Gen T n) (h : (stageLeg hΘ hA χ P s m).gen X' = (stageLeg hΘ hA χ P s r).gen X)
    (S : T.Marking) :
    (stageAncestry hΘ hA χ P s m).key (@PresentedExt.RelCellularGen.level Θ M base P s) X' S
      = (stageAncestry hΘ hA χ P s r).key (@PresentedExt.RelCellularGen.level Θ M base P s) X S := by
  rw [← key_stageHom hΘ hA χ P s m r X' S, ← key_stageHom hΘ hA χ P s r m X S]
  refine key_eq_of_stageIdx hΘ hA χ P s (m + r) (r + m) (Nat.add_comm m r) _ _ S ?_
  rw [stageLeg_gen_stageHom, stageLeg_gen_stageHom]
  exact h

/-- The claim `C(q)` of the proof of `thm:vertical-total`, for a triple `q` of natural numbers: for every `r ≥ 0`,
every generator `X ∈ Gen_{T,n}` of `𝓝_r` and every marking `S` of `T` with `key_{α_r}(X, S) = q`, (1) the filler set
`Φ_∞` is defined at `(ϖ_{r,∞} X, S)`, and (2) if `X` is not a formal coherence of `𝓝_r`, there are `m ≥ 0` and a
generator `X' ∈ Gen_{T,n}` of `𝓝_m` with `ϖ_{m,∞} X' = ϖ_{r,∞} X` such that `V_m(X', S)` is defined. The proof is the
induction on keys of `lem:vertical-key-induction`, in the four steps of the blueprint proof. -/
theorem eventually_defined (q : Nat × Nat × Nat) : ∀ (r : Nat) {T : Table} {n : Nat}
    (X : (stage hΘ hA χ P s r).ext.Gen T n) (S : T.Marking),
    (stageAncestry hΘ hA χ P s r).key (@PresentedExt.RelCellularGen.level Θ M base P s) X S = q →
      ((fillers hΘ hA χ P s).val ((stageLeg hΘ hA χ P s r).gen X) S).isSome ∧
        (¬ AraCoherator.FormalGen (stage hΘ hA χ P s r).fromCoherator T n X →
          ∃ (m : Nat) (X' : (stage hΘ hA χ P s m).ext.Gen T n),
            (stageLeg hΘ hA χ P s m).gen X' = (stageLeg hΘ hA χ P s r).gen X ∧ ((stage hΘ hA χ P s m).verticalFiller X'
                S).isSome) := by
  refine keyLt_induction (Q := fun q => ∀ (r : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n)
      (S : T.Marking), (stageAncestry hΘ hA χ P s r).key (@PresentedExt.RelCellularGen.level Θ M base P s) X S = q →
        ((fillers hΘ hA χ P s).val ((stageLeg hΘ hA χ P s r).gen X) S).isSome ∧
          (¬ AraCoherator.FormalGen (stage hΘ hA χ P s r).fromCoherator T n X →
            ∃ (m : Nat) (X' : (stage hΘ hA χ P s m).ext.Gen T n),
              (stageLeg hΘ hA χ P s m).gen X' = (stageLeg hΘ hA χ P s r).gen X ∧
                ((stage hΘ hA χ P s m).verticalFiller X' S).isSome)) (fun q ih => ?_) q
  intro r T n X S hq
  -- Step 1 of the blueprint proof: at every stage `m`, the reads of kind (i) of a marked generator `(X', S)` of key
  -- `q`, with `X'` not a formal coherence, have smaller keys (`prop:reads-precede` (a)), so `Φ_∞` is defined at their
  -- images by part (1) of the induction hypothesis.
  have readsI : ∀ (m : Nat) (X' : (stage hΘ hA χ P s m).ext.Gen T n),
      (stageAncestry hΘ hA χ P s m).key (@PresentedExt.RelCellularGen.level Θ M base P s) X' S = q →
      ¬ AraCoherator.FormalGen (stage hΘ hA χ P s m).fromCoherator T n X' →
      ∀ {T' : Table} {n' : Nat} (W : (stage hΘ hA χ P s m).ext.Gen T' n') (S' : T'.Marking),
        IsFaceRead hΘ X' S W S' → ((fillers hΘ hA χ P s).val ((stageLeg hΘ hA χ P s m).gen W) S').isSome := by
    intro m X' hq' hX' T' n' W S' hr
    have hlt := keyLt_read_face hΘ (@PresentedExt.RelCellularGen.level Θ M base P s) (stageAncestry hΘ hA χ P s m)
      (stage hΘ hA χ P s m).fromCoherator (stageAncestry_isExact hΘ hA χ P s m) (stage_boundedFaces hΘ hA χ P s
          m) X' hX' S W S' hr
    rw [hq'] at hlt
    exact (ih _ hlt m W _ rfl).1
  by_cases hX : AraCoherator.FormalGen (stage hΘ hA χ P s r).fromCoherator T n X
  · -- Step 2: a formal coherence `X = υ_r X₀` has a value in `Φ_r` by condition (ii) of the soundness of the stage
    -- `r` (`thm:vertical-extension` (a)), hence in `Φ_∞` (`lem:vertical-fillers` (c)); part (2) has nothing to prove.
    refine ⟨?_, fun hn => absurd hX hn⟩
    obtain ⟨X₀, hX₀⟩ := hX
    have hdef := (stage_isSound hΘ hA χ P s r).formal X₀ S
    rw [hX₀] at hdef
    exact (fillers_isSome_iff hΘ hA χ P s r X S).2 ⟨r, X, rfl, hdef⟩
  · -- Step 3: `lem:reads-later` (a) gives a stage `m₁` and a generator `X₁` of `𝓝_{m₁}` with
    -- `ϖ_{m₁,∞} X₁ = ϖ_{r,∞} X` such that `Φ_{m₁}` is defined at the reads of kind (i) of `(X₁, S)`. By (F1) and (F2),
    -- `X₁` is not a formal coherence and `(X₁, S)` has key `q`. The datum of `J_S` is compatible at the faces of
    -- `φ_{X₁}` relative to `Φ_{m₁}` (`lem:filler-reads` (a)), and
    -- `V_{m₁+1}` is defined at `(ϖ_{m₁} X₁, S)` (`lem:filler-reads` (b)). This proves part (2).
    obtain ⟨m₁, X₁, hleg₁, hreads₁⟩ := exists_stage_faceReads hΘ hA χ P s r X S (readsI r X hq hX)
    have hX₁ : ¬ AraCoherator.FormalGen (stage hΘ hA χ P s m₁).fromCoherator T n X₁ :=
      fun hf => hX (formalGen_of_stageLeg_eq hΘ hA χ P s hleg₁ hf)
    have hq₁ : (stageAncestry hΘ hA χ P s m₁).key (@PresentedExt.RelCellularGen.level Θ M base P s) X₁ S = q :=
      Eq.trans (key_eq_of_stageLeg_eq hΘ hA χ P s X X₁ hleg₁ S) hq
    have hc₁ := Stage.facesCompatible_of_reads hΘ (stage hΘ hA χ P s m₁).fromCoherator (stage hΘ hA χ P s m₁).fillers
      (stage_isSound hΘ hA χ P s m₁).consistent X₁ S hreads₁
    have hV := Stage.next_verticalFiller_isSome hΘ hA (stage hΘ hA χ P s m₁) X₁ hX₁ S hc₁
    have hleg₁' : (stageLeg hΘ hA χ P s (m₁ + 1)).gen ((stageStep hΘ hA χ P s m₁).gen X₁) = (stageLeg hΘ hA χ P s
        r).gen X :=
      Eq.trans (stageLeg_gen_succ hΘ hA χ P s m₁ X₁) hleg₁
    refine ⟨?_, fun _ => ⟨m₁ + 1, (stageStep hΘ hA χ P s m₁).gen X₁, hleg₁', hV⟩⟩
    -- Step 4: the reads of kinds (ii) and (iii) of `(X₁, S)` at the stage `m₁` have smaller keys
    -- (`prop:reads-precede` (b) and (c); part (c) uses that `X₁` has an ancestor, by exactness of `α_{m₁}`), so `Φ_∞`
    -- is defined at their images by part (1) of the induction hypothesis. `lem:reads-later` (b) gives a stage `m₂`
    -- and a generator `X₂` of `𝓝_{m₂}` with `ϖ_{m₂,∞} X₂ = ϖ_{r,∞} X` such that `Φ_{m₂}` is defined at the reads of
    -- `(X₂, S)`, and
    -- `Φ_{m₂+1}` is defined at `(ϖ_{m₂} X₂, S)` (`lem:filler-reads` (c)). This proves part (1).
    have hA₁ : (stageAncestry hΘ hA χ P s m₁).ancestor X₁ ≠ none :=
      fun hn => hX₁ ((stageAncestry_isExact hΘ hA χ P s m₁ X₁).1 hn)
    obtain ⟨m₂, X₂, hleg₂, hreads₂⟩ := exists_stage_reads hΘ hA χ P s m₁ X₁ S hc₁ (readsI m₁ X₁ hq₁ hX₁)
      (fun W S' hr => by
        have hlt := keyLt_read_conj hΘ (@PresentedExt.RelCellularGen.level Θ M base P s) (stageAncestry hΘ hA χ P s m₁)
          hA χ (stage hΘ hA χ P s m₁).fromCoherator (stageAncestry_isExact hΘ hA χ P s m₁) (stage_boundedFaces hΘ hA χ
              P s m₁)
          (stageAncestry_boundedTables hΘ hA χ P s m₁) (stage hΘ hA χ P s m₁).fillers (stage_hasFormalFillers hΘ hA χ P
              s m₁)
          (stage_boundedFillers hΘ hA χ P s m₁) X₁ hX₁ S W S' hr
        rw [hq₁] at hlt
        exact (ih _ hlt m₁ W _ rfl).1)
      (fun hS => by
        have hlt := keyLt_read_enlarged (@PresentedExt.RelCellularGen.level Θ M base P s) (stageAncestry hΘ hA χ P s m₁)
          (stageAncestry_boundedTables hΘ hA χ P s m₁) X₁ hA₁ S X₁ _ ⟨hS, rfl⟩
        rw [hq₁] at hlt
        exact (ih _ hlt m₁ X₁ _ rfl).1)
    have hX₂ : ¬ AraCoherator.FormalGen (stage hΘ hA χ P s m₂).fromCoherator T n X₂ :=
      fun hf => hX₁ (formalGen_of_stageLeg_eq hΘ hA χ P s hleg₂ hf)
    have hdef := Stage.next_fillers_isSome hΘ hA (stage hΘ hA χ P s m₂) (stage_isSound hΘ hA χ P s m₂) X₂ hX₂ S hreads₂
    have hleg₂' : (stageLeg hΘ hA χ P s (m₂ + 1)).gen ((stageStep hΘ hA χ P s m₂).gen X₂) = (stageLeg hΘ hA χ P s
        r).gen X :=
      Eq.trans (stageLeg_gen_succ hΘ hA χ P s m₂ X₂) (Eq.trans hleg₂ hleg₁)
    exact (fillers_isSome_iff hΘ hA χ P s r X S).2 ⟨m₂ + 1, (stageStep hΘ hA χ P s m₂).gen X₂, hleg₂', hdef⟩

/-- **Every marked generator receives a filler**, part (a) (blueprint `thm:vertical-total` (a)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `λ : Θ → M` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism by a cellular tower, and `s` a family of globular sum structures on the arities of the generators of
`P`. Then the filler set `Φ_∞` of the vertical extension `𝓝(𝓜)` is defined at every marked generator `(X, S)` of
`𝓝(𝓜)`, with `X ∈ Gen_{T,n}` and `S` a marking of `T` (`def:filler-set-defined-everywhere`). -/
theorem fillers_isSome : (fillers hΘ hA χ P s).IsTotal := by
  intro T n X S
  obtain ⟨r, X₀, hX₀⟩ := exists_stageLeg_gen hΘ hA χ P s X
  subst hX₀
  exact (eventually_defined hΘ hA χ P s _ r X₀ S rfl).1

/-- **Every marked generator receives a filler**, part (b) (blueprint `thm:vertical-total` (b)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an
admissible contraction of `𝓐`, `λ : Θ → M` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism by a cellular tower, and `s` a family of globular sum structures on the arities of the generators of
`P`. Let `r ≥ 0`, let `X ∈ Gen_{T,n}` be a generator of the stage `𝓝_r` that is not a formal coherence of `𝓝_r`, and
let `S` be a marking of `T`. Then there are `m ≥ 0` and a generator `X' ∈ Gen_{T,n}` of `𝓝_m` with
`ϖ_{m,∞} X' = ϖ_{r,∞} X` such that the vertical filler `V_m(X', S)` is defined. The stage and the generator are named
through the legs (`rem:reads-later-legs`). -/
theorem exists_verticalFiller (r : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n)
    (hX : ¬ AraCoherator.FormalGen (stage hΘ hA χ P s r).fromCoherator T n X) (S : T.Marking) :
    ∃ (m : Nat) (X' : (stage hΘ hA χ P s m).ext.Gen T n),
      (stageLeg hΘ hA χ P s m).gen X' = (stageLeg hΘ hA χ P s r).gen X ∧ ((stage hΘ hA χ P s m).verticalFiller X'
          S).isSome :=
  (eventually_defined hΘ hA χ P s _ r X S rfl).2 hX

end VerticalExt

end HomotopyHypothesis.Globular
