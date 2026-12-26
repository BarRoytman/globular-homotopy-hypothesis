import HomotopyHypothesis.VerticalTable.ValuesClosed

/-!
# Elementary expansions

This file formalizes the second subsection of the blueprint section "Elementary expansions and the
straightening homotopy" (`sec:verticaltable-straightening`): the lemma on elementary expansions
(`lem:expansion`: part (a) is `isCompatibleAtFaces_freeFace`, part (b) is
`isCompatibleAtFaces_expandingCell`). The other declarations are steps of its proof. The file
`StraighteningCompatible.lean` applies `lem:expansion` at every mark of dimension greater than
`ℓ(S)`.

Throughout, `(Z, A)` is a pair over a presented extension `E` relative to a model `B` (a pair of
complexes when `B` is the empty model), `D = (f₀, f₁, x)` is a
cylinder datum for it in a model `Y` (the Lean argument is `d`), and `D̂(z)` is its value at `z`
relative to a filler set `Φ`. The lemma `lem:expansion` extends the compatibility of `D` at the
attached cells `z_a` with `a` in a closed set `G ⊇ A` of indices over an elementary expansion of the
submodel `Z_G`: attached cells `e₀` of dimension `k` and `e₁` of dimension `k + 1` such that the
index of `e₀` is not in `G`, `t(e₁) = e₀`, and `P = s(e₁)` lies in `Z_G`. The values it prescribes
at `e₀` and at `e₁` are the fourth side `side(f₁(e₁), M, ē)` and the cancellation cell
`cancel_□(f₁(e₁), M, ē)` of the square of `def:square`, where `ē = f₀(e₁)^{D̂,e₁}_{<k}` is the
conjugate of `f₀(e₁)` along `e₁` by the values of `D` below `k`, and `M = D̂(P)` is absent when the
value at `P` is undefined.

The formalized proof, which the blueprint proof describes, has two points of note (`rem:expansion`).
1. It uses the hypothesis `A ⊆ G` to place `e₀` outside `Z_A`.
2. Step 1 of the proof shows that `a₀ ∉ A`, since `a₀ ∉ G`, and that `a₁ ∉ A`, since otherwise `e₁`
   and its target `e₀` would lie in `Z_A`; it does not show that `a₁ ∉ G`. Steps 2 and 3 of the
   blueprint proof are `freeFace_faces`, `conjByValues_src_tgt` and `freeFace_square`.

## Background

The notions of presented extensions, pairs relative to a model, closed sets of indices, cylinder data,
filler sets, values and compatibility used here are recalled in the module docstring of
`VerticalTable/ValuesClosed.lean`. From `VerticalTable/Squares.lean` (`def:square`):
`O.fourthSide Y c b a` is the fourth side `side(c, b, a) = (c ∗_j b) ∗_j a⁻¹` (`c ∗_j a⁻¹` when
`b = none`), and `VerticalTable.squareCancellationCell χ ι Y c b a` is the cancellation cell
`cancel_□(c, b, a)` of the square, formed with `O^υ`. The term `DefinedAtFaces hΘ Φ P` says that `Φ`
is defined at the faces of `(Z, A)` (`def:defined-at-faces`), and `cellFace _ hi ε z` is the face
`s_i(z)` or `t_i(z)` of a cell `z` (`def:iterated-face`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-- Steps 1 and 2 of the proof of `lem:expansion`, for arbitrary composition operations `O`, under
the hypotheses of `isCompatibleAtFaces_freeFace` that do not mention the prescribed values, with `e₀`
given as `t(e₁)` and `P = s(e₁)`: the cell `t(e₁)` lies outside `Z_A`; `D` is compatible at every
face of `e₁` of dimension less than `k` that lies outside `Z_A`; and if `P` lies outside `Z_A`, then
`D̂(P)` is defined and `D` is compatible at `P` and its faces. -/
theorem freeFace_faces (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext B} (hdef : DefinedAtFaces hΘ Φ P) {Y : Mod E.ext} (d : PairCylDatum P Y)
    {G : P.cx.pres.Idx → Prop} (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a)
    (hd : ∀ a, G a → ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2) {k : Nat}
    {a₀ a₁ : P.cx.pres.Idx} {e₁ : P.cx.model.val.Cell (k + 1)}
    (h₀ : ¬ G a₀) (he₀ : P.cx.pres.cellOf a₀ = ⟨k, P.cx.model.val.tgt e₁⟩)
    (he₁ : P.cx.pres.cellOf a₁ = ⟨k + 1, e₁⟩)
    (hP : (P.cx.pres.submodelOn G).mem _ (P.cx.model.val.src e₁)) :
    ¬ P.Mem (P.cx.model.val.tgt e₁) ∧
      (∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
        (hy : ¬ P.Mem (cellFace P.cx.model.val (Nat.lt_trans hi (Nat.lt_succ_self k)) ε e₁)),
        d.IsCompatibleAt O (value hΘ Φ d) _ hy) ∧
      (¬ P.Mem (P.cx.model.val.src e₁) → (value hΘ Φ d (P.cx.model.val.src e₁)).isSome ∧
        IsCompatibleAtFaces hΘ Φ d (P.cx.model.val.src e₁)) := by
  -- Step 1: the cell `t(e₁) = z_{a₀}` lies outside `Z_A`. Otherwise `a₀ ∈ A`
  -- (`cor:cell-in-submodel-on` for the closed set `A`), and `A ⊆ G` contradicts `a₀ ∉ G`.
  have hz₀ : ¬ P.Mem (P.cx.pres.cellOf a₀).2 := fun hm =>
    h₀ (hle a₀ ((P.cx.pres.cellOf_mem_submodelOn_iff (E.isCellular hΘ) P.closed a₀).mp hm))
  have hout₀ : ¬ P.Mem (P.cx.model.val.tgt e₁) :=
    P.not_mem_of_eq (s := ⟨k, P.cx.model.val.tgt e₁⟩) he₀.symm hz₀
  -- Step 2: the index `a₁` is not in `A`, since otherwise `e₁`, and with it its target, would lie
  -- in `Z_A`.
  have ha₁ : ¬ P.sub a₁ := by
    intro ha
    have hm := P.cx.pres.cellOf_mem_submodelOn (S := P.sub) ha
    rw [he₁] at hm
    exact hout₀ ((P.cx.pres.submodelOn P.sub).restrict_mem _ hm)
  -- Step 3: since `Φ` is defined at the faces of `(Z, A)` and `a₁ ∉ A`, it is defined at the
  -- occurrences of every proper face of `z_{a₁} = e₁`.
  have hocc := hdef a₁ ha₁
  rw [he₁] at hocc
  -- Step 4: at a proper face of `e₁` that lies in `Z_G` and outside `Z_A`, the value is defined and
  -- `D` is compatible there and at its faces (`lem:values-defined-closed`).
  have hface : ∀ (i : Nat) (hi : i < k + 1) (ε : Globe.Face),
      (P.cx.pres.submodelOn G).mem _ (cellFace P.cx.model.val hi ε e₁) →
      ∀ hy : ¬ P.Mem (cellFace P.cx.model.val hi ε e₁),
      (value hΘ Φ d (cellFace P.cx.model.val hi ε e₁)).isSome ∧
        IsCompatibleAtFaces hΘ Φ d (cellFace P.cx.model.val hi ε e₁) := by
    intro i hi ε hyG hy
    have hr := isCompatibleAtFaces_of_mem_closed hΘ Φ hΦ d hG hd _ hyG hy
    have hs := hr.1.mpr (fun W u hsub hout => hocc i hi ε W u hsub hout)
    exact ⟨hs, hr.2 hs⟩
  refine ⟨hout₀, fun i hi ε hy => ?_, hface k (Nat.lt_succ_self k) Globe.Face.sigma hP⟩
  -- Step 5: a face of `e₁` of dimension less than `k` is a face of `P` (`lem:iterated-face-face`),
  -- so it lies in `Z_G` with `P`.
  have hff : cellFace P.cx.model.val hi ε (P.cx.model.val.src e₁)
      = cellFace P.cx.model.val (Nat.lt_trans hi (Nat.lt_succ_self k)) ε e₁ :=
    cellFace_cellFace P.cx.model.val hi (Nat.lt_succ_self k) ε Globe.Face.sigma e₁
  have hyG : (P.cx.pres.submodelOn G).mem _
      (cellFace P.cx.model.val (Nat.lt_trans hi (Nat.lt_succ_self k)) ε e₁) := by
    rw [← hff]
    exact (P.cx.pres.submodelOn G).restrict_mem _ hP
  exact (hface i _ ε hyG hy).2.1 hy

/-- Part (b) of `lem:conjugate-faces` for the conjugate `ē = f₀(e₁)^{D̂,e₁}_{<k}` of `f₀(e₁)` along a
`(k+1)`-cell `e₁` of `Z` by the values of `D` below `k`, used in Step 3 of the proof of
`lem:expansion`: if `D` is compatible at every face of `e₁` of dimension less than `k` that lies
outside `Z_A`, then `s(ē) = (f₀(s e₁))^{D̂}` and `t(ē) = (f₀(t e₁))^{D̂}`, the conjugates along
`s(e₁)` and along `t(e₁)`. -/
theorem conjByValues_src_tgt (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {P : ComplexPair E.ext B}
    {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat} (e₁ : P.cx.model.val.Cell (k + 1))
    (hc : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (hy : ¬ P.Mem (cellFace P.cx.model.val (Nat.lt_trans hi (Nat.lt_succ_self k)) ε e₁)),
      d.IsCompatibleAt O (value hΘ Φ d) _ hy) :
    Y.val.src (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k))
        = conjugate O (globCells P.cx.model.val) (globSub (P.cx.pres.submodelOn P.sub)) Y
          (P.cx.model.val.src e₁) (d.bot.app _ (P.cx.model.val.src e₁))
          (fun _ _ v _ => (value hΘ Φ d v).getD (O.identity Y (d.bot.app _ v))) ∧
      Y.val.tgt (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k))
        = conjugate O (globCells P.cx.model.val) (globSub (P.cx.pres.submodelOn P.sub)) Y
          (P.cx.model.val.tgt e₁) (d.bot.app _ (P.cx.model.val.tgt e₁))
          (fun _ _ v _ => (value hΘ Φ d v).getD (O.identity Y (d.bot.app _ v))) := by
  have hmid := fun ε => cellFace_conjugateUpTo_mid (O := O) (W := globCells P.cx.model.val)
    (A := globSub (P.cx.pres.submodelOn P.sub)) Y (f₀ := fun _ z => d.bot.app _ z)
    (f₁ := fun _ z => d.top.app _ z)
    (h := fun _ z _ => (value hΘ Φ d z).getD (O.identity Y (d.bot.app _ z)))
    (fun _ _ hv => d.agree_mem hv) (Nat.le_refl (k + 1)) (Nat.le_succ k) e₁
    (fun i hi ε hy => Exists.elim (hc i hi ε hy) (fun _ hv => hv.2)) (d.bot.app _ e₁)
    (fun i hi ε => (cellFace_map d.bot hi ε e₁).symm) (Nat.le_refl k) (Nat.le_refl k)
    (Nat.lt_succ_self k) ε
  exact ⟨hmid Globe.Face.sigma, hmid Globe.Face.tau⟩

/-- Step 3 of the proof of `lem:expansion`, under the hypotheses of `freeFace_faces`, with
`P = s(e₁)` and `ē = f₀(e₁)^{D̂,e₁}_{<k}`: if `D̂(P) = M` is defined, then `M` runs from `s(ē)` to
`s(f₁(e₁))`; if `D̂(P)` is undefined, then `s(ē) = s(f₁(e₁))`. These are the hypotheses of
`lem:square` for the sides `ē`, `D̂(P)` and `f₁(e₁)`. -/
theorem freeFace_square (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext B} (hdef : DefinedAtFaces hΘ Φ P) {Y : Mod E.ext} (d : PairCylDatum P Y)
    {G : P.cx.pres.Idx → Prop} (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a)
    (hd : ∀ a, G a → ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2) {k : Nat}
    {a₀ a₁ : P.cx.pres.Idx} {e₁ : P.cx.model.val.Cell (k + 1)}
    (h₀ : ¬ G a₀) (he₀ : P.cx.pres.cellOf a₀ = ⟨k, P.cx.model.val.tgt e₁⟩)
    (he₁ : P.cx.pres.cellOf a₁ = ⟨k + 1, e₁⟩)
    (hP : (P.cx.pres.submodelOn G).mem _ (P.cx.model.val.src e₁)) :
    (∀ b', value hΘ Φ d (P.cx.model.val.src e₁) = some b' →
      Y.val.src b' = Y.val.src (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k
        (Nat.le_succ k)) ∧ Y.val.tgt b' = Y.val.src (d.top.app _ e₁)) ∧
    (value hΘ Φ d (P.cx.model.val.src e₁) = none →
      Y.val.src (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k))
        = Y.val.src (d.top.app _ e₁)) := by
  have hf := freeFace_faces hΘ Φ hΦ hdef d hG hle hd h₀ he₀ he₁ hP
  have hconj := conjByValues_src_tgt hΘ Φ d e₁ hf.2.1
  have hgs : d.top.app _ (P.cx.model.val.src e₁) = Y.val.src (d.top.app _ e₁) :=
    cellFace_map d.top (Nat.lt_succ_self k) Globe.Face.sigma e₁
  refine ⟨fun b' hb' => ?_, fun hnone => ?_⟩
  · -- Step 1: if `D̂(P) = M`, then `P` lies outside `Z_A` (`lem:pair-values-unfold` (a)), and `M`
    -- runs from `(f₀(P))^{D̂} = s(ē)` to `f₁(P) = s(f₁(e₁))`, by compatibility at `P`.
    by_cases hm : P.Mem (P.cx.model.val.src e₁)
    · exact absurd (isSome_of_eq_some hb') (not_isSome_of_eq_none (value_of_mem hΘ Φ d hm))
    · refine Exists.elim ((hf.2.2 hm).2.1 hm) (fun v hv => ?_)
      have hvb : v = b' := Option.some.inj (Eq.trans hv.1.symm hb')
      subst hvb
      exact ⟨Eq.trans (Eq.trans (congrArg (fun t => Y.val.src (Option.getD t _)) hv.1.symm) hv.2.1)
          hconj.1.symm,
        Eq.trans (Eq.trans (congrArg (fun t => Y.val.tgt (Option.getD t _)) hv.1.symm) hv.2.2) hgs⟩
  · -- Step 2: if `D̂(P)` is undefined, then `P` lies in `Z_A` (by `freeFace_faces`), and
    -- `(f₀(P))^{D̂} = f₀(P) = f₁(P)` (`lem:conjugate-in-sub`, `lem:pair-cylinder-datum` (a)).
    by_cases hm : P.Mem (P.cx.model.val.src e₁)
    · have hin := conjugateUpTo_of_mem (O := O) (W := globCells P.cx.model.val)
        (A := globSub (P.cx.pres.submodelOn P.sub)) Y (Nat.le_refl k) hm
        (d.bot.app _ (P.cx.model.val.src e₁))
        (fun _ _ v _ => (value hΘ Φ d v).getD (O.identity Y (d.bot.app _ v))) k (Nat.le_refl k)
      exact Eq.trans hconj.1 (Eq.trans hin (Eq.trans (d.agree_mem hm) hgs))
    · exact absurd (hf.2.2 hm).1 (not_isSome_of_eq_none hnone)

/-- **Elementary expansions**, part (a), the free face (blueprint `lem:expansion` (a)). Let
`Θ` be a globular completion, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of
`𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with
morphism of globular extensions `υ`, and `Φ` a consistent filler set on `E` for the operations
`O^υ`; composites and reversals are those of `O^υ`, and values and compatibility are relative to
`Φ`. Let `B` be a model of `E` and `(Z, A)` a pair over `E` relative to `B` with presentation `Q` and
attached cells `z_a`,
such that `Φ` is defined at the faces of `(Z, A)`. Let `Y` be a model of `E` and `D = (f₀, f₁, x)` a
cylinder datum for `(Z, A)` in `Y`. Let `G` be a closed set of indices of `Q` with `A ⊆ G` such that
`D` is compatible at `z_a` and its faces for every `a ∈ G` with `a ∉ A`. Let `k ≥ 0`, and let `a₀`
and `a₁` be indices whose attached cells `e₀ = z_{a₀}` and `e₁ = z_{a₁}` have dimensions `k` and
`k + 1`, such that `a₀ ∉ G`, `t(e₁) = e₀`, and `P = s(e₁)` lies in `Z_G`. Let
`ē = f₀(e₁)^{D̂,e₁}_{<k}` be the conjugate of `f₀(e₁)` along `e₁` by the values of `D` below `k`,
and `M` the value `D̂(P)` when it is defined and absent otherwise. If `D̂(e₀)` is defined and
`D̂(e₀) = side(f₁(e₁), M, ē)`, then `D` is compatible at `e₀` and its faces.

The hypothesis `hv₀` passes `D̂(P)` to the fourth side as an element of `Option`, `none` standing for
the absent side `M`. -/
theorem isCompatibleAtFaces_freeFace (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext B} (hdef : DefinedAtFaces hΘ Φ P) {Y : Mod E.ext} (d : PairCylDatum P Y)
    {G : P.cx.pres.Idx → Prop} (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a)
    (hd : ∀ a, G a → ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2) {k : Nat}
    {a₀ a₁ : P.cx.pres.Idx} {e₀ : P.cx.model.val.Cell k} {e₁ : P.cx.model.val.Cell (k + 1)}
    (h₀ : ¬ G a₀) (he₀ : P.cx.pres.cellOf a₀ = ⟨k, e₀⟩) (he₁ : P.cx.pres.cellOf a₁ = ⟨k + 1, e₁⟩)
    (ht : P.cx.model.val.tgt e₁ = e₀) (hP : (P.cx.pres.submodelOn G).mem _ (P.cx.model.val.src e₁))
    (hv₀ : value hΘ Φ d e₀ = some ((AraCoherator.extensionOps χ ι).fourthSide Y (d.top.app _ e₁)
      (value hΘ Φ d (P.cx.model.val.src e₁))
      (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k)))) :
    IsCompatibleAtFaces hΘ Φ d e₀ := by
  -- Step 1: substitute `e₀ = t(e₁)`. By `freeFace_faces`, `conjByValues_src_tgt` and
  -- `freeFace_square`, the cells `ē`, `D̂(P)` and `f₁(e₁)` satisfy the hypotheses of `lem:square`,
  -- and `lem:square` (a) makes the fourth side run from `t(ē) = (f₀(e₀))^{D̂}` to `t(f₁(e₁))`.
  subst ht
  have hf := freeFace_faces hΘ Φ hΦ hdef d hG hle hd h₀ he₀ he₁ hP
  have hconj := conjByValues_src_tgt hΘ Φ d e₁ hf.2.1
  have hsq := (AraCoherator.extensionOps χ ι).fourthSide_src_tgt Y
    (freeFace_square hΘ Φ hΦ hdef d hG hle hd h₀ he₀ he₁ hP).1
    (freeFace_square hΘ Φ hΦ hdef d hG hle hd h₀ he₀ he₁ hP).2
  refine ⟨fun _ => ⟨_, hv₀, ?_, ?_⟩, fun i hi ε hy => ?_⟩
  · -- Step 2: so the value at `e₀` runs from `(f₀(e₀))^{D̂}` to `t(f₁(e₁)) = f₁(e₀)`, which is
    -- compatibility at `e₀`.
    exact Eq.trans (congrArg (fun t => Y.val.src (Option.getD t _)) hv₀) (Eq.trans hsq.1 hconj.2)
  · exact Eq.trans (congrArg (fun t => Y.val.tgt (Option.getD t _)) hv₀)
      (Eq.trans hsq.2 (cellFace_map d.top (Nat.lt_succ_self k) Globe.Face.tau e₁).symm)
  · -- Step 3: a face of `e₀` of dimension less than `k` is a face of `e₁`
    -- (`lem:iterated-face-face`), at which `freeFace_faces` gives compatibility.
    have heq : cellFace P.cx.model.val hi ε (P.cx.model.val.tgt e₁)
        = cellFace P.cx.model.val (Nat.lt_trans hi (Nat.lt_succ_self k)) ε e₁ :=
      cellFace_cellFace P.cx.model.val hi (Nat.lt_succ_self k) ε Globe.Face.tau e₁
    revert hy
    rw [heq]
    exact hf.2.1 i hi ε

/-- **Elementary expansions**, part (b), the expanding cell (blueprint `lem:expansion` (b)). Let `Θ`,
`E`, `ι`, `υ`, `Φ`, `(Z, A)`, `Y`, `D = (f₀, f₁, x)`, `G`, `k`, `a₀`, `a₁`, `e₀`, `e₁`, `P`, `ē` and
`M` be as in `isCompatibleAtFaces_freeFace`, with all its hypotheses: `Φ` is consistent and defined at the
faces of `(Z, A)`, `G ⊇ A` is closed and `D` is compatible at `z_a` and its faces for every `a ∈ G`
with `a ∉ A`, `a₀ ∉ G`, `t(e₁) = e₀`, `P` lies in `Z_G`, and `D̂(e₀) = side(f₁(e₁), M, ē)`. If
moreover `D̂(e₁)` is defined and `D̂(e₁) = cancel_□(f₁(e₁), M, ē)`, the cancellation cell of the
square (`def:square`), then `D` is compatible at `e₁` and its faces. -/
theorem isCompatibleAtFaces_expandingCell (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ)
    {P : ComplexPair E.ext B} (hdef : DefinedAtFaces hΘ Φ P) {Y : Mod E.ext} (d : PairCylDatum P Y)
    {G : P.cx.pres.Idx → Prop} (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a)
    (hd : ∀ a, G a → ¬ P.sub a → IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2) {k : Nat}
    {a₀ a₁ : P.cx.pres.Idx} {e₀ : P.cx.model.val.Cell k} {e₁ : P.cx.model.val.Cell (k + 1)}
    (h₀ : ¬ G a₀) (he₀ : P.cx.pres.cellOf a₀ = ⟨k, e₀⟩) (he₁ : P.cx.pres.cellOf a₁ = ⟨k + 1, e₁⟩)
    (ht : P.cx.model.val.tgt e₁ = e₀) (hP : (P.cx.pres.submodelOn G).mem _ (P.cx.model.val.src e₁))
    (hv₀ : value hΘ Φ d e₀ = some ((AraCoherator.extensionOps χ ι).fourthSide Y (d.top.app _ e₁)
      (value hΘ Φ d (P.cx.model.val.src e₁))
      (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k))))
    (hv₁ : value hΘ Φ d e₁ = some (VerticalTable.squareCancellationCell χ ι Y (d.top.app _ e₁)
      (value hΘ Φ d (P.cx.model.val.src e₁))
      (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k)))) :
    IsCompatibleAtFaces hΘ Φ d e₁ := by
  -- Step 1: substitute `e₀ = t(e₁)`. Compatibility at `e₀` is part (a); by `lem:square` (b) the
  -- cancellation cell runs from `(D̂(e₀) ∗_k ē) ∗_k M⁻¹`, the last composite a right composite and
  -- left out when `M` is absent, to `f₁(e₁)`.
  subst ht
  have hf := freeFace_faces hΘ Φ hΦ hdef d hG hle hd h₀ he₀ he₁ hP
  have h0 := isCompatibleAtFaces_freeFace hΘ χ ι Φ hΦ hdef d hG hle hd h₀ he₀ he₁ rfl hP hv₀
  have hsq := freeFace_square hΘ Φ hΦ hdef d hG hle hd h₀ he₀ he₁ hP
  -- Step 2: the conjugate `(f₀(e₁))^{D̂}` is step `k` of the conjugate along `e₁` applied to `ē`
  -- (`def:conjugate-step`). Its left factor is over `t(e₁) = e₀`, which lies outside `Z_A`, so it
  -- sends `ē` to `D̂(e₀) ∗_k ē`.
  have hL := Eq.trans (conjLeft_of_not_mem (O := AraCoherator.extensionOps χ ι)
    (W := globCells P.cx.model.val) (A := globSub (P.cx.pres.submodelOn P.sub)) Y
    (Nat.lt_succ_self k) (P.cx.model.val.tgt e₁) hf.1
    (fun _ => (value hΘ Φ d (P.cx.model.val.tgt e₁)).getD
      ((AraCoherator.extensionOps χ ι).identity Y (d.bot.app _ (P.cx.model.val.tgt e₁))))
    (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k)))
    (congrArg (fun t => (AraCoherator.extensionOps χ ι).whiskerL Y (Nat.lt_succ_self k)
      (Option.getD t ((AraCoherator.extensionOps χ ι).identity Y
        (d.bot.app _ (P.cx.model.val.tgt e₁))))
      (conjByValues hΘ Φ d (Nat.le_refl _) e₁ (d.bot.app _ e₁) k (Nat.le_succ k))) hv₀)
  generalize hbv : value hΘ Φ d (P.cx.model.val.src e₁) = b at hv₀ hv₁ hsq hL
  have hcan := VerticalTable.squareCancellationCell_src_tgt hΘ hA χ ι Y hsq.1 hsq.2
  refine ⟨fun _ => ⟨_, hv₁, Eq.trans (congrArg (fun t => Y.val.src (Option.getD t _)) hv₁)
    (Eq.trans hcan.1 ?_), Eq.trans (congrArg (fun t => Y.val.tgt (Option.getD t _)) hv₁) hcan.2⟩,
    fun i hi ε hy => ?_⟩
  · -- Step 3: the right factor, over `P`, is left out when `P` lies in `Z_A`, where `M` is absent;
    -- otherwise `M = D̂(P)` is defined (`freeFace_faces`) and the factor sends a cell `y` to the
    -- right composite `y ∗_k M⁻¹`.
    by_cases hm : P.Mem (P.cx.model.val.src e₁)
    · have hb : b = none := Eq.trans hbv.symm (value_of_mem hΘ Φ d hm)
      subst hb
      exact Eq.trans hL.symm (conjRight_of_mem Y (Nat.lt_succ_self k) _ hm _ _).symm
    · refine Exists.elim (exists_eq_some_of_isSome (hf.2.2 hm).1) (fun M hM => ?_)
      have hb : b = some M := Eq.trans hbv.symm hM
      subst hb
      refine Eq.trans ?_ (conjRight_of_not_mem Y (Nat.lt_succ_self k) _ hm _ _).symm
      exact congr (congrArg (fun t r => (AraCoherator.extensionOps χ ι).whiskerR Y
          (Nat.lt_succ_self k) t r) hL.symm)
        (congrArg (fun t => (AraCoherator.extensionOps χ ι).reversal Y (Option.getD t
          ((AraCoherator.extensionOps χ ι).identity Y (d.bot.app _ (P.cx.model.val.src e₁)))))
          hM.symm)
  · -- Step 4: the proper faces of `e₁` outside `Z_A`: those of dimension less than `k` by
    -- `freeFace_faces`, `P` by compatibility at `P`, and `e₀` by part (a).
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hik => exact hf.2.1 i hik ε hy
    | inr hik =>
      subst hik
      cases ε with
      | sigma => exact (hf.2.2 hy).2.1 hy
      | tau => exact h0.1 hy

end HomotopyHypothesis.Globular.FillerSet
