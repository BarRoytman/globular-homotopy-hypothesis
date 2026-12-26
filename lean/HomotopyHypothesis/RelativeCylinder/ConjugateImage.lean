import HomotopyHypothesis.RelativeCylinder.ConjugateNatural
import HomotopyHypothesis.AraCoherator.ImageComposites

/-!
# Conjugates for the image of composition operations

Let `σ : E → E'` be a morphism of globular extensions, `O` composition operations on `E`, `W` a
globular set, `A` a sub-presheaf of `W` and `Y` a model of `E'`. This file proves that the partial
conjugates formed in `Y` with the image operations `σ_♯O` are the partial conjugates formed in the
restriction `σ^*Y` with `O`, read back as cells of `Y`, and that a family of middle cells is
compatible at a cell for `σ_♯O` in `Y` if and only if it is compatible there for `O` in `σ^*Y`
(blueprint `lem:conjugate-image`, in the section "Conjugates", `sec:relcylinders-conjugates`).

The proofs follow the blueprint, with two differences. First, on paper a cell `c` of `Y` is also
the cell `c̄` of `σ^*Y`; in Lean the two are elements of different types, related by
`Presheaf.cellToRestrict` and its inverse `Presheaf.cellOfRestrict` (`rem:cell-to-restrict-encoding`),
so each statement reads the cells of `Y` in `σ^*Y` and the result back in `Y`. Second, the two cases
of the induction step in the proof of part (a), the left factor and the right factor, are the
theorems `conjLeft_image` and `conjRight_image`, and the step is `conjStep_image`. Each of them
takes as hypotheses the conditions under which the composites of the step are composable; in the
induction these are derived from part (b) of `lem:conjugate-faces` (`cellFace_conjugateUpTo_mid`)
through the one-step lemmas `conjStep_composable_left` and `conjStep_composable_right`, the equations of
`lem:conjugate-composable`, which is not applied.

The main declarations are `conjugateUpTo_image` (part (a) of `lem:conjugate-image`) and
`isCompatibleAt_image_iff` (part (b)).

## Background

For a morphism of globular extensions `σ : E → E'`, the image `σ_♯O` of composition operations `O`
on `E` (`CompositionOps.image`, `def:ops-image`, in `AraCoherator/Images.lean`) are the
composition operations on `E'` whose whiskering, reversal and identity operations are the images
under `σ` of those of `O`. The restriction of a model `Y` of `E'` is the model `σ^*Y` of `E`
(`restrictModel σ Y`, `def:restrict-model`, in `Restriction/Restrict.lean`); it has the same
`n`-cells as `Y`, and `Presheaf.cellToRestrict σ Y.val c` is the `n`-cell `c` of `Y` read as the
`n`-cell `c̄` of `σ^*Y`, with inverse `Presheaf.cellOfRestrict σ Y.val` (`def:cell-to-restrict` and
`lem:cell-to-restrict-inv`, in `Globular/RestrictCell.lean`).

Recall from `ConjugateDefs.lean` the conjugates of `sec:relcylinders-conjugates`. A family of middle
cells `h` assigns to every `k`-cell `v` of `W` outside `A` a `(k+1)`-cell `h(v)` of `Y`. For `j < b`,
the left factor over a `j`-cell `u` of `W` by a `(j+1)`-cell `m` sends a `b`-cell `y` to the
composite `m ∗_j y`, and the right factor over a `j`-cell `v` by `m` sends `y` to `y ∗_j m⁻¹`
(`conjLeft`, `conjRight`, `def:conjugate-step`); each returns `y` itself when the cell of `W` lies in
`A` or when the two cells are not composable. For an `n`-cell `w` of `W` and a `b`-cell `x` of `Y`
with `n ≤ b`, the partial conjugates are `x_0 = x` and, for `j < n`, the image `x_{j+1}` of `x_j`
under step `j`: the left factor over `t_j(w)` by `h(t_j(w))`, followed by the right factor over
`s_j(w)` by `h(s_j(w))` (`conjStep`, `conjugateUpTo`, `def:conjugate-along`). For graded maps
`f₀, f₁ : W → Y`, the family `h` is compatible at a `k`-cell `v` outside `A` (`IsCompatibleAt`,
`def:compatible-at`) when the source of `h(v)` is the conjugate of `f₀(v)` along `v` by `h` and the
target of `h(v)` is `f₁(v)`. Each of these notions is formed with composition operations, which are
the first explicit argument of the Lean declaration.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension} (O : CompositionOps E) (σ : GlobularFunctor E E')
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

/-- Case (1) of the induction step in the proof of `lem:conjugate-image` (a): the left factor over
`u` by `m`, formed with `σ_♯O` in `Y`, is the left factor over `u` by `m̄`, formed with `O` in
`σ^*Y` and read back in `Y`, provided that `s(m) = t_j(y)` whenever `u` lies outside `A`. -/
theorem conjLeft_image (Y : Mod E') {j b : Nat} (hj : j < b) (u : W.obj j)
    (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (y : Y.val.Cell b)
    (hc : ∀ hu : ¬ A.mem j u, Y.val.src (m hu) = cellFace Y.val hj Globe.Face.tau y) :
    conjLeft (O.image σ) W A Y hj u m y
      = Presheaf.cellOfRestrict σ Y.val (conjLeft O W A (restrictModel σ Y) hj u
          (fun hu => Presheaf.cellToRestrict σ Y.val (m hu)) (Presheaf.cellToRestrict σ Y.val y)) := by
  by_cases hu : A.mem j u
  -- `u` lies in `A`: both left factors return their argument, and `y` is `ȳ` read back in `Y`.
  · refine Eq.trans (conjLeft_of_mem Y hj u hu m y) ?_
    refine Eq.trans (Presheaf.cellOfRestrict_cellToRestrict σ Y.val y).symm ?_
    exact congrArg (Presheaf.cellOfRestrict σ Y.val)
      (conjLeft_of_mem (O := O) (restrictModel σ Y) hj u hu _ _).symm
  -- `u` lies outside `A`: both factors are composites, compared by `lem:ops-image-composites` (a).
  · refine Eq.trans (conjLeft_of_not_mem Y hj u hu m y) ?_
    refine Eq.trans (O.image_whiskerL σ Y hj (m hu) y (hc hu)) ?_
    exact congrArg (Presheaf.cellOfRestrict σ Y.val)
      (conjLeft_of_not_mem (O := O) (restrictModel σ Y) hj u hu
        (fun hu => Presheaf.cellToRestrict σ Y.val (m hu)) (Presheaf.cellToRestrict σ Y.val y)).symm

/-- Case (2) of the induction step in the proof of `lem:conjugate-image` (a): the right factor over
`v` by `m`, formed with `σ_♯O` in `Y`, is the right factor over `v` by `m̄`, formed with `O` in
`σ^*Y` and read back in `Y`, provided that `s_j(y) = s(m)` whenever `v` lies outside `A`. The
blueprint writes this condition as `s_j(y) = t(m⁻¹)`; the two agree by `lem:ops-reversal-faces` (1). -/
theorem conjRight_image (Y : Mod E') {j b : Nat} (hj : j < b) (v : W.obj j)
    (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (y : Y.val.Cell b)
    (hc : ∀ hv : ¬ A.mem j v, cellFace Y.val hj Globe.Face.sigma y = Y.val.src (m hv)) :
    conjRight (O.image σ) W A Y hj v m y
      = Presheaf.cellOfRestrict σ Y.val (conjRight O W A (restrictModel σ Y) hj v
          (fun hv => Presheaf.cellToRestrict σ Y.val (m hv)) (Presheaf.cellToRestrict σ Y.val y)) := by
  by_cases hv : A.mem j v
  -- `v` lies in `A`: both right factors return their argument.
  · refine Eq.trans (conjRight_of_mem Y hj v hv m y) ?_
    refine Eq.trans (Presheaf.cellOfRestrict_cellToRestrict σ Y.val y).symm ?_
    exact congrArg (Presheaf.cellOfRestrict σ Y.val)
      (conjRight_of_mem (O := O) (restrictModel σ Y) hj v hv _ _).symm
  -- `v` lies outside `A`: the reversal `m⁻¹` formed with `σ_♯O`, read in `σ^*Y`, is `m̄⁻¹` formed
  -- with `O` (`lem:ops-image-reversal` (a)), and `lem:ops-image-composites` (b) compares the
  -- composites.
  · refine Eq.trans (conjRight_of_not_mem Y hj v hv m y) ?_
    refine Eq.trans ?_ (congrArg (Presheaf.cellOfRestrict σ Y.val)
      (conjRight_of_not_mem (O := O) (restrictModel σ Y) hj v hv
        (fun hv => Presheaf.cellToRestrict σ Y.val (m hv)) (Presheaf.cellToRestrict σ Y.val y)).symm)
    have hc' : cellFace Y.val hj Globe.Face.sigma y = Y.val.tgt ((O.image σ).reversal Y (m hv)) :=
      Eq.trans (hc hv) ((O.image σ).reversal_tgt Y (m hv)).symm
    have hr : Presheaf.cellToRestrict σ Y.val ((O.image σ).reversal Y (m hv))
        = O.reversal (restrictModel σ Y) (Presheaf.cellToRestrict σ Y.val (m hv)) :=
      Eq.trans (congrArg (Presheaf.cellToRestrict σ Y.val) (O.image_reversal σ Y (m hv)))
        (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _)
    refine Eq.trans (O.image_whiskerR σ Y hj y _ hc') ?_
    exact congrArg (fun t => Presheaf.cellOfRestrict σ Y.val (O.whiskerR (restrictModel σ Y) hj
      (Presheaf.cellToRestrict σ Y.val y) t)) hr

/-- The induction step in the proof of `lem:conjugate-image` (a): step `j` along `w` by `h`, formed
with `σ_♯O` in `Y`, is step `j` along `w` by `h̄`, formed with `O` in `σ^*Y` and read back in `Y`,
provided that both composites of the step are composable in `Y`. These are the hypotheses `hcL`,
the condition of `conjLeft_image` over `t_j(w)`, and `hcR`, the condition of `conjRight_image` over
`s_j(w)` for the image of `y` under the left factor. -/
theorem conjStep_image (Y : Mod E') {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (h : MiddleCells W A Y)
    {j : Nat} (hjn : j < n) (y : Y.val.Cell b)
    (hcL : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w),
      Y.val.src (h j (gsFace W hjn Globe.Face.tau w) hu)
        = cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y)
    (hcR : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w),
      cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma
          (conjLeft (O.image σ) W A Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.tau w)
            (h j (gsFace W hjn Globe.Face.tau w)) y)
        = Y.val.src (h j (gsFace W hjn Globe.Face.sigma w) hv)) :
    conjStep (O.image σ) W A Y hnb w (fun k _ => h k) j hjn y
      = Presheaf.cellOfRestrict σ Y.val (conjStep O W A (restrictModel σ Y) hnb w
          (fun k _ v hv => Presheaf.cellToRestrict σ Y.val (h k v hv)) j hjn
          (Presheaf.cellToRestrict σ Y.val y)) := by
  have hL := conjLeft_image O σ Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.tau w)
    (h j (gsFace W hjn Globe.Face.tau w)) y hcL
  have hR := conjRight_image O σ Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.sigma w)
    (h j (gsFace W hjn Globe.Face.sigma w)) _ hcR
  rw [conjStep_def]
  refine Eq.trans hR ?_
  have hz := Eq.trans (congrArg (Presheaf.cellToRestrict σ Y.val) hL)
    (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _)
  exact congrArg (fun t => Presheaf.cellOfRestrict σ Y.val (conjRight O W A (restrictModel σ Y)
    (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.sigma w)
    (fun hv => Presheaf.cellToRestrict σ Y.val (h j (gsFace W hjn Globe.Face.sigma w) hv)) t)) hz

/-- **Conjugates for the image of composition operations**, part (a) (blueprint
`lem:conjugate-image`). Let `σ : E → E'` be a morphism of globular extensions, `O` composition
operations on `E`, `W` a globular set, `A` a sub-presheaf of `W` and `Y` a model of `E'`. Let
`f₀, f₁ : W → Y` be graded maps with `f₀(v) = f₁(v)` for every cell `v` of `A`, and let `h` be a
family of middle cells without bound in `Y`. Let `n ≤ b` and `d ≤ n` be natural numbers, `w` an
`n`-cell of `W` and `x` a `b`-cell of `Y`, and suppose that
(i) for every `k < d` and every label `ε` such that the face `ε_{k,n}^* w` lies outside `A`, the
family `h` is compatible at `ε_{k,n}^* w` with `f₀` and `f₁` for `σ_♯O` (hypothesis `hc`), and
(ii) `ε_{i,b}^* x = f₀(ε_{i,n}^* w)` for every `i < n` and every label `ε` (hypothesis `hx`).
Then for every `j ≤ d` the partial conjugate `x^{h,w}_{<j}`, formed in `Y` with `σ_♯O`, is the
partial conjugate `x̄^{h̄,w}_{<j}`, formed in `σ^*Y` with `O`, read back as a cell of `Y`.

Here `h̄` is the family `v ↦ h(v)` read in `σ^*Y`, and `fun k _ => h k` is the restriction of `h`
below `n`. -/
theorem conjugateUpTo_image (Y : Mod E') {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt (O.image σ) W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    (j : Nat) (hjd : j ≤ d) :
    conjugateUpTo (O.image σ) W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn)
      = Presheaf.cellOfRestrict σ Y.val (conjugateUpTo O W A (restrictModel σ Y) hnb w
          (Presheaf.cellToRestrict σ Y.val x)
          (fun k _ v hv => Presheaf.cellToRestrict σ Y.val (h k v hv)) j (Nat.le_trans hjd hdn)) := by
  -- Induction on `j ≤ d`, as in the blueprint proof.
  induction j with
  | zero => exact (Presheaf.cellOfRestrict_cellToRestrict σ Y.val x).symm
  | succ j ih =>
    have hjd' : j ≤ d := Nat.le_of_succ_le hjd
    have hjn : j < n := Nat.lt_of_lt_of_le hjd hdn
    -- The composites of step `j` in `Y` are composable (the equations of `lem:conjugate-composable`,
    -- derived here): the faces of
    -- `x_j` in dimension `j` are given by `lem:conjugate-faces` (b), and `h` is compatible at the
    -- faces of `w` in dimension `j` that lie outside `A`.
    have hτ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx hjd' (Nat.le_refl j) hjn
      Globe.Face.tau
    have hσ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx hjd' (Nat.le_refl j) hjn
      Globe.Face.sigma
    have hcu : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w),
        IsCompatibleAt (O.image σ) W A f₀ f₁ h _ hu := fun hu => hc j hjd Globe.Face.tau hu
    have hcv : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w),
        IsCompatibleAt (O.image σ) W A f₀ f₁ h _ hv := fun hv => hc j hjd Globe.Face.sigma hv
    have hcL := conjStep_composable_left Y hnb w hjn _ hτ hcu
    have hcR := conjStep_composable_right Y hnb w hjn _ hτ hσ hcu hcv
    -- Compare the steps, then use the induction hypothesis read in `σ^*Y`.
    have h₁ := conjStep_image O σ Y hnb w h hjn _ hcL hcR
    refine Eq.trans h₁ ?_
    have h₂ := Eq.trans (congrArg (Presheaf.cellToRestrict σ Y.val) (ih hjd'))
      (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _)
    exact congrArg (fun t => Presheaf.cellOfRestrict σ Y.val (conjStep O W A (restrictModel σ Y) hnb w
      (fun k _ v hv => Presheaf.cellToRestrict σ Y.val (h k v hv)) j hjn t)) h₂

/-- **Conjugates for the image of composition operations**, part (b): compatibility (blueprint
`lem:conjugate-image`). Let `σ : E → E'` be a morphism of globular extensions, `O` composition
operations on `E`, `W` a globular set, `A` a sub-presheaf of `W` and `Y` a model of `E'`. Let
`f₀, f₁ : W → Y` be graded maps with `f₀(u) = f₁(u)` for every cell `u` of `A`, let `h` be a family
of middle cells without bound in `Y`, and let `v` be a `k`-cell of `W` outside `A`. Suppose that `h`
is compatible with `f₀` and `f₁` for `σ_♯O` at every proper face of `v` that lies outside `A`
(hypothesis `hcf`), and that `ε_{i,k}^*(f₀(v)) = f₀(ε_{i,k}^* v)` for every `i < k` and every label
`ε` (hypothesis `hf`). Then `h` is compatible at `v` with `f₀` and `f₁`, for `σ_♯O` in `Y`, if and
only if `h̄` is compatible at `v` with `f̄₀` and `f̄₁`, for `O` in `σ^*Y`.

Here `f̄₀`, `f̄₁` and `h̄` are the maps `v ↦ f₀(v)`, `v ↦ f₁(v)` and `v ↦ h(v)` with values read in
`σ^*Y`. -/
theorem isCompatibleAt_image_iff (Y : Mod E') {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    (h : MiddleCells W A Y) {k : Nat} (v : W.obj k)
    (hv : ¬ A.mem k v)
    (hcf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (hu : ¬ A.mem i (gsFace W hi ε v)),
      IsCompatibleAt (O.image σ) W A f₀ f₁ h _ hu)
    (hf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      cellFace Y.val hi ε (f₀ k v) = f₀ i (gsFace W hi ε v)) :
    IsCompatibleAt (O.image σ) W A f₀ f₁ h v hv ↔
      IsCompatibleAt O W A (Y := restrictModel σ Y) (fun k v => Presheaf.cellToRestrict σ Y.val (f₀ k v))
        (fun k v => Presheaf.cellToRestrict σ Y.val (f₁ k v))
        (fun k v hv => Presheaf.cellToRestrict σ Y.val (h k v hv)) v hv := by
  -- Part (a) with `n = b = d = j = k`, `w = v` and `x = f₀(v)`: the conjugate of `f₀(v)` along `v`
  -- formed in `Y` is the one formed in `σ^*Y`, read back in `Y`.
  have hconj := conjugateUpTo_image O σ Y hagree (Nat.le_refl k) (Nat.le_refl k) v hcf (f₀ k v) hf
    k (Nat.le_refl k)
  -- Reading cells in `σ^*Y` commutes with sources and targets (`lem:cell-to-restrict-face`).
  have hs : (restrictModel σ Y).val.src (Presheaf.cellToRestrict σ Y.val (h k v hv))
      = Presheaf.cellToRestrict σ Y.val (Y.val.src (h k v hv)) :=
    Presheaf.cellToRestrict_src σ Y.val (h k v hv)
  have ht : (restrictModel σ Y).val.tgt (Presheaf.cellToRestrict σ Y.val (h k v hv))
      = Presheaf.cellToRestrict σ Y.val (Y.val.tgt (h k v hv)) :=
    Presheaf.cellToRestrict_tgt σ Y.val (h k v hv)
  constructor
  -- Read the two equations of compatibility of `h` at `v` in `σ^*Y`.
  · intro hcomp
    constructor
    · refine Eq.trans hs ?_
      refine Eq.trans (congrArg (Presheaf.cellToRestrict σ Y.val) (Eq.trans hcomp.1 hconj)) ?_
      exact Presheaf.cellToRestrict_cellOfRestrict σ Y.val _
    · exact Eq.trans ht (congrArg (Presheaf.cellToRestrict σ Y.val) hcomp.2)
  -- Conversely, reading cells in `σ^*Y` is injective (`lem:cell-to-restrict-inv`).
  · intro hcomp
    constructor
    · refine Eq.trans ?_ hconj.symm
      refine Presheaf.cellToRestrict_injective σ Y.val ?_
      refine Eq.trans hs.symm (Eq.trans hcomp.1 ?_)
      exact (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _).symm
    · exact Presheaf.cellToRestrict_injective σ Y.val (Eq.trans ht.symm hcomp.2)

end HomotopyHypothesis.Model
