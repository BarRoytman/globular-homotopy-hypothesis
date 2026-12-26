import HomotopyHypothesis.RelativeCylinder.ConjugateSteps
import HomotopyHypothesis.FreeModels.FreeDefs

/-!
# The faces of conjugates

Let `O` be composition operations on a globular extension `E`, `A` a sub-presheaf of a globular set
`W` and `Y` a model of `E`. For `n ≤ b`, an `n`-cell `w` of `W`, a `b`-cell `x` of `Y` and a family
`h` of middle cells, this file computes the faces of the partial conjugates `x^{h,w}_{<j}`. It
formalizes `lem:conjugate-faces-above`, `lem:conjugate-faces` (main result `conjugateUpTo_faces`),
`lem:conjugate-composable` and `cor:conjugate-parallel` (section `sec:relcylinders-conjugates`).

Most statements carry the hypotheses of `lem:conjugate-faces` under the binder names `hagree`, `hc`
and `hx`: graded maps `f₀, f₁ : W → Y` with `f₀(v) = f₁(v)` for every cell `v` of `A` (`hagree`); a
bound `d ≤ n` such that `h` is compatible with `f₀, f₁` at every face `ε_{k,n}^* w` with `k < d`
outside `A` (`hc`); and `ε_{i,b}^* x = f₀(ε_{i,n}^* w)` for all `i < n` and labels `ε` (`hx`). The
proof of `conjugateUpTo_faces` is the blueprint's induction on `j`; its inductive step is split into
five lemmas without blueprint node, on step `j < n` applied to a `b`-cell `y` with
`t_j(y) = (f₀(t_j w))^h` (`hτ`) and `s_j(y) = (f₀(s_j w))^h` (`hσ`), and `h` compatible at those of
`t_j(w)`, `s_j(w)` that lie outside `A` (`hcu`, `hcv`). In `cellFace_conjugateUpTo_above` the
family is a family below `n`; elsewhere a family without bound is restricted as `fun k _ => h k`.

## Background

From `RelativeCylinder/ConjugateDefs.lean`: a family of middle cells without bound
(`def:middle-cells`) assigns to each `k`-cell `v` of `W` outside `A` (`hv : ¬ A.mem k v`) a
`(k+1)`-cell `h k v hv` of `Y`; a family below `n` takes the further argument `k < n`. The left
factor `conjLeft O W A Y hj u m` over a `j`-cell `u` sends `y` to `m ∗_j y` if `u` lies outside `A`
and `s(m) = t_j(y)`, and to `y` otherwise; the right factor `conjRight` sends `y` to `y ∗_j m⁻¹`
under the corresponding conditions. Step `j` along `w` (`conjStep`) is the left factor over `t_j(w)`
by `h(t_j w)`, then the right factor over `s_j(w)` by `h(s_j w)`. The partial conjugate
`x^{h,w}_{<j}` is `conjugateUpTo O W A Y hnb w x h j hj`, and `conjugate O W A Y w x h` is
`(x)^h = x^{h,w}_{<n}` for an `n`-cell `x` (`def:conjugate-along`). A graded map `W → Y` is a
function `GradedMap W Y`; `IsCompatibleAt` says `s(h(v)) = (f₀(v))^h` and
`t(h(v)) = f₁(v)` (`def:compatible-at`). The face `ε_{i,b}^* y` (`s_i(y)` or `t_i(y)`) of label
`ε` (`Globe.Face.sigma`, `Globe.Face.tau`) in dimension `i < b` of a `b`-cell `y` of `Y` is
`cellFace Y.val hib ε y` (`def:iterated-face`, in `Coherator/FacesAndElements.lean`), and that of a
cell `w` of `W` is `gsFace W hin ε w` (`def:gs-faces`). The reversal `m⁻¹` is `O.reversal Y m`
(`def:ops-composites`). A morphism of globular sets `f : W → ι^* Y` into the underlying globular set
`globCells Y.val` (`def:underlying-globular-set`) has the underlying graded map `f.app`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {O : CompositionOps E}
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

/-! ### One step -/

/-- The left composite of step `j` along `w` is composable: under `hτ` and `hcu`, if `t_j(w)` lies
outside `A` then `s(h(t_j w)) = t_j(y)`. -/
theorem conjStep_composable_left (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    {h : MiddleCells W A Y} {n b : Nat} (hnb : n ≤ b)
    (w : W.obj n) {j : Nat} (hjn : j < n) (y : Y.val.Cell b)
    (hτ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y
      = conjugate O W A Y (gsFace W hjn Globe.Face.tau w) (f₀ j (gsFace W hjn Globe.Face.tau w))
          (fun k _ => h k))
    (hcu : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w), IsCompatibleAt O W A f₀ f₁ h _ hu) :
    ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w),
      Y.val.src (h j (gsFace W hjn Globe.Face.tau w) hu)
        = cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y :=
  fun hu => Eq.trans (hcu hu).1 hτ.symm

/-- The right composite of step `j` along `w` is composable: under `hτ`, `hσ`, `hcu` and `hcv`, if
`s_j(w)` lies outside `A`, the image `y'` of `y` under the left factor over `t_j(w)` by `h(t_j w)`
satisfies `s_j(y') = s(h(s_j w))`. -/
theorem conjStep_composable_right (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    {h : MiddleCells W A Y} {n b : Nat} (hnb : n ≤ b)
    (w : W.obj n) {j : Nat} (hjn : j < n) (y : Y.val.Cell b)
    (hτ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y
      = conjugate O W A Y (gsFace W hjn Globe.Face.tau w) (f₀ j (gsFace W hjn Globe.Face.tau w))
          (fun k _ => h k))
    (hσ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma y
      = conjugate O W A Y (gsFace W hjn Globe.Face.sigma w)
          (f₀ j (gsFace W hjn Globe.Face.sigma w)) (fun k _ => h k))
    (hcu : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w), IsCompatibleAt O W A f₀ f₁ h _ hu)
    (hcv : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w), IsCompatibleAt O W A f₀ f₁ h _ hv) :
    ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w),
      cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma
          (conjLeft O W A Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.tau w)
            (h j (gsFace W hjn Globe.Face.tau w)) y)
        = Y.val.src (h j (gsFace W hjn Globe.Face.sigma w) hv) := by
  intro hv
  have h₁ := conjLeft_cellFace_src (O := O) Y (Nat.lt_of_lt_of_le hjn hnb)
    (gsFace W hjn Globe.Face.tau w) (h j (gsFace W hjn Globe.Face.tau w)) y
    (conjStep_composable_left Y hnb w hjn y hτ hcu)
  exact Eq.trans h₁ (Eq.trans hσ (hcv hv).1.symm)

/-- Steps 1 and 2 of the proof of `lem:conjugate-faces`: under `hagree`, `hτ`, `hσ`, `hcu` and
`hcv`, the face of label `ε` in dimension `j` of step `j` along `w` at `y` is `f₁(ε_{j,n}^* w)`. -/
theorem conjStep_cellFace_eq (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b : Nat} (hnb : n ≤ b)
    (w : W.obj n) {j : Nat} (hjn : j < n) (y : Y.val.Cell b)
    (hτ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y
      = conjugate O W A Y (gsFace W hjn Globe.Face.tau w) (f₀ j (gsFace W hjn Globe.Face.tau w))
          (fun k _ => h k))
    (hσ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma y
      = conjugate O W A Y (gsFace W hjn Globe.Face.sigma w)
          (f₀ j (gsFace W hjn Globe.Face.sigma w)) (fun k _ => h k))
    (hcu : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w), IsCompatibleAt O W A f₀ f₁ h _ hu)
    (hcv : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w), IsCompatibleAt O W A f₀ f₁ h _ hv)
    (e : Globe.Face) :
    cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) e (conjStep O W A Y hnb w (fun k _ => h k) j hjn y)
      = f₁ j (gsFace W hjn e w) := by
  have hcL := conjStep_composable_left Y hnb w hjn y hτ hcu
  have hcR := conjStep_composable_right Y hnb w hjn y hτ hσ hcu hcv
  rw [conjStep_def]
  cases e with
  | sigma => -- Step 2: the right factor over `s_j(w)` makes the source `f₁(s_j w)`.
    have hin : A.mem j (gsFace W hjn Globe.Face.sigma w) →
        cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma
            (conjLeft O W A Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.tau w)
              (h j (gsFace W hjn Globe.Face.tau w)) y)
          = f₁ j (gsFace W hjn Globe.Face.sigma w) := by
      intro hv
      refine Eq.trans (conjLeft_cellFace_src Y _ _ _ y hcL) (Eq.trans hσ ?_)
      refine Eq.trans (conjugateUpTo_of_mem Y (Nat.le_refl j) hv _ _ j (Nat.le_refl j)) ?_
      exact hagree j _ hv
    exact conjRight_cellFace_src Y _ _ _ _ _ hcR hin (fun hv => (hcv hv).2)
  | tau => -- Step 1: the left factor makes the target `f₁(t_j w)`; the right one keeps it.
    have hin : A.mem j (gsFace W hjn Globe.Face.tau w) →
        cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y
          = f₁ j (gsFace W hjn Globe.Face.tau w) := by
      intro hu
      refine Eq.trans hτ ?_
      refine Eq.trans (conjugateUpTo_of_mem Y (Nat.le_refl j) hu _ _ j (Nat.le_refl j)) ?_
      exact hagree j _ hu
    have h₁ := conjRight_cellFace_tgt (O := O) Y (Nat.lt_of_lt_of_le hjn hnb)
      (gsFace W hjn Globe.Face.sigma w) (h j (gsFace W hjn Globe.Face.sigma w)) _ hcR
    exact Eq.trans h₁ (conjLeft_cellFace_tgt Y _ _ _ y _ hcL hin (fun hu => (hcu hu).2))

/-- Under `hτ`, `hσ`, `hcu` and `hcv`, step `j` along `w` does not change the faces of `y` in the
dimensions `i < j`. -/
theorem conjStep_cellFace_below (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    {h : MiddleCells W A Y} {n b : Nat} (hnb : n ≤ b)
    (w : W.obj n) {j : Nat} (hjn : j < n) (y : Y.val.Cell b)
    (hτ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y
      = conjugate O W A Y (gsFace W hjn Globe.Face.tau w) (f₀ j (gsFace W hjn Globe.Face.tau w))
          (fun k _ => h k))
    (hσ : cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma y
      = conjugate O W A Y (gsFace W hjn Globe.Face.sigma w)
          (f₀ j (gsFace W hjn Globe.Face.sigma w)) (fun k _ => h k))
    (hcu : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w), IsCompatibleAt O W A f₀ f₁ h _ hu)
    (hcv : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w), IsCompatibleAt O W A f₀ f₁ h _ hv)
    {i : Nat} (hij : i < j) (e : Globe.Face) :
    cellFace Y.val (Nat.lt_trans hij (Nat.lt_of_lt_of_le hjn hnb)) e
        (conjStep O W A Y hnb w (fun k _ => h k) j hjn y)
      = cellFace Y.val (Nat.lt_trans hij (Nat.lt_of_lt_of_le hjn hnb)) e y := by
  have hcL := conjStep_composable_left Y hnb w hjn y hτ hcu
  have hcR := conjStep_composable_right Y hnb w hjn y hτ hσ hcu hcv
  rw [conjStep_def]
  exact Eq.trans (conjRight_cellFace_below Y hij _ e _ _ _ hcR)
    (conjLeft_cellFace_below Y hij _ e _ _ y hcL)

/-- For `j < i < n`, step `j` along the face `ε_{i,n}^* w` is the left factor over `t_j(w)` followed
by the right factor over `s_j(w)`, since `ε_{i,n}^* w` and `w` have the same faces in dimension `j`
(`lem:gs-face-face`). Used in Step 3 of the proof of `lem:conjugate-faces`. -/
theorem conjStep_gsFace (Y : Mod E)
    {h : MiddleCells W A Y} {n : Nat}
    (w : W.obj n) {i j : Nat} (hin : i < n) (hji : j < i) (hjn : j < n) (e : Globe.Face)
    (y : Y.val.Cell i) :
    conjStep O W A Y (Nat.le_refl i) (gsFace W hin e w) (fun k _ => h k) j hji y
      = conjRight O W A Y hji (gsFace W hjn Globe.Face.sigma w) (h j (gsFace W hjn Globe.Face.sigma w))
          (conjLeft O W A Y hji (gsFace W hjn Globe.Face.tau w)
            (h j (gsFace W hjn Globe.Face.tau w)) y) := by
  have e₁ : gsFace W hji Globe.Face.sigma (gsFace W hin e w) = gsFace W hjn Globe.Face.sigma w :=
    gsFace_gsFace W hji hin Globe.Face.sigma e w
  have e₂ : gsFace W hji Globe.Face.tau (gsFace W hin e w) = gsFace W hjn Globe.Face.tau w :=
    gsFace_gsFace W hji hin Globe.Face.tau e w
  rw [conjStep_def, e₁, e₂]

/-! ### The faces of the partial conjugates -/

/-- Faces of partial conjugates (`lem:conjugate-faces`), part (b) as the first component and part
(a) as the second. Let `f₀, f₁, d, x` satisfy `hagree`, `hc` and `hx` (see the module docstring),
let `j ≤ d` and let `ε` be a label. Then (b) `ε_{i,b}^*(x^{h,w}_{<j}) = f₀(u)^{h,u}_{<j}` for
`j ≤ i < n` and `u = ε_{i,n}^* w`, and (a) `ε_{i,b}^*(x^{h,w}_{<j}) = f₁(ε_{i,n}^* w)` for
`i < j`. -/
theorem conjugateUpTo_faces (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    (j : Nat) (hjd : j ≤ d) :
    (∀ (i : Nat) (hji : j ≤ i) (hin : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hin hnb) ε
          (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
        = conjugateUpTo O W A Y (Nat.le_refl i) (gsFace W hin ε w) (f₀ i (gsFace W hin ε w))
            (fun k _ => h k) j hji) ∧
    (∀ (i : Nat) (hij : i < j) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hij (Nat.le_trans hjd (Nat.le_trans hdn hnb))) ε
          (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
        = f₁ i (gsFace W (Nat.lt_of_lt_of_le hij (Nat.le_trans hjd hdn)) ε w)) := by
  induction j with
  | zero => -- `j = 0`: part (a) is empty and part (b) is the hypothesis `hx`.
    constructor
    · intro i _ hin ε
      exact hx i hin ε
    · intro i hij
      exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    have hjd' : j ≤ d := Nat.le_of_succ_le hjd
    have hjn : j < n := Nat.lt_of_lt_of_le hjd hdn
    have hprev := ih hjd'
    have hτ := hprev.1 j (Nat.le_refl j) hjn Globe.Face.tau
    have hσ := hprev.1 j (Nat.le_refl j) hjn Globe.Face.sigma
    have hcu : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w),
        IsCompatibleAt O W A f₀ f₁ h _ hu := fun hu => hc j hjd Globe.Face.tau hu
    have hcv : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w),
        IsCompatibleAt O W A f₀ f₁ h _ hv := fun hv => hc j hjd Globe.Face.sigma hv
    constructor
    · intro i hji hin ε -- Part (b) for `j + 1`, Step 3 of the blueprint proof.
      have hji' : j < i := hji
      have h₁ := conjStep_cellFace_above (O := O) Y hnb w (fun k _ => h k) hjn hji'
        (Nat.lt_of_lt_of_le hin hnb) ε
        (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd' hdn))
      have h₂ := hprev.1 i (Nat.le_of_lt hji') hin ε
      refine Eq.trans h₁ ?_
      refine Eq.trans ?_ (conjStep_gsFace Y w hin hji' hjn ε _).symm
      exact congrArg (fun t => conjRight O W A Y hji' (gsFace W hjn Globe.Face.sigma w)
        (h j (gsFace W hjn Globe.Face.sigma w))
          (conjLeft O W A Y hji' (gsFace W hjn Globe.Face.tau w)
            (h j (gsFace W hjn Globe.Face.tau w)) t)) h₂
    · intro i hij ε -- Part (a) for `j + 1`: below `j`, then in dimension `j`.
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
      | inl hij' =>
        refine Eq.trans (conjStep_cellFace_below Y hnb w hjn _ hτ hσ hcu hcv hij' ε) ?_
        exact hprev.2 i hij' ε
      | inr hij' =>
        subst hij'
        exact conjStep_cellFace_eq Y hagree hnb w hjn _ hτ hσ hcu hcv ε

/-- Faces of partial conjugates above the dimension of the cell (`lem:conjugate-faces-above`). For
`n ≤ i < b`, a family `h` of middle cells below `n` and a label `ε`, with no further hypothesis,
`ε_{i,b}^*(x^{h,w}_{<j}) = (ε_{i,b}^* x)^{h,w}_{<j}` for every `j ≤ n`. -/
theorem cellFace_conjugateUpTo_above (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (x : Y.val.Cell b)
    (h : MiddleCellsBelow W A Y n)
    {i : Nat} (hni : n ≤ i) (hib : i < b) (ε : Globe.Face) (j : Nat) (hj : j ≤ n) :
    cellFace Y.val hib ε (conjugateUpTo O W A Y hnb w x h j hj)
      = conjugateUpTo O W A Y hni w (cellFace Y.val hib ε x) h j hj := by
  revert hj
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    have hjn : j < n := Nat.lt_of_succ_le hj
    have hji : j < i := Nat.lt_of_lt_of_le hjn hni
    have h₁ := conjStep_cellFace_above (O := O) Y hnb w h hjn hji hib ε
      (conjugateUpTo O W A Y hnb w x h j (Nat.le_of_succ_le hj))
    refine Eq.trans h₁ ?_
    have h₂ := ih (Nat.le_of_succ_le hj)
    exact congrArg (fun t => conjRight O W A Y hji (gsFace W hjn Globe.Face.sigma w)
        (h j hjn (gsFace W hjn Globe.Face.sigma w))
          (conjLeft O W A Y hji (gsFace W hjn Globe.Face.tau w)
            (h j hjn (gsFace W hjn Globe.Face.tau w)) t)) h₂

/-- Faces of partial conjugates, part (a) (`lem:conjugate-faces`): under `hagree`, `hc` and `hx`,
`ε_{i,b}^*(x^{h,w}_{<j}) = f₁(ε_{i,n}^* w)` for `j ≤ d`, `i < j` and every label `ε`. -/
theorem cellFace_conjugateUpTo_below (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    {j : Nat} (hjd : j ≤ d) {i : Nat} (hij : i < j) (ε : Globe.Face) :
    cellFace Y.val (Nat.lt_of_lt_of_le hij (Nat.le_trans hjd (Nat.le_trans hdn hnb))) ε
        (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
      = f₁ i (gsFace W (Nat.lt_of_lt_of_le hij (Nat.le_trans hjd hdn)) ε w) :=
  (conjugateUpTo_faces Y hagree hnb hdn w hc x hx j hjd).2 i hij ε

/-- Faces of partial conjugates, part (b) (`lem:conjugate-faces`): under `hagree`, `hc` and `hx`,
`ε_{i,b}^*(x^{h,w}_{<j}) = f₀(u)^{h,u}_{<j}` with `u = ε_{i,n}^* w`, for `j ≤ d`, `j ≤ i < n` and
every label `ε`. -/
theorem cellFace_conjugateUpTo_mid (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    {j : Nat} (hjd : j ≤ d) {i : Nat} (hji : j ≤ i) (hin : i < n) (ε : Globe.Face) :
    cellFace Y.val (Nat.lt_of_lt_of_le hin hnb) ε
        (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
      = conjugateUpTo O W A Y (Nat.le_refl i) (gsFace W hin ε w) (f₀ i (gsFace W hin ε w))
          (fun k _ => h k) j hji :=
  (conjugateUpTo_faces Y hagree hnb hdn w hc x hx j hjd).1 i hji hin ε

/-! ### The composites of a conjugate are composable -/

/-- The composites of a conjugate are composable (`lem:conjugate-composable` (1)): under `hagree`,
`hc` and `hx`, if `j < d` and `t_j(w)` lies outside `A`, then `s(h(t_j w)) = t_j(x^{h,w}_{<j})`. -/
theorem conjugateUpTo_composable_left (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    {j : Nat} (hjd : j < d)
    (hu : ¬ A.mem j (gsFace W (Nat.lt_of_lt_of_le hjd hdn) Globe.Face.tau w)) :
    Y.val.src (h j _ hu)
      = cellFace Y.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hjd hdn) hnb) Globe.Face.tau
          (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j
            (Nat.le_of_lt (Nat.lt_of_lt_of_le hjd hdn))) := by
  have hτ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx (Nat.le_of_lt hjd)
    (Nat.le_refl j) (Nat.lt_of_lt_of_le hjd hdn) Globe.Face.tau
  exact Eq.trans (hc j hjd Globe.Face.tau hu).1 hτ.symm

/-- The composites of a conjugate are composable (`lem:conjugate-composable` (2)): under `hagree`,
`hc` and `hx`, if `j < d` and `s_j(w)` lies outside `A`, the image `y_j` of `x^{h,w}_{<j}` under the
left factor over `t_j(w)` by `h(t_j w)` satisfies `s_j(y_j) = t(h(s_j w)⁻¹)`. -/
theorem conjugateUpTo_composable_right (Y : Mod E) {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    {j : Nat} (hjd : j < d)
    (hv : ¬ A.mem j (gsFace W (Nat.lt_of_lt_of_le hjd hdn) Globe.Face.sigma w)) :
    cellFace Y.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hjd hdn) hnb) Globe.Face.sigma
        (conjLeft O W A Y (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hjd hdn) hnb)
          (gsFace W (Nat.lt_of_lt_of_le hjd hdn) Globe.Face.tau w)
          (h j (gsFace W (Nat.lt_of_lt_of_le hjd hdn) Globe.Face.tau w))
          (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j
            (Nat.le_of_lt (Nat.lt_of_lt_of_le hjd hdn))))
      = Y.val.tgt (O.reversal Y (h j _ hv)) := by
  have hjn : j < n := Nat.lt_of_lt_of_le hjd hdn
  have hτ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx (Nat.le_of_lt hjd)
    (Nat.le_refl j) hjn Globe.Face.tau
  have hσ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx (Nat.le_of_lt hjd)
    (Nat.le_refl j) hjn Globe.Face.sigma
  have h₁ := conjStep_composable_right Y hnb w hjn _ hτ hσ (fun hu => hc j hjd Globe.Face.tau hu)
    (fun hv' => hc j hjd Globe.Face.sigma hv') hv
  exact Eq.trans h₁ (O.reversal_tgt Y (h j _ hv)).symm

/-! ### The conjugate is parallel to the top -/

/-- The conjugate is parallel to the top (`cor:conjugate-parallel` (1)). Let `f₀, f₁ : W → ι^* Y`
be morphisms of globular sets agreeing on `A`, `w` an `n`-cell of `W`, and `h` compatible with
`f₀, f₁` at every proper face of `w` outside `A`. Then `ε_{i,n}^*((f₀(w))^h) = f₁(ε_{i,n}^* w)`. -/
theorem cellFace_conjugate {Y : Mod E} {f₀ f₁ : PresheafHom W (globCells Y.val)}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀.app k v = f₁.app k v)
    {h : MiddleCells W A Y} {n : Nat} (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < n) (ε : Globe.Face) (hv : ¬ A.mem k (gsFace W hk ε w)),
      IsCompatibleAt O W A f₀.app f₁.app h _ hv)
    {i : Nat} (hi : i < n) (ε : Globe.Face) :
    cellFace Y.val hi ε (conjugate O W A Y w (f₀.app n w) (fun k _ => h k))
      = f₁.app i (gsFace W hi ε w) :=
  cellFace_conjugateUpTo_below (O := O) Y (f₀ := f₀.app) (f₁ := f₁.app) hagree (Nat.le_refl n)
    (Nat.le_refl n) w hc (f₀.app n w)
    -- Part (a) of `lem:conjugate-faces` with `b = d = j = n`; `hx` is the naturality of `f₀`.
    (fun i' hi' ε' => (f₀.naturality (Globe.face i' n hi' ε') w).symm) (Nat.le_refl n) hi ε

/-- The conjugate is parallel to the top (`cor:conjugate-parallel` (2)): under the hypotheses of
`cellFace_conjugate`, for a cell `w` of dimension `n = m + 1 ≥ 1`, `s((f₀(w))^h) = s(f₁(w))` and
`t((f₀(w))^h) = t(f₁(w))`. -/
theorem conjugate_parallel {Y : Mod E} {f₀ f₁ : PresheafHom W (globCells Y.val)}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀.app k v = f₁.app k v)
    {h : MiddleCells W A Y} {m : Nat}
    (w : W.obj (m + 1))
    (hc : ∀ (k : Nat) (hk : k < m + 1) (ε : Globe.Face) (hv : ¬ A.mem k (gsFace W hk ε w)),
      IsCompatibleAt O W A f₀.app f₁.app h _ hv) :
    Y.val.src (conjugate O W A Y w (f₀.app (m + 1) w) (fun k _ => h k))
        = Y.val.src (f₁.app (m + 1) w) ∧
      Y.val.tgt (conjugate O W A Y w (f₀.app (m + 1) w) (fun k _ => h k))
        = Y.val.tgt (f₁.app (m + 1) w) :=
  ⟨Eq.trans (cellFace_conjugate hagree w hc (Nat.lt_succ_self m) Globe.Face.sigma)
      (f₁.naturality (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) w),
    Eq.trans (cellFace_conjugate hagree w hc (Nat.lt_succ_self m) Globe.Face.tau)
      (f₁.naturality (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) w)⟩

end HomotopyHypothesis.Model
