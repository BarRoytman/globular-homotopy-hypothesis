import HomotopyHypothesis.RelativeCylinder.ConjugateDefs
import HomotopyHypothesis.Coherator.CompositesSubmodels

/-!
# The faces of the two factors of a step of a conjugation

Let `E` be a globular extension, `O` composition operations on `E`, `W` a globular set, `A` a
sub-presheaf of `W` and `Y` a model of `E`. Step `j` of a conjugation along a cell `w` of `W`
applies first a left factor `y ↦ m ∗_j y` over the face `t_j(w)` and then a right factor
`y ↦ y ∗_j m⁻¹` over the face `s_j(w)`, each left out when its face lies in `A` (blueprint
`def:conjugate-step`). This file computes the faces of the image of a `b`-cell under each factor,
in dimension `j`, below `j` and above `j`, and shows that morphisms of models commute with the
factors.

The result named in the blueprint is `conjStep_cellFace_above` (`lem:conjugate-step-faces-above`):
a step commutes with the faces above its dimension, with no hypothesis on composability. Its proof
treats the two factors one at a time, by `conjLeft_cellFace_above` and `conjRight_cellFace_above`.
The other lemmas are steps of blueprint proofs stated separately: the faces of the factors in
dimension `j` and below (`conjLeft_cellFace_src`, `_tgt`, `_below` and `conjRight_cellFace_tgt`,
`_src`, `_below`) are Steps 1 and 2 of the proof of `lem:conjugate-faces`, in
`ConjugateFaces.lean`, and `conjLeft_map` and `conjRight_map` are the two factors in the proof of
`lem:conjugate-natural`, in `ConjugateNatural.lean`.

The formalization departs from `def:conjugate-step` as recorded in `rem:conjugate-total`. The
blueprint's factor tests whether its face lies outside `A` and whether the two cells are
composable; the Lean factor tests only the first, and leaves the second to the composite of `O`,
which is a total function with value `x` at cells `m`, `x` that are not composable
(`rem:ops-composites-encoding`): the cells `m` and `y` of a composite `m ∗_j y` are composable
when `s(m) = t_j(y)`, and those of `y ∗_j m` when `s_j(y) = t(m)`. The lemmas
`CompositionOps.whiskerL_of_not_comp` and `CompositionOps.whiskerR_of_not_comp` (in
`Coherator/Composites.lean`) state that value; with them
`CompositionOps.whiskerL_cellFace_above_total` and `CompositionOps.whiskerR_cellFace_above_total` (in
`Coherator/CompositesSubmodels.lean`) compute the faces above dimension `j` of a composite whether or
not its cells are composable, which is case (2) of the proof of `lem:conjugate-step-faces-above`. The lemmas on the faces in dimension `j` and below, and on
morphisms, assume the cells of each factor composable whenever its face lies outside `A`.

## Background

For `a < b`, a label `ε` (`Globe.Face.sigma` for `σ`, `Globe.Face.tau` for `τ`) and a `b`-cell `x`
of `Y`, `cellFace Y.val h ε x` (in `Coherator/FacesAndElements.lean`, blueprint `def:iterated-face`)
is the face `ε_{a,b}^* x`, and `s_a(x) = σ_{a,b}^* x`, `t_a(x) = τ_{a,b}^* x`; `Y.val.src m` and
`Y.val.tgt m` are the source `s(m)` and the target `t(m)` of a cell `m`. For a `b`-cell `w` of `W`,
`gsFace W h ε w` (in `Globular/GlobeFace.lean`, blueprint `def:gs-faces`) is the face
`ε_{a,b}^* w`. `A.mem j u` says that the `j`-cell `u` of `W` lies in `A` (blueprint
`def:sub-presheaf`).

The composites `m ∗_j x` and `x ∗_j m` and the reversal `m⁻¹` are `O.whiskerL Y h m x`,
`O.whiskerR Y h x m` and `O.reversal Y m` (in `Coherator/Composites.lean`, blueprint
`def:ops-composites`); `m ∗_j x` is composable when `s(m) = t_j(x)`, and `x ∗_j m` when
`s_j(x) = t(m)`.

The left factor over a `j`-cell `u` of `W` by `m`, `conjLeft O W A Y hj u m` (in
`ConjugateDefs.lean`, blueprint `def:conjugate-step` (1)), sends a `b`-cell `y` to `y` if `u` lies
in `A` and to `m ∗_j y` otherwise; the right factor over `v` by `m`, `conjRight O W A Y hj v m`,
sends `y` to `y` if `v` lies in `A` and to `y ∗_j m⁻¹` otherwise. The middle cell
`m : ¬ A.mem j u → Y.val.Cell (j + 1)` is a `(j+1)`-cell of `Y` given only when `u` lies outside
`A`, and a hypothesis `∀ hu : ¬ A.mem j u, P (m hu)` says that `m` has the property `P` whenever
`u` lies outside `A`. Step `j` along an `n`-cell `w` by `h`, `conjStep O W A Y hnb w h j hjn`
(blueprint `def:conjugate-step` (2)), is the left factor over `t_j(w)` by `h(t_j(w))` followed by
the right factor over `s_j(w)` by `h(s_j(w))`, where the family of middle cells `h` below `n`
assigns to every `k`-cell `v` of `W` outside `A` with `k < n` the `(k+1)`-cell `h k hk v hv`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {O : CompositionOps E}
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

/-! ### Faces of the left factor -/

/-- The left factor keeps the source in dimension `j`: let `j < b`, `u` a `j`-cell of `W`, `m` a
`(j+1)`-cell of `Y` given when `u` lies outside `A`, and `x` a `b`-cell of `Y` with `s(m) = t_j(x)`
whenever `u` lies outside `A`; then the image `x'` of `x` under the left factor over `u` by `m`
satisfies `s_j(x') = s_j(x)`. Step 1 of the proof of `lem:conjugate-faces`. -/
theorem conjLeft_cellFace_src (Y : Mod E) {j b : Nat} (hj : j < b) (u : W.obj j)
    (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ∀ hu : ¬ A.mem j u, Y.val.src (m hu) = cellFace Y.val hj Globe.Face.tau x) :
    cellFace Y.val hj Globe.Face.sigma (conjLeft O W A Y hj u m x)
      = cellFace Y.val hj Globe.Face.sigma x := by
  by_cases hu : A.mem j u
  · rw [conjLeft_of_mem Y hj u hu m x]
  · rw [conjLeft_of_not_mem Y hj u hu m x]
    exact O.whiskerL_cellFace_src Y hj (m hu) x (hc hu)

/-- The target in dimension `j` of the image `x'` of a `b`-cell `x` under the left factor over the
`j`-cell `u` by `m`: let `t` be a `j`-cell of `Y` such that `t_j(x) = t` if `u` lies in `A`, and
`s(m) = t_j(x)` and `t(m) = t` if `u` lies outside `A`; then `t_j(x') = t`. Step 1 of the proof of
`lem:conjugate-faces`, where `t = f_1(u)`. -/
theorem conjLeft_cellFace_tgt (Y : Mod E) {j b : Nat} (hj : j < b) (u : W.obj j)
    (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b) (t : Y.val.Cell j)
    (hc : ∀ hu : ¬ A.mem j u, Y.val.src (m hu) = cellFace Y.val hj Globe.Face.tau x)
    (hin : A.mem j u → cellFace Y.val hj Globe.Face.tau x = t)
    (hout : ∀ hu : ¬ A.mem j u, Y.val.tgt (m hu) = t) :
    cellFace Y.val hj Globe.Face.tau (conjLeft O W A Y hj u m x) = t := by
  by_cases hu : A.mem j u
  · rw [conjLeft_of_mem Y hj u hu m x]
    exact hin hu
  · rw [conjLeft_of_not_mem Y hj u hu m x]
    exact Eq.trans (O.whiskerL_cellFace_tgt Y hj (m hu) x (hc hu)) (hout hu)

/-- The left factor keeps the faces below dimension `j`: for `a < j < b`, a label `ε`, and a
`b`-cell `x` with `s(m) = t_j(x)` whenever `u` lies outside `A`, the image `x'` of `x` under the
left factor over `u` by `m` satisfies `ε_{a,b}^* x' = ε_{a,b}^* x`. Step 1 of the proof of
`lem:conjugate-faces`, from `cor:ops-composites-faces-below` (1). -/
theorem conjLeft_cellFace_below (Y : Mod E) {a j b : Nat} (haj : a < j) (hj : j < b)
    (e : Globe.Face) (u : W.obj j) (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ∀ hu : ¬ A.mem j u, Y.val.src (m hu) = cellFace Y.val hj Globe.Face.tau x) :
    cellFace Y.val (Nat.lt_trans haj hj) e (conjLeft O W A Y hj u m x)
      = cellFace Y.val (Nat.lt_trans haj hj) e x := by
  by_cases hu : A.mem j u
  · rw [conjLeft_of_mem Y hj u hu m x]
  · rw [conjLeft_of_not_mem Y hj u hu m x]
    exact O.whiskerL_cellFace_below Y haj hj e (m hu) x (hc hu)

/-- The left factor commutes with the faces above dimension `j`, with no hypothesis: for
`j < a < b`, a label `ε` and a `b`-cell `x`, the face `ε_{a,b}^*` of the image of `x` under the left
factor over `u` by `m` is the image of the `a`-cell `ε_{a,b}^* x` under the same factor. The
left-factor case of the proof of `lem:conjugate-step-faces-above`. -/
theorem conjLeft_cellFace_above (Y : Mod E) {j a b : Nat} (hja : j < a) (hab : a < b)
    (e : Globe.Face) (u : W.obj j) (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    cellFace Y.val hab e (conjLeft O W A Y (Nat.lt_trans hja hab) u m x)
      = conjLeft O W A Y hja u m (cellFace Y.val hab e x) := by
  by_cases hu : A.mem j u
  · rw [conjLeft_of_mem Y (Nat.lt_trans hja hab) u hu m x,
      conjLeft_of_mem Y hja u hu m (cellFace Y.val hab e x)]
  · rw [conjLeft_of_not_mem Y (Nat.lt_trans hja hab) u hu m x,
      conjLeft_of_not_mem Y hja u hu m (cellFace Y.val hab e x)]
    exact O.whiskerL_cellFace_above_total Y hja hab e (m hu) x

/-! ### Faces of the right factor -/

/-- The right factor keeps the target in dimension `j`: let `j < b`, `v` a `j`-cell of `W`, `m` a
`(j+1)`-cell of `Y` given when `v` lies outside `A`, and `x` a `b`-cell of `Y` with
`s_j(x) = s(m)` whenever `v` lies outside `A`; then the image `x'` of `x` under the right factor
over `v` by `m` satisfies `t_j(x') = t_j(x)`. Step 2 of the proof of `lem:conjugate-faces`. The
hypothesis is the composability of `x` with `m⁻¹`, since `t(m⁻¹) = s(m)`
(`lem:ops-reversal-faces` (1)). -/
theorem conjRight_cellFace_tgt (Y : Mod E) {j b : Nat} (hj : j < b) (v : W.obj j)
    (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ∀ hv : ¬ A.mem j v, cellFace Y.val hj Globe.Face.sigma x = Y.val.src (m hv)) :
    cellFace Y.val hj Globe.Face.tau (conjRight O W A Y hj v m x)
      = cellFace Y.val hj Globe.Face.tau x := by
  by_cases hv : A.mem j v
  · rw [conjRight_of_mem Y hj v hv m x]
  · rw [conjRight_of_not_mem Y hj v hv m x]
    have hc' : cellFace Y.val hj Globe.Face.sigma x = Y.val.tgt (O.reversal Y (m hv)) :=
      Eq.trans (hc hv) (O.reversal_tgt Y (m hv)).symm
    exact O.whiskerR_cellFace_tgt Y hj x (O.reversal Y (m hv)) hc'

/-- The source in dimension `j` of the image `x'` of a `b`-cell `x` under the right factor over the
`j`-cell `v` by `m`: let `s` be a `j`-cell of `Y` such that `s_j(x) = s` if `v` lies in `A`, and
`s_j(x) = s(m)` and `t(m) = s` if `v` lies outside `A`; then `s_j(x') = s`, since
`s_j(x ∗_j m⁻¹) = s(m⁻¹) = t(m)`. Step 2 of the proof of `lem:conjugate-faces`, where
`s = f_1(v)`. -/
theorem conjRight_cellFace_src (Y : Mod E) {j b : Nat} (hj : j < b) (v : W.obj j)
    (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) (s : Y.val.Cell j)
    (hc : ∀ hv : ¬ A.mem j v, cellFace Y.val hj Globe.Face.sigma x = Y.val.src (m hv))
    (hin : A.mem j v → cellFace Y.val hj Globe.Face.sigma x = s)
    (hout : ∀ hv : ¬ A.mem j v, Y.val.tgt (m hv) = s) :
    cellFace Y.val hj Globe.Face.sigma (conjRight O W A Y hj v m x) = s := by
  by_cases hv : A.mem j v
  · rw [conjRight_of_mem Y hj v hv m x]
    exact hin hv
  · rw [conjRight_of_not_mem Y hj v hv m x]
    have hc' : cellFace Y.val hj Globe.Face.sigma x = Y.val.tgt (O.reversal Y (m hv)) :=
      Eq.trans (hc hv) (O.reversal_tgt Y (m hv)).symm
    have h₁ : cellFace Y.val hj Globe.Face.sigma (O.whiskerR Y hj x (O.reversal Y (m hv)))
        = Y.val.src (O.reversal Y (m hv)) :=
      O.whiskerR_cellFace_src Y hj x (O.reversal Y (m hv)) hc'
    exact Eq.trans h₁ (Eq.trans (O.reversal_src Y (m hv)) (hout hv))

/-- The right factor keeps the faces below dimension `j`: for `a < j < b`, a label `ε`, and a
`b`-cell `x` with `s_j(x) = s(m)` whenever `v` lies outside `A`, the image `x'` of `x` under the
right factor over `v` by `m` satisfies `ε_{a,b}^* x' = ε_{a,b}^* x`. Step 2 of the proof of
`lem:conjugate-faces`, from `cor:ops-composites-faces-below` (2). -/
theorem conjRight_cellFace_below (Y : Mod E) {a j b : Nat} (haj : a < j) (hj : j < b)
    (e : Globe.Face) (v : W.obj j) (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ∀ hv : ¬ A.mem j v, cellFace Y.val hj Globe.Face.sigma x = Y.val.src (m hv)) :
    cellFace Y.val (Nat.lt_trans haj hj) e (conjRight O W A Y hj v m x)
      = cellFace Y.val (Nat.lt_trans haj hj) e x := by
  by_cases hv : A.mem j v
  · rw [conjRight_of_mem Y hj v hv m x]
  · rw [conjRight_of_not_mem Y hj v hv m x]
    have hc' : cellFace Y.val hj Globe.Face.sigma x = Y.val.tgt (O.reversal Y (m hv)) :=
      Eq.trans (hc hv) (O.reversal_tgt Y (m hv)).symm
    exact O.whiskerR_cellFace_below Y haj hj e x (O.reversal Y (m hv)) hc'

/-- The right factor commutes with the faces above dimension `j`, with no hypothesis: for
`j < a < b`, a label `ε` and a `b`-cell `x`, the face `ε_{a,b}^*` of the image of `x` under the
right factor over `v` by `m` is the image of the `a`-cell `ε_{a,b}^* x` under the same factor. The
right-factor case of the proof of `lem:conjugate-step-faces-above`. -/
theorem conjRight_cellFace_above (Y : Mod E) {j a b : Nat} (hja : j < a) (hab : a < b)
    (e : Globe.Face) (v : W.obj j) (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    cellFace Y.val hab e (conjRight O W A Y (Nat.lt_trans hja hab) v m x)
      = conjRight O W A Y hja v m (cellFace Y.val hab e x) := by
  by_cases hv : A.mem j v
  · rw [conjRight_of_mem Y (Nat.lt_trans hja hab) v hv m x,
      conjRight_of_mem Y hja v hv m (cellFace Y.val hab e x)]
  · rw [conjRight_of_not_mem Y (Nat.lt_trans hja hab) v hv m x,
      conjRight_of_not_mem Y hja v hv m (cellFace Y.val hab e x)]
    exact O.whiskerR_cellFace_above_total Y hja hab e x (O.reversal Y (m hv))

/-- **A step commutes with the faces above its dimension** (blueprint
`lem:conjugate-step-faces-above`). Let `E` be a globular extension, `O` composition operations on
`E`, `W` a globular set, `A` a sub-presheaf of `W` and `Y` a model of `E`. Let `n ≤ b` be natural
numbers, `w` an `n`-cell of `W`, `h` a family of middle cells below `n`, `j < n` and `i` natural
numbers with `j < i < b`, `ε` a label and `y` a `b`-cell of `Y`, and let `y'` be the image of `y`
under step `j` along `w` by `h`. Then `ε_{i,b}^* y'` is the image of the `i`-cell `ε_{i,b}^* y`
under the left factor over `t_j(w)` by `h(t_j(w))` followed by the right factor over `s_j(w)` by
`h(s_j(w))`. The right side is written with the two factors rather than with `conjStep` because
`i` may be less than `n`, and `conjStep` takes cells of dimension at least `n`. -/
theorem conjStep_cellFace_above (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (h : MiddleCellsBelow W A Y n)
    {j i : Nat} (hjn : j < n) (hji : j < i) (hib : i < b) (e : Globe.Face) (y : Y.val.Cell b) :
    cellFace Y.val hib e (conjStep O W A Y hnb w h j hjn y)
      = conjRight O W A Y hji (gsFace W hjn Globe.Face.sigma w)
          (h j hjn (gsFace W hjn Globe.Face.sigma w))
          (conjLeft O W A Y hji (gsFace W hjn Globe.Face.tau w)
            (h j hjn (gsFace W hjn Globe.Face.tau w)) (cellFace Y.val hib e y)) := by
  -- The two factors one at a time, as in the blueprint proof: the right factor commutes with
  -- `ε_{i,b}^*` at the image of `y` under the left factor, and the left factor at `y`.
  have h₁ := conjRight_cellFace_above (O := O) Y hji hib e (gsFace W hjn Globe.Face.sigma w)
    (h j hjn (gsFace W hjn Globe.Face.sigma w))
    (conjLeft O W A Y (Nat.lt_trans hji hib) (gsFace W hjn Globe.Face.tau w)
      (h j hjn (gsFace W hjn Globe.Face.tau w)) y)
  have h₂ := conjLeft_cellFace_above (O := O) Y hji hib e (gsFace W hjn Globe.Face.tau w)
    (h j hjn (gsFace W hjn Globe.Face.tau w)) y
  exact Eq.trans h₁ (congrArg (conjRight O W A Y hji (gsFace W hjn Globe.Face.sigma w)
    (h j hjn (gsFace W hjn Globe.Face.sigma w))) h₂)

/-! ### Naturality of the factors -/

/-- Morphisms of models commute with the left factor: let `g : Y → Y'` be a morphism of models,
`j < b`, `u` a `j`-cell of `W`, `m` a `(j+1)`-cell of `Y` given when `u` lies outside `A`, and `x`
a `b`-cell of `Y` with `s(m) = t_j(x)` whenever `u` lies outside `A`; then `g` sends the image of
`x` under the left factor over `u` by `m` to the image of `g(x)` under the left factor over `u` by
`g(m)`. The left factor in the proof of `lem:conjugate-natural`, from
`lem:ops-composites-natural` (1). Here `g.app _` applies `g` to cells. -/
theorem conjLeft_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') {j b : Nat} (hj : j < b)
    (u : W.obj j) (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ∀ hu : ¬ A.mem j u, Y.val.src (m hu) = cellFace Y.val hj Globe.Face.tau x) :
    g.app _ (conjLeft O W A Y hj u m x)
      = conjLeft O W A Y' hj u (fun hu => g.app _ (m hu)) (g.app _ x) := by
  by_cases hu : A.mem j u
  · rw [conjLeft_of_mem Y hj u hu m x,
      conjLeft_of_mem Y' hj u hu (fun hu => g.app _ (m hu)) (g.app _ x)]
  · rw [conjLeft_of_not_mem Y hj u hu m x,
      conjLeft_of_not_mem Y' hj u hu (fun hu => g.app _ (m hu)) (g.app _ x)]
    exact O.whiskerL_map g hj (m hu) x (hc hu)

/-- Morphisms of models commute with the right factor: let `g : Y → Y'` be a morphism of models,
`j < b`, `v` a `j`-cell of `W`, `m` a `(j+1)`-cell of `Y` given when `v` lies outside `A`, and `x`
a `b`-cell of `Y` with `s_j(x) = s(m)` whenever `v` lies outside `A`; then `g` sends the image of
`x` under the right factor over `v` by `m` to the image of `g(x)` under the right factor over `v`
by `g(m)`. The right factor in the proof of `lem:conjugate-natural`, from
`lem:ops-composites-natural` (2) and (3). -/
theorem conjRight_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') {j b : Nat} (hj : j < b)
    (v : W.obj j) (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b)
    (hc : ∀ hv : ¬ A.mem j v, cellFace Y.val hj Globe.Face.sigma x = Y.val.src (m hv)) :
    g.app _ (conjRight O W A Y hj v m x)
      = conjRight O W A Y' hj v (fun hv => g.app _ (m hv)) (g.app _ x) := by
  by_cases hv : A.mem j v
  · rw [conjRight_of_mem Y hj v hv m x,
      conjRight_of_mem Y' hj v hv (fun hv => g.app _ (m hv)) (g.app _ x)]
  · rw [conjRight_of_not_mem Y hj v hv m x,
      conjRight_of_not_mem Y' hj v hv (fun hv => g.app _ (m hv)) (g.app _ x)]
    have hc' : cellFace Y.val hj Globe.Face.sigma x = Y.val.tgt (O.reversal Y (m hv)) :=
      Eq.trans (hc hv) (O.reversal_tgt Y (m hv)).symm
    rw [O.whiskerR_map g hj x (O.reversal Y (m hv)) hc', O.reversal_map g (m hv)]

end HomotopyHypothesis.Model
