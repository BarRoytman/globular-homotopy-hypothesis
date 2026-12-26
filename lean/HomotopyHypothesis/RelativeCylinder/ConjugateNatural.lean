import HomotopyHypothesis.RelativeCylinder.ConjugateFaces

/-!
# Conjugates under morphisms of models and of globular sets

Let `E` be a globular extension, `O` composition operations on `E`, `W` a globular set, `A` a
sub-presheaf of `W` and `Y` a model of `E`. This file proves five properties of the partial
conjugates `x^{h,w}_{<j}` of a `b`-cell `x` of `Y` along an `n`-cell `w` of `W` by a family `h` of
middle cells, all from the blueprint section `sec:relcylinders-conjugates`.

* `conjugateUpTo_congr` (`lem:conjugate-congr`): the partial conjugates along `w` read the family
  only at the proper faces of `w` outside `A`; `conjugateUpTo_congr_below`
  (`lem:conjugate-congr-below`): below `j`, only at the proper faces of dimension less than `j`.
* `conjugateUpTo_congr_parallel` (`lem:conjugate-same-faces`): the partial conjugates along two
  `n`-cells with the same proper faces agree.
* `conjugateUpTo_extendFamily` (`lem:conjugate-family-extension`): along a cell of dimension at
  most `e`, conjugating by the extension of a family given below `e` is conjugating by that family.
* `conjugateUpTo_transport` (`lem:conjugate-transport`): for a morphism of globular sets
  `p : W' → W` and a sub-presheaf `A'` of `W'` with `v ∈ A'` if and only if `p(v) ∈ A`,
  conjugating along `w'` by `h ∘ p` is conjugating along `p(w')` by `h`.
* `map_conjugateUpTo` (`lem:conjugate-natural`): a morphism of models `g : Y → Y'` carries
  `x^{h,w}_{<j}` to `g(x)^{h',w}_{<j}`, under the hypotheses of `lem:conjugate-faces`, for every
  family `h'` that agrees with `g ∘ h` at the faces of `w` outside `A` below the bound.

The remaining declarations are lemmas about a single step or a single factor, used in these
proofs. The image of composition operations along a morphism of globular extensions
(`lem:conjugate-image`) is treated in `ConjugateImage.lean`.

The proofs are inductions on `j`, as in the blueprint, with two points of organization. The proof
of `lem:conjugate-natural` proves the case `h' = g ∘ h` by induction and then applies
`conjugateUpTo_congr_below`, which is why it comes last in the file. As the blueprint proof records,
the composability of the two composites of each step is not taken from
`conjugateUpTo_composable_left` and `conjugateUpTo_composable_right` (`lem:conjugate-composable`).
The same two equations are derived inside the induction, from part (b) of `lem:conjugate-faces`
(`cellFace_conjugateUpTo_mid`) and the one-step lemmas `conjStep_composable_left` and
`conjStep_composable_right` of `ConjugateFaces.lean`, and passed to `conjStep_map`. In the proof of
`lem:conjugate-transport`, the identification of the steps along `w'` and along `p(w')` is split
into one lemma for each factor (`conjLeft_transport`, `conjRight_transport`, by cases on whether
the face lies in `A'`) and one for the step (`conjStep_transport`, which identifies the faces of
`p(w')` with the images of the faces of `w'` by the naturality of `p`).

## Background

The face of label `ε` in dimension `a < b` of a `b`-cell `w` of a globular set is
`gsFace W h ε w`, the restriction `ε_{a,b}^* w` (in `Globular/GlobeFace.lean`); the face of a
`b`-cell `x` of a model is `cellFace Y.val h ε x` (in `Coherator/FacesAndElements.lean`), and
`s_j(·)`, `t_j(·)` are the faces of labels `σ`, `τ` in dimension `j`. A sub-presheaf `A` of `W`
(`SubPresheaf`) is a set of cells closed under restriction, with membership `A.mem k v`. A morphism
of globular sets `p : W' → W` (`PresheafHom`) has components `p.app k` commuting with restriction.

The composites `m ∗_j y` and `y ∗_j m` and the reversal `m⁻¹` are those of `O`
(`def:ops-composites`); in the formalization a composite is total, with value `y` on cells that
are not composable. A family of middle cells below `n` (`def:middle-cells`) assigns to every
`k`-cell `v ∉ A` with `k < n` a `(k+1)`-cell `h(v)` of `Y`; in Lean it is a function of `k`, a
proof of `k < n`, `v` and a proof of `v ∉ A`, and a family without bound omits the proof of
`k < n`. The left factor over a `j`-cell `u` by `m` (`conjLeft`) sends a `b`-cell `y` to
`m ∗_j y` if `u ∉ A` and to `y` if `u ∈ A`; the right factor over `v` (`conjRight`) sends `y` to
`y ∗_j m⁻¹` if `v ∉ A` and to `y` if `v ∈ A`. Step `j` along `w` by `h` (`conjStep`) is the left
factor over `t_j(w)` by `h(t_j(w))` followed by the right factor over `s_j(w)` by `h(s_j(w))`, and
the partial conjugates (`conjugateUpTo`, `def:conjugate-along`) are `x^{h,w}_{<0} = x` and
`x^{h,w}_{<j+1}` the image of `x^{h,w}_{<j}` under step `j`; the conjugate `(x)^h` (`conjugate`)
of an `n`-cell `x` along `w` is `x^{h,w}_{<n}`. All of these are in `ConjugateDefs.lean`.

For maps `f₀, f₁` assigning to every `k`-cell of `W` a `k`-cell of `Y` (graded maps, the bottom
and the top) and a family `h` without bound, `h` is compatible at a cell `v ∉ A`
(`IsCompatibleAt`, `def:compatible-at`, in `ConjugateDefs.lean`) if `s(h(v)) = (f₀(v))^h`,
the conjugate along `v`, and `t(h(v)) = f₁(v)`. The extension of a family `h` given below
`e` (`extendFamily`, `def:family-extension`, in `ConjugateDefs.lean`) is the family without bound
equal to `h` below `e` and to the identity cell of `f₀(v)` at a cell `v` of dimension at least `e`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {O : CompositionOps E}
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

/-! ### Dependence on the middle cells -/

/-- Conjugates depend only on the middle cells at the faces (blueprint `lem:conjugate-congr`). Let
`O` be composition operations on a globular extension `E`, `W` a globular set, `A` a sub-presheaf
of `W` and `Y` a model of `E`. Let `n ≤ b`, `w` an `n`-cell of `W`, `x` a `b`-cell of `Y`, and
`h, h'` families of middle cells below `n` with `h(v) = h'(v)` for every proper face `v` of `w`
outside `A`. Then `x^{h,w}_{<j} = x^{h',w}_{<j}` for every `j ≤ n`.

The proper faces of `w` are written `ε_{k,n}^* w` with `k < n` and a label `ε`. -/
theorem conjugateUpTo_congr (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (x : Y.val.Cell b)
    {h h' : MiddleCellsBelow W A Y n}
    (hh : ∀ (k : Nat) (hk : k < n) (ε : Globe.Face) (hv : ¬ A.mem k (gsFace W hk ε w)),
      h k hk _ hv = h' k hk _ hv)
    (j : Nat) (hj : j ≤ n) :
    conjugateUpTo O W A Y hnb w x h j hj = conjugateUpTo O W A Y hnb w x h' j hj := by
  revert hj
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    have hjn : j < n := Nat.lt_of_succ_le hj
    -- Step `j` reads the family only at `s_j(w)` and `t_j(w)`, where `h` and `h'` agree.
    have eσ : h j hjn (gsFace W hjn Globe.Face.sigma w) = h' j hjn (gsFace W hjn Globe.Face.sigma w) :=
      funext fun hv => hh j hjn Globe.Face.sigma hv
    have eτ : h j hjn (gsFace W hjn Globe.Face.tau w) = h' j hjn (gsFace W hjn Globe.Face.tau w) :=
      funext fun hv => hh j hjn Globe.Face.tau hv
    show conjStep O W A Y hnb w h j hjn (conjugateUpTo O W A Y hnb w x h j (Nat.le_of_succ_le hj))
      = conjStep O W A Y hnb w h' j hjn (conjugateUpTo O W A Y hnb w x h' j (Nat.le_of_succ_le hj))
    rw [conjStep_def, conjStep_def, eσ, eτ, ih (Nat.le_of_succ_le hj)]

/-- **Partial conjugates read the faces below their bound** (blueprint `lem:conjugate-congr-below`), a
refinement of `lem:conjugate-congr` proved by the same induction on `j`: for `j ≤ n`, the partial
conjugate `x^{h,w}_{<j}` along an `n`-cell `w` depends only on the values of the family `h` at the proper
faces of `w` of dimension less than `j` that lie outside `A`. The proof of
`lem:straightening-components`, in the chapter "Fillers through the vertical table", uses it. -/
theorem conjugateUpTo_congr_below (O : CompositionOps E)
    (W : Presheaf Globe.category) (A : SubPresheaf W) (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (x : Y.val.Cell b) {h h' : Model.MiddleCellsBelow W A Y n}
    (j : Nat) (hh : ∀ (k : Nat) (hk : k < n), k < j → ∀ (ε : Globe.Face) (hv : ¬ A.mem k (gsFace W hk ε w)),
      h k hk _ hv = h' k hk _ hv) (hj : j ≤ n) :
    conjugateUpTo O W A Y hnb w x h j hj = conjugateUpTo O W A Y hnb w x h' j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    -- Step `j` reads the family at `s_j(w)` and `t_j(w)`, of dimension `j < j + 1`.
    have hjn : j < n := Nat.lt_of_succ_le hj
    have eσ : h j hjn (gsFace W hjn Globe.Face.sigma w) = h' j hjn (gsFace W hjn Globe.Face.sigma w) :=
      funext fun hv => hh j hjn (Nat.lt_succ_self j) Globe.Face.sigma hv
    have eτ : h j hjn (gsFace W hjn Globe.Face.tau w) = h' j hjn (gsFace W hjn Globe.Face.tau w) :=
      funext fun hv => hh j hjn (Nat.lt_succ_self j) Globe.Face.tau hv
    rw [conjugateUpTo_succ, conjugateUpTo_succ, conjStep_def, conjStep_def, eσ, eτ,
      ih (fun k hk hkj ε hv => hh k hk (Nat.lt_succ_of_lt hkj) ε hv) (Nat.le_of_succ_le hj)]

/-- **Conjugates along cells with the same proper faces** (blueprint `lem:conjugate-same-faces`). Let `E` be a
globular extension, `O` composition operations on `E`, `W` a globular set, `A` a sub-presheaf of `W`, `Y` a model
of `E`, `n ≤ b`, and `w`, `w'` two `n`-cells of `W` with `s_i(w) = s_i(w')` and `t_i(w) = t_i(w')` for every
`i < n`. Then for every `b`-cell `x` of `Y`, every family `h` of middle cells below `n` and every `j ≤ n`, the
partial conjugates agree: `x^{h,w}_{<j} = x^{h,w'}_{<j}`. -/
theorem conjugateUpTo_congr_parallel (O : CompositionOps E) (W : Presheaf Globe.category)
    (A : SubPresheaf W) (Y : Mod E) {n b : Nat} (hnb : n ≤ b) {w w' : W.obj n}
    (hf : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face), gsFace W hi ε w = gsFace W hi ε w')
    (x : Y.val.Cell b) (h : Model.MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j ≤ n) : conjugateUpTo O W A Y hnb w x h j hj = conjugateUpTo O W A Y hnb w' x h j hj := by
  revert hj
  -- Induction on `j`; step `j` reads `w` only through `t_j(w)` and `s_j(w)` (`def:conjugate-step`).
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [conjugateUpTo_succ, conjugateUpTo_succ, ih (Nat.le_of_succ_le hj), conjStep_def, conjStep_def,
      hf j (Nat.lt_of_succ_le hj) Globe.Face.sigma, hf j (Nat.lt_of_succ_le hj) Globe.Face.tau]

/-- Conjugates by the extended family (blueprint `lem:conjugate-family-extension`). Let `O` be
composition operations on a globular extension `E`, `W` a globular set, `A` a sub-presheaf of `W`
and `Y` a model of `E`. Let `f₀` be a graded map from `W` to `Y`, `e` a natural number, `h` a
family of middle cells below `e` and `h̃` its extension by identity cells (`extendFamily`). Let
`n ≤ e` and `n ≤ b`, `w` an `n`-cell of `W` and `x` a `b`-cell of `Y`. Then
`x^{h̃,w}_{<j} = x^{h,w}_{<j}` for every `j ≤ n`, both sides formed with the restrictions of the
families below `n`. It is `lem:conjugate-congr` applied to `h̃` and `h`. -/
theorem conjugateUpTo_extendFamily (Y : Mod E) (f₀ : GradedMap W Y) {e : Nat}
    (h : MiddleCellsBelow W A Y e)
    {n b : Nat} (hne : n ≤ e) (hnb : n ≤ b) (w : W.obj n) (x : Y.val.Cell b) (j : Nat)
    (hj : j ≤ n) :
    conjugateUpTo O W A Y hnb w x (fun k _ => extendFamily O W A f₀ h k) j hj
      = conjugateUpTo O W A Y hnb w x (fun k hk => h k (Nat.lt_of_lt_of_le hk hne)) j hj :=
  conjugateUpTo_congr Y hnb w x
    (fun _ hk _ hv => extendFamily_of_lt O W A f₀ h (Nat.lt_of_lt_of_le hk hne) _ hv) j hj

/-! ### Conjugates along a map of globular sets -/

/-- The left factor under a morphism of globular sets, used in the proof of
`lem:conjugate-transport`: for `p : W' → W` with `v ∈ A'` if and only if `p(v) ∈ A`, the left
factor over a `j`-cell `u'` of `W'`, for `A' ⊆ W'` and with the middle cell `m(p(u'))`, is the left
factor over `u = p(u')`, for `A ⊆ W` and with the middle cell `m(u)`. The cell `u` and the equation
`hu` let the statement apply where `u` is a face of `p(w')`, equal to `p` of a face of `w'` only by
the naturality of `p`. -/
theorem conjLeft_transport {W' : Presheaf Globe.category} {A' : SubPresheaf W'}
    (p : PresheafHom W' W) (hp : ∀ (k : Nat) (v : W'.obj k), A'.mem k v ↔ A.mem k (p.app k v))
    (Y : Mod E) {j b : Nat} (hj : j < b) (u' : W'.obj j) {u : W.obj j} (hu : p.app j u' = u)
    (m : (v : W.obj j) → ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    conjLeft O W' A' Y hj u' (fun h => m (p.app j u') (fun h' => h ((hp j u').mpr h'))) x
      = conjLeft O W A Y hj u (m u) x := by
  subst hu
  by_cases h : A'.mem j u'
  · exact Eq.trans (conjLeft_of_mem Y hj u' h _ x)
      (conjLeft_of_mem Y hj (p.app j u') ((hp j u').mp h) _ x).symm
  · have h' : ¬ A.mem j (p.app j u') := fun h'' => h ((hp j u').mpr h'')
    exact Eq.trans (conjLeft_of_not_mem Y hj u' h _ x)
      (conjLeft_of_not_mem Y hj (p.app j u') h' _ x).symm

/-- The right factor under a morphism of globular sets, used in the proof of
`lem:conjugate-transport`: the statement of `conjLeft_transport` with right factors in place of
left factors. -/
theorem conjRight_transport {W' : Presheaf Globe.category} {A' : SubPresheaf W'}
    (p : PresheafHom W' W) (hp : ∀ (k : Nat) (v : W'.obj k), A'.mem k v ↔ A.mem k (p.app k v))
    (Y : Mod E) {j b : Nat} (hj : j < b) (u' : W'.obj j) {u : W.obj j} (hu : p.app j u' = u)
    (m : (v : W.obj j) → ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    conjRight O W' A' Y hj u' (fun h => m (p.app j u') (fun h' => h ((hp j u').mpr h'))) x
      = conjRight O W A Y hj u (m u) x := by
  subst hu
  by_cases h : A'.mem j u'
  · exact Eq.trans (conjRight_of_mem Y hj u' h _ x)
      (conjRight_of_mem Y hj (p.app j u') ((hp j u').mp h) _ x).symm
  · have h' : ¬ A.mem j (p.app j u') := fun h'' => h ((hp j u').mpr h'')
    exact Eq.trans (conjRight_of_not_mem Y hj u' h _ x)
      (conjRight_of_not_mem Y hj (p.app j u') h' _ x).symm

/-- One step of the proof of `lem:conjugate-transport`: for `p : W' → W` with `v ∈ A'` if and only
if `p(v) ∈ A`, step `j` along an `n`-cell `w'` of `W'` by `h ∘ p` is step `j` along `p(w')` by `h`.
The proof identifies `p(t_j w')` with `t_j(p w')` and `p(s_j w')` with `s_j(p w')` by the
naturality of `p`, and applies `conjLeft_transport` and `conjRight_transport`. -/
theorem conjStep_transport {W' : Presheaf Globe.category} {A' : SubPresheaf W'}
    (p : PresheafHom W' W) (hp : ∀ (k : Nat) (v : W'.obj k), A'.mem k v ↔ A.mem k (p.app k v))
    (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w' : W'.obj n)
    (h : MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j < n) (x : Y.val.Cell b) :
    conjStep O W' A' Y hnb w' (fun k hk v hv => h k hk (p.app k v) (fun h' => hv ((hp k v).mpr h')))
        j hj x
      = conjStep O W A Y hnb (p.app n w') h j hj x := by
  refine Eq.trans (conjStep_def O W' A' Y hnb w' _ j hj x) ?_
  refine Eq.trans ?_ (conjStep_def O W A Y hnb (p.app n w') h j hj x).symm
  have hL := conjLeft_transport (O := O) p hp Y (Nat.lt_of_lt_of_le hj hnb)
    (gsFace W' hj Globe.Face.tau w') (p.naturality (Globe.face j n hj Globe.Face.tau) w') (h j hj) x
  have hR := conjRight_transport (O := O) p hp Y (Nat.lt_of_lt_of_le hj hnb)
    (gsFace W' hj Globe.Face.sigma w') (p.naturality (Globe.face j n hj Globe.Face.sigma) w')
    (h j hj)
    (conjLeft O W A Y (Nat.lt_of_lt_of_le hj hnb) (gsFace W hj Globe.Face.tau (p.app n w'))
      (h j hj (gsFace W hj Globe.Face.tau (p.app n w'))) x)
  exact Eq.trans (congrArg (conjRight O W' A' Y (Nat.lt_of_lt_of_le hj hnb)
    (gsFace W' hj Globe.Face.sigma w')
    (fun h' => h j hj (p.app j (gsFace W' hj Globe.Face.sigma w'))
      (fun h'' => h' ((hp j _).mpr h'')))) hL) hR

/-- Conjugates along a morphism of globular sets (blueprint `lem:conjugate-transport`). Let `O` be
composition operations on a globular extension `E` and `Y` a model of `E`. Let `W, W'` be globular
sets, `A` a sub-presheaf of `W`, `A'` a sub-presheaf of `W'`, and `p : W' → W` a morphism of
globular sets such that, for every cell `v` of `W'`, `v ∈ A'` if and only if `p(v) ∈ A`. Let
`n ≤ b`, `w'` an `n`-cell of `W'`, `x` a `b`-cell of `Y` and `h` a family of middle cells below `n`
for `A ⊆ W`. Then `x^{h∘p,w'}_{<j} = x^{h,p(w')}_{<j}` for every `j ≤ n`, the left side formed for
`A' ⊆ W'` and the right side for `A ⊆ W`.

The family `h ∘ p` sends a cell `v ∉ A'` of dimension `k < n` to `h(p(v))`; the term
`fun h' => hv ((hp k v).mpr h')` is the proof that `p(v) ∉ A`. -/
theorem conjugateUpTo_transport {W' : Presheaf Globe.category} {A' : SubPresheaf W'}
    (p : PresheafHom W' W) (hp : ∀ (k : Nat) (v : W'.obj k), A'.mem k v ↔ A.mem k (p.app k v))
    (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w' : W'.obj n) (x : Y.val.Cell b)
    (h : MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j ≤ n) :
    conjugateUpTo O W' A' Y hnb w' x
        (fun k hk v hv => h k hk (p.app k v) (fun h' => hv ((hp k v).mpr h'))) j hj
      = conjugateUpTo O W A Y hnb (p.app n w') x h j hj := by
  revert hj
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    have h₁ := ih (Nat.le_of_succ_le hj)
    have h₂ := conjStep_transport (O := O) p hp Y hnb w' h j hj
      (conjugateUpTo O W A Y hnb (p.app n w') x h j (Nat.le_of_succ_le hj))
    exact Eq.trans (congrArg (conjStep O W' A' Y hnb w'
      (fun k hk v hv => h k hk (p.app k v) (fun h' => hv ((hp k v).mpr h'))) j hj) h₁) h₂

/-! ### Morphisms of models -/

/-- One step of the proof of `lem:conjugate-natural`: a morphism of models `g : Y → Y'` carries the
image of a `b`-cell `y` under step `j` along `w` by `h` to the image of `g(y)` under step `j` along
`w` by `g ∘ h`, provided both composites of the step are composable. The hypothesis `hcL` says
that `s(h(t_j w)) = t_j(y)` when `t_j(w) ∉ A`, and `hcR` that `s_j(y') = s(h(s_j w))` when
`s_j(w) ∉ A`, where `y'` is the image of `y` under the left factor; the proof applies
`lem:ops-composites-natural` to each factor (`conjLeft_map`, `conjRight_map`). -/
theorem conjStep_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') {n b : Nat} (hnb : n ≤ b)
    (w : W.obj n) (h : MiddleCells W A Y)
    {j : Nat} (hjn : j < n) (y : Y.val.Cell b)
    (hcL : ∀ hu : ¬ A.mem j (gsFace W hjn Globe.Face.tau w),
      Y.val.src (h j (gsFace W hjn Globe.Face.tau w) hu)
        = cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.tau y)
    (hcR : ∀ hv : ¬ A.mem j (gsFace W hjn Globe.Face.sigma w),
      cellFace Y.val (Nat.lt_of_lt_of_le hjn hnb) Globe.Face.sigma
          (conjLeft O W A Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.tau w)
            (h j (gsFace W hjn Globe.Face.tau w)) y)
        = Y.val.src (h j (gsFace W hjn Globe.Face.sigma w) hv)) :
    g.app _ (conjStep O W A Y hnb w (fun k _ => h k) j hjn y)
      = conjStep O W A Y' hnb w (fun k _ v hv => g.app _ (h k v hv)) j hjn (g.app _ y) := by
  have h₁ := conjRight_map (O := O) g (Nat.lt_of_lt_of_le hjn hnb)
    (gsFace W hjn Globe.Face.sigma w) (h j (gsFace W hjn Globe.Face.sigma w)) _ hcR
  have h₂ := conjLeft_map (O := O) g (Nat.lt_of_lt_of_le hjn hnb)
    (gsFace W hjn Globe.Face.tau w) (h j (gsFace W hjn Globe.Face.tau w)) y hcL
  exact Eq.trans h₁ (congrArg (conjRight O W A Y' (Nat.lt_of_lt_of_le hjn hnb)
    (gsFace W hjn Globe.Face.sigma w)
    (fun hv => g.app _ (h j (gsFace W hjn Globe.Face.sigma w) hv))) h₂)

/-- **Morphisms of models carry conjugates to conjugates** (blueprint `lem:conjugate-natural`). Let
`O` be composition operations on a globular extension `E`, `W` a globular set, `A` a sub-presheaf
of `W`, and `g : Y → Y'` a morphism of models of `E`. Let `f₀, f₁` be graded maps from `W` to `Y`
with `f₀(v) = f₁(v)` for every cell `v` of `A`, and `h` a family of middle cells without bound in
`Y`. Let `n ≤ b` and `d ≤ n`, `w` an `n`-cell of `W` and `x` a `b`-cell of `Y`, and suppose that
(i) `h` is compatible with `f₀` and `f₁` at `ε_{k,n}^* w` for every `k < d` and every label `ε`
such that this face lies outside `A`, and (ii) `ε_{i,b}^* x = f₀(ε_{i,n}^* w)` for every `i < n`
and every label `ε`. Let `h'` be a family of middle cells below `n` in `Y'` such that (iii)
`h'(ε_{k,n}^* w) = g(h(ε_{k,n}^* w))` for every `k < d` and every label `ε` such that this face lies
outside `A` (the hypothesis `hh'`). Then `g(x^{h,w}_{<j}) = g(x)^{h',w}_{<j}` for every `j ≤ d`.

Here `g.app _` is `g` applied to cells, and the partial conjugate in `Y` is formed with the
restriction of `h` below `n` (`fun k _ => h k`). The family `h' = g ∘ h`, `v ↦ g(h(v))`, satisfies
(iii); a family `h'` defined in `Y'` by other means need agree with `g ∘ h` only at these faces. -/
theorem map_conjugateUpTo {Y Y' : Mod E} (g : (modelCat E).Hom Y Y')
    {f₀ f₁ : GradedMap W Y}
    (hagree : ∀ (k : Nat) (v : W.obj k), A.mem k v → f₀ k v = f₁ k v)
    {h : MiddleCells W A Y} {n b d : Nat}
    (hnb : n ≤ b) (hdn : d ≤ n) (w : W.obj n)
    (hc : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      IsCompatibleAt O W A f₀ f₁ h _ hv)
    (x : Y.val.Cell b)
    (hx : ∀ (i : Nat) (hi : i < n) (ε : Globe.Face),
      cellFace Y.val (Nat.lt_of_lt_of_le hi hnb) ε x = f₀ i (gsFace W hi ε w))
    {h' : MiddleCellsBelow W A Y' n}
    (hh' : ∀ (k : Nat) (hk : k < d) (ε : Globe.Face)
      (hv : ¬ A.mem k (gsFace W (Nat.lt_of_lt_of_le hk hdn) ε w)),
      h' k (Nat.lt_of_lt_of_le hk hdn) _ hv = g.app _ (h k _ hv))
    (j : Nat) (hjd : j ≤ d) :
    g.app _ (conjugateUpTo O W A Y hnb w x (fun k _ => h k) j (Nat.le_trans hjd hdn))
      = conjugateUpTo O W A Y' hnb w (g.app _ x) h' j (Nat.le_trans hjd hdn) := by
  -- Step 1: the family `g ∘ h`, by induction on the bound `i ≤ d`.
  have hnat : ∀ (i : Nat) (hid : i ≤ d),
      g.app _ (conjugateUpTo O W A Y hnb w x (fun k _ => h k) i (Nat.le_trans hid hdn))
        = conjugateUpTo O W A Y' hnb w (g.app _ x) (fun k _ v hv => g.app _ (h k v hv)) i
            (Nat.le_trans hid hdn) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hid
      have hid' : i ≤ d := Nat.le_of_succ_le hid
      have hin : i < n := Nat.lt_of_lt_of_le hid hdn
      -- The faces `t_i(x_i)` and `s_i(x_i)` are the conjugates of `f₀(t_i w)` and `f₀(s_i w)`
      -- (`lem:conjugate-faces` (b) with `i = j`); with compatibility at `t_i(w)` and `s_i(w)`
      -- they make both composites of step `i` composable (`lem:conjugate-composable`).
      have hτ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx hid' (Nat.le_refl i) hin
        Globe.Face.tau
      have hσ := cellFace_conjugateUpTo_mid Y hagree hnb hdn w hc x hx hid' (Nat.le_refl i) hin
        Globe.Face.sigma
      have hcu : ∀ hu : ¬ A.mem i (gsFace W hin Globe.Face.tau w),
          IsCompatibleAt O W A f₀ f₁ h _ hu := fun hu => hc i hid Globe.Face.tau hu
      have hcv : ∀ hv : ¬ A.mem i (gsFace W hin Globe.Face.sigma w),
          IsCompatibleAt O W A f₀ f₁ h _ hv := fun hv => hc i hid Globe.Face.sigma hv
      have hcL := conjStep_composable_left Y hnb w hin _ hτ hcu
      have hcR := conjStep_composable_right Y hnb w hin _ hτ hσ hcu hcv
      -- `g` commutes with step `i` (`lem:ops-composites-natural`); then the induction hypothesis.
      have h₁ := conjStep_map g hnb w h hin _ hcL hcR
      exact Eq.trans h₁ (congrArg (conjStep O W A Y' hnb w (fun k _ v hv => g.app _ (h k v hv)) i hin)
        (ih hid'))
  -- Step 2: `h'` agrees with `g ∘ h` at the faces of `w` outside `A` of dimension less than
  -- `j ≤ d` (hypothesis (iii)), so the two conjugates below `j` are equal (`lem:conjugate-congr-below`).
  refine Eq.trans (hnat j hjd) ?_
  exact conjugateUpTo_congr_below O W A Y' hnb w (g.app _ x) j
    (fun k _ hkj ε hv => (hh' k (Nat.lt_of_lt_of_le hkj hjd) ε hv).symm) (Nat.le_trans hjd hdn)

end HomotopyHypothesis.Model
