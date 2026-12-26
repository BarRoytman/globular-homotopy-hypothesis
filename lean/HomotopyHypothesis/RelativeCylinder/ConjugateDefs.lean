import HomotopyHypothesis.Coherator.IdentityCells
import HomotopyHypothesis.Globular.GlobeFace

/-!
# Conjugates along a cell of a globular set: the definitions

Let `E` be a globular extension, `O` composition operations on `E`, `W` a globular set, `A` a
sub-presheaf of `W` and `Y` a model of `E`. A family of middle cells `h` assigns to each `k`-cell
`v` of `W` outside `A` a `(k+1)`-cell `h(v)` of `Y`. For an `n`-cell `w` of `W` and a `b`-cell `x`
of `Y` with `n ≤ b`, this file defines the partial conjugates `x^{h,w}_{<j}`, for `j ≤ n`, of `x`
along `w` by `h`: they start at `x^{h,w}_{<0} = x`, and for `j < n`
`x^{h,w}_{<j+1} = (h(t_j w) ∗_j x^{h,w}_{<j}) ∗_j h(s_j w)⁻¹`, where a factor over a face of `w`
that lies in `A` is left out.

The file formalizes the following items of the blueprint section `sec:relcylinders-conjugates`:
the left and right factors and the steps of a conjugation (`conjLeft`, `conjRight`, `conjStep`;
`def:conjugate-step`), the partial conjugates and the conjugate (`conjugateUpTo`, `conjugate`;
`def:conjugate-along`), conjugates along a cell of `A` (`conjugateUpTo_of_mem`;
`lem:conjugate-in-sub`) and along a cell whose proper faces below a dimension `d` lie in `A`
(`conjugateUpTo_of_faces_mem`; `lem:conjugate-faces-in-sub`), compatibility of a family of middle
cells at a cell (`IsCompatibleAt`; `def:compatible-at`), and the extension of a family given below a bound by identity cells
(`extendFamily`, `extendFamily_of_lt`; `def:family-extension`). The other theorems of the file are
the defining equations of these definitions, stated for rewriting. The main declarations are
`conjugateUpTo`, `conjugate`, `IsCompatibleAt` and `extendFamily`.

The formalization departs from the blueprint in the form of the two factors
(`rem:conjugate-total`). The blueprint sends `x` to `m ∗_j x` when the `j`-cell `u` lies outside `A`
and `s(m) = t_j(x)`, and to `x` otherwise; `conjLeft` sends `x` to `x` when `u` lies in `A` and to
the composite `m ∗_j x` of `O` otherwise. The two maps agree because that composite has the value
`x` when `s(m) ≠ t_j(x)`. The right factor is treated in the same way.

## Background

*Composition operations* `O` on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`,
blueprint `def:composition-operations`) consist of whiskering operations and, for every `j`, a
reversal operation and an identity operation, all cells of `E` with prescribed source and target.
For `j < b`, a `(j+1)`-cell `m` and a `b`-cell `x` of `Y`, they give the composite `m ∗_j x`
(`CompositionOps.whiskerL`, in `Coherator/Composites.lean`), defined when `s(m) = t_j(x)`, and
the composite `x ∗_j m` (`CompositionOps.whiskerR`), defined when `s_j(x) = t(m)`
(`def:ops-composites`); in the formalization both are total, with the value `x` on cells that are
not composable (`rem:ops-composites-encoding`). The reversal `m⁻¹` of a `(j+1)`-cell `m`
(`CompositionOps.reversal`) runs from `t(m)` to `s(m)`, and the identity cell `1_y` of a `j`-cell
`y` (`CompositionOps.identity`, in `Coherator/IdentityCells.lean`, `def:ops-identity-cells`)
is a `(j+1)`-cell from `y` to `y`. A *sub-presheaf* `A` of `W` (`SubPresheaf`, in
`Prerequisites/SubPresheaf.lean`, `def:sub-presheaf`) is a family of subsets of the sets of cells
closed under restriction; `A.mem k v` says that the `k`-cell `v` lies in `A`. For `a < b` and a
label `ε ∈ {σ, τ}` (`Globe.Face.sigma`, `Globe.Face.tau`), `gsFace W h ε w` (in
`Globular/GlobeFace.lean`, `def:gs-faces`) is the face `ε_{a,b}^* w` of a `b`-cell `w` of `W`, written
`s_a(w)` for `σ` and `t_a(w)` for `τ`. Finally, `Y.val.Cell b` is the set of `b`-cells of the
underlying presheaf of `Y`, and `Y.val.src`, `Y.val.tgt` give the source and the target of a cell
of positive dimension.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Graded maps and families of middle cells -/

/-- A *graded map* `f : W → Y` from a globular set `W` to a model `Y` of `E` (blueprint
`def:graded-map`): a function sending each `k`-cell `v` of `W` to a `k`-cell `f(v)` of `Y`, for
every `k`. It need not commute with faces. -/
abbrev GradedMap (W : Presheaf Globe.category) (Y : Mod E) : Type :=
  (k : Nat) → W.obj k → Y.val.Cell k

/-- A *family of middle cells below `e`* for a sub-presheaf `A` of a globular set `W` in a model `Y`
(blueprint `def:middle-cells`): it sends each `k < e` and each `k`-cell `v` of `W` outside `A`
to a `(k+1)`-cell `h(v)` of `Y`. The cell is given as a function of a proof of `v ∉ A`. -/
abbrev MiddleCellsBelow (W : Presheaf Globe.category) (A : SubPresheaf W) (Y : Mod E) (e : Nat) :
    Type :=
  (k : Nat) → k < e → (v : W.obj k) → ¬ A.mem k v → Y.val.Cell (k + 1)

/-- A *family of middle cells without bound* for a sub-presheaf `A` of a globular set `W` in a model
`Y` (blueprint `def:middle-cells`): it sends each `k`-cell `v` of `W` outside `A`, in every
dimension `k`, to a `(k+1)`-cell `h(v)` of `Y`. Its restriction below `e` is `fun k _ => h k`. -/
abbrev MiddleCells (W : Presheaf Globe.category) (A : SubPresheaf W) (Y : Mod E) : Type :=
  (k : Nat) → (v : W.obj k) → ¬ A.mem k v → Y.val.Cell (k + 1)

variable (O : CompositionOps E)
variable (W : Presheaf Globe.category) (A : SubPresheaf W)

/-! ### The two factors of a step -/

open Classical in
/-- The left factor over a cell `u` by `m` (blueprint `def:conjugate-step` (1)). Let `j < b`, `u` a
`j`-cell of `W` and `m` a `(j+1)`-cell of `Y`, given when `u` lies outside `A`. The left factor is
the map on the `b`-cells of `Y` that sends `x` to `x` if `u ∈ A` and to the composite `m ∗_j x` of
`O` if `u ∉ A`. The cell `m` is passed as a function of a proof of `u ∉ A`. -/
noncomputable def conjLeft (Y : Mod E) {j b : Nat} (hj : j < b) (u : W.obj j)
    (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b) : Y.val.Cell b :=
  if hu : A.mem j u then x else O.whiskerL Y hj (m hu) x

open Classical in
/-- The right factor over a cell `v` by `m` (blueprint `def:conjugate-step` (1)). Let `j < b`, `v` a
`j`-cell of `W` and `m` a `(j+1)`-cell of `Y`, given when `v` lies outside `A`. The right factor is
the map on the `b`-cells of `Y` that sends `x` to `x` if `v ∈ A` and to the composite `x ∗_j m⁻¹`
of `O` if `v ∉ A`. The cell `m` is passed as a function of a proof of `v ∉ A`. -/
noncomputable def conjRight (Y : Mod E) {j b : Nat} (hj : j < b) (v : W.obj j)
    (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) : Y.val.Cell b :=
  if hv : A.mem j v then x else O.whiskerR Y hj x (O.reversal Y (m hv))

/-- Step `j` along `w` by `h` (blueprint `def:conjugate-step` (2)). Let `n ≤ b`, `w` an `n`-cell of
`W`, `h` a family of middle cells below `n` and `j < n`. Step `j` is the map on the `b`-cells of
`Y` that applies the left factor over `t_j(w)` by `h(t_j(w))` and then the right factor over
`s_j(w)` by `h(s_j(w))`. The family `h` sends `k < n`, a `k`-cell `v` of `W` and a proof of
`v ∉ A` to the `(k+1)`-cell `h(v)` of `Y` (`def:middle-cells`). -/
noncomputable def conjStep (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (h : MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j < n) (x : Y.val.Cell b) : Y.val.Cell b :=
  conjRight O W A Y (Nat.lt_of_lt_of_le hj hnb) (gsFace W hj Globe.Face.sigma w)
    (h j hj (gsFace W hj Globe.Face.sigma w))
    (conjLeft O W A Y (Nat.lt_of_lt_of_le hj hnb) (gsFace W hj Globe.Face.tau w)
      (h j hj (gsFace W hj Globe.Face.tau w)) x)

/-- The defining equation of step `j` along `w`, stated for rewriting. -/
theorem conjStep_def (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (h : MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j < n) (x : Y.val.Cell b) :
    conjStep O W A Y hnb w h j hj x
      = conjRight O W A Y (Nat.lt_of_lt_of_le hj hnb) (gsFace W hj Globe.Face.sigma w)
          (h j hj (gsFace W hj Globe.Face.sigma w))
          (conjLeft O W A Y (Nat.lt_of_lt_of_le hj hnb) (gsFace W hj Globe.Face.tau w)
            (h j hj (gsFace W hj Globe.Face.tau w)) x) := rfl

/-! ### The partial conjugates -/

/-- The partial conjugates (blueprint `def:conjugate-along`). Let `n ≤ b`, `w` an `n`-cell of `W`,
`x` a `b`-cell of `Y` and `h` a family of middle cells below `n`. For `j ≤ n`,
`conjugateUpTo O W A Y hnb w x h j hj` is the partial conjugate `x^{h,w}_{<j}` of `x` along `w` by
`h`, defined by recursion on `j`: `x^{h,w}_{<0} = x`, and `x^{h,w}_{<j+1}` is the image of
`x^{h,w}_{<j}` under step `j` along `w` by `h`. -/
noncomputable def conjugateUpTo (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (x : Y.val.Cell b)
    (h : MiddleCellsBelow W A Y n) :
    (j : Nat) → j ≤ n → Y.val.Cell b :=
  fun j => Nat.rec (motive := fun j => j ≤ n → Y.val.Cell b) (fun _ => x)
    (fun j ih hj => conjStep O W A Y hnb w h j hj (ih (Nat.le_of_succ_le hj))) j

/-- The conjugate (blueprint `def:conjugate-along`). Let `w` be an `n`-cell of `W`, `x` an `n`-cell
of `Y` and `h` a family of middle cells below `n`. The conjugate of `x` along `w` by `h` is the
partial conjugate `x^{h,w}_{<n}`; when `x = f(w)` the blueprint writes it `(f(w))^h`. -/
noncomputable def conjugate (Y : Mod E) {n : Nat} (w : W.obj n) (x : Y.val.Cell n)
    (h : MiddleCellsBelow W A Y n) : Y.val.Cell n :=
  conjugateUpTo O W A Y (Nat.le_refl n) w x h n (Nat.le_refl n)

/-- The partial conjugate below `0` is the cell itself: `x^{h,w}_{<0} = x`. -/
theorem conjugateUpTo_zero (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n) (x : Y.val.Cell b)
    (h : MiddleCellsBelow W A Y n) (hj : 0 ≤ n) :
    conjugateUpTo O W A Y hnb w x h 0 hj = x := rfl

/-- The recursion step of the partial conjugates: for `j < n`, `x^{h,w}_{<j+1}` is the image of
`x^{h,w}_{<j}` under step `j` along `w` by `h`. -/
theorem conjugateUpTo_succ (Y : Mod E) {n b : Nat} (hnb : n ≤ b) (w : W.obj n) (x : Y.val.Cell b)
    (h : MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j + 1 ≤ n) :
    conjugateUpTo O W A Y hnb w x h (j + 1) hj
      = conjStep O W A Y hnb w h j hj (conjugateUpTo O W A Y hnb w x h j (Nat.le_of_succ_le hj)) :=
  rfl

/-- The defining equation `(x)^h = x^{h,w}_{<n}` of the conjugate, stated for rewriting. -/
theorem conjugate_def (Y : Mod E) {n : Nat} (w : W.obj n) (x : Y.val.Cell n)
    (h : MiddleCellsBelow W A Y n) :
    conjugate O W A Y w x h = conjugateUpTo O W A Y (Nat.le_refl n) w x h n (Nat.le_refl n) := rfl

/-! ### Reading the factors -/

variable {O W A}

/-- The left factor over a cell `u` of `A` sends every cell to itself. -/
theorem conjLeft_of_mem (Y : Mod E) {j b : Nat} (hj : j < b) (u : W.obj j) (hu : A.mem j u)
    (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    conjLeft O W A Y hj u m x = x :=
  dite_eq_left hu

/-- The left factor over a cell `u` outside `A` by `m` sends `x` to the composite `m ∗_j x` of `O`.
-/
theorem conjLeft_of_not_mem (Y : Mod E) {j b : Nat} (hj : j < b) (u : W.obj j)
    (hu : ¬ A.mem j u) (m : ¬ A.mem j u → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    conjLeft O W A Y hj u m x = O.whiskerL Y hj (m hu) x :=
  dite_eq_right hu

/-- The right factor over a cell `v` of `A` sends every cell to itself. -/
theorem conjRight_of_mem (Y : Mod E) {j b : Nat} (hj : j < b) (v : W.obj j) (hv : A.mem j v)
    (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    conjRight O W A Y hj v m x = x :=
  dite_eq_left hv

/-- The right factor over a cell `v` outside `A` by `m` sends `x` to the composite `x ∗_j m⁻¹` of
`O`. -/
theorem conjRight_of_not_mem (Y : Mod E) {j b : Nat} (hj : j < b) (v : W.obj j)
    (hv : ¬ A.mem j v) (m : ¬ A.mem j v → Y.val.Cell (j + 1)) (x : Y.val.Cell b) :
    conjRight O W A Y hj v m x = O.whiskerR Y hj x (O.reversal Y (m hv)) :=
  dite_eq_right hv

/-- **Conjugates along a cell of the sub-presheaf** (blueprint `lem:conjugate-in-sub`). Let `O` be
composition operations on a globular extension `E`, `W` a globular set, `A` a sub-presheaf of `W`
and `Y` a model of `E`. Let `n ≤ b`, `w` an `n`-cell of `W` that lies in `A`, `x` a `b`-cell of `Y`
and `h` a family of middle cells below `n`. Then `x^{h,w}_{<j} = x` for every `j ≤ n`. -/
theorem conjugateUpTo_of_mem (Y : Mod E) {n b : Nat} (hnb : n ≤ b) {w : W.obj n}
    (hw : A.mem n w) (x : Y.val.Cell b)
    (h : MiddleCellsBelow W A Y n)
    (j : Nat) (hj : j ≤ n) : conjugateUpTo O W A Y hnb w x h j hj = x := by
  revert hj
  -- Induction on `j`; the partial conjugate below `0` is `x` by definition.
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    have hjn : j < n := Nat.lt_of_succ_le hj
    -- The faces `t_j(w)` and `s_j(w)` are restrictions of `w`, so they lie in `A`.
    have hu : A.mem j (gsFace W hjn Globe.Face.tau w) :=
      A.restrict_mem (Globe.face j n hjn Globe.Face.tau) hw
    have hv : A.mem j (gsFace W hjn Globe.Face.sigma w) :=
      A.restrict_mem (Globe.face j n hjn Globe.Face.sigma) hw
    -- By the induction hypothesis step `j` is applied to `x`, and both of its factors, being over
    -- cells of `A`, return their argument.
    have h₁ : conjugateUpTo O W A Y hnb w x h (j + 1) hj = conjStep O W A Y hnb w h j hjn x :=
      Eq.trans (conjugateUpTo_succ O W A Y hnb w x h j hj)
        (congrArg (conjStep O W A Y hnb w h j hjn) (ih (Nat.le_of_succ_le hj)))
    rw [h₁, conjStep_def, conjLeft_of_mem Y _ _ hu, conjRight_of_mem Y _ _ hv]

/-- **Conjugates along a cell whose low faces lie in the sub-presheaf** (blueprint
`lem:conjugate-faces-in-sub`). Let `E` be a globular extension, `O` composition operations on `E`,
`W` a globular set, `A` a sub-presheaf of `W` and `Y` a model of `E`. Let `n ≤ b` and `d ≤ n` be
natural numbers and `w` an `n`-cell of `W` such that `s_j(w)` and `t_j(w)` lie in `A` for every
`j < d`. Let `x` be a `b`-cell of `Y` and `h` a family of middle cells below `n`. Then
`x^{h,w}_{<d} = x`.

The hypothesis `hw` quantifies over the two labels `ε ∈ {σ, τ}` of the faces `s_j(w)` and
`t_j(w)`, and over `j < n` with `j < d` (the face `s_j(w)` is defined for `j < n`). -/
theorem conjugateUpTo_of_faces_mem (O : CompositionOps E) (W : Presheaf Globe.category)
    (A : SubPresheaf W) (Y : Mod E) {n b d : Nat} (hnb : n ≤ b) (hdn : d ≤ n) {w : W.obj n}
    (hw : ∀ (j : Nat) (hj : j < n), j < d → ∀ ε : Globe.Face, A.mem j (gsFace W hj ε w))
    (x : Y.val.Cell b) (h : Model.MiddleCellsBelow W A Y n) :
    conjugateUpTo O W A Y hnb w x h d hdn = x := by
  -- Induction on `d`; the partial conjugate below `0` is `x` by definition.
  induction d with
  | zero => rfl
  | succ j ih =>
    have hjn : j < n := Nat.lt_of_succ_le hdn
    -- By the induction hypothesis step `j` is applied to `x`. It applies the left factor over
    -- `t_j(w)` and the right factor over `s_j(w)`; both faces lie in `A` by `hw`, so both factors
    -- return their argument.
    have h₁ : conjugateUpTo O W A Y hnb w x h (j + 1) hdn = conjStep O W A Y hnb w h j hjn x :=
      Eq.trans (conjugateUpTo_succ O W A Y hnb w x h j hdn)
        (congrArg (conjStep O W A Y hnb w h j hjn)
          (ih (Nat.le_of_succ_le hdn) (fun j' hj' hjd ε => hw j' hj' (Nat.lt_succ_of_lt hjd) ε)))
    rw [h₁, conjStep_def, conjLeft_of_mem Y _ _ (hw j hjn (Nat.lt_succ_self j) Globe.Face.tau),
      conjRight_of_mem Y _ _ (hw j hjn (Nat.lt_succ_self j) Globe.Face.sigma)]

/-! ### Compatible middle cells -/

variable (O W A)

/-- Compatibility of a family of middle cells at a cell (blueprint `def:compatible-at`). Let
`f₀, f₁ : W → Y` be graded maps, that is, functions sending each `k`-cell of `W` to a `k`-cell of
`Y`, not required to commute with faces, and let `h` be a family of middle cells without bound,
sending each `k`-cell `v` of `W` outside `A` to a `(k+1)`-cell `h(v)` of `Y`. For a `k`-cell `v`
of `W` outside `A`, the family `h` is compatible at `v` with `f₀` and `f₁` when
`s(h(v)) = (f₀(v))^h` and `t(h(v)) = f₁(v)`, the conjugate being formed with `O` along `v` by the
restriction of `h` below `k` (the argument `fun k' _ => h k'`). -/
def IsCompatibleAt {Y : Mod E} (f₀ f₁ : GradedMap W Y)
    (h : MiddleCells W A Y) {k : Nat} (v : W.obj k)
    (hv : ¬ A.mem k v) : Prop :=
  Y.val.src (h k v hv) = conjugate O W A Y v (f₀ k v) (fun k' _ => h k') ∧
    Y.val.tgt (h k v hv) = f₁ k v

/-- The defining equations of compatibility at a cell, stated as an equivalence for rewriting. -/
theorem isCompatibleAt_def {Y : Mod E} (f₀ f₁ : GradedMap W Y)
    (h : MiddleCells W A Y) {k : Nat} (v : W.obj k)
    (hv : ¬ A.mem k v) :
    IsCompatibleAt O W A f₀ f₁ h v hv ↔
      (Y.val.src (h k v hv) = conjugate O W A Y v (f₀ k v) (fun k' _ => h k') ∧
        Y.val.tgt (h k v hv) = f₁ k v) := Iff.rfl

open Classical in
/-- The extension of a family by identity cells (blueprint `def:family-extension`). Let
`f₀ : W → Y` be a graded map, `e` a natural number and `h` a family of middle cells below `e`. The
extension `h̃` is the family of middle cells without bound with `h̃(v) = h(v)` for a `k`-cell
`v ∉ A` with `k < e`, and `h̃(v) = 1_{f₀(v)}`, the identity cell of `O`, for a `k`-cell `v ∉ A`
with `k ≥ e`. Conjugates by `h̃` along cells of dimension at most `e` are the conjugates by `h`
(`lem:conjugate-family-extension`, `conjugateUpTo_extendFamily` in
`RelativeCylinder/ConjugateNatural.lean`). -/
noncomputable def extendFamily {Y : Mod E} (f₀ : GradedMap W Y) {e : Nat}
    (h : MiddleCellsBelow W A Y e) :
    MiddleCells W A Y :=
  fun k v hv => if hk : k < e then h k hk v hv else O.identity Y (f₀ k v)

/-- Below the bound the extension is the given family (blueprint `def:family-extension`): for a
`k`-cell `v` of `W` outside `A` with `k < e`, `h̃(v) = h(v)`. -/
theorem extendFamily_of_lt {Y : Mod E} (f₀ : GradedMap W Y) {e : Nat}
    (h : MiddleCellsBelow W A Y e) {k : Nat}
    (hk : k < e) (v : W.obj k) (hv : ¬ A.mem k v) :
    extendFamily O W A f₀ h k v hv = h k hk v hv :=
  dite_eq_left hk

end HomotopyHypothesis.Model
