import HomotopyHypothesis.RelativeCylinder.SetCylinderCells
import HomotopyHypothesis.RelativeCylinder.ConjugateNatural
import HomotopyHypothesis.FreeModels.FreeRelative

/-!
# Solutions below a rank: faces of the bottom and top cells, and the middle formula

Let `E` be a globular extension with composition operations `O`, `W` a globular set, `A` a
sub-presheaf of `W`, `F_A` a model of `E` and `η_A : A → F_A` a morphism of globular sets into the
underlying globular set of `F_A`. Let `S` be the system of cylinder generators over `F_A`
(`cylCells`), `Y` a model of `E`, `f : F_A → Y` a morphism of models, `N` a natural number and `y`
a solution of `S` below `N` at `f`. This file proves Step 2 of the proof of
`thm:set-relative-cylinder-exists` (blueprint section `sec:relcylinders-setcylinders`). Part (i)
says that the bottom cells `β_{f,y}` and the top cells `θ_{f,y}` commute with faces in codimension
one on the cells available below `N`, and that their values at the source and the target of an
`(n+1)`-cell are parallel when both faces are available (`cylBot_faces`, `cylTop_faces`). Part (ii)
says that for every `n`-cell `w` of `W` with `2 depth_A(w) < N` the cells `χ_{f,y}(w)` and
`θ_{f,y}(w)` are parallel (`cylMid_parallel`). The second part is proved by strong induction on
`n` through `lem:conjugate-faces` (a), applied in `⟨w⟩` to the graded maps `β_{f,y}` and
`θ_{f,y}` and to the family `u ↦ y_{m(u)}` extended by identity cells (`cylMidFam`,
`def:family-extension`): compatibility and the face lemma are stated for families of middle cells
without bound, while `u ↦ y_{m(u)}` is given only below `n`.

The formalization departs from the blueprint proof in two places. Step 2 (i) of the blueprint
gives the commutation with faces in every codimension on all cells available below `N`
(`lem:maps-from-faces` (1)); here codimension one is proved on the available cells, and every
codimension only for the bottom cells on the cells of `⟨w⟩` (`cylBotFam_faces`), which is the form
used in Step 2 (ii). In Step 2 (ii), the equation `s(y_{m(u)}) = χ_{f,y}(u)` at a proper face `u`
of `w` outside `A` is proved without the induction hypothesis, since the first member of `π(a, b)`
is `a` for all `a` and `b` (`lem:pair-or-first` (1)); only the equation
`t(y_{m(u)}) = θ_{f,y}(u)` uses it.

The main result is `cylMid_parallel`. Step 3 (`SetCylinderNatural.lean`) uses it together with
`cylBot_faces`, `cylTop_faces`, the families `cylBotFam`, `cylTopFam`, `cylMidFam` and the lemmas
`cylBotFam_faces` and `cylMidFam_compatible`; Step 4 (`SetCylinderSolutions.lean`) uses
`cylMid_parallel`. No declaration of this file is named in a blueprint `\lean` tag.

## Background

The following notions are defined in `RelativeCylinder/SetCylinderCells.lean` (Step 1 of the
proof). A `k`-cell `v` of `W` is available below `N` (`CylAvail W A N k v`) if `v ∈ A` or
`2 depth_A(v) < N`, where `depth_A` is the depth relative to `A` (`def:depth`); it is stated as the
implication `v ∉ A → 2 depth_A(v) < N`. For such a cell the bottom cell `β_{f,y}(v)` (`cylBotVal`)
and the top cell `θ_{f,y}(v)` (`cylTopVal`) are `f(η_A(v))` if `v ∈ A`, and otherwise the values
`y_{b(v)}` and `y_{t(v)}` of the cylinder generators `b(v)` and `t(v)`. For an `n`-cell `w` of
`W`, `⟨w⟩` (`cylFaces w`) is the element subfunctor of `w` regarded as a globular set, whose cells
are `w` and its faces (`def:element-sub`); a cell of `⟨w⟩` is a cell `u.val` of `W` with a proof
that it lies in `⟨w⟩`. The sub-presheaf `⟨w⟩ ∩ A` (`cylFacesSub A w`) is the preimage of `A`, and
`cylFacesTop w` is `w` as an `n`-cell of `⟨w⟩`. When `2 depth_A(w) < N`, every cell of `⟨w⟩` is
available below `N`, and `χ_{f,y}(w)` (`cylMidConj`) is the conjugate of `β_{f,y}(w)` along `w` by
the family `u ↦ y_{m(u)}` of middle cells below `n` (`cylMidVals`), formed in `⟨w⟩` relative to
`⟨w⟩ ∩ A`.

A solution of `S` below `N` at `f` (`RankedCells.IsSolBelow`, in `FreeModels/RankedCellsDefs.lean`,
`def:ranked-cells-solution`) is a family `y` of cells `y_c ∈ Y_{dim c}`, one for each cylinder
generator `c` of rank less than `N`, such that the boundary of `y_c` is the boundary formula of `c`
at `f` and `y`; in Lean the family takes a generator and a proof that its rank is less than `N`.
For an `(n+1)`-cell `v` outside `A` the formula of `b(v)` is `π(β_{f,y}(s_n(v)), β_{f,y}(t_n(v)))`
and that of `t(v)` is `π(θ_{f,y}(s_n(v)), θ_{f,y}(t_n(v)))`; for an `n`-cell `w` outside `A` the
formula of `m(w)` is `π(χ_{f,y}(w), θ_{f,y}(w))`. Here `π(a, b)` (`pairOrFirst`, in
`FreeModels/FreeSystem.lean`, `def:pair-or-first`) is `(a, b)` if `a` and `b` are parallel and
`(a, a)` otherwise.

The following notions are defined in `RelativeCylinder/ConjugateDefs.lean`. A graded map `W → Y`
sends each `k`-cell of `W` to a `k`-cell of `Y` and need not commute with faces. A family of middle
cells without bound sends each `k`-cell `v` of `W` outside `A` to a `(k+1)`-cell of `Y`. Such a
family `h` is compatible at `v` with graded maps `f₀` and `f₁` (`IsCompatibleAt`,
`def:compatible-at`) if `s(h(v)) = (f₀(v))^h` and `t(h(v)) = f₁(v)`, where `(f₀(v))^h` is the
conjugate of `f₀(v)` along `v` by `h` (`conjugate`, `def:conjugate-along`). The extension of a
family `h` below `e` by identity cells (`extendFamily`, `def:family-extension`) takes the value
`h(v)` at a `k`-cell `v ∉ A` with `k < e` and the identity cell `1_{f₀(v)}` of `O` at one with
`k ≥ e`.

Faces are written as follows: `Y.val.restrictCell ε x` is the face with label `ε` in dimension `n`
of an `(n+1)`-cell `x` of `Y`; for `h : a < b`, `cellFace Y.val h ε x` and `gsFace W h ε v` are the
faces with label `ε` in dimension `a` of a `b`-cell `x` of `Y` and of a `b`-cell `v` of `W`; the
labels `Globe.Face.sigma` and `Globe.Face.tau` give the source and the target. The proposition
`Y.val.Parallel n a b` says that the `n`-cells `a` and `b` are parallel (`def:presheaf-parallel`);
it holds for all `0`-cells.
-/
set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (O : CompositionOps E)
variable {W : Presheaf Globe.category} {A : SubPresheaf W}
variable {FA : Mod E} (ηA : PresheafHom A.toPresheaf (globCells FA.val))

/-- The cells available below `N` are closed under faces in codimension one: if an `(n+1)`-cell `v`
of `W` is available below `N`, so is its face with label `e` in dimension `n`. A face outside `A`
forces `v ∉ A`, since `A` is closed under faces, and has smaller depth than `v` (`cylFace_rank`). -/
theorem cylAvail_face (N : Nat) (n : Nat) (e : Globe.Face) (v : W.obj (n + 1))
    (p : CylAvail W A N (n + 1) v) : CylAvail W A N n (gsFace W (Nat.lt_succ_self n) e v) := by
  intro h
  have hv : ¬ A.mem (n + 1) v := fun hv => h (A.restrict_mem _ hv)
  exact Nat.lt_trans (cylFace_rank n v e h) (p hv)

/-- Step 2 (i) of the proof of `thm:set-relative-cylinder-exists` for the bottom cells. Let `y` be a
solution of `S` below `N` at `f` and `n ≥ 0`. For every `(n+1)`-cell `v` of `W` whose source
`s_n(v)` and target `t_n(v)` are available below `N`, the cells `β_{f,y}(s_n(v))` and
`β_{f,y}(t_n(v))` are parallel; and for every `(n+1)`-cell `v` available below `N` and every label
`e`, the face of `β_{f,y}(v)` with label `e` in dimension `n` is `β_{f,y}` of the face of `v` with
label `e`. This is `lem:faces-of-formula` (2) for the cells available below `N` (`cylAvail_face`);
outside `A` its hypothesis is the solution equation at `b(v)`. -/
theorem cylBot_faces {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) (n : Nat) :
    (∀ (v : W.obj (n + 1))
        (ps : CylAvail W A N n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma v))
        (pt : CylAvail W A N n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau v)),
        Y.val.Parallel n (cylBotVal ηA f y n _ ps) (cylBotVal ηA f y n _ pt)) ∧
      ∀ (v : W.obj (n + 1)) (p : CylAvail W A N (n + 1) v) (e : Globe.Face),
        Y.val.restrictCell e (cylBotVal ηA f y (n + 1) v p)
          = cylBotVal ηA f y n (gsFace W (Nat.lt_succ_self n) e v) (cylAvail_face N n e v p) := by
  have hxS : ∀ (m : Nat) (v : W.obj (m + 1)) (p : CylAvail W A N (m + 1) v),
      ¬ A.mem (m + 1) v →
        Y.val.bdryOf (m + 1) (cylBotVal ηA f y (m + 1) v p)
          = pairOrFirst Y.val
              (cylBotVal ηA f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma v)
                (cylAvail_face N m Globe.Face.sigma v p))
              (cylBotVal ηA f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau v)
                (cylAvail_face N m Globe.Face.tau v p)) :=
    fun m v p hA => Eq.trans
      (congrArg (Y.val.bdryOf (m + 1)) (cylBotVal_of_not_mem ηA f y (m + 1) v p hA))
      (hsol (SetCylCell.bot (m + 1) v hA) (p hA))
  exact faces_of_formula W A ηA f (cylAvail_face N) (cylBotVal ηA f y)
    (fun k v _ h => cylBotVal_of_mem ηA f y k v h) hxS n

/-- Step 2 (i) of the proof of `thm:set-relative-cylinder-exists` for the top cells. Let `y` be a
solution of `S` below `N` at `f` and `n ≥ 0`. For every `(n+1)`-cell `v` of `W` whose source
`s_n(v)` and target `t_n(v)` are available below `N`, the cells `θ_{f,y}(s_n(v))` and
`θ_{f,y}(t_n(v))` are parallel; and for every `(n+1)`-cell `v` available below `N` and every label
`e`, the face of `θ_{f,y}(v)` with label `e` in dimension `n` is `θ_{f,y}` of the face of `v` with
label `e`. This is `lem:faces-of-formula` (2), as for `cylBot_faces`, with the solution equation at
`t(v)`. -/
theorem cylTop_faces {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) (n : Nat) :
    (∀ (v : W.obj (n + 1))
        (ps : CylAvail W A N n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma v))
        (pt : CylAvail W A N n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau v)),
        Y.val.Parallel n (cylTopVal ηA f y n _ ps) (cylTopVal ηA f y n _ pt)) ∧
      ∀ (v : W.obj (n + 1)) (p : CylAvail W A N (n + 1) v) (e : Globe.Face),
        Y.val.restrictCell e (cylTopVal ηA f y (n + 1) v p)
          = cylTopVal ηA f y n (gsFace W (Nat.lt_succ_self n) e v) (cylAvail_face N n e v p) := by
  have hxS : ∀ (m : Nat) (v : W.obj (m + 1)) (p : CylAvail W A N (m + 1) v),
      ¬ A.mem (m + 1) v →
        Y.val.bdryOf (m + 1) (cylTopVal ηA f y (m + 1) v p)
          = pairOrFirst Y.val
              (cylTopVal ηA f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma v)
                (cylAvail_face N m Globe.Face.sigma v p))
              (cylTopVal ηA f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau v)
                (cylAvail_face N m Globe.Face.tau v p)) :=
    fun m v p hA => Eq.trans
      (congrArg (Y.val.bdryOf (m + 1)) (cylTopVal_of_not_mem ηA f y (m + 1) v p hA))
      (hsol (SetCylCell.top (m + 1) v hA) (p hA))
  exact faces_of_formula W A ηA f (cylAvail_face N) (cylTopVal ηA f y)
    (fun k v _ h => cylTopVal_of_mem ηA f y k v h) hxS n

/-! ### The families on the faces of a cell -/

/-- For an `n`-cell `w` of `W` with `2 depth_A(w) < N`, the bottom cells `u ↦ β_{f,y}(u)` on the
cells of `⟨w⟩`, as a graded map `⟨w⟩ → Y`; every cell of `⟨w⟩` is available below `N`
(`cylFaces_bot_rank`). It is the bottom to which `lem:conjugate-faces` is applied in
`cylMid_parallel`. -/
noncomputable def cylBotFam {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N) : GradedMap (cylFaces w) Y :=
  fun k u => cylBotVal ηA f y k u.val (fun _ => cylFaces_bot_rank w u hN)

/-- For an `n`-cell `w` of `W` with `2 depth_A(w) < N`, the top cells `u ↦ θ_{f,y}(u)` on the cells
of `⟨w⟩`, as a graded map `⟨w⟩ → Y`. It is the top to which `lem:conjugate-faces` is applied in
`cylMid_parallel`. -/
noncomputable def cylTopFam {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N) : GradedMap (cylFaces w) Y :=
  fun k u => cylTopVal ηA f y k u.val (fun _ => cylFaces_bot_rank w u hN)

/-- For an `n`-cell `w` of `W` with `2 depth_A(w) < N`, the extension by identity cells
(`def:family-extension`) of the family `u ↦ y_{m(u)}` of middle cells below `n` on `⟨w⟩`
(`cylMidVals`): its value at a `k`-cell `u` of `⟨w⟩` outside `A` is `y_{m(u)}` if `k < n` and
`1_{β_{f,y}(u)}` if `k ≥ n`. Compatibility and the face lemma of conjugates are stated for families
without bound, and this is the family to which they are applied. -/
noncomputable def cylMidFam {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N) :
    (k : Nat) → (u : (cylFaces w).obj k) → ¬ (cylFacesSub A w).mem k u → Y.val.Cell (k + 1) :=
  extendFamily O (cylFaces w) (cylFacesSub A w) (cylBotFam ηA f y w hN) (cylMidVals y w hN)

/-- Let `y` be a solution of `S` below `N` at `f` and `w` an `n`-cell of `W` with
`2 depth_A(w) < N`. For every `b`-cell `u` of `⟨w⟩`, every `a < b` and every label `e`, the face of
`β_{f,y}(u)` with label `e` in dimension `a` is `β_{f,y}` of the face of `u` with label `e` in
dimension `a`. It follows from the codimension-one case (`cylBot_faces`) by `lem:maps-from-faces`
(1); at `u = w` it is hypothesis (ii) of `lem:conjugate-faces`. -/
theorem cylBotFam_faces {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N) (b : Nat) (u : (cylFaces w).obj b) {a : Nat} (h : a < b)
    (e : Globe.Face) :
    cellFace Y.val h e (cylBotFam ηA f y w hN b u)
      = cylBotFam ηA f y w hN a (gsFace (cylFaces w) h e u) :=
  gsFace_of_restrictCell (D := fun _ _ => True) (fun _ _ _ _ _ _ => True.intro)
    (fun k u _ => cylBotFam ηA f y w hN k u)
    (fun m u _ e => (cylBot_faces O ηA f y hsol m).2 u.val _ e) b u True.intro h e

/-- Let `y` be a solution of `S` below `N` at `f`, `w` an `n`-cell of `W` with `2 depth_A(w) < N`,
`k < n`, and `u` a `k`-cell of `⟨w⟩` outside `A`. Then `s(y_{m(u)})` is the conjugate of
`β_{f,y}(u)` along `u` by the restriction below `k` of the family `u' ↦ y_{m(u')}`, formed in `⟨w⟩`
relative to `⟨w⟩ ∩ A`. The solution equation at `m(u)` gives `s(y_{m(u)}) = χ_{f,y}(u)` whether or
not `χ_{f,y}(u)` and `θ_{f,y}(u)` are parallel (`lem:pair-or-first` (1)), and
`lem:conjugate-transport` for the inclusion `⟨u⟩ ⊆ ⟨w⟩` (`lem:element-sub-least`) moves the
conjugate from `⟨u⟩` to `⟨w⟩`. -/
theorem cylMid_src_face {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N) {k : Nat} (hk : k < n) (u : (cylFaces w).obj k)
    (hu : ¬ A.mem k u.val) :
    Y.val.src (cylMidVals y w hN k hk u hu)
      = conjugate O (cylFaces w) (cylFacesSub A w) Y u (cylBotFam ηA f y w hN k u)
          (fun j hj => cylMidVals y w hN j (Nat.lt_trans hj hk)) := by
  have h₁ := hsol (SetCylCell.mid k u.val hu) (cylFaces_mid_rank hk w u hu hN)
  have h₂ := Eq.trans (congrArg Presheaf.PairOf.src h₁) (pairOrFirst_src _ _ _)
  have h₃ := conjugate_transport O (A' := cylFacesSub A u.val) (A := cylFacesSub A w)
    (SubPresheaf.inclOfLe (SubPresheaf.ofElement_le u.property)) (fun _ _ => Iff.rfl) Y
    (cylFacesTop u.val) (cylBotVal ηA f y k u.val (fun _ => cylFaces_bot_rank w u hN))
    (fun j hj => cylMidVals y w hN j (Nat.lt_trans hj hk))
  exact Eq.trans h₂ h₃

/-- Let `y` be a solution of `S` below `N` at `f` and `w` an `n`-cell of `W` with
`2 depth_A(w) < N`, and suppose that `t(y_{m(u)}) = θ_{f,y}(u)` for every `k < n` and every
`k`-cell `u` of `⟨w⟩` outside `A`. Then for every `k < n` and every label `ε` such that the face of
`w` with label `ε` in dimension `k` lies outside `A`, the extended family `cylMidFam` is compatible
at that face with `β_{f,y}` and `θ_{f,y}` on `⟨w⟩` (`def:compatible-at`). This is hypothesis (i) of
`lem:conjugate-faces`; the source equation is `cylMid_src_face` with
`lem:conjugate-family-extension`. -/
theorem cylMidFam_compatible {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N)
    (hmt : ∀ (k : Nat) (hk : k < n) (u : (cylFaces w).obj k) (hu : ¬ A.mem k u.val),
      Y.val.tgt (cylMidVals y w hN k hk u hu) = cylTopFam ηA f y w hN k u)
    (k : Nat) (hk : k < n) (ε : Globe.Face)
    (hu : ¬ (cylFacesSub A w).mem k (gsFace (cylFaces w) hk ε (cylFacesTop w))) :
    IsCompatibleAt O (cylFaces w) (cylFacesSub A w) (cylBotFam ηA f y w hN) (cylTopFam ηA f y w hN)
      (cylMidFam O ηA f y w hN) _ hu := by
  have hext := extendFamily_of_lt O (cylFaces w) (cylFacesSub A w) (cylBotFam ηA f y w hN)
    (cylMidVals y w hN) hk _ hu
  constructor
  · refine Eq.trans (congrArg Y.val.src hext) ?_
    refine Eq.trans (cylMid_src_face O ηA f y hsol w hN hk _ hu) ?_
    exact (conjugateUpTo_extendFamily Y (cylBotFam ηA f y w hN) (cylMidVals y w hN)
      (Nat.le_of_lt hk) (Nat.le_refl k) _ _ k (Nat.le_refl k)).symm
  · exact Eq.trans (congrArg Y.val.tgt hext) (hmt k hk _ hu)

/-- Step 2 (ii) of the proof of `thm:set-relative-cylinder-exists`. Let `y` be a solution of `S`
below `N` at `f`. For every `n ≥ 0` and every `n`-cell `w` of `W` with `2 depth_A(w) < N`, the
cells `χ_{f,y}(w)` and `θ_{f,y}(w)` are parallel, so the formula `π(χ_{f,y}(w), θ_{f,y}(w))` of
`m(w)` is their pair. The proof is by strong induction on `n`. -/
theorem cylMid_parallel {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) (n : Nat) (w : W.obj n)
    (hN : 2 * depth W A n w < N) :
    Y.val.Parallel n (cylMidConj O ηA f y w hN) (cylTopVal ηA f y n w (fun _ => hN)) := by
  -- The strong induction on the dimension is an induction on `m` of the statement for all `j < m`.
  have hall : ∀ (m j : Nat), j < m → ∀ (v : W.obj j) (hv : 2 * depth W A j v < N),
      Y.val.Parallel j (cylMidConj O ηA f y v hv) (cylTopVal ηA f y j v (fun _ => hv)) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro j hj v hv
      cases Nat.lt_or_ge j m with
      | inl hlt => exact ih j hlt v hv
      | inr hge =>
        have hjm : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
        subst hjm
        cases j with
        | zero => exact True.intro
        | succ i =>
          -- The induction hypothesis at a proper face `u` of `v` outside `A` and the solution
          -- equation at `m(u)` give `t(y_{m(u)}) = θ_{f,y}(u)`.
          have hmt : ∀ (k : Nat) (hk : k < i + 1) (u : (cylFaces v).obj k)
              (hu : ¬ A.mem k u.val),
              Y.val.tgt (cylMidVals y v hv k hk u hu) = cylTopFam ηA f y v hv k u := by
            intro k hk u hu
            have hpar := ih k hk u.val (cylFaces_bot_rank v u hv)
            have h₁ := hsol (SetCylCell.mid k u.val hu) (cylFaces_mid_rank hk v u hu hv)
            exact congrArg Presheaf.PairOf.tgt
              (Eq.trans h₁ (pairOrFirst_of_parallel Y.val _ _ hpar))
          have hagree : ∀ (k : Nat) (u : (cylFaces v).obj k), (cylFacesSub A v).mem k u →
              cylBotFam ηA f y v hv k u = cylTopFam ηA f y v hv k u := fun k u h =>
            Eq.trans (cylBotVal_of_mem ηA f y k u.val h) (cylTopVal_of_mem ηA f y k u.val h).symm
          -- `χ_{f,y}(v)` is the conjugate by the extended family
          -- (`lem:conjugate-family-extension`), and `lem:conjugate-faces` (a) gives its faces in
          -- dimension `i` as `θ_{f,y}` of the faces of `v`; by Step 2 (i) these are the faces of
          -- `θ_{f,y}(v)`.
          have hconj : cylMidConj O ηA f y v hv
              = conjugateUpTo O (cylFaces v) (cylFacesSub A v) Y (Nat.le_refl (i + 1))
                  (cylFacesTop v) (cylBotFam ηA f y v hv (i + 1) (cylFacesTop v))
                  (fun k _ => cylMidFam O ηA f y v hv k) (i + 1) (Nat.le_refl (i + 1)) :=
            (conjugateUpTo_extendFamily Y (cylBotFam ηA f y v hv) (cylMidVals y v hv)
              (Nat.le_refl (i + 1)) (Nat.le_refl (i + 1)) _ _ (i + 1) (Nat.le_refl (i + 1))).symm
          have hface : ∀ ε : Globe.Face,
              cellFace Y.val (Nat.lt_succ_self i) ε (cylMidConj O ηA f y v hv)
                = cylTopFam ηA f y v hv i (gsFace (cylFaces v) (Nat.lt_succ_self i) ε
                    (cylFacesTop v)) := by
            intro ε
            rw [hconj]
            exact cellFace_conjugateUpTo_below Y hagree (Nat.le_refl (i + 1)) (Nat.le_refl (i + 1))
              (cylFacesTop v) (fun k hk ε' hu => cylMidFam_compatible O ηA f y hsol v hv hmt k hk ε' hu)
              _ (fun i' hi' ε' => cylBotFam_faces O ηA f y hsol v hv (i + 1) (cylFacesTop v) hi' ε')
              (Nat.le_refl (i + 1)) (Nat.lt_succ_self i) ε
          have htop := (cylTop_faces O ηA f y hsol i).2 v (fun _ => hv)
          exact ⟨Eq.trans (hface Globe.Face.sigma) (htop Globe.Face.sigma).symm,
            Eq.trans (hface Globe.Face.tau) (htop Globe.Face.tau).symm⟩
  exact hall (n + 1) n (Nat.lt_succ_self n) w hN

end HomotopyHypothesis.Model
