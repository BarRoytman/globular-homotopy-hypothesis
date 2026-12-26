import HomotopyHypothesis.RelativeCylinder.SetCylinder
import HomotopyHypothesis.FreeModels.RankedCellsDefs
import HomotopyHypothesis.FreeModels.FreeSystem

/-!
# The system of cylinder generators

Let `E` be a globular extension with composition operations `O`, `W` a globular set, `A` a
sub-presheaf of `W`, `F_A` a model of `E` and `η_A : A → F_A` a morphism of globular sets into the
underlying globular set of `F_A`. This file constructs the system of ranked generators `S` over
`F_A` of Step 1 of the proof of `thm:set-relative-cylinder-exists` (blueprint section
`sec:relcylinders-setcylinders`). Its generators are the cylinder generators `b(w)`, `t(w)` and
`m(w)` of `A ⊆ W`, one of each for every cell `w` of `W` outside `A`, with the dimensions and ranks
of `def:set-cylinder-generators`. The system is `cylCells`, and its boundary formulas are
`cylBdry`. Freeness of `F_A` on `A` is not assumed here; it enters at Step 5, in
`SetCylinderSolutions.lean`. Steps 2 and 3 of the proof are in `SetCylinderFaces.lean` and
`SetCylinderNatural.lean`.

Fix a model `Y`, a morphism of models `f : F_A → Y`, a natural number `N`, and a family `y` of
cells `y_c` of `Y` of dimension `|c|` indexed by the cylinder generators `c` of rank less than
`N`. A cell `v` of `W` is available below `N` (`CylAvail`) if `v ∈ A` or `2 depth_A(v) < N`. For
such a cell the bottom cell `β_{f,y}(v)` (`cylBotVal`) is `f(η_A(v))` if `v ∈ A` and `y_{b(v)}`
otherwise, and the top cell `θ_{f,y}(v)` (`cylTopVal`) is `f(η_A(v))` if `v ∈ A` and `y_{t(v)}`
otherwise. For an `n`-cell `w` with `2 depth_A(w) < N`, the cell `χ_{f,y}(w)` (`cylMidConj`) is
the conjugate of `β_{f,y}(w)` along `w` by the middle cells `u ↦ y_{m(u)}` (`cylMidVals`), formed
in the element subfunctor `⟨w⟩` of `w` relative to `⟨w⟩ ∩ A`. Write `π` for the pair of two cells
(`def:pair-or-first`) and `s_n(w)`, `t_n(w)` for the source and the target of an `(n+1)`-cell `w`.
The boundary formulas are: for a `0`-cell `w`, the unique boundary datum of dimension `0` for
`b(w)` and for `t(w)`; for an `(n+1)`-cell `w`, `π(β_{f,y}(s_n(w)), β_{f,y}(t_n(w)))` for `b(w)`
and `π(θ_{f,y}(s_n(w)), θ_{f,y}(t_n(w)))` for `t(w)`; and for an `n`-cell `w`,
`π(χ_{f,y}(w), θ_{f,y}(w))` for `m(w)`. The formula of a generator is read at `N` equal to its
rank. In the Lean statements a family `y` is a function of a generator `c` and a proof of
`r(c) < N`, where `r(c)` is the rank of `c`.

The conjugate `χ_{f,y}(w)` is formed in `⟨w⟩` and not in `W` because a family of middle cells
along a cell of `W` has a value at every cell of `W` of smaller dimension outside `A`, while the
family `y` has values only at the generators of rank less than `N`. The proper faces of `w`
outside `A` have smaller depth than `w` (`lem:depth-face`), so their middle cells are available.
The last declaration, `conjugate_transport`, is the case `j = n = b` of
`lem:conjugate-transport`. The later steps use it to identify `χ_{f,y}(w)` with the conjugate of
`β_{f,y}(w)` along `w` formed in `W` (Steps 4 and 5), and `χ_{f,y}(u)`, for a proper face `u` of
`w`, with the conjugate along `u` formed in `⟨w⟩` (Step 2).

The main declaration is `cylCells`. The later steps reason about its formulas through
`cylBotVal`, `cylTopVal`, `cylMidConj`, their unfolding lemmas, and the rank bounds
`cylFace_rank`, `cylFaces_bot_rank` and `cylFaces_mid_rank`. No declaration of this file is
named in a blueprint `\lean` tag: the system it constructs appears in the blueprint only inside
the proof of `thm:set-relative-cylinder-exists`.

## Background

The cylinder generators form the type `SetCylCell W A` (in `RelativeCylinder/SetCylinder.lean`,
`def:set-cylinder-generators`), with constructors `bot n w hw`, `top n w hw` and `mid n w hw` for
`b(w)`, `t(w)` and `m(w)`, where `w` is an `n`-cell of `W` and `hw` says that `w ∉ A`. Their
dimensions (`SetCylCell.dim`) are `n`, `n` and `n + 1`, and their ranks (`SetCylCell.rank`) are
`2 depth_A(w)`, `2 depth_A(w)` and `2 depth_A(w) + 1`. The depth `depth W A n w` (in
`FreeModels/Depth.lean`, `def:depth`) is `0` for a `0`-cell; for an `(n+1)`-cell it is the larger
of the contributions of its source and target, where a face in `A` contributes `0` and a face `v`
outside `A` contributes `depth_A(v) + 1`. A system of ranked generators over `F_A`
(`RankedCells`, in `FreeModels/RankedCellsDefs.lean`, `def:ranked-cells`) consists of a set of
generators, each with a dimension, a rank and a boundary formula; the formula of a generator `g`
assigns to every model `Y`, every morphism of models `f : F_A → Y` and every family of cells
indexed by the generators of rank less than the rank of `g` a boundary datum of dimension
`|g|` in `Y`. A boundary datum of dimension `0` is the single element `()`, and one of
dimension `n + 1` is a parallel pair of `n`-cells (`Presheaf.Bdry`). The pair `π(x, x')` of two
cells `x` and `x'` of the same dimension (`pairOrFirst`, in `FreeModels/FreeSystem.lean`,
`def:pair-or-first`) is `(x, x')` if they are parallel and `(x, x)` otherwise. For an `n`-cell `w` of `W`, an `n`-cell `x` of
`Y` and a family `h` of middle cells below `n` (cells `h(v) ∈ Y_{k+1}` for the cells `v ∈ W_k`
outside `A` with `k < n`), the conjugate `conjugate O W A Y w x h` (in
`RelativeCylinder/ConjugateDefs.lean`, `def:conjugate-along`) is the last of the partial
conjugates `x_0 = x` and `x_{j+1} = (h(t_j w) ∗_j x_j) ∗_j h(s_j w)⁻¹`, a factor being left out
when its face lies in `A`; the composites and reversals are those of `O`. The element subfunctor
`SubPresheaf.ofElement w` (`def:element-sub`) consists of `w` and its faces; regarded as a
globular set (`def:sub-presheaf-presheaf`), its cells are pairs of a cell of `W` and a proof of
membership, and `⟨w⟩ ∩ A` is the preimage of `A` under the inclusion
(`SubPresheaf.preimage`, `def:sub-presheaf-preimage`), so that a cell of `⟨w⟩` lies in it exactly
when its underlying cell of `W` lies in `A`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (O : CompositionOps E)
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

/-- A `k`-cell `v` of `W` is available below `N` if `v ∈ A` or `2 depth_A(v) < N` (Step 1 of the
proof of `thm:set-relative-cylinder-exists`): then the bottom and top cells of `v` can be read from
a family of values of the generators of rank less than `N`. It is stated as the implication
`v ∉ A → 2 depth_A(v) < N`, whose proof is passed to `cylBotVal` and `cylTopVal`. -/
def CylAvail (W : Presheaf Globe.category) (A : SubPresheaf W) (N : Nat) (k : Nat)
    (v : W.obj k) : Prop :=
  ∀ _ : ¬ A.mem k v, 2 * depth W A k v < N

/-- For an `(n+1)`-cell `w` of `W` and a codimension-one face `v` of `w` outside `A`,
`2 depth_A(v) < 2 depth_A(w)` (from `lem:depth-face` (1)). So the faces of `w` are available below
the rank of `b(w)` and `t(w)`, at which their boundary formulas are read. -/
theorem cylFace_rank (n : Nat) (w : W.obj (n + 1)) (e : Globe.Face) :
    ∀ _ : ¬ A.mem n (gsFace W (Nat.lt_succ_self n) e w),
      2 * depth W A n (gsFace W (Nat.lt_succ_self n) e w) < 2 * depth W A (n + 1) w :=
  fun h => Nat.mul_lt_mul_of_pos_left (depth_face_lt W A (Nat.lt_succ_self n) e w h)
    (Nat.zero_lt_succ 1)

/-- The element subfunctor `⟨w⟩` of a cell `w` of `W` (`def:element-sub`), regarded as a globular
set: its cells are `w` and its faces. The conjugate `χ_{f,y}(w)` is formed in it. -/
abbrev cylFaces {n : Nat} (w : W.obj n) : Presheaf Globe.category :=
  (SubPresheaf.ofElement w).toPresheaf

/-- The sub-presheaf `⟨w⟩ ∩ A` of `⟨w⟩`, the preimage of `A` under the inclusion of `⟨w⟩` into
`W` (`def:sub-presheaf-preimage`). A cell of `⟨w⟩` lies in it exactly when its underlying cell of
`W` lies in `A`, by definition. -/
abbrev cylFacesSub (A : SubPresheaf W) {n : Nat} (w : W.obj n) : SubPresheaf (cylFaces w) :=
  SubPresheaf.preimage (SubPresheaf.ofElement w).incl A

/-- The cell `w`, as an `n`-cell of `⟨w⟩`, along which `χ_{f,y}(w)` is formed. -/
abbrev cylFacesTop {n : Nat} (w : W.obj n) : (cylFaces w).obj n :=
  ⟨w, SubPresheaf.mem_ofElement_self w⟩

/-- For an `n`-cell `w` of `W` with `2 depth_A(w) < N` and a `k`-cell `u` of `⟨w⟩`,
`2 depth_A(u) < N` (from `lem:depth-face` (3)). So every cell of `⟨w⟩` is available below `N`. -/
theorem cylFaces_bot_rank {k n N : Nat} (w : W.obj n) (u : (cylFaces w).obj k)
    (hN : 2 * depth W A n w < N) : 2 * depth W A k u.val < N :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (depth_le_of_mem_ofElement W A w u.property)) hN

/-- For `k < n`, an `n`-cell `w` of `W` with `2 depth_A(w) < N` and a `k`-cell `u` of `⟨w⟩`
outside `A`, `2 depth_A(u) + 1 < N` (from `lem:depth-face` (2)). So the generator `m(u)` has rank
less than `N`, and its value is available to form `χ_{f,y}(w)`. -/
theorem cylFaces_mid_rank {k n N : Nat} (hk : k < n) (w : W.obj n) (u : (cylFaces w).obj k)
    (hu : ¬ A.mem k u.val) (hN : 2 * depth W A n w < N) : 2 * depth W A k u.val + 1 < N := by
  have hd : depth W A k u.val < depth W A n w := depth_lt_of_mem_ofElement W A hk w u.property hu
  have h₁ : 2 * depth W A k u.val + 1 < 2 * (depth W A k u.val + 1) :=
    Nat.lt_succ_self (2 * depth W A k u.val + 1)
  have h₂ : 2 * (depth W A k u.val + 1) ≤ 2 * depth W A n w := Nat.mul_le_mul_left 2 hd
  exact Nat.lt_trans (Nat.lt_of_lt_of_le h₁ h₂) hN

variable {FA : Mod E} (ηA : PresheafHom A.toPresheaf (globCells FA.val))

open Classical in

/-- The bottom cell `β_{f,y}(v)` of a cell `v` of `W` available below `N`, for a morphism of
models `f : F_A → Y` and values `y` of the generators of rank less than `N`: `f(η_A(v))` if
`v ∈ A`, and `y_{b(v)}` otherwise. -/
noncomputable def cylBotVal {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (hv : CylAvail W A N k v) : Y.val.Cell k :=
  if h : A.mem k v then f.app _ (ηA.app k ⟨v, h⟩) else y (SetCylCell.bot k v h) (hv h)

open Classical in

/-- The top cell `θ_{f,y}(v)` of a cell `v` of `W` available below `N`: `f(η_A(v))` if `v ∈ A`,
and `y_{t(v)}` otherwise. -/
noncomputable def cylTopVal {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (hv : CylAvail W A N k v) : Y.val.Cell k :=
  if h : A.mem k v then f.app _ (ηA.app k ⟨v, h⟩) else y (SetCylCell.top k v h) (hv h)

/-- For an `n`-cell `w` of `W` with `2 depth_A(w) < N`, the family of middle cells below `n` on
`⟨w⟩` relative to `⟨w⟩ ∩ A` given by `u ↦ y_{m(u)}`, by which `χ_{f,y}(w)` is formed. -/
def cylMidVals {Y : Mod E} {N : Nat} (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    {n : Nat} (w : W.obj n) (hN : 2 * depth W A n w < N) :
    (j : Nat) → j < n → (u : (cylFaces w).obj j) → ¬ (cylFacesSub A w).mem j u →
      Y.val.Cell (j + 1) :=
  fun j hj u hu => y (SetCylCell.mid j u.val hu) (cylFaces_mid_rank hj w u hu hN)

/-- The cell `χ_{f,y}(w)` of an `n`-cell `w` of `W` with `2 depth_A(w) < N`: the conjugate of
`β_{f,y}(w)` along `w` by the family `u ↦ y_{m(u)}` (`cylMidVals`), formed in `⟨w⟩` relative to
`⟨w⟩ ∩ A`. It is the source in the boundary formula of `m(w)`. -/
noncomputable def cylMidConj {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) {n : Nat} (w : W.obj n)
    (hN : 2 * depth W A n w < N) : Y.val.Cell n :=
  conjugate O (cylFaces w) (cylFacesSub A w) Y (cylFacesTop w)
    (cylBotVal ηA f y n w (fun _ => hN)) (cylMidVals y w hN)

/-- For a cell `v ∈ A`, `β_{f,y}(v) = f(η_A(v))`. -/
theorem cylBotVal_of_mem {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (h : A.mem k v) : cylBotVal ηA f y k v (fun h' => absurd h h') = f.app _ (ηA.app k ⟨v, h⟩) :=
  dite_eq_left h

/-- For a cell `v ∉ A` available below `N`, `β_{f,y}(v) = y_{b(v)}`. -/
theorem cylBotVal_of_not_mem {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (hv : CylAvail W A N k v) (h : ¬ A.mem k v) :
    cylBotVal ηA f y k v hv = y (SetCylCell.bot k v h) (hv h) :=
  dite_eq_right h

/-- For a cell `v ∈ A`, `θ_{f,y}(v) = f(η_A(v))`. -/
theorem cylTopVal_of_mem {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (h : A.mem k v) : cylTopVal ηA f y k v (fun h' => absurd h h') = f.app _ (ηA.app k ⟨v, h⟩) :=
  dite_eq_left h

/-- For a cell `v ∉ A` available below `N`, `θ_{f,y}(v) = y_{t(v)}`. -/
theorem cylTopVal_of_not_mem {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (hv : CylAvail W A N k v) (h : ¬ A.mem k v) :
    cylTopVal ηA f y k v hv = y (SetCylCell.top k v h) (hv h) :=
  dite_eq_right h

/-- For a morphism of models `g : Y → Y'` and a cell `v` of `W` available below `N`,
`β_{g∘f, g(y)}(v) = g(β_{f,y}(v))`, where `g(y)` is the family `(g(y_c))_c`. This is the first
observation of Step 3 of the proof of `thm:set-relative-cylinder-exists`; the proof distinguishes
whether `v` lies in `A`. -/
theorem cylBotVal_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    {N : Nat} (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (hv : CylAvail W A N k v) :
    cylBotVal ηA ((modelCat E).comp g f) (fun h hh => g.app _ (y h hh)) k v hv
      = g.app _ (cylBotVal ηA f y k v hv) := by
  by_cases h : A.mem k v
  · exact Eq.trans (cylBotVal_of_mem ηA _ _ k v h)
      (congrArg (g.app _) (cylBotVal_of_mem ηA f y k v h).symm)
  · exact Eq.trans (cylBotVal_of_not_mem ηA _ _ k v hv h)
      (congrArg (g.app _) (cylBotVal_of_not_mem ηA f y k v hv h).symm)

/-- For a morphism of models `g : Y → Y'` and a cell `v` of `W` available below `N`,
`θ_{g∘f, g(y)}(v) = g(θ_{f,y}(v))`, where `g(y)` is the family `(g(y_c))_c`. -/
theorem cylTopVal_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    {N : Nat} (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim) (k : Nat) (v : W.obj k)
    (hv : CylAvail W A N k v) :
    cylTopVal ηA ((modelCat E).comp g f) (fun h hh => g.app _ (y h hh)) k v hv
      = g.app _ (cylTopVal ηA f y k v hv) := by
  by_cases h : A.mem k v
  · exact Eq.trans (cylTopVal_of_mem ηA _ _ k v h)
      (congrArg (g.app _) (cylTopVal_of_mem ηA f y k v h).symm)
  · exact Eq.trans (cylTopVal_of_not_mem ηA _ _ k v hv h)
      (congrArg (g.app _) (cylTopVal_of_not_mem ηA f y k v hv h).symm)

/-- The boundary formulas of the cylinder generators (Step 1 of the proof of
`thm:set-relative-cylinder-exists`), at a morphism of models `f : F_A → Y` and values `y` of the
generators of rank less than the rank of the generator. For a `0`-cell `w` the formula of `b(w)`
and of `t(w)` is the unique boundary datum `()` of dimension `0`. For an `(n+1)`-cell `w` with
source `s_n(w)` and target `t_n(w)`, the formula of `b(w)` is
`π(β_{f,y}(s_n(w)), β_{f,y}(t_n(w)))` and that of `t(w)` is
`π(θ_{f,y}(s_n(w)), θ_{f,y}(t_n(w)))`. For an `n`-cell `w` the formula of `m(w)` is
`π(χ_{f,y}(w), θ_{f,y}(w))`. Here `π` is the pair of two cells (`pairOrFirst`): `π(x, x')` is
`(x, x')` if `x` and `x'` are parallel and `(x, x)` otherwise. Step 2 of the proof shows that the
two cells of each formula are parallel at solutions below the rank of the generator. -/
noncomputable def cylBdry : (g : SetCylCell W A) → (Y : Mod E) → (modelCat E).Hom FA Y →
    ((h : SetCylCell W A) → h.rank < g.rank → Y.val.Cell h.dim) → Y.val.Bdry g.dim
  | SetCylCell.bot 0 _ _, _, _, _ => ()
  | SetCylCell.bot (n + 1) w _, Y, f, y =>
    pairOrFirst Y.val
      (cylBotVal ηA f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)
        (cylFace_rank n w Globe.Face.sigma))
      (cylBotVal ηA f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w)
        (cylFace_rank n w Globe.Face.tau))
  | SetCylCell.top 0 _ _, _, _, _ => ()
  | SetCylCell.top (n + 1) w _, Y, f, y =>
    pairOrFirst Y.val
      (cylTopVal ηA f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)
        (cylFace_rank n w Globe.Face.sigma))
      (cylTopVal ηA f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w)
        (cylFace_rank n w Globe.Face.tau))
  | SetCylCell.mid n w _, Y, f, y =>
    pairOrFirst Y.val (cylMidConj O ηA f y w (Nat.lt_succ_self _))
      (cylTopVal ηA f y n w (fun _ => Nat.lt_succ_self _))

/-- The system of ranked generators `S` over `F_A` of Step 1 of the proof of
`thm:set-relative-cylinder-exists`, for a model `F_A` and a morphism of globular sets
`η_A : A → F_A`: its generators are the cylinder generators of `A ⊆ W`, with their dimensions and
ranks (`def:set-cylinder-generators`), and its boundary formulas are `cylBdry`. -/
noncomputable def cylCells : RankedCells FA where
  Gen := SetCylCell W A
  dim := SetCylCell.dim
  rank := SetCylCell.rank
  bdry := cylBdry O ηA

/-- Conjugates along a morphism of globular sets, for the full conjugate (the case `j = n = b`
of `lem:conjugate-transport`). Let `W'` be a globular set with a sub-presheaf `A'`, and
`p : W' → W` a morphism of globular sets such that a cell `v` of `W'` lies in `A'` if and only if
`p(v)` lies in `A`. Let `Y` be a model, `w'` a `b`-cell of `W'`, `x` a `b`-cell of `Y`, and `μ` a
family of middle cells below `b` for `A ⊆ W` in `Y`. Then the conjugate of `x` along `w'` by
`μ ∘ p`, formed for `A' ⊆ W'`, equals the conjugate of `x` along `p(w')` by `μ`, formed for
`A ⊆ W`. The family `μ ∘ p` is written out in the statement: its value at `v ∉ A'` is `μ(p(v))`,
with `p(v) ∉ A` by the hypothesis on `p`. -/
theorem conjugate_transport {W' : Presheaf Globe.category} {A' : SubPresheaf W'}
    (p : PresheafHom W' W) (hp : ∀ (k : Nat) (v : W'.obj k), A'.mem k v ↔ A.mem k (p.app k v))
    (Y : Mod E) {b : Nat} (w' : W'.obj b) (x : Y.val.Cell b)
    (mid : (n : Nat) → n < b → (v : W.obj n) → ¬ A.mem n v → Y.val.Cell (n + 1)) :
    conjugate O W' A' Y w' x (fun n hn v hv => mid n hn (p.app n v) (fun h => hv ((hp n v).mpr h)))
      = conjugate O W A Y (p.app b w') x mid :=
  conjugateUpTo_transport p hp Y (Nat.le_refl b) w' x mid b (Nat.le_refl b)

end HomotopyHypothesis.Model
