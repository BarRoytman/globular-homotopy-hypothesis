import HomotopyHypothesis.FreeModels.FreeSystem
import HomotopyHypothesis.FreeModels.RankedCellsDefs
import HomotopyHypothesis.FreeModels.Depth

/-!
# The standard system of a sub-globular set

The system of ranked generators of a sub-globular set, ranked by depth, and its naturality.
Blueprint chapter "Free models on globular sets" (`ch:free-models`), section "Free models on
globular sets" (`sec:free-on`): `def:standard-system`, part (2) of `lem:faces-of-formula`, and
`lem:standard-system-natural`, with the remark `rem:standard-system`. These enter the proofs of
`thm:free-on-exists` and `thm:free-on-relative-complex`.

Let `A ⊆ W` be a sub-globular set and `F_A` a model with a morphism of globular sets
`η_A : A → ι^* F_A`. The standard system `depthSystem W A η_A` over `F_A`
(FreeModels/RankedCells.lean) has
* as generators the cells `w ∈ W_n` outside `A`, of dimension `n` and rank `dp_A(w)`, the depth of
  `w` relative to `A` (FreeModels/Depth.lean);
* as boundary formula, for `w` of dimension `m + 1`, at a morphism of models `f : F_A → Y` and a
  family `y`, the pair `par(γ(σ w), γ(τ w))` of the values at the source and the target of `w`
  (`pairOrFirst`, `def:pair-or-first`), where the value `γ(u)` (`depthVal`, written `γ_{f,y}(u)` in
  the blueprint) is `f(η_A(u))` for `u` in `A` and the cell `y_u` of the generator `u`
  otherwise. A face outside `A` has smaller depth (`lem:depth-face`), so the formula reads only
  generators of smaller rank.

A family of cells of a model `Y` given by this formula, on sets of cells closed under faces in
codimension one, has the faces prescribed by `W`, and its values at the two faces of a cell are
parallel (`faces_of_formula`, `lem:faces-of-formula`, part (2)): on `A` by the naturality of `η_A`
and `f`, outside `A` by part (1) (`restrictCell_of_pairOrFirst`, FreeModels/FreeSystem.lean). The
system is natural (`depthSystem_isNatural`): morphisms of models commute with `γ`, and at a
solution below the rank of `w` the two values `γ(σ w)` and `γ(τ w)` are parallel, so that the
formula is their pair on both sides (`depthVal_parallel`, by `faces_of_formula` on the cells of
smaller depth). In the library a generator is a pair `(n, w)` with a proof that `w` is not in `A`,
and `γ(u)` takes a proof that `u` lies in `A` or has depth below the bound as an argument
(`rem:standard-system`). The same system, for the empty sub-globular set over the empty model,
gives the existence of free models (`thm:free-on-exists`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (W : Presheaf Globe.category) (A : SubPresheaf W) {FA : Mod E}
  (ηA : PresheafHom A.toPresheaf (globCells FA.val))

open Classical in
/-- The value at a cell (`def:standard-system`, part (1)). For a morphism of models `f : F_A → Y`,
a bound `N` and a family `y` of cells indexed by the generators of depth less than `N`, the value
`γ(u)` at a cell `u ∈ W_m` that lies in `A` or has depth less than `N` (the hypothesis `hu`):
`f(η_A(u))` if `u` lies in `A`, and `y_u` otherwise. -/
noncomputable def depthVal {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (vals : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → depth W A h.1 h.2.val < N →
      Y.val.Cell h.1)
    (m : Nat) (u : W.obj m) (hu : ¬ A.mem m u → depth W A m u < N) : Y.val.Cell m :=
  if hA : A.mem m u then f.app _ (ηA.app m ⟨u, hA⟩) else vals ⟨m, u, hA⟩ (hu hA)

/-- The value at a cell `u` of `A` is `γ(u) = f(η_A(u))`. The bound is vacuous for `u` in `A`; the
statement uses the proof `fun h' => absurd hA h'`, and the equation applies to `depthVal` with any
proof of the bound. -/
theorem depthVal_of_mem {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (vals : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → depth W A h.1 h.2.val < N →
      Y.val.Cell h.1)
    (m : Nat) (u : W.obj m) (hA : A.mem m u) :
    depthVal W A ηA f vals m u (fun h' => absurd hA h') = f.app _ (ηA.app m ⟨u, hA⟩) :=
  dite_eq_left hA

/-- The value at a cell `u` outside `A` is the cell `y_u` of the generator `u`. -/
theorem depthVal_of_not_mem {Y : Mod E} (f : (modelCat E).Hom FA Y) {N : Nat}
    (vals : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → depth W A h.1 h.2.val < N →
      Y.val.Cell h.1)
    (m : Nat) (u : W.obj m) (hu : ¬ A.mem m u → depth W A m u < N) (hA : ¬ A.mem m u) :
    depthVal W A ηA f vals m u hu = vals ⟨m, u, hA⟩ (hu hA) :=
  dite_eq_right hA

/-- The boundary formula of a generator `w ∈ W_n` (`def:standard-system`, part (2)): the unique
boundary datum of dimension `0` if `n = 0`, and the pair `par(γ(σ w), γ(τ w))` of the values at the
source and the target of `w` if `n = m + 1` (`def:pair-or-first`), with the bound `N = dp_A(w)`.
The values are defined by `lem:depth-face`, part (1). -/
noncomputable def depthBdry {Y : Mod E} (f : (modelCat E).Hom FA Y) :
    (n : Nat) → (w : W.obj n) →
      ((h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → depth W A h.1 h.2.val < depth W A n w →
        Y.val.Cell h.1) → Y.val.Bdry n
  | 0, _, _ => ()
  | m + 1, w, vals =>
    pairOrFirst Y.val
      (depthVal W A ηA f vals m
          (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) w)
        (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.sigma w hA))
      (depthVal W A ηA f vals m
          (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) w)
        (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.tau w hA))

/-- The standard system of `A ⊆ W` over `(F_A, η_A)` (`def:standard-system`, part (2)): the system
of ranked generators over `F_A` (`def:ranked-cells`) whose generators are the cells `w ∈ W_n`
outside `A`, of dimension `n` and rank `dp_A(w)`, with the boundary formula `depthBdry`. -/
noncomputable def depthSystem : RankedCells FA where
  Gen := Σ n : Nat, {w : W.obj n // ¬ A.mem n w}
  dim c := c.1
  rank c := depth W A c.1 c.2.val
  bdry c _ f vals := depthBdry W A ηA f c.1 c.2.val vals

/-- A morphism of models `f : F_A → Y` commutes with the faces of the cells `f(η_A(v))`, `v ∈ A`:
`e^*(f(η_A(v))) = f(η_A(e_{m,m+1}^* v))`, by the naturality of `η_A` and of `f`. A step of the
proof of `lem:faces-of-formula`, part (2); no blueprint node of its own. -/
theorem restrictCell_app_ηA {Y : Mod E} (f : (modelCat E).Hom FA Y) {m : Nat} (e : Globe.Face)
    (v : W.obj (m + 1)) (hA : A.mem (m + 1) v) :
    Y.val.restrictCell e (f.app _ (ηA.app (m + 1) ⟨v, hA⟩))
      = f.app _ (ηA.app m ⟨gsFace W (Nat.lt_succ_self m) e v, A.restrict_mem _ hA⟩) := by
  have h₁ := ηA.naturality (Globe.face m (m + 1) (Nat.lt_succ_self m) e) ⟨v, hA⟩
  have h₂ := f.naturality (E.globeFace m e) (ηA.app (m + 1) ⟨v, hA⟩)
  exact Eq.trans h₂.symm (congrArg (f.app _) h₁.symm)

/-- Families of cells given by the boundary formula (`lem:faces-of-formula`, part (2)). Let
`f : F_A → Y` be a morphism of models, `P_n` sets of cells of `W` closed under faces in
codimension one, and `x` a family of cells of `Y` on them with `x(v) = f(η_A(v))` for `v` in `A`
and, for `v` outside `A` of dimension `m + 1`, `∂x(v) = par(x(σ v), x(τ v))`. Then for every `n`,
the values of `x` at the two faces of an `(n + 1)`-cell whose faces lie in `P_n` are parallel, and
`x` has the faces prescribed by `W`: `e^*(x(v)) = x(e_{n,n+1}^* v)` for `v ∈ P_{n+1}`. On `A` this
is naturality (`restrictCell_app_ηA`), outside `A` the boundary formula, through part (1)
(`restrictCell_of_pairOrFirst`); parallelism is then `parallel_of_restrictCell`. -/
theorem faces_of_formula {Y : Mod E} (f : (modelCat E).Hom FA Y)
    {P : (n : Nat) → W.obj n → Prop}
    (hP : ∀ (m : Nat) (e : Globe.Face) (v : W.obj (m + 1)), P (m + 1) v →
      P m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) e) v))
    (x : (n : Nat) → (v : W.obj n) → P n v → Y.val.Cell n)
    (hxA : ∀ (n : Nat) (v : W.obj n) (p : P n v) (hA : A.mem n v),
      x n v p = f.app _ (ηA.app n ⟨v, hA⟩))
    (hxS : ∀ (m : Nat) (v : W.obj (m + 1)) (p : P (m + 1) v), ¬ A.mem (m + 1) v →
      Y.val.bdryOf (m + 1) (x (m + 1) v p)
        = pairOrFirst Y.val
            (x m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) v)
              (hP m Globe.Face.sigma v p))
            (x m (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) v)
              (hP m Globe.Face.tau v p)))
    (n : Nat) :
    (∀ (v : W.obj (n + 1))
        (ps : P n (W.restrict (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.sigma) v))
        (pt : P n (W.restrict (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.tau) v)),
        Y.val.Parallel n (x n _ ps) (x n _ pt)) ∧
      ∀ (v : W.obj (n + 1)) (p : P (n + 1) v) (e : Globe.Face),
        Y.val.restrictCell e (x (n + 1) v p)
          = x n (W.restrict (Globe.face n (n + 1) (Nat.lt_succ_self n) e) v) (hP n e v p) := by
  have hfaces : ∀ (m : Nat) (v : W.obj (m + 1)) (p : P (m + 1) v) (e : Globe.Face),
      Y.val.restrictCell e (x (m + 1) v p)
        = x m (gsFace W (Nat.lt_succ_self m) e v) (hP m e v p) := by
    refine restrictCell_of_pairOrFirst hP x (fun m v p => ?_)
    by_cases hA : A.mem (m + 1) v
    · refine Or.inl (fun e => ?_)
      refine Eq.trans (congrArg (Y.val.restrictCell e) (hxA (m + 1) v p hA)) ?_
      refine Eq.trans (restrictCell_app_ηA W A ηA f e v hA) ?_
      exact (hxA m _ (hP m e v p) (A.restrict_mem _ hA)).symm
    · exact Or.inr (hxS m v p hA)
  refine ⟨?_, hfaces n⟩
  cases n with
  | zero => exact fun _ _ _ => trivial
  | succ m => exact fun v ps pt => parallel_of_restrictCell hP x (hfaces m) v ps pt

/-- Morphisms of models `k : Y → Y'` commute with the values:
`γ_{k ∘ f, (k(y_u))_u}(u) = k(γ_{f,y}(u))`. A step of the proof of `lem:standard-system-natural`,
part (2); no blueprint node of its own. -/
theorem depthVal_map {Y Y' : Mod E} (k : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    {N : Nat}
    (vals : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → depth W A h.1 h.2.val < N →
      Y.val.Cell h.1)
    (m : Nat) (u : W.obj m) (hu : ¬ A.mem m u → depth W A m u < N) :
    depthVal W A ηA ((modelCat E).comp k f) (fun h hh => k.app _ (vals h hh)) m u hu
      = k.app _ (depthVal W A ηA f vals m u hu) := by
  by_cases hA : A.mem m u
  · exact Eq.trans (depthVal_of_mem W A ηA _ _ m u hA)
      (congrArg (k.app _) (depthVal_of_mem W A ηA f vals m u hA).symm)
  · exact Eq.trans (depthVal_of_not_mem W A ηA _ _ m u hu hA)
      (congrArg (k.app _) (depthVal_of_not_mem W A ηA f vals m u hu hA).symm)

/-- At a solution, the values at the two faces are parallel (`lem:standard-system-natural`,
part (1)). For a morphism of models `f : F_A → Y`, `w ∈ W_{m+1}` and a solution `y` of the standard
system below `dp_A(w)` at `f`, the values `γ(σ w)` and `γ(τ w)` are parallel. This is
`faces_of_formula` for `γ` on the sets `P_j` of the cells that lie in `A` or have depth less than
`dp_A(w)`, which are closed under faces in codimension one (`lem:depth-face`); outside `A`, `γ`
satisfies the boundary formula by the solution equations. -/
theorem depthVal_parallel {Y : Mod E} (f : (modelCat E).Hom FA Y) {m : Nat} (w : W.obj (m + 1))
    (y : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → depth W A h.1 h.2.val
      < depth W A (m + 1) w → Y.val.Cell h.1)
    (hsol : (depthSystem W A ηA).IsSolBelow f (depth W A (m + 1) w) y) :
    Y.val.Parallel m
      (depthVal W A ηA f y m
          (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) w)
        (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.sigma w hA))
      (depthVal W A ηA f y m
          (W.restrict (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) w)
        (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.tau w hA)) := by
  have hP : ∀ (j : Nat) (e : Globe.Face) (v : W.obj (j + 1)),
      (¬ A.mem (j + 1) v → depth W A (j + 1) v < depth W A (m + 1) w) →
        (¬ A.mem j (gsFace W (Nat.lt_succ_self j) e v) →
          depth W A j (gsFace W (Nat.lt_succ_self j) e v) < depth W A (m + 1) w) := by
    intro j e v hv hA'
    have hv' : ¬ A.mem (j + 1) v := fun hm => hA' (A.restrict_mem _ hm)
    exact Nat.lt_trans (depth_face_lt W A (Nat.lt_succ_self j) e v hA') (hv hv')
  have hxS : ∀ (j : Nat) (v : W.obj (j + 1))
      (hv : ¬ A.mem (j + 1) v → depth W A (j + 1) v < depth W A (m + 1) w),
      ¬ A.mem (j + 1) v →
        Y.val.bdryOf (j + 1) (depthVal W A ηA f y (j + 1) v hv)
          = pairOrFirst Y.val
              (depthVal W A ηA f y j (gsFace W (Nat.lt_succ_self j) Globe.Face.sigma v)
                (hP j Globe.Face.sigma v hv))
              (depthVal W A ηA f y j (gsFace W (Nat.lt_succ_self j) Globe.Face.tau v)
                (hP j Globe.Face.tau v hv)) := by
    intro j v hv hA
    refine Eq.trans (congrArg (Y.val.bdryOf (j + 1))
      (depthVal_of_not_mem W A ηA f y (j + 1) v hv hA)) ?_
    exact hsol ⟨j + 1, v, hA⟩ (hv hA)
  have hfm := faces_of_formula W A ηA f hP (depthVal W A ηA f y)
    (fun n v _ hA => depthVal_of_mem W A ηA f y n v hA) hxS m
  exact hfm.left w _ _

/-- The standard system is natural (`lem:standard-system-natural`, part (2);
`def:ranked-cells-natural`). In dimension `0` both sides are the unique boundary datum; in
dimension `m + 1` both sides are the pair of the images of `γ(σ w)` and `γ(τ w)`
(`depthVal_map`, `lem:pair-or-first`, part (3)), which are parallel at a solution below the rank of
`w` (`depthVal_parallel`). -/
theorem depthSystem_isNatural : (depthSystem W A ηA).IsNatural := by
  intro g Y Y' k f y hsol
  cases g with
  | mk n w =>
    cases n with
    | zero => rfl
    | succ m =>
      have hσ := depthVal_map W A ηA k f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma w.val)
        (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.sigma w.val hA)
      have hτ := depthVal_map W A ηA k f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau w.val)
        (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.tau w.val hA)
      show pairOrFirst Y'.val
          (depthVal W A ηA ((modelCat E).comp k f) (fun h hh => k.app _ (y h hh)) m
            (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.sigma w.val hA))
          (depthVal W A ηA ((modelCat E).comp k f) (fun h hh => k.app _ (y h hh)) m
            (gsFace W (Nat.lt_succ_self m) Globe.Face.tau w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.tau w.val hA))
        = Presheaf.PairOf.map k (pairOrFirst Y.val
          (depthVal W A ηA f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.sigma w.val hA))
          (depthVal W A ηA f y m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.tau w.val hA)))
      rw [hσ, hτ]
      exact pairOrFirst_map k _ _ (depthVal_parallel W A ηA f w.val y hsol)

end HomotopyHypothesis.Model
