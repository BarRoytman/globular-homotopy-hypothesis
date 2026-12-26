import HomotopyHypothesis.Prerequisites.Chain

/-!
# Double chains

This file formalizes the first part of the section "Double chains" (`sec:double-chains`) of the
Prerequisites chapter: double chains with their horizontal and vertical composites (blueprint
`def:double-chain`), grid composites and the diagonal (`def:grid-composite`), the composition of
grid composites (`lem:grid-composite-trans`), and part 1 of `lem:diagonal-grid`. The section
continues in `Prerequisites/DoubleChainDiagonal.lean`, with part 2 of `lem:diagonal-grid` and the
colimit of the diagonal (`lem:double-chain-diagonal`).

A double chain in a category `C` (`DoubleChain C`) consists of objects `X(m, n)` for natural
numbers `m` (the row) and `n` (the column), horizontal steps `h_{m,n} : X(m, n) → X(m, n+1)` and
vertical steps `v_{m,n} : X(m, n) → X(m+1, n)`, every square commuting:
`v_{m,n+1} ∘ h_{m,n} = h_{m+1,n} ∘ v_{m,n}`. Each row and each column is a chain. The composite of
the horizontal steps of row `m` from column `n` to column `n'` (`DoubleChain.hUp`) and the
composite of the vertical steps of column `n` from row `m` to row `m'` (`DoubleChain.vUp`)
commute (`DoubleChain.vUp_hUp`). The grid composite from `(a, b)` to `(c, d)`, for `a ≤ c` and
`b ≤ d` (`DoubleChain.grid`), is the vertical composite from `(a, b)` to `(c, b)` followed by the
horizontal composite from `(c, b)` to `(c, d)`, and grid composites compose
(`DoubleChain.grid_trans`). The diagonal chain `X(0, 0) → X(1, 1) → ⋯` has the steps
`h_{n+1,n} ∘ v_{n,n}` (`DoubleChain.dstep`), and its composite from `n` to `N` is the grid
composite from `(n, n)` to `(N, N)` (`DoubleChain.diag_climb`). In the chapter "Composites of
relative cellular morphisms" (`Composites/Diagonal.lean`), the presentation of a composite is
read along the diagonal of a double chain of presentations.

## Background

Recall from `Prerequisites/Chain.lean` that a climb from `n` to `m` (`Climb n m`, `def:climb`) is
a string of successor steps, of which there is exactly one when `n ≤ m` and none otherwise; that
for a chain given by its objects `obj i` and its steps `step i : obj i → obj (i + 1)`,
`climbHom obj step p` is the composite of the steps along a climb `p`, the identity along the
empty climb `Climb.refl` (`def:chain-composite`); and that `chainUp obj step h`, for `h : n ≤ m`,
is the composite `x_{n,m}` of the steps from `n` to `m`, with `x_{n,n} = id`, `x_{n,n+1}` the step
and `x_{m,k} ∘ x_{n,m} = x_{n,k}` (`lem:chain-composite`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Double chain** in a category `C` (blueprint `def:double-chain`): objects `X(m, n)` for
natural numbers `m` and `n` (`obj`), horizontal steps `h_{m,n} : X(m, n) → X(m, n+1)` (`hstep`)
and vertical steps `v_{m,n} : X(m, n) → X(m+1, n)` (`vstep`), with
`v_{m,n+1} ∘ h_{m,n} = h_{m+1,n} ∘ v_{m,n}` for all `m` and `n` (`square`). Row `m` is the chain
`X(m, 0) → X(m, 1) → ⋯`, column `n` the chain `X(0, n) → X(1, n) → ⋯`. -/
structure DoubleChain (C : Category.{u}) where
  obj : Nat → Nat → C.Obj
  hstep : (m n : Nat) → C.Hom (obj m n) (obj m (n + 1))
  vstep : (m n : Nat) → C.Hom (obj m n) (obj (m + 1) n)
  square : ∀ m n, C.comp (vstep m (n + 1)) (hstep m n) = C.comp (hstep (m + 1) n) (vstep m n)

variable {C : Category.{u}} (X : DoubleChain C)

/-- **The horizontal composite** `h^m_{n,n'}` of a double chain (blueprint `def:double-chain`): for
`n ≤ n'`, the composite `X(m, n) → X(m, n')` of the horizontal steps of row `m` from column `n` to
column `n'`. -/
noncomputable def DoubleChain.hUp (m : Nat) {n n' : Nat} (h : n ≤ n') :
    C.Hom (X.obj m n) (X.obj m n') :=
  chainUp (X.obj m) (X.hstep m) h

/-- **The vertical composite** `v^n_{m,m'}` of a double chain (blueprint `def:double-chain`): for
`m ≤ m'`, the composite `X(m, n) → X(m', n)` of the vertical steps of column `n` from row `m` to
row `m'`. -/
noncomputable def DoubleChain.vUp (n : Nat) {m m' : Nat} (h : m ≤ m') :
    C.Hom (X.obj m n) (X.obj m' n) :=
  chainUp (fun i => X.obj i n) (fun i => X.vstep i n) h

/-- One vertical step commutes with the horizontal composites along a climb: for a row `m` and a
climb `q` from `n` to `n'`, `v_{m,n'} ∘ h^m_q = h^{m+1}_q ∘ v_{m,n}`, where
`h^m_q : X(m, n) → X(m, n')` is the composite of the horizontal steps of row `m` along `q`. Proof:
by induction on `q`, with one commuting square per step. A step of the proof of
`lem:grid-composite-trans`, with no blueprint node of its own. -/
theorem DoubleChain.vstep_climb (m : Nat) {n : Nat} : ∀ {n' : Nat} (q : Climb n n'),
    C.comp (X.vstep m n') (climbHom (X.obj m) (X.hstep m) q)
      = C.comp (climbHom (X.obj (m + 1)) (X.hstep (m + 1)) q) (X.vstep m n)
  | _, Climb.refl => Eq.trans (C.comp_id _) (C.id_comp _).symm
  | _, Climb.step (m := k) q => by
    show C.comp (X.vstep m (k + 1)) (C.comp (X.hstep m k) (climbHom (X.obj m) (X.hstep m) q))
      = C.comp (C.comp (X.hstep (m + 1) k) (climbHom (X.obj (m + 1)) (X.hstep (m + 1)) q))
          (X.vstep m n)
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t _) (X.square m k)) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (X.hstep (m + 1) k) t)
      (DoubleChain.vstep_climb m q)) ?_
    exact (C.assoc _ _ _).symm

/-- Vertical composites commute with horizontal composites, along climbs: for a climb `q` from `n`
to `n'` and a climb `p` from `m` to `m'`, `v^{n'}_p ∘ h^m_q = h^{m'}_q ∘ v^n_p`, where `h^m_q` is
the composite of the horizontal steps of row `m` along `q` and `v^n_p` the composite of the
vertical steps of column `n` along `p`. Proof: by induction on `p`, with
`DoubleChain.vstep_climb` at each step. A step of the proof of `lem:grid-composite-trans`, with no
blueprint node of its own. -/
theorem DoubleChain.climb_climb {n n' : Nat} (q : Climb n n') {m : Nat} :
    ∀ {m' : Nat} (p : Climb m m'),
      C.comp (climbHom (fun i => X.obj i n') (fun i => X.vstep i n') p)
          (climbHom (X.obj m) (X.hstep m) q)
        = C.comp (climbHom (X.obj m') (X.hstep m') q)
          (climbHom (fun i => X.obj i n) (fun i => X.vstep i n) p)
  | _, Climb.refl => Eq.trans (C.id_comp _) (C.comp_id _).symm
  | _, Climb.step (m := k) p => by
    show C.comp (C.comp (X.vstep k n') (climbHom (fun i => X.obj i n') (fun i => X.vstep i n') p))
        (climbHom (X.obj m) (X.hstep m) q)
      = C.comp (climbHom (X.obj (k + 1)) (X.hstep (k + 1)) q)
          (C.comp (X.vstep k n) (climbHom (fun i => X.obj i n) (fun i => X.vstep i n) p))
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (X.vstep k n') t) (DoubleChain.climb_climb q p)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t _) (X.vstep_climb k q)) ?_
    exact C.assoc _ _ _

/-- **Vertical composites commute with horizontal composites** (blueprint
`lem:grid-composite-trans`, part 1): for `m ≤ m'` and `n ≤ n'`,
`v^{n'}_{m,m'} ∘ h^m_{n,n'} = h^{m'}_{n,n'} ∘ v^n_{m,m'}`, that is, the two composites
`X(m, n) → X(m', n')` around the rectangle agree. It is `DoubleChain.climb_climb` along the
climbs. -/
theorem DoubleChain.vUp_hUp {m m' n n' : Nat} (hm : m ≤ m') (hn : n ≤ n') :
    C.comp (X.vUp n' hm) (X.hUp m hn) = C.comp (X.hUp m' hn) (X.vUp n hm) :=
  X.climb_climb (Classical.choice (Climb.nonempty hn)) (Classical.choice (Climb.nonempty hm))

/-- **The grid composite** `g_{(a,b),(c,d)}` of a double chain (blueprint `def:grid-composite`):
for `a ≤ c` and `b ≤ d`, the morphism `X(a, b) → X(c, d)` that is the vertical composite of
column `b` from row `a` to row `c` followed by the horizontal composite of row `c` from column `b`
to column `d`. By `lem:grid-composite-trans` it is also the horizontal composite first, then the
vertical. -/
noncomputable def DoubleChain.grid {a b c d : Nat} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    C.Hom (X.obj a b) (X.obj c d) :=
  C.comp (X.hUp c h₂) (X.vUp b h₁)

/-- **Grid composites compose** (blueprint `lem:grid-composite-trans`, part 2): for `a ≤ c ≤ e`
and `b ≤ d ≤ f`, `g_{(c,d),(e,f)} ∘ g_{(a,b),(c,d)} = g_{(a,b),(e,f)}`. Proof: exchange the middle
horizontal and vertical composites (`DoubleChain.vUp_hUp`), then compose the composites of row
`e` and of column `b` (`lem:chain-composite`). -/
theorem DoubleChain.grid_trans {a b c d e f : Nat} (h₁ : a ≤ c) (h₂ : b ≤ d) (h₃ : c ≤ e)
    (h₄ : d ≤ f) :
    C.comp (X.grid h₃ h₄) (X.grid h₁ h₂) = X.grid (Nat.le_trans h₁ h₃) (Nat.le_trans h₂ h₄) := by
  show C.comp (C.comp (X.hUp e h₄) (X.vUp d h₃)) (C.comp (X.hUp c h₂) (X.vUp b h₁))
    = C.comp (X.hUp e (Nat.le_trans h₂ h₄)) (X.vUp b (Nat.le_trans h₁ h₃))
  refine Eq.trans (C.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => C.comp (X.hUp e h₄) t) (C.assoc _ _ _).symm) ?_
  refine Eq.trans (congrArg (fun t => C.comp (X.hUp e h₄) (C.comp t (X.vUp b h₁)))
    (X.vUp_hUp h₃ h₂)) ?_
  refine Eq.trans (congrArg (fun t => C.comp (X.hUp e h₄) t) (C.assoc _ _ _)) ?_
  refine Eq.trans (C.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp t _)
    (chainUp_trans (X.obj e) (X.hstep e) h₂ h₄)) ?_
  exact congrArg (fun t => C.comp (X.hUp e (Nat.le_trans h₂ h₄)) t)
    (chainUp_trans (fun i => X.obj i b) (fun i => X.vstep i b) h₁ h₃)

/-- **The step of the diagonal** of a double chain (blueprint `def:grid-composite`): the morphism
`δ_n = h_{n+1,n} ∘ v_{n,n} : X(n, n) → X(n+1, n) → X(n+1, n+1)`. The diagonal is the chain with
the stages `X(n, n)` and these steps. -/
def DoubleChain.dstep (n : Nat) : C.Hom (X.obj n n) (X.obj (n + 1) (n + 1)) :=
  C.comp (X.hstep (n + 1) n) (X.vstep n n)

/-- The step of the diagonal is a grid composite: `h_{n+1,n} ∘ v_{n,n} = g_{(n,n),(n+1,n+1)}`,
since the composites over one step are the steps. A step of the proof of `lem:diagonal-grid`, with
no blueprint node of its own. -/
theorem DoubleChain.dstep_eq_grid (n : Nat) :
    X.dstep n = X.grid (Nat.le_succ n) (Nat.le_succ n) :=
  Eq.trans (congrArg (fun t => C.comp t (X.vstep n n))
      (chainUp_succ (X.obj (n + 1)) (X.hstep (n + 1)) n).symm)
    (congrArg (fun t => C.comp (X.hUp (n + 1) (Nat.le_succ n)) t)
      (chainUp_succ (fun i => X.obj i n) (fun i => X.vstep i n) n).symm)

/-- **The composites of the diagonal are grid composites** (blueprint `lem:diagonal-grid`,
part 1): for a climb `p` from `n` to `N`, the composite of the steps of the diagonal along `p` is
the grid composite `g_{(n,n),(N,N)}`. Proof: by induction on `p`; along the empty climb both are
identities, and one more step is the grid composite over one step (`DoubleChain.dstep_eq_grid`),
and grid composites compose (`DoubleChain.grid_trans`). -/
theorem DoubleChain.diag_climb {n : Nat} : ∀ {N : Nat} (p : Climb n N),
    climbHom (fun i => X.obj i i) X.dstep p = X.grid (Climb.le p) (Climb.le p)
  | _, Climb.refl => Eq.trans (C.comp_id _).symm (Eq.trans
      (congrArg (fun t => C.comp t (C.id (X.obj n n))) (chainUp_refl (X.obj n) (X.hstep n) n).symm)
      (congrArg (fun t => C.comp (X.hUp n (Nat.le_refl n)) t)
        (chainUp_refl (fun i => X.obj i n) (fun i => X.vstep i n) n).symm))
  | _, Climb.step (m := k) p => by
    show C.comp (X.dstep k) (climbHom (fun i => X.obj i i) X.dstep p) = _
    refine Eq.trans (congrArg (fun t => C.comp t _) (X.dstep_eq_grid k)) ?_
    refine Eq.trans (congrArg (fun t => C.comp (X.grid (Nat.le_succ k) (Nat.le_succ k)) t)
      (DoubleChain.diag_climb p)) ?_
    exact X.grid_trans _ _ _ _

end HomotopyHypothesis.CategoryTheory
