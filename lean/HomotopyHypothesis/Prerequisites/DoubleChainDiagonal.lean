import HomotopyHypothesis.Prerequisites.DoubleChain
import HomotopyHypothesis.Prerequisites.ChainSteps

/-!
# The diagonal of a double chain

This file formalizes the second part of the section "Double chains" (`sec:double-chains`) of the
Prerequisites chapter: part 2 of `lem:diagonal-grid` (`DoubleChain.leg_grid`) and the colimit of
the diagonal (`lem:double-chain-diagonal`, `DoubleChain.isChainColimit_diag`).

Let `X` be a double chain in a category `C`, with horizontal steps `h_{m,n}` and vertical steps
`v_{m,n}`. Let `ρ_{m,n} : X(m, n) → Y_m` be, for every row `m`, a colimit cocone of row `m`; let
`y_m : Y_m → Y_{m+1}` be morphisms with `y_m ∘ ρ_{m,n} = ρ_{m+1,n} ∘ v_{m,n}` for all `m` and `n`;
and let `ζ_m : Y_m → Z` be a colimit cocone of the chain `Y_0 → Y_1 → ⋯` with steps `y_m`. Then
the morphisms `ζ_n ∘ ρ_{n,n} : X(n, n) → Z` are a colimit cocone of the diagonal chain
`X(0, 0) → X(1, 1) → ⋯`. The proof reads a cocone `e` under the diagonal as a cocone under every
row: its leg at `(m, n)` is `e_N` after the grid composite from `(m, n)` to `(N, N)`, the same for
every `N` with `m ≤ N` and `n ≤ N`. The mediating morphisms out of the rows then form a cocone
under the chain of the `Y_m`, and the mediating morphism out of `Z` to it is the one sought. The
lemma holds in every category.

## Background

Recall from `Prerequisites/ChainSteps.lean` that morphisms `λ_i : X_i → B` are a colimit cocone of
the chain with objects `X_i` and steps `x_i : X_i → X_{i+1}` (`IsChainColimit obj step λ`,
`def:chain-colimit-unbundled`) when they satisfy the cocone equations `λ_{i+1} ∘ x_i = λ_i`
(`leg_step`), and every family of morphisms `e_i : X_i → W` with `e_{i+1} ∘ x_i = e_i` is
`e_i = m ∘ λ_i` for exactly one morphism `m : B → W`. A double chain, its grid composites
(`DoubleChain.grid`) and its diagonal steps (`DoubleChain.dstep`) are those of
`Prerequisites/DoubleChain.lean` (`def:double-chain`, `def:grid-composite`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}} (X : DoubleChain C)

/-- **The legs through a grid composite** (blueprint `lem:diagonal-grid`, part 2): let `X` be a
double chain in `C`, let `ρ_{m,n} : X(m, n) → Y_m` be morphisms with
`ρ_{m,i+1} ∘ h_{m,i} = ρ_{m,i}` for all `m` and `i`, let `y_m : Y_m → Y_{m+1}` be morphisms with
`y_m ∘ ρ_{m,n} = ρ_{m+1,n} ∘ v_{m,n}` for all `m` and `n`, and let `ζ_m : Y_m → Z` be morphisms
with `ζ_{i+1} ∘ y_i = ζ_i` for every `i`. Then for `a ≤ c` and `b ≤ d`,
`(ζ_c ∘ ρ_{c,d}) ∘ g_{(a,b),(c,d)} = ζ_a ∘ ρ_{a,b}`. Only these equations are assumed, no colimit
property. Proof: the horizontal part by the equations of row `c`
(`lem:chain-steps-cocone-composite`), the vertical part by induction on the climb from `a` to
`c`. -/
theorem DoubleChain.leg_grid (Y : Nat → C.Obj) (ρ : (m n : Nat) → C.Hom (X.obj m n) (Y m))
    (hρ : ∀ m, ∀ i : Nat, C.comp (ρ m (i + 1)) (X.hstep m i) = ρ m i)
    (ystep : (m : Nat) → C.Hom (Y m) (Y (m + 1)))
    (hy : ∀ m n, C.comp (ystep m) (ρ m n) = C.comp (ρ (m + 1) n) (X.vstep m n))
    {Z : C.Obj} (ζ : (m : Nat) → C.Hom (Y m) Z)
    (hζ : ∀ i : Nat, C.comp (ζ (i + 1)) (ystep i) = ζ i)
    {a b c d : Nat} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    C.comp (C.comp (ζ c) (ρ c d)) (X.grid h₁ h₂) = C.comp (ζ a) (ρ a b) := by
  -- The vertical part, by induction on the climb from `a` to `c`.
  have hv : ∀ {c' : Nat} (p : Climb a c'),
      C.comp (C.comp (ζ c') (ρ c' b)) (climbHom (fun i => X.obj i b) (fun i => X.vstep i b) p)
        = C.comp (ζ a) (ρ a b) := by
    intro c' p
    induction p with
    | refl => exact C.comp_id _
    | step p ih =>
      rename_i k
      show C.comp (C.comp (ζ (k + 1)) (ρ (k + 1) b))
          (C.comp (X.vstep k b) (climbHom (fun i => X.obj i b) (fun i => X.vstep i b) p)) = _
      refine Eq.trans (C.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => C.comp (ζ (k + 1)) t) (C.assoc _ _ _).symm) ?_
      refine Eq.trans (congrArg (fun t => C.comp (ζ (k + 1)) (C.comp t _)) (hy k b).symm) ?_
      refine Eq.trans (congrArg (fun t => C.comp (ζ (k + 1)) t) (C.assoc _ _ _)) ?_
      refine Eq.trans (C.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => C.comp t _) (hζ k)) ?_
      exact Eq.trans (C.assoc _ _ _).symm ih
  show C.comp (C.comp (ζ c) (ρ c d)) (C.comp (X.hUp c h₂) (X.vUp b h₁)) = _
  refine Eq.trans (C.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp t (X.vUp b h₁)) (C.assoc _ _ _)) ?_
  refine Eq.trans (congrArg (fun t => C.comp (C.comp (ζ c) t) (X.vUp b h₁))
    (leg_comp_chainUp (hρ c) h₂)) ?_
  exact hv (Classical.choice (Climb.nonempty h₁))

/-- **The diagonal of a double chain** (blueprint `lem:double-chain-diagonal`): let `X` be a double
chain in `C`; let `ρ_{m,n} : X(m, n) → Y_m` be, for every row `m`, a colimit cocone of row `m`;
let `y_m : Y_m → Y_{m+1}` be morphisms with `y_m ∘ ρ_{m,n} = ρ_{m+1,n} ∘ v_{m,n}` for all `m` and
`n`; and let `ζ_m : Y_m → Z` be a colimit cocone of the chain with objects `Y_m` and steps `y_m`.
Then the morphisms `ζ_n ∘ ρ_{n,n}` are a colimit cocone of the diagonal chain, with objects
`X(n, n)` and steps `h_{n+1,n} ∘ v_{n,n}`. The cocone equations and Steps 1-3 of the blueprint
proof are marked in the proof. -/
theorem DoubleChain.isChainColimit_diag (Y : Nat → C.Obj)
    (ρ : (m n : Nat) → C.Hom (X.obj m n) (Y m))
    (hρ : ∀ m, IsChainColimit (X.obj m) (X.hstep m) (ρ m))
    (ystep : (m : Nat) → C.Hom (Y m) (Y (m + 1)))
    (hy : ∀ m n, C.comp (ystep m) (ρ m n) = C.comp (ρ (m + 1) n) (X.vstep m n))
    {Z : C.Obj} (ζ : (m : Nat) → C.Hom (Y m) Z) (hζ : IsChainColimit Y ystep ζ) :
    IsChainColimit (fun n => X.obj n n) X.dstep (fun n => C.comp (ζ n) (ρ n n)) := by
  have hgrid := fun {a b c d : Nat} (h₁ : a ≤ c) (h₂ : b ≤ d) =>
    X.leg_grid Y ρ (fun m => (hρ m).leg_step) ystep hy ζ hζ.leg_step h₁ h₂
  -- The cocone equations of the diagonal.
  have hleg : ∀ i : Nat, C.comp (C.comp (ζ (i + 1)) (ρ (i + 1) (i + 1))) (X.dstep i)
      = C.comp (ζ i) (ρ i i) := fun i =>
    Eq.trans (congrArg (fun t => C.comp _ t) (X.dstep_eq_grid i)) (hgrid _ _)
  refine ⟨hleg, fun W e he => ?_⟩
  -- Step 1: a cocone under the diagonal, read through grid composites, is a cocone under every row.
  have hediag : ∀ {n N : Nat} (h : n ≤ N), C.comp (e N) (X.grid h h) = e n := fun {n N} h =>
    Eq.trans (congrArg (fun t => C.comp (e N) t)
      (X.diag_climb (Classical.choice (Climb.nonempty h))).symm) (leg_comp_chainUp he h)
  let e' : (m n : Nat) → C.Hom (X.obj m n) W := fun m n =>
    C.comp (e (m + n)) (X.grid (Nat.le_add_right m n) (Nat.le_add_left n m))
  have he'grid : ∀ {m n N : Nat} (h₁ : m ≤ N) (h₂ : n ≤ N),
      C.comp (e N) (X.grid h₁ h₂) = e' m n := by
    intro m n N h₁ h₂
    -- Both sides equal the leg at the diagonal object `(M, M)`, `M` the larger of `N` and `m + n`.
    let M := Nat.max N (m + n)
    have hNM : N ≤ M := Nat.le_max_left N (m + n)
    have hmM : m + n ≤ M := Nat.le_max_right N (m + n)
    refine Eq.trans (congrArg (fun t => C.comp t (X.grid h₁ h₂)) (hediag hNM).symm) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (e M) t) (X.grid_trans h₁ h₂ hNM hNM)) ?_
    refine Eq.trans ?_ (congrArg (fun t => C.comp t _) (hediag hmM))
    refine Eq.trans ?_ (C.assoc _ _ _).symm
    exact congrArg (fun t => C.comp (e M) t) (X.grid_trans _ _ hmM hmM).symm
  have hrow : ∀ m i, C.comp (e' m (i + 1)) (X.hstep m i) = e' m i := by
    intro m i
    have hh : X.hstep m i = X.grid (Nat.le_refl m) (Nat.le_succ i) :=
      Eq.trans (C.comp_id _).symm (Eq.trans
        (congrArg (fun t => C.comp t (C.id (X.obj m i)))
          (chainUp_succ (X.obj m) (X.hstep m) i).symm)
        (congrArg (fun t => C.comp (X.hUp m (Nat.le_succ i)) t)
          (chainUp_refl (fun j => X.obj j i) (fun j => X.vstep j i) m).symm))
    refine Eq.trans (congrArg (fun t => C.comp (e' m (i + 1)) t) hh) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (e (m + (i + 1))) t) (X.grid_trans _ _ _ _)) ?_
    exact he'grid _ _
  have hcol : ∀ m n, C.comp (e' (m + 1) n) (X.vstep m n) = e' m n := by
    intro m n
    have hv : X.vstep m n = X.grid (Nat.le_succ m) (Nat.le_refl n) :=
      Eq.trans (C.id_comp _).symm (Eq.trans
        (congrArg (fun t => C.comp t (X.vstep m n))
          (chainUp_refl (X.obj (m + 1)) (X.hstep (m + 1)) n).symm)
        (congrArg (fun t => C.comp (X.hUp (m + 1) (Nat.le_refl n)) t)
          (chainUp_succ (fun j => X.obj j n) (fun j => X.vstep j n) m).symm))
    refine Eq.trans (congrArg (fun t => C.comp (e' (m + 1) n) t) hv) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (e (m + 1 + n)) t) (X.grid_trans _ _ _ _)) ?_
    exact he'grid _ _
  -- Step 2: the mediating morphisms out of the rows form a cocone under the chain of the `Y_m`.
  let u : (m : Nat) → C.Hom (Y m) W := fun m => Classical.choose ((hρ m).desc W (e' m) (hrow m))
  have hu : ∀ m n, C.comp (u m) (ρ m n) = e' m n := fun m =>
    Classical.choose_spec ((hρ m).desc W (e' m) (hrow m))
  have hustep : ∀ m, C.comp (u (m + 1)) (ystep m) = u m := by
    intro m
    refine (hρ m).hom_ext W _ _ (fun n => ?_)
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (u (m + 1)) t) (hy m n)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (X.vstep m n)) (hu (m + 1) n)) ?_
    exact Eq.trans (hcol m n) (hu m n).symm
  refine Exists.elim (hζ.desc W u hustep) (fun μ hμ => ⟨μ, fun n => ?_, fun μ' hμ' => ?_⟩)
  · refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (ρ n n)) (hμ n)) ?_
    refine Eq.trans (hu n n) ?_
    exact he'grid (Nat.le_refl n) (Nat.le_refl n) |>.symm.trans (hediag (Nat.le_refl n))
  -- Step 3: uniqueness.
  · refine hζ.hom_ext W μ' μ (fun m => (hρ m).hom_ext W _ _ (fun n => ?_))
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans ?_ (Eq.trans (hu m n).symm (congrArg (fun t => C.comp t (ρ m n)) (hμ m)).symm)
    -- `ζ_m ∘ ρ_{m,n} = ζ_{m+n} ∘ ρ_{m+n,m+n} ∘ g`, with `g` the grid composite from `(m, n)` to
    -- `(m + n, m + n)`.
    refine Eq.trans (congrArg (fun t => C.comp μ' t)
      (hgrid (Nat.le_add_right m n) (Nat.le_add_left n m)).symm) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    exact congrArg (fun t => C.comp t _) (hμ' (m + n))

end HomotopyHypothesis.CategoryTheory
