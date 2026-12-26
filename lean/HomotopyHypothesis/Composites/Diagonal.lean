import HomotopyHypothesis.Cellular.FillingIso
import HomotopyHypothesis.Prerequisites.DoubleChainDiagonal
import HomotopyHypothesis.Prerequisites.ChainIso

/-!
# The diagonal of a double chain of presentations, and its comparisons with the first row

This file formalizes the section "Diagonals of presentations" (`sec:diagonal-presentations`,
chapter/composites/diagonal.tex) of the blueprint chapter "Composites of relative cellular
morphisms": def:diagonal-tower, lem:diagonal-presentation, def:diagonal-presentation,
def:diagonal-comparison and lem:diagonal-comparison.

Let `f_m : A → B_m` (`m ∈ ℕ`) be morphisms of globular extensions with presentations `R_m`
(stages `(R_m)_n`, steps `r^m_n`, legs `λ^m_n : (R_m)_n → B_m`), and let
`θ^m_n : (R_m)_n → (R_{m+1})_n` be morphisms commuting with the steps,
`θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`. The stages, the steps of the rows and the `θ^m_n` form a
double chain in the category of globular extensions (`rowsDouble`, def:double-chain). Let
`g_m : B_m → B_{m+1}` be morphisms with `g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n`, and let `ζ_m : B_m → C`
be a colimit cocone of the chain `(B_m, g_m)`. Then the morphisms `ζ_n ∘ λ^n_n` are a colimit
cocone of the diagonal chain, with stages `(R_n)_n` and steps `r^{n+1}_n ∘ θ^n_n`
(`diag_isChainColimit`), by the diagonal lemma for double chains (lem:double-chain-diagonal). If
moreover `e_n : (R_n)_n ≅ (R_{n+1})_n` are isomorphisms of globular extensions with `θ^n_n = e_n`
as morphisms, then the diagonal tower (`diagTower`, def:diagonal-tower), with the stages
`(R_n)_n` and, at `n`, the step `r^{n+1}_n ∘ e_n`, is a cellular tower, each step being a filling
step after an isomorphism (lem:filling-precomp-iso); the morphisms `ζ_n ∘ λ^n_n` are a colimit
cocone over it (`diagCocone_isColimit`, lem:diagonal-presentation); so `ζ_0 ∘ f_0` is relative
cellular, presented by the diagonal tower (`RelCellular.diagonal`, def:diagonal-presentation).

The comparisons from the first row to the diagonal are the composites `θ_n : (R_0)_n → (R_n)_n` of
the morphisms `θ^0_n, …, θ^{n-1}_n` down column `n` (`diagTheta`, def:diagonal-comparison); their
properties are lem:diagonal-comparison. They commute with the steps when the `θ^m_n` do and
`θ^n_n = e_n` (`diagTheta_step`), since both sides are a grid composite of the double chain of the
rows (lem:grid-composite-trans). They satisfy `(ζ_n ∘ λ^n_n) ∘ θ_n = ζ_0 ∘ λ^0_n` as soon as
`g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n` and `ζ_{m+1} ∘ g_m = ζ_m` for all `m` and `n` (`diagTheta_leg`),
since the morphisms `ζ_m ∘ λ^m_n` then satisfy the cocone equations down column `n`
(lem:chain-steps-cocone-composite); neither the commuting squares nor the colimit property is needed
for this. They are isomorphisms when the `θ^m_n` with `m < n` are (`diagTheta_iso`), since
composites of isomorphisms along a climb are isomorphisms (lem:chain-composite-iso).

The stages of the diagonal tower and the targets of the comparisons agree with the stages
`(R_n)_n` by definition only at `0` and at `n + 1` separately, so the tower, its legs and the
comparisons are written by cases on `n`.

## Background

Recall from Prerequisites/DoubleChain.lean that a double chain `X` in a category (`DoubleChain`,
def:double-chain) has objects `X(m, n)`, horizontal steps `X(m, n) → X(m, n + 1)` (`hstep`),
vertical steps `X(m, n) → X(m + 1, n)` (`vstep`) and commuting squares (`square`); that
`X.hUp m h` and `X.vUp n h` are the composites of the horizontal steps along row `m` and of the
vertical steps down column `n` (def:grid-composite); and that `X.dstep n` is the diagonal step
`X(n, n) → X(n + 1, n + 1)`, the vertical step `X(n, n) → X(n + 1, n)` followed by the horizontal
step `X(n + 1, n) → X(n + 1, n + 1)`. Recall from Cellular/FillingIso.lean that filler data `K`
over a morphism `F : X → Y` carried back along an isomorphism `e : X₀ ≅ X` is filler data over
`F ∘ e` (`FillerData.precompIso`), adjoined exactly by `F ∘ e` when `F` adjoins exactly `K`
(`IsFillingBy.precompIso`, lem:filling-precomp-iso); from Prerequisites/ChainSteps.lean the
unbundled colimit cocones `IsChainColimit` (def:chain-colimit-unbundled), which agree with the
colimit cocones of chains (`isChainColimit_iff`, lem:chain-colimit-unbundled); from
Prerequisites/Chain.lean the fact that legs satisfying the cocone equations satisfy them along
composites of steps (`leg_comp_chainUp`, lem:chain-steps-cocone-composite); and from
Prerequisites/ChainIso.lean that a composite of
isomorphisms along a climb is an isomorphism (`chainUp_isIso`, lem:chain-composite-iso).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Diagonal

variable {A C : GlobularExtension} {B : Nat → GlobularExtension}
  {f : (m : Nat) → GlobularFunctor A (B m)} (R : (m : Nat) → RelCellular (f m))
  (θ : (m n : Nat) → GlobularFunctor ((R m).tower.chain.obj n) ((R (m + 1)).tower.chain.obj n))
  (hθ : ∀ m n, GlobularFunctor.comp (θ m (n + 1)) ((R m).tower.chain.step n)
      = GlobularFunctor.comp ((R (m + 1)).tower.chain.step n) (θ m n))

/-- The double chain of the rows. For presentations `R_m` of morphisms `f_m : A → B_m` and
morphisms `θ^m_n : (R_m)_n → (R_{m+1})_n` with `θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`, the double
chain in the category of globular extensions (def:double-chain) with objects `(R_m)_n`, horizontal
steps the steps `r^m_n` of the rows, and vertical steps the `θ^m_n`. It has no blueprint node of
its own; it is the double chain of the proof of lem:diagonal-presentation. -/
def rowsDouble : DoubleChain extCat where
  obj m n := (R m).tower.chain.obj n
  hstep m n := (R m).tower.chain.step n
  vstep m n := θ m n
  square m n := hθ m n

variable (e : (n : Nat) →
  Iso (C := extCat) ((R n).tower.chain.obj n) ((R (n + 1)).tower.chain.obj n))

/-- The diagonal tower (blueprint def:diagonal-tower (1)). For presentations `R_m` of morphisms
`f_m : A → B_m`, with stages `(R_m)_n` and steps `r^m_n` adjoining exactly the fillers of filler
data `K^m_n`, and isomorphisms `e_n : (R_n)_n ≅ (R_{n+1})_n` of the category of globular
extensions, the cellular tower from `A` with chain `A = (R_0)_0 → (R_1)_1 → ⋯`, steps
`r^{n+1}_n ∘ e_n` and, at step `n`, the filler data `(K^{n+1}_n)^{e_n}` carried back along `e_n`
(def:filler-data-precomp-iso); each step adjoins exactly their fillers by
lem:filling-precomp-iso. -/
noncomputable def diagTower : CellularTower A where
  chain :=
    { next := fun n => (R (n + 1)).tower.chain.obj (n + 1)
      step := fun n => match n with
        | 0 => GlobularFunctor.comp ((R 1).tower.chain.step 0) (e 0).hom
        | m + 1 => GlobularFunctor.comp ((R (m + 2)).tower.chain.step (m + 1)) (e (m + 1)).hom }
  fillers n := match n with
    | 0 => ((R 1).tower.fillers 0).precompIso (e 0)
    | m + 1 => ((R (m + 2)).tower.fillers (m + 1)).precompIso (e (m + 1))
  free n := match n with
    | 0 => IsFillingBy.precompIso _ ((R 1).tower.free 0)
    | m + 1 => IsFillingBy.precompIso _ ((R (m + 2)).tower.free (m + 1))

variable (ζ : (m : Nat) → GlobularFunctor (B m) C)

/-- The legs of the diagonal tower (blueprint def:diagonal-tower (2)). For presentations `R_m` of
morphisms `f_m : A → B_m`, with stages `(R_m)_n` and legs `λ^m_n`, isomorphisms
`e_n : (R_n)_n ≅ (R_{n+1})_n` of the category of globular extensions (which give the diagonal
tower) and morphisms `ζ_m : B_m → C`, the morphisms `ζ_n ∘ λ^n_n : (R_n)_n → C`. -/
noncomputable def diagLeg (n : Nat) :
    GlobularFunctor ((diagTower R e).chain.obj n) C :=
  match n with
  | 0 => GlobularFunctor.comp (ζ 0) ((R 0).cocone.leg 0)
  | m + 1 => GlobularFunctor.comp (ζ (m + 1)) ((R (m + 1)).cocone.leg (m + 1))

variable (g : (m : Nat) → GlobularFunctor (B m) (B (m + 1)))
  (hg : ∀ m n, GlobularFunctor.comp (g m) ((R m).cocone.leg n)
      = GlobularFunctor.comp ((R (m + 1)).cocone.leg n) (θ m n))
  (hζ : IsChainColimit (C := extCat) B g ζ) (he : ∀ n, θ n n = (e n).hom)

include hθ hg hζ in
/-- The diagonal is a colimit, for the chain given by its stages and steps: the core of the proof
of blueprint lem:diagonal-presentation, which has no node of its own. Let `f_m : A → B_m` be
morphisms of globular extensions with presentations `R_m` (stages `(R_m)_n`, steps `r^m_n`, legs
`λ^m_n`), let `θ^m_n : (R_m)_n → (R_{m+1})_n` be morphisms with
`θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`, let `g_m : B_m → B_{m+1}` be morphisms with
`g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n`, and let `ζ_m : B_m → C` be a colimit cocone of the chain
`(B_m, g_m)` (def:chain-colimit-unbundled). Then the morphisms `ζ_n ∘ λ^n_n` are a colimit cocone of
the diagonal chain, with stages `(R_n)_n` and steps `r^{n+1}_n ∘ θ^n_n`
(def:chain-colimit-unbundled). It is the diagonal lemma for double chains
(lem:double-chain-diagonal) for the double chain of the rows. -/
theorem diag_isChainColimit :
    IsChainColimit (C := extCat) (fun n => (R n).tower.chain.obj n)
      (fun n => GlobularFunctor.comp ((R (n + 1)).tower.chain.step n) (θ n n))
      (fun n => GlobularFunctor.comp (ζ n) ((R n).cocone.leg n)) :=
  DoubleChain.isChainColimit_diag (rowsDouble R θ hθ) B
    (fun m n => (R m).cocone.leg n) (fun m => (isChainColimit_iff _).mp (R m).isColimit) g hg ζ hζ

/-- The diagonal cocone (blueprint def:diagonal-tower (3)). Let `f_m : A → B_m` be
morphisms of globular extensions with presentations `R_m` (stages `(R_m)_n`, steps `r^m_n`, legs
`λ^m_n`), let `θ^m_n : (R_m)_n → (R_{m+1})_n` be morphisms with
`θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`, let `e_n : (R_n)_n ≅ (R_{n+1})_n` be isomorphisms of
globular extensions with `θ^n_n = e_n`, let `g_m : B_m → B_{m+1}` be morphisms with
`g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n`, and let `ζ_m : B_m → C` be a colimit cocone of the chain
`(B_m, g_m)`. The cocone under the chain of the diagonal tower (with stages `(R_n)_n` and steps
`r^{n+1}_n ∘ e_n`) with vertex `C` and legs `ζ_n ∘ λ^n_n`; its cocone equations are those of the
diagonal chain, with steps `r^{n+1}_n ∘ θ^n_n` (`diag_isChainColimit`), read through
`θ^n_n = e_n`. -/
noncomputable def diagCocone : (diagTower R e).chain.CoconeAt (C := extCat) C where
  leg := diagLeg R e ζ
  leg_step n := by
    have h := (diag_isChainColimit R θ hθ ζ g hg hζ).leg_step n
    rw [he n] at h
    match n with
    | 0 => exact h
    | m + 1 => exact h

/-- The diagonal of a double chain of presentations (blueprint lem:diagonal-presentation). Let
`f_m : A → B_m` be morphisms of globular extensions with presentations `R_m` (stages `(R_m)_n`,
steps `r^m_n`, legs `λ^m_n`), let `θ^m_n : (R_m)_n → (R_{m+1})_n` be morphisms with
`θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`, let `e_n : (R_n)_n ≅ (R_{n+1})_n` be isomorphisms of
globular extensions with `θ^n_n = e_n`, let `g_m : B_m → B_{m+1}` be morphisms with
`g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n`, and let `ζ_m : B_m → C` be a colimit cocone of the chain
`(B_m, g_m)` (def:chain-colimit-unbundled). Then the diagonal cocone, with legs `ζ_n ∘ λ^n_n`, is a
colimit cocone in the category of globular extensions under the chain of the diagonal tower
(def:chain-colimit). -/
theorem diagCocone_isColimit : (diagCocone R θ hθ e ζ g hg hζ he).IsColimit := by
  have hc := diag_isChainColimit R θ hθ ζ g hg hζ
  intro W c
  let c' : (n : Nat) → GlobularFunctor ((R n).tower.chain.obj n) W := fun n => match n with
    | 0 => c.leg 0
    | m + 1 => c.leg (m + 1)
  -- A cocone under the chain of the diagonal tower is a cocone under the diagonal chain of the
  -- rows, since `θ^n_n = e_n`; the two chains have the same objects and steps.
  have hc' : ∀ i : Nat, extCat.comp (c' (i + 1))
      (GlobularFunctor.comp ((R (i + 1)).tower.chain.step i) (θ i i)) = c' i := fun i => by
    rw [he i]
    match i with
    | 0 => exact c.leg_step 0
    | m + 1 => exact c.leg_step (m + 1)
  obtain ⟨μ, hμ, huniq⟩ := hc.universal W c' hc'
  refine ⟨μ, fun n => ?_, fun μ' hμ' => huniq μ' (fun n => ?_)⟩
  · match n with
    | 0 => exact hμ 0
    | m + 1 => exact hμ (m + 1)
  · match n with
    | 0 => exact hμ' 0
    | m + 1 => exact hμ' (m + 1)

/-- The diagonal presentation (blueprint def:diagonal-presentation). Let `f_m : A → B_m` be
morphisms of globular extensions with presentations `R_m` (stages `(R_m)_n`, steps `r^m_n`, legs
`λ^m_n`), let `θ^m_n : (R_m)_n → (R_{m+1})_n` be morphisms with
`θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`, let `e_n : (R_n)_n ≅ (R_{n+1})_n` be isomorphisms of
globular extensions with `θ^n_n = e_n`, let `g_m : B_m → B_{m+1}` be morphisms with
`g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n`, let `ζ_m : B_m → C` be a colimit cocone of the chain
`(B_m, g_m)`, and let `H : A → C` be a morphism with `ζ_0 ∘ f_0 = H`. The presentation of `H` by the
diagonal tower, with stages `(R_n)_n` and steps `r^{n+1}_n ∘ e_n`, and the diagonal cocone, with
legs `ζ_n ∘ λ^n_n`, a colimit cocone (lem:diagonal-presentation); its leg at `0` is
`ζ_0 ∘ λ^0_0 = ζ_0 ∘ f_0 = H`. -/
noncomputable def RelCellular.diagonal (H : GlobularFunctor A C)
    (hH : GlobularFunctor.comp (ζ 0) (f 0) = H) : RelCellular H where
  tower := diagTower R e
  cocone := diagCocone R θ hθ e ζ g hg hζ he
  leg_zero := Eq.trans (congrArg (fun t => GlobularFunctor.comp (ζ 0) t) (R 0).leg_zero) hH
  isColimit := diagCocone_isColimit R θ hθ e ζ g hg hζ he

/-- The comparisons of the first row with the diagonal (blueprint def:diagonal-comparison). For
presentations `R_m` of morphisms `f_m : A → B_m` of globular extensions, with stages `(R_m)_n`,
morphisms `θ^m_n : (R_m)_n → (R_{m+1})_n`, isomorphisms `e_n : (R_n)_n ≅ (R_{n+1})_n` of the
category of globular extensions (which give the diagonal tower, with stages `(R_n)_n`) and a
natural number `n`, the composite `θ_n = θ^{n-1}_n ∘ ⋯ ∘ θ^0_n : (R_0)_n → (R_n)_n` down column
`n` (def:chain-composite), into the stage `n` of the diagonal tower; `θ_0` is the identity of `A`.
It is the vertical composite of the double chain of the rows when the `θ^m_n` commute with the
steps, but the definition does not need that. -/
noncomputable def diagTheta (n : Nat) :
    GlobularFunctor ((R 0).tower.chain.obj n) ((diagTower R e).chain.obj n) :=
  match n with
  | 0 => chainUp (C := extCat) (fun i => (R i).tower.chain.obj 0) (fun i => θ i 0)
      (Nat.zero_le 0)
  | m + 1 => chainUp (C := extCat) (fun i => (R i).tower.chain.obj (m + 1)) (fun i => θ i (m + 1))
      (Nat.zero_le (m + 1))

include hθ he in
/-- Comparisons of the first row with the diagonal, part (1) (blueprint lem:diagonal-comparison
(1)). For presentations `R_m` of morphisms `f_m : A → B_m`, with steps `r^m_n`, morphisms
`θ^m_n : (R_m)_n → (R_{m+1})_n` with `θ^m_{n+1} ∘ r^m_n = r^{m+1}_n ∘ θ^m_n`, and isomorphisms
`e_n : (R_n)_n ≅ (R_{n+1})_n` with `θ^n_n = e_n`, the comparisons satisfy
`θ_{n+1} ∘ r^0_n = (r^{n+1}_n ∘ e_n) ∘ θ_n` for every `n`: both sides are the grid composite from
`(0, n)` to `(n + 1, n + 1)` (lem:grid-composite-trans). -/
theorem diagTheta_step (n : Nat) :
    GlobularFunctor.comp (diagTheta R θ e (n + 1)) ((R 0).tower.chain.step n)
      = GlobularFunctor.comp ((diagTower R e).chain.step n) (diagTheta R θ e n) := by
  let X := rowsDouble R θ hθ
  -- Both sides are the grid composite from `(0, n)` to `(n + 1, n + 1)` of the double chain of
  -- the rows: the left side down column `n + 1` after a horizontal step, the right side along
  -- row `n + 1` after column `n`.
  have hL : extCat.comp (X.vUp (n + 1) (Nat.zero_le (n + 1))) (X.hstep 0 n)
      = extCat.comp (X.hUp (n + 1) (Nat.le_succ n)) (X.vUp n (Nat.zero_le (n + 1))) := by
    refine Eq.trans (congrArg (fun t => extCat.comp (X.vUp (n + 1) (Nat.zero_le (n + 1))) t)
      (chainUp_succ (X.obj 0) (X.hstep 0) n).symm) ?_
    exact X.vUp_hUp (Nat.zero_le (n + 1)) (Nat.le_succ n)
  have hR : extCat.comp (extCat.comp (X.hstep (n + 1) n) (e n).hom) (X.vUp n (Nat.zero_le n))
      = extCat.comp (X.hUp (n + 1) (Nat.le_succ n)) (X.vUp n (Nat.zero_le (n + 1))) := by
    refine Eq.trans (extCat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => extCat.comp t _)
      (chainUp_succ (X.obj (n + 1)) (X.hstep (n + 1)) n).symm) ?_
    refine congrArg (fun t => extCat.comp (X.hUp (n + 1) (Nat.le_succ n)) t) ?_
    refine Eq.trans (congrArg (fun t => extCat.comp t (X.vUp n (Nat.zero_le n)))
      ((he n).symm.trans (chainUp_succ (fun i => X.obj i n) (fun i => X.vstep i n) n).symm)) ?_
    exact chainUp_trans (fun i => X.obj i n) (fun i => X.vstep i n) (Nat.zero_le n) (Nat.le_succ n)
  match n with
  | 0 => exact Eq.trans hL hR.symm
  | m + 1 => exact Eq.trans hL hR.symm

include hg in
/-- Comparisons of the first row with the diagonal, part (2) (blueprint lem:diagonal-comparison
(2)). Let `f_m : A → B_m` be morphisms of globular extensions with presentations `R_m` (stages
`(R_m)_n`, legs `λ^m_n`), let `θ^m_n : (R_m)_n → (R_{m+1})_n` be morphisms, let
`e_n : (R_n)_n ≅ (R_{n+1})_n` be isomorphisms of globular extensions (which give the diagonal tower,
with stages `(R_n)_n`), let `g_m : B_m → B_{m+1}` be morphisms with
`g_m ∘ λ^m_n = λ^{m+1}_n ∘ θ^m_n` for all `m` and `n`, and let `ζ_m : B_m → C` be morphisms with
`ζ_{m+1} ∘ g_m = ζ_m` for every `m`. Then, for every `n`, the leg `ζ_n ∘ λ^n_n` of the diagonal
tower after the comparison `θ_n` is `ζ_0 ∘ λ^0_n`: the morphisms `ζ_m ∘ λ^m_n` satisfy the cocone
equations down column `n`, hence along the composite `θ_n` of its steps
(lem:chain-steps-cocone-composite). Neither the commuting squares nor a colimit property is needed.
-/
theorem diagTheta_leg (hcone : ∀ m : Nat, GlobularFunctor.comp (ζ (m + 1)) (g m) = ζ m)
    (n : Nat) :
    GlobularFunctor.comp (diagLeg R e ζ n) (diagTheta R θ e n)
      = GlobularFunctor.comp (ζ 0) ((R 0).cocone.leg n) := by
  -- The morphisms `ζ_m ∘ λ^m_n` satisfy the cocone equations down column `n`.
  have hcol : ∀ i : Nat,
      extCat.comp (GlobularFunctor.comp (ζ (i + 1)) ((R (i + 1)).cocone.leg n)) (θ i n)
        = GlobularFunctor.comp (ζ i) ((R i).cocone.leg n) := fun i =>
    Eq.trans (congrArg (fun t => GlobularFunctor.comp (ζ (i + 1)) t) (hg i n).symm)
      (congrArg (fun t => GlobularFunctor.comp t ((R i).cocone.leg n)) (hcone i))
  have h := leg_comp_chainUp (C := extCat) (obj := fun i => (R i).tower.chain.obj n)
    (step := fun i => θ i n)
    (ℓ := fun i => GlobularFunctor.comp (ζ i) ((R i).cocone.leg n)) hcol (Nat.zero_le n)
  match n with
  | 0 => exact h
  | m + 1 => exact h

/-- Comparisons of the first row with the diagonal, part (3) (blueprint lem:diagonal-comparison
(3)). For presentations `R_m` of morphisms `f_m : A → B_m` of globular extensions, with stages
`(R_m)_n`, morphisms `θ^m_n : (R_m)_n → (R_{m+1})_n`, isomorphisms `e_n : (R_n)_n ≅ (R_{n+1})_n` of
the category of globular extensions (which give the diagonal tower, with stages `(R_n)_n`), and a
natural number `n` such that `θ^m_n` is an isomorphism of the category of globular extensions for
every `m < n`, the comparison `θ_n : (R_0)_n → (R_n)_n` is an isomorphism (lem:chain-composite-iso).
-/
theorem diagTheta_iso (n : Nat)
    (hs : ∀ m : Nat, m < n → ∃ e' : Iso (C := extCat) ((R m).tower.chain.obj n)
      ((R (m + 1)).tower.chain.obj n), e'.hom = θ m n) :
    ∃ e' : Iso (C := extCat) ((R 0).tower.chain.obj n) ((diagTower R e).chain.obj n),
      e'.hom = diagTheta R θ e n := by
  have h := chainUp_isIso (C := extCat) (fun i => (R i).tower.chain.obj n) (fun i => θ i n)
    (Nat.zero_le n) (fun i _ hi => hs i hi)
  match n with
  | 0 => exact h
  | m + 1 => exact h

end Diagonal

end HomotopyHypothesis.Globular
