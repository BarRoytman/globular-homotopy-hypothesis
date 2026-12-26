import HomotopyHypothesis.BallLifting.Operations

/-!
# Terminal objects and pullbacks

This file formalizes the section "Terminal objects and pullbacks" (`sec:balllifting-proper`) of
the blueprint chapter "Homotopy lifting for balls" (`ch:balllifting`): with degeneracies, every
morphism to a terminal object is `J(S)`-injective (`BallDegeneracies.inj_srcFamily_of_isTerminal`,
`lem:ball-lifting-fibrant`), and with reversal of cells, the pullback of a morphism with homotopy
lifting for balls along a `J(S)`-injective morphism has homotopy lifting for balls
(`BallShapes.hasBallLifting_of_isPullback`, `lem:ball-lifting-right-proper`).

The formalization follows the blueprint.

## Background

Recall from `Prerequisites/Initial.lean` that `IsTerminal C T` says that every object has exactly
one morphism to `T` (`def:terminal-object`), and from `Prerequisites/Squares.lean` that
`IsPullback p f f' p'`, for `p : E → Y`, `f : X → Y`, `f' : P → E` and `p' : P → X`, says that
`p ∘ f' = f ∘ p'` and that every pair `a : Z → E`, `b : Z → X` with `p ∘ a = f ∘ b` is
`(f' ∘ m, p' ∘ m)` for exactly one `m : Z → P` (`def:pullback`). Ball shapes, cells, the family
`J(S)` of the source inclusions (`srcFamily`), homotopy lifting for balls (`HasBallLifting`),
degeneracies `ρ_n` and reversal of cells are recalled in `Shapes.lean` and `Operations.lean`; `A.Inj
p` is the right lifting property of `p` against every member of `A` (`Lifting/Lifting.lean`,
`def:injective`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- **Morphisms to a terminal object** (blueprint `lem:ball-lifting-fibrant`). Let `S` be ball
shapes in `C` with degeneracies `ρ` and `T` a terminal object. Every morphism `p : X → T` is
`J(S)`-injective: a square `p ∘ a = v ∘ σ_n` has the lift `a ∘ ρ_n`, since `a ∘ ρ_n ∘ σ_n = a`
and `p ∘ a ∘ ρ_n = v` by terminality. -/
theorem BallDegeneracies.inj_srcFamily_of_isTerminal {S : BallShapes C} (D : BallDegeneracies S)
    {T : C.Obj} (hT : IsTerminal C T) {X : C.Obj} (p : C.Hom X T) : S.srcFamily.Inj p := by
  intro (n : Nat) a v _
  refine ⟨C.comp a (D.degen n), (D.isCellFromTo_degen a).left, ?_⟩
  -- Both are morphisms to the terminal object `T`.
  obtain ⟨t, ht⟩ := hT (S.ball (n + 1))
  exact Eq.trans (ht _) (ht v).symm

/-- **Pullbacks along `J(S)`-injective morphisms** (blueprint `lem:ball-lifting-right-proper`).
Let `S` be ball shapes in `C` with reversal of cells, `p : E → Y` a `J(S)`-injective morphism,
`f : X → Y` a morphism in `W(S)`, and `(P, f', p')` a pullback of `p` and `f`, with `f' : P → E`,
`p' : P → X` and `p ∘ f' = f ∘ p'`. Then `f'` lies in `W(S)`.

Proof. Let `(u, b)` be a lifting problem for `f'`. Step 1: `(p' ∘ u, p ∘ b)` is a lifting problem
for `f`, which gives `a : B^n → X` with `a ∘ δ_n = p' ∘ u` and a cell `H` from `p ∘ b` to `f ∘ a`.
Step 2: the right lifting property of `p` against `σ_n` in the square `(b, H)` gives
`K : B^{n+1} → E` with `K ∘ σ_n = b` and `p ∘ K = H`. Step 3: `e = K ∘ τ_n` satisfies
`p ∘ e = f ∘ a`, so the pullback gives `c : B^n → P` with `f' ∘ c = e` and `p' ∘ c = a`. Step 4:
`c ∘ δ_n = u`, by the uniqueness clause of the pullback, since `f' ∘ c ∘ δ_n = K ∘ τ_n ∘ δ_n =
K ∘ σ_n ∘ δ_n = b ∘ δ_n = f' ∘ u` (`lem:ball-shapes-globular`) and `p' ∘ c ∘ δ_n = a ∘ δ_n =
p' ∘ u`. So `K` is a cell from `b` to `f' ∘ c`, and `lem:ball-lifting-one-side` (1) gives the
other cell. -/
theorem BallShapes.hasBallLifting_of_isPullback (S : BallShapes C) (hr : S.HasReversal)
    {E X Y P : C.Obj}
    {p : C.Hom E Y} {f : C.Hom X Y} {f' : C.Hom P E} {p' : C.Hom P X}
    (hp : S.srcFamily.Inj p) (hf : S.HasBallLifting f) (hpb : IsPullback p f f' p') :
    S.HasBallLifting f' := by
  refine S.hasBallLifting_of_cells_to_image hr f' (fun n u b hb => ?_)
  -- Step 1: homotopy lifting for `f` at `(p' ∘ u, p ∘ b)`.
  have hb' : C.comp (C.comp p b) (S.bdry n) = C.comp f (C.comp p' u) := by
    refine Eq.trans (C.assoc p b (S.bdry n)) ?_
    refine Eq.trans (congrArg (fun t => C.comp p t) hb) ?_
    refine Eq.trans (C.assoc p f' u).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t u) hpb.left) (C.assoc f p' u)
  obtain ⟨a, ha, ⟨H, hH⟩, _⟩ := hf n (C.comp p' u) (C.comp p b) hb'
  -- Step 2: the lift `K` of the square `(b, H)` against `σ_n`.
  obtain ⟨K, hKσ, hpK⟩ := hp n b H hH.left.symm
  -- Step 3: the morphism `c : B^n → P` with `f' ∘ c = K ∘ τ_n` and `p' ∘ c = a`.
  have hpe : C.comp p (C.comp K (S.tgt n)) = C.comp f a :=
    Eq.trans (C.assoc p K (S.tgt n)).symm
      (Eq.trans (congrArg (fun t => C.comp t (S.tgt n)) hpK) hH.right)
  obtain ⟨c, ⟨hfc, hpc⟩, _⟩ := hpb.right (S.ball n) (C.comp K (S.tgt n)) a hpe
  -- Step 4: `c ∘ δ_n = u`, by the uniqueness clause of the pullback.
  have hpu : C.comp p (C.comp f' u) = C.comp f (C.comp p' u) :=
    Eq.trans (C.assoc p f' u).symm
      (Eq.trans (congrArg (fun t => C.comp t u) hpb.left) (C.assoc f p' u))
  obtain ⟨m, _, hm⟩ := hpb.right (S.sphere n) (C.comp f' u) (C.comp p' u) hpu
  have hf'c : C.comp f' (C.comp c (S.bdry n)) = C.comp f' u := by
    refine Eq.trans (C.assoc f' c (S.bdry n)).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) hfc) ?_
    refine Eq.trans (C.assoc K (S.tgt n) (S.bdry n)) ?_
    refine Eq.trans (congrArg (fun t => C.comp K t) (S.src_comp_bdry n).symm) ?_
    refine Eq.trans (C.assoc K (S.src n) (S.bdry n)).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) hKσ) hb
  have hp'c : C.comp p' (C.comp c (S.bdry n)) = C.comp p' u :=
    Eq.trans (C.assoc p' c (S.bdry n)).symm
      (Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) hpc) ha)
  have hcu : C.comp c (S.bdry n) = u :=
    Eq.trans (hm _ hf'c hp'c) (hm u rfl rfl).symm
  exact ⟨c, hcu, K, hKσ, hfc.symm⟩

end HomotopyHypothesis.CategoryTheory
