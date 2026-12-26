import HomotopyHypothesis.BallLifting.Shapes

/-!
# Retracts, and injective morphisms against the boundary inclusions

This file formalizes the second half of the section "Ball shapes and homotopy lifting"
(`sec:balllifting-shapes`) of the blueprint chapter "Homotopy lifting for balls"
(`ch:balllifting`): the class `W(S)` of morphisms with homotopy lifting for balls is closed under
retracts (`BallShapes.HasBallLifting.of_retract`, `lem:ball-lifting-retract`), its morphisms lie
in both halves `W^→(S)` and `W^←(S)` (`BallShapes.HasBallLifting.toImage`,
`BallShapes.HasBallLifting.fromImage`, `lem:ball-lifting-halves`), and a `J(S)`-injective morphism
`q` lifts against the boundary inclusions every square whose top factors through a morphism `i`
with `q ∘ i` in `W^←(S)` (`BallShapes.exists_lift_of_hasBallLiftingFromImage`); for `i` the identity,
a `J(S)`-injective morphism of `W^←(S)` is `I(S)`-injective
(`BallShapes.inj_bdryFamily_of_hasBallLifting`, `lem:ball-lifting-trivial-fibration`). None of
these results needs operations on the ball shapes.

The formalization follows the blueprint.

## Background

Recall from `Shapes.lean` that ball shapes `S` have spheres `S^n`, balls `B^n`, boundary
inclusions `δ_n`, source and target inclusions `σ_n, τ_n` and hemispheres; that
`S.IsCellFromTo H c c'` says `H ∘ σ_n = c` and `H ∘ τ_n = c'` (`def:ball-cell`); and that
`S.HasBallLifting f` is homotopy lifting for balls (`def:ball-lifting`), with the halves
`S.HasBallLiftingToImage f` and `S.HasBallLiftingFromImage f` (`def:ball-lifting-halves`). Recall
from `Lifting/Lifting.lean` that `IsRetract C f g` says that `f` is a retract of `g`: there are
`i, r, i', r'` with `r ∘ i = id`, `r' ∘ i' = id`, `g ∘ i = i' ∘ f` and `r' ∘ g = f ∘ r`
(`def:morphism-retract`), and that `A.Inj p` says that `p` has the right lifting property against
every member of the family `A` (`def:injective`): every square `p ∘ u = v ∘ A_λ` has a lift `w`
with `w ∘ A_λ = u` and `p ∘ w = v`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

namespace BallShapes

variable {C : Category.{u}} {S : BallShapes C}

/-- **Retracts** (blueprint `lem:ball-lifting-retract`): if `f : X → Y` is a retract of
`g : X' → Y'` and `g` has homotopy lifting for balls, so has `f`.

Proof. With the morphisms `i, r, i', r'` of the retract and a lifting problem `(u, b)` for `f`,
the pair `(i ∘ u, i' ∘ b)` is a lifting problem for `g`, since `i' ∘ b ∘ δ_n = i' ∘ f ∘ u =
g ∘ i ∘ u`. Its solution `a'` with cells `H`, `H'` gives `a = r ∘ a'`, with
`a ∘ δ_n = r ∘ i ∘ u = u`, and the cells `r' ∘ H`, `r' ∘ H'` between `r' ∘ i' ∘ b = b` and
`r' ∘ g ∘ a' = f ∘ a`. -/
theorem HasBallLifting.of_retract {X Y X' Y' : C.Obj} {f : C.Hom X Y} {g : C.Hom X' Y'}
    (h : IsRetract C f g) (hg : S.HasBallLifting g) : S.HasBallLifting f := by
  obtain ⟨i, r, i', r', hri, hri', hgi, hrg⟩ := h
  intro n u b hb
  -- Step 1: the lifting problem `(i ∘ u, i' ∘ b)` for `g`.
  have hb' : C.comp (C.comp i' b) (S.bdry n) = C.comp g (C.comp i u) := by
    refine Eq.trans (C.assoc i' b (S.bdry n)) ?_
    refine Eq.trans (congrArg (fun t => C.comp i' t) hb) ?_
    refine Eq.trans (C.assoc i' f u).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t u) hgi.symm) ?_
    exact C.assoc g i u
  obtain ⟨a', ha', ⟨H, hH⟩, ⟨H', hH'⟩⟩ := hg n (C.comp i u) (C.comp i' b) hb'
  -- Step 2: `a = r ∘ a'` has boundary `r ∘ i ∘ u = u`.
  have ha : C.comp (C.comp r a') (S.bdry n) = u := by
    refine Eq.trans (C.assoc r a' (S.bdry n)) ?_
    refine Eq.trans (congrArg (fun t => C.comp r t) ha') ?_
    refine Eq.trans (C.assoc r i u).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t u) hri) (C.id_comp u)
  -- Step 3: `r'` carries `i' ∘ b` to `b` and `g ∘ a'` to `f ∘ a`.
  have e₁ : C.comp r' (C.comp i' b) = b := by
    refine Eq.trans (C.assoc r' i' b).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t b) hri') (C.id_comp b)
  have e₂ : C.comp r' (C.comp g a') = C.comp f (C.comp r a') := by
    refine Eq.trans (C.assoc r' g a').symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t a') hrg) ?_
    exact C.assoc f r a'
  have k₁ := hH.comp r'
  have k₂ := hH'.comp r'
  rw [e₁, e₂] at k₁ k₂
  exact ⟨C.comp r a', ha, ⟨_, k₁⟩, ⟨_, k₂⟩⟩

/-- **A morphism of the class has both halves** (blueprint `lem:ball-lifting-halves`), cells to the
image: every morphism of `W(S)` lies in `W^→(S)`, with the lift `a` of a solution and its cell from
`b` to `f ∘ a`. -/
theorem HasBallLifting.toImage {X Y : C.Obj} {f : C.Hom X Y} (hf : S.HasBallLifting f) :
    S.HasBallLiftingToImage f :=
  fun n u b hb => Exists.elim (hf n u b hb) (fun a ha => ⟨a, ha.1, ha.2.1⟩)

/-- **A morphism of the class has both halves** (blueprint `lem:ball-lifting-halves`), cells from
the image: every morphism of `W(S)` lies in `W^←(S)`, with the lift `a` of a solution and its cell
from `f ∘ a` to `b`. -/
theorem HasBallLifting.fromImage {X Y : C.Obj} {f : C.Hom X Y} (hf : S.HasBallLifting f) :
    S.HasBallLiftingFromImage f :=
  fun n u b hb => Exists.elim (hf n u b hb) (fun a ha => ⟨a, ha.1, ha.2.2⟩)

/-- **Injective morphisms against the source inclusions** (blueprint
`lem:ball-lifting-trivial-fibration` (1)). Let `q : E → Y` be `J(S)`-injective and `i : X → E` a
morphism with `q ∘ i` in `W^←(S)`. For every `u : S^n → X` and `b : B^n → Y` with
`b ∘ δ_n = q ∘ i ∘ u` there is `a : B^n → E` with `a ∘ δ_n = i ∘ u` and `q ∘ a = b`.

Proof. Step 1: `(u, b)` is a lifting problem for `q ∘ i`; its half `W^←(S)` gives `a'` with
`a' ∘ δ_n = u` and a cell `H` from `q ∘ i ∘ a'` to `b`. Step 2: the right lifting property of `q`
against `σ_n` in the square `(i ∘ a', H)` gives `K : B^{n+1} → E` with `K ∘ σ_n = i ∘ a'` and
`q ∘ K = H`. Step 3: `a = K ∘ τ_n` has `a ∘ δ_n = K ∘ σ_n ∘ δ_n = i ∘ a' ∘ δ_n = i ∘ u`
(`lem:ball-shapes-globular`) and `q ∘ a = H ∘ τ_n = b`. -/
theorem exists_lift_of_hasBallLiftingFromImage {X E Y : C.Obj} {i : C.Hom X E} {q : C.Hom E Y}
    (hq : S.srcFamily.Inj q) (hqi : S.HasBallLiftingFromImage (C.comp q i)) (n : Nat)
    (u : C.Hom (S.sphere n) X) (b : C.Hom (S.ball n) Y)
    (hb : C.comp b (S.bdry n) = C.comp (C.comp q i) u) :
    ∃ a : C.Hom (S.ball n) E, C.comp a (S.bdry n) = C.comp i u ∧ C.comp q a = b := by
  -- Step 1: the half `W^←(S)` of `q ∘ i` at `(u, b)`.
  obtain ⟨a', ha', H, hH⟩ := hqi n u b hb
  -- Step 2: the lift `K` of the square `(i ∘ a', H)` against `σ_n`.
  have hsq : C.comp q (C.comp i a') = C.comp H (S.src n) :=
    Eq.trans (C.assoc q i a').symm hH.left.symm
  obtain ⟨K, hKσ, hqK⟩ := hq n (C.comp i a') H hsq
  refine ⟨C.comp K (S.tgt n), ?_, ?_⟩
  · -- Step 3: `K ∘ τ_n ∘ δ_n = K ∘ σ_n ∘ δ_n = i ∘ a' ∘ δ_n = i ∘ u`.
    show C.comp (C.comp K (S.tgt n)) (S.bdry n) = C.comp i u
    refine Eq.trans (C.assoc K (S.tgt n) (S.bdry n)) ?_
    refine Eq.trans (congrArg (fun t => C.comp K t) (S.src_comp_bdry n).symm) ?_
    refine Eq.trans (C.assoc K (S.src n) (S.bdry n)).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) hKσ) ?_
    exact Eq.trans (C.assoc i a' (S.bdry n)) (congrArg (fun t => C.comp i t) ha')
  · -- `q ∘ K ∘ τ_n = H ∘ τ_n = b`.
    show C.comp q (C.comp K (S.tgt n)) = b
    refine Eq.trans (C.assoc q K (S.tgt n)).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t (S.tgt n)) hqK) hH.right

/-- **Injective morphisms against the source inclusions** (blueprint
`lem:ball-lifting-trivial-fibration` (2)): if `f : X → Y` is `J(S)`-injective and lies in `W^←(S)`,
then `f` is `I(S)`-injective. It is part (1) for `q = f` and `i = id_X`. -/
theorem inj_bdryFamily_of_hasBallLifting {X Y : C.Obj} {f : C.Hom X Y}
    (hJ : S.srcFamily.Inj f) (hW : S.HasBallLiftingFromImage f) : S.bdryFamily.Inj f := by
  intro n u b hsq
  have hW' : S.HasBallLiftingFromImage (C.comp f (C.id X)) :=
    Eq.subst (motive := fun t => S.HasBallLiftingFromImage t) (C.comp_id f).symm hW
  obtain ⟨a, ha, hfa⟩ := exists_lift_of_hasBallLiftingFromImage hJ hW' n u b
    (Eq.trans hsq.symm (congrArg (fun t => C.comp t u) (C.comp_id f).symm))
  exact ⟨a, Eq.trans ha (C.id_comp u), hfa⟩

end BallShapes

end HomotopyHypothesis.CategoryTheory
