import HomotopyHypothesis.BallLifting.SphereChains
import HomotopyHypothesis.BallLifting.Operations
import HomotopyHypothesis.Lifting.SmallObject

/-!
# The key lemma, and cancellation on the right

This file formalizes the third part of the section "Cylinders and the key lemma"
(`sec:balllifting-cylinders`) of the blueprint chapter "Homotopy lifting for balls"
(`ch:balllifting`): the results that use prescribed-end lifting. Against a `J(S)`-injective
morphism `q : E → Y`, a morphism `b : B^n → Y` whose boundary is `q ∘ u`, for `u : S^n → E`
connected to `u'` by sphere homotopies, is carried forward along them to `b'` with boundary
`q ∘ u'`, and a lift of `b'` with boundary `u'` is carried back to a lift of `b` with boundary `u`
(`BallCylinders.IsConnected.lift_back`, `lem:sphere-chain-lift-back`). The key lemma: a
`J(S)`-injective morphism `q` for which there is a morphism `i` of `W^→(S)` with `q ∘ i` in
`W^←(S)` is `I(S)`-injective (`BallCylinders.inj_bdryFamily_of_hasBallLifting_comp`,
`thm:ball-key-lemma`).
With cell factorizations for `J(S)` and the relative `J(S)`-cell complexes in `W(S)`, a morphism `g`
lies in `W(S)` when `g ∘ f` and `f` do (`BallCylinders.hasBallLifting_cancel_right`,
`lem:ball-lifting-cancel-right`), the third implication of two-out-of-three.

The formalization follows the blueprint. The lift back is proved by induction on the relation, as
`lem:sphere-chain-extend` is; the key lemma uses neither degeneracies nor concatenation nor
reversal of cells, and lifts only against the source inclusions.

## Background

Recall from `Shapes.lean` the ball shapes `S` (`def:ball-shapes`), the families `I(S)` and `J(S)`
of the boundary and source inclusions (`S.bdryFamily`, `S.srcFamily`, `def:ball-families`), cells
(`IsCellFromTo H c c'`: `H ∘ σ_n = c` and `H ∘ τ_n = c'`, `def:ball-cell`) and the class `W(S)`
(`HasBallLifting`, `def:ball-lifting`) with its halves `W^→(S)` and `W^←(S)`
(`HasBallLiftingToImage`, `HasBallLiftingFromImage`, `def:ball-lifting-halves`); from
`Class.lean` the lift of `lem:ball-lifting-trivial-fibration` (1); from `Operations.lean`
degeneracies (`BallDegeneracies`, `def:ball-degeneracies`) and concatenation of cells
(`HasConcatenation`, `def:ball-concatenation`); from `Cylinders.lean` the cylinders `Cy` on `S` (`BallCylinders`,
`def:ball-cylinders`) with homotopy extension (`extension`) and prescribed-end lifting
(`HasPrescribedEndLifting`, `def:prescribed-end-lifting`); and from `SphereChains.lean` the
relation `Cy.IsConnected u u'` of morphisms `S^n → Z` connected by sphere homotopies
(`def:sphere-chain`). `A.Inj q` says that `q` has the right lifting property against every member
of the family `A` (`Lifting/Lifting.lean`, `def:injective`): every square `q ∘ u = v ∘ A_λ` has a
lift `w` with `w ∘ A_λ = u` and `q ∘ w = v`. `A.HasCellFactorizations` says that every morphism is
`p ∘ j` with `j` a relative `A`-cell complex (`A.IsCellComplex j`) and `p` `A`-injective
(`Lifting/SmallObject.lean`, `def:cell-factorizations`; `Lifting/Complexes.lean`,
`def:family-cell-complex`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}} {S : BallShapes C}

namespace BallCylinders

/-- **Lifts carried back along sphere homotopies** (blueprint `lem:sphere-chain-lift-back`). Let
`Cy` be cylinders on ball shapes `S` with prescribed-end lifting, `q : E → Y` a `J(S)`-injective
morphism, `u, u' : S^n → E` with `u` connected to `u'` by sphere homotopies, and `b : B^n → Y` with
`b ∘ δ_n = q ∘ u`. Then there is `b' : B^n → Y` with `b' ∘ δ_n = q ∘ u'` such that for every
`a' : B^n → E` with `a' ∘ δ_n = u'` and `q ∘ a' = b'` there is `a : B^n → E` with `a ∘ δ_n = u`
and `q ∘ a = b`.

Proof. Induction on the relation from `u` to `u'`. For `u' = u`, `b' = b` and `a = a'`. For a
step by a sphere homotopy `K` from a morphism `u₁` to which `u` is connected, the induction
hypothesis gives `b₁` with `b₁ ∘ δ_n = q ∘ u₁` and the property. Forward: homotopy extension of `q ∘ K` from `b₁`
gives `G : Cyl(B^n) → Y` with `G ∘ ι^B_{n,0} = b₁` and `G ∘ Cyl(δ_n) = q ∘ K`; put
`b' = G ∘ ι^B_{n,1}`, with boundary `G ∘ Cyl(δ_n) ∘ ι^S_{n,1} = q ∘ K ∘ ι^S_{n,1}`. Back: for `a'`
over `b'` with boundary `K ∘ ι^S_{n,1}`, prescribed-end lifting for `(q, G, K, a')` gives `G'` with
`q ∘ G' = G` and `G' ∘ Cyl(δ_n) = K`; the bottom `a₁ = G' ∘ ι^B_{n,0}` has boundary
`K ∘ ι^S_{n,0} = u₁` and lies over `G ∘ ι^B_{n,0} = b₁`, and the property of `b₁` gives `a`. -/
theorem IsConnected.lift_back {Cy : BallCylinders S} (hP : Cy.HasPrescribedEndLifting)
    {E Y : C.Obj} {q : C.Hom E Y} (hq : S.srcFamily.Inj q) {n : Nat}
    {u u' : C.Hom (S.sphere n) E} (h : Cy.IsConnected u u') (b : C.Hom (S.ball n) Y)
    (hb : C.comp b (S.bdry n) = C.comp q u) :
    ∃ b' : C.Hom (S.ball n) Y, C.comp b' (S.bdry n) = C.comp q u' ∧
      ∀ a' : C.Hom (S.ball n) E, C.comp a' (S.bdry n) = u' → C.comp q a' = b' →
        ∃ a : C.Hom (S.ball n) E, C.comp a (S.bdry n) = u ∧ C.comp q a = b := by
  induction h with
  | refl => exact ⟨b, hb, fun a' ha' hqa' => ⟨a', ha', hqa'⟩⟩
  | step _ K hK ih =>
    obtain ⟨b₁, hb₁, hback⟩ := ih
    -- Forward: homotopy extension of `q ∘ K` from `b₁`.
    have hqK : C.comp (C.comp q K) (Cy.sphereBot n) = C.comp b₁ (S.bdry n) :=
      Eq.trans (C.assoc q K (Cy.sphereBot n))
        (Eq.trans (congrArg (fun t => C.comp q t) hK) hb₁.symm)
    obtain ⟨G, hG₀, hGK⟩ := Cy.extension n b₁ (C.comp q K) hqK
    refine ⟨C.comp G (Cy.ballTop n), ?_, fun a' ha' hqa' => ?_⟩
    · -- The boundary of `b' = G ∘ ι^B_{n,1}` is `q ∘ K ∘ ι^S_{n,1}`.
      refine Eq.trans (comp_comp_eq G (Cy.cylBdry_comp_sphereTop n).symm) ?_
      exact Eq.trans (congrArg (fun t => C.comp t (Cy.sphereTop n)) hGK)
        (C.assoc q K (Cy.sphereTop n))
    · -- Back: prescribed-end lifting for `(q, G, K, a')`.
      obtain ⟨G', hqG', hG'K, _⟩ := hP q hq n G K a' hGK.symm hqa' ha'.symm
      refine hback (C.comp G' (Cy.ballBot n)) ?_ ?_
      · -- The bottom of `G'` has boundary `K ∘ ι^S_{n,0} = u₁`.
        refine Eq.trans (comp_comp_eq G' (Cy.cylBdry_comp_sphereBot n).symm) ?_
        exact Eq.trans (congrArg (fun t => C.comp t (Cy.sphereBot n)) hG'K) hK
      · -- It lies over the bottom `b₁` of `G`.
        refine Eq.trans (C.assoc q G' (Cy.ballBot n)).symm ?_
        exact Eq.trans (congrArg (fun t => C.comp t (Cy.ballBot n)) hqG') hG₀

/-- **The key lemma** (blueprint `thm:ball-key-lemma`). Let `Cy` be cylinders on ball shapes `S`
with prescribed-end lifting, `q : E → Y` a `J(S)`-injective morphism and `i : X → E` a morphism of
`W^→(S)` such that `q ∘ i` lies in `W^←(S)`. Then `q` is `I(S)`-injective.

Proof. Let `q ∘ u = b ∘ δ_n` be a square. Step 1: `lem:sphere-chain-of-ball-lifting` connects `u`
to `i ∘ u'` for some `u' : S^n → X`. Step 2: `lem:sphere-chain-lift-back` gives `b'` with
`b' ∘ δ_n = q ∘ i ∘ u'` and the lift-back property. Step 3: `lem:ball-lifting-trivial-fibration`
(1), for `q`, `i` and the pair `(u', b')`, gives `a''` with `a'' ∘ δ_n = i ∘ u'` and `q ∘ a'' = b'`.
Step 4: the lift-back property carries `a''` back to the lift `a` of the square. -/
theorem inj_bdryFamily_of_hasBallLifting_comp (Cy : BallCylinders S)
    (hP : Cy.HasPrescribedEndLifting) {X E Y : C.Obj} {i : C.Hom X E} {q : C.Hom E Y}
    (hq : S.srcFamily.Inj q) (hi : S.HasBallLiftingToImage i)
    (hqi : S.HasBallLiftingFromImage (C.comp q i)) : S.bdryFamily.Inj q := by
  intro n u b hsq
  -- Step 1: `u` connected to `i ∘ u'`.
  obtain ⟨u', hu'⟩ := Cy.exists_isConnected_of_hasBallLifting hi n u
  -- Step 2: `b` carried forward along the sphere homotopies, to `b'`.
  obtain ⟨b', hb', hback⟩ := hu'.lift_back hP hq b hsq.symm
  -- Step 3: a lift `a''` of `(i ∘ u', b')` (`lem:ball-lifting-trivial-fibration` (1)).
  obtain ⟨a'', ha'', hqa''⟩ := BallShapes.exists_lift_of_hasBallLiftingFromImage hq hqi n u' b'
    (Eq.trans hb' (C.assoc q i u').symm)
  -- Step 4: carried back to a lift of the square.
  exact hback a'' ha'' hqa''

/-- **Cancellation on the right** (blueprint `lem:ball-lifting-cancel-right`). Let `S` be ball
shapes with degeneracies `ρ` and concatenation of cells, and `Cy` cylinders on `S` with
prescribed-end lifting, such that `J(S)` has cell factorizations and every relative `J(S)`-cell
complex lies in `W(S)`. If `f : X → Y` and `g : Y → Z` are morphisms with `g ∘ f` and `f` in
`W(S)`, then `g` lies in `W(S)`.

Proof. Factor `g = p ∘ j` with `j` a relative `J(S)`-cell complex and `p` `J(S)`-injective. Then
`j` lies in `W(S)` by hypothesis, so `j ∘ f` does (`lem:ball-lifting-comp`), and
`p ∘ (j ∘ f) = g ∘ f` lies in `W(S)`. By `lem:ball-lifting-halves`, `j ∘ f` lies in `W^→(S)` and
`p ∘ (j ∘ f)` in `W^←(S)`, so the key lemma (`thm:ball-key-lemma`, with `i = j ∘ f`) makes `p`
`I(S)`-injective, so `p` lies in `W(S)` (`lem:ball-lifting-injective`), and so does
`g = p ∘ j` (`lem:ball-lifting-comp`). -/
theorem hasBallLifting_cancel_right (Cy : BallCylinders S) (hP : Cy.HasPrescribedEndLifting)
    (D : BallDegeneracies S) (hcat : S.HasConcatenation) (hfac : S.srcFamily.HasCellFactorizations)
    (hcx : ∀ {X Y : C.Obj} (j : C.Hom X Y), S.srcFamily.IsCellComplex j → S.HasBallLifting j)
    {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} (hgf : S.HasBallLifting (C.comp g f))
    (hf : S.HasBallLifting f) : S.HasBallLifting g := by
  -- The cell factorization `g = p ∘ j`.
  obtain ⟨V, j, p, hj, hp, hpj⟩ := hfac Y Z g
  have hjW : S.HasBallLifting j := hcx j hj
  have hjf : S.HasBallLifting (C.comp j f) := S.hasBallLifting_comp hcat hf hjW
  have e : C.comp p (C.comp j f) = C.comp g f :=
    Eq.trans (C.assoc p j f).symm (congrArg (fun t => C.comp t f) hpj)
  have hpjf : S.HasBallLifting (C.comp p (C.comp j f)) :=
    Eq.subst (motive := fun t => S.HasBallLifting t) e.symm hgf
  -- The key lemma for `i = j ∘ f` and `q = p`, with the halves of `lem:ball-lifting-halves`.
  have hpI : S.bdryFamily.Inj p :=
    Cy.inj_bdryFamily_of_hasBallLifting_comp hP hp hjf.toImage hpjf.fromImage
  have hpW : S.HasBallLifting p := D.hasBallLifting_of_inj hpI
  exact Eq.subst (motive := fun t => S.HasBallLifting t) hpj
    (S.hasBallLifting_comp hcat hjW hpW)

end BallCylinders

end HomotopyHypothesis.CategoryTheory
