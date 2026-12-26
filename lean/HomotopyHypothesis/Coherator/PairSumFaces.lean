import HomotopyHypothesis.Coherator.PairSum

/-!
# Face computations in binary globular sums

This file collects face computations in binary globular sums, used to prove that the pairs of
the whiskering operations are parallel: the first pairs (Coherator/WhiskerPairs.lean) and the
successor pairs of fillers (`whiskerGoodL_of_isFiller` and its companions in
AraCoherator/AdmissibleContraction.lean). They are steps of the proof of
`def:whisker-first-pairs` (section "Composition operations" of the chapter "Coherators") and of
Steps 1 and 2 of the proof of `def:ops-of-contraction-whiskers` (chapter "Ara coherators"), and
have no blueprint node of their own. Everything here is derived from the statements of
Coherator/PairSum.lean (the legs, the gluing equation, `lem:pair-sum-extend`), not from the
construction of the sum.

* Below the gluing dimension the two legs agree on faces (`pairLeg_glue_lt`).
* A restriction of `x ∘ ι(ε_{n+1,m})` is `x ∘ ι(ε'_{n,m})` (`restrict_comp_face`).
* After an extension `ext₁(e)` (resp. `ext₀(e)`), three kinds of cells no longer depend on `e`:
  an extended cell, a cell through the leg that the extension leaves alone, and a face through
  the leg that the extension moves (`pairExt1_indep_*`, `pairExt0_indep_*`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Below the gluing dimension the two legs agree on faces: for `n < j`,
`ℓ₀ ∘ ε_{n,p} = ℓ₁ ∘ ε_{n,q}` in `D_p ∗_j D_q`. The two sides are `ℓ₀ ∘ σ_{j,p} ∘ ε_{n,j}` and
`ℓ₁ ∘ τ_{j,q} ∘ ε_{n,j}` by `lem:globe-comp-face`, equal by the gluing equation. The inequalities
`n < p` and `n < q` are not hypotheses: they follow from `n < j`. -/
theorem pairLeg_glue_lt (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    (n : Nat) (hn : n < j) (e : Globe.Face) :
    E.cat.comp (pairLeg0 E p j q hp hq) (E.incl.map (Globe.face n p (Nat.lt_trans hn hp) e))
      = E.cat.comp (pairLeg1 E p j q hp hq)
          (E.incl.map (Globe.face n q (Nat.lt_trans hn hq) e)) := by
  refine Eq.trans (congrArg (fun t => E.cat.comp (pairLeg0 E p j q hp hq) t)
    (E.map_comp_face n j p (Globe.face j p hp Globe.Face.sigma) hn (Nat.lt_trans hn hp)
      e).symm) ?_
  refine Eq.trans (E.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp t (E.incl.map (Globe.face n j hn e)))
    (pairLeg_glue E p j q hp hq)) ?_
  refine Eq.trans (E.cat.assoc _ _ _) ?_
  exact congrArg (fun t => E.cat.comp (pairLeg1 E p j q hp hq) t)
    (E.map_comp_face n j q (Globe.face j q hq Globe.Face.tau) hn (Nat.lt_trans hn hq) e)

/-- The restriction of `x ∘ ι(ε_{n+1,m})` to the face `f` is `x ∘ ι(f_{n,m})`
(`lem:globe-comp-face`). The inequality `n < m` is not a hypothesis: it follows from
`n + 1 < m`. -/
theorem GlobularExtension.restrict_comp_face (E : GlobularExtension) {Z : E.cat.Obj} {m : Nat}
    (x : E.cat.Hom (E.incl.obj m) Z) (n : Nat) (hn : n + 1 < m) (e f : Globe.Face) :
    E.restrict (E.cat.comp x (E.incl.map (Globe.face (n + 1) m hn e))) f
      = E.cat.comp x (E.incl.map (Globe.face n m (Nat.lt_trans (Nat.lt_succ_self n) hn) f)) :=
  Eq.trans (E.cat.assoc _ _ _) (congrArg (fun t => E.cat.comp x t)
    (E.map_comp_face n (n + 1) m (Globe.face (n + 1) m hn e) (Nat.lt_succ_self n)
      (Nat.lt_trans (Nat.lt_succ_self n) hn) f))

/-- The restrictions of `a ∘ c` and `a' ∘ c` to a face `f` agree when `a` and `a'` agree on the
restriction `y` of `c` to `f`. -/
theorem GlobularExtension.restrict_comp_of_eq (E : GlobularExtension) {Z W : E.cat.Obj}
    {n : Nat} (a a' : E.cat.Hom Z W) (c : E.Cell (n + 1) Z) (f : Globe.Face) (y : E.Cell n Z)
    (hy : E.restrict c f = y) (h : E.cat.comp a y = E.cat.comp a' y) :
    E.restrict (E.cat.comp a c) f = E.restrict (E.cat.comp a' c) f := by
  refine Eq.trans (E.cat.assoc a c (E.globeFace n f)) ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp a t) hy) ?_
  refine Eq.trans h ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp a' t) hy).symm ?_
  exact (E.cat.assoc a' c (E.globeFace n f)).symm

/-! ### After an extension at position 1 -/

/-- The cell `ext₁(e) ∘ ext₁(e') ∘ y` does not depend on `e` (`lem:pair-sum-extend` (1)). -/
theorem pairExt1_indep_pairExt1 (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    {n : Nat} (y : E.cat.Hom (E.incl.obj n) (pairSum E p j q hp hq)) (e e' e'' : Globe.Face) :
    E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e)
        (E.cat.comp (pairExt1 E p j q hp hq e') y)
      = E.cat.comp (pairExt1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq) e'')
        (E.cat.comp (pairExt1 E p j q hp hq e') y) := by
  refine Eq.trans (E.cat.assoc _ _ y).symm ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp t y) (pairExt1_comp E p j q hp hq e e' e'')) ?_
  exact E.cat.assoc _ _ y

/-- The cell `ext₁(e) ∘ ℓ₀ ∘ x` does not depend on `e`: it is `ℓ₀ ∘ x`
(`lem:pair-sum-extend-legs-one`). -/
theorem pairExt1_indep_leg0 (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    {n : Nat} (x : E.cat.Hom (E.incl.obj n) (E.incl.obj p)) (e e'' : Globe.Face) :
    E.cat.comp (pairExt1 E p j q hp hq e) (E.cat.comp (pairLeg0 E p j q hp hq) x)
      = E.cat.comp (pairExt1 E p j q hp hq e'') (E.cat.comp (pairLeg0 E p j q hp hq) x) := by
  refine Eq.trans (E.cat.assoc _ _ x).symm ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp t x)
    (Eq.trans (pairExt1_leg0 E p j q hp hq e) (pairExt1_leg0 E p j q hp hq e'').symm)) ?_
  exact E.cat.assoc _ _ x

/-- The cell `ext₁(e) ∘ ℓ₁ ∘ ι(f_{n,q})` does not depend on `e`: it is `ℓ₁ ∘ ι(f_{n,q+1})`
(`lem:pair-sum-extend-legs-one`, `lem:globe-comp-face`). -/
theorem pairExt1_indep_leg1 (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    (n : Nat) (hn : n < q) (f e e'' : Globe.Face) :
    E.cat.comp (pairExt1 E p j q hp hq e)
        (E.cat.comp (pairLeg1 E p j q hp hq) (E.incl.map (Globe.face n q hn f)))
      = E.cat.comp (pairExt1 E p j q hp hq e'')
        (E.cat.comp (pairLeg1 E p j q hp hq) (E.incl.map (Globe.face n q hn f))) := by
  have key : ∀ e₀ : Globe.Face,
      E.cat.comp (pairExt1 E p j q hp hq e₀)
          (E.cat.comp (pairLeg1 E p j q hp hq) (E.incl.map (Globe.face n q hn f)))
        = E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq))
          (E.incl.map (Globe.face n (q + 1) (Nat.lt_succ_of_lt hn) f)) := by
    intro e₀
    refine Eq.trans (E.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => E.cat.comp t (E.incl.map (Globe.face n q hn f)))
      (pairExt1_leg1 E p j q hp hq e₀)) ?_
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    exact congrArg (fun t => E.cat.comp (pairLeg1 E p j (q + 1) hp (Nat.lt_succ_of_lt hq)) t)
      (E.map_comp_face n q (q + 1) (Globe.face q (q + 1) (Nat.lt_succ_self q) e₀) hn
        (Nat.lt_succ_of_lt hn) f)
  exact Eq.trans (key e) (key e'').symm

/-! ### After an extension at position 0 -/

/-- The cell `ext₀(e) ∘ ext₀(e') ∘ y` does not depend on `e` (`lem:pair-sum-extend` (2)). -/
theorem pairExt0_indep_pairExt0 (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    {n : Nat} (y : E.cat.Hom (E.incl.obj n) (pairSum E p j q hp hq)) (e e' e'' : Globe.Face) :
    E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e)
        (E.cat.comp (pairExt0 E p j q hp hq e') y)
      = E.cat.comp (pairExt0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq e'')
        (E.cat.comp (pairExt0 E p j q hp hq e') y) := by
  refine Eq.trans (E.cat.assoc _ _ y).symm ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp t y) (pairExt0_comp E p j q hp hq e e' e'')) ?_
  exact E.cat.assoc _ _ y

/-- The cell `ext₀(e) ∘ ℓ₁ ∘ x` does not depend on `e`: it is `ℓ₁ ∘ x`
(`lem:pair-sum-extend-legs-zero`). -/
theorem pairExt0_indep_leg1 (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    {n : Nat} (x : E.cat.Hom (E.incl.obj n) (E.incl.obj q)) (e e'' : Globe.Face) :
    E.cat.comp (pairExt0 E p j q hp hq e) (E.cat.comp (pairLeg1 E p j q hp hq) x)
      = E.cat.comp (pairExt0 E p j q hp hq e'') (E.cat.comp (pairLeg1 E p j q hp hq) x) := by
  refine Eq.trans (E.cat.assoc _ _ x).symm ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp t x)
    (Eq.trans (pairExt0_leg1 E p j q hp hq e) (pairExt0_leg1 E p j q hp hq e'').symm)) ?_
  exact E.cat.assoc _ _ x

/-- The cell `ext₀(e) ∘ ℓ₀ ∘ ι(f_{n,p})` does not depend on `e`: it is `ℓ₀ ∘ ι(f_{n,p+1})`
(`lem:pair-sum-extend-legs-zero`, `lem:globe-comp-face`). -/
theorem pairExt0_indep_leg0 (E : GlobularExtension) (p j q : Nat) (hp : j < p) (hq : j < q)
    (n : Nat) (hn : n < p) (f e e'' : Globe.Face) :
    E.cat.comp (pairExt0 E p j q hp hq e)
        (E.cat.comp (pairLeg0 E p j q hp hq) (E.incl.map (Globe.face n p hn f)))
      = E.cat.comp (pairExt0 E p j q hp hq e'')
        (E.cat.comp (pairLeg0 E p j q hp hq) (E.incl.map (Globe.face n p hn f))) := by
  have key : ∀ e₀ : Globe.Face,
      E.cat.comp (pairExt0 E p j q hp hq e₀)
          (E.cat.comp (pairLeg0 E p j q hp hq) (E.incl.map (Globe.face n p hn f)))
        = E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
          (E.incl.map (Globe.face n (p + 1) (Nat.lt_succ_of_lt hn) f)) := by
    intro e₀
    refine Eq.trans (E.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => E.cat.comp t (E.incl.map (Globe.face n p hn f)))
      (pairExt0_leg0 E p j q hp hq e₀)) ?_
    refine Eq.trans (E.cat.assoc _ _ _) ?_
    exact congrArg (fun t => E.cat.comp (pairLeg0 E (p + 1) j q (Nat.lt_succ_of_lt hp) hq) t)
      (E.map_comp_face n p (p + 1) (Globe.face p (p + 1) (Nat.lt_succ_self p) e₀) hn
        (Nat.lt_succ_of_lt hn) f)
  exact Eq.trans (key e) (key e'').symm

end HomotopyHypothesis.Globular
