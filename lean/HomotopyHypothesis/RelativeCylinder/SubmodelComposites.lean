import HomotopyHypothesis.RelativeCylinder.ConjugateDefs
import HomotopyHypothesis.Coherator.CompositesSubmodels

/-!
# Conjugates of cells of a submodel

Let `E` be a globular extension, `O` composition operations on `E` and `Y` a model of `E`. This
file proves that a submodel `P` of `Y` contains the partial conjugates of its cells by middle cells
that lie in `P` (blueprint `lem:conjugates-in-submodel`, `conjugateUpTo_mem`, section "Relative
cylinders of markings", `sec:relcylinders-markings`). The library uses it in `Ends.lean`, for the
closed sets of attached cells of a relative cylinder (`lem:relative-cylinder-closed`). Its proof
applies, at each step, the lemmas that a submodel contains the composites of two of its cells and
the reversals of its cells (`lem:composites-in-submodel`, `lem:reversals-in-sub-presheaf`, in
`Coherator/CompositesSubmodels.lean`).

The proof is that of the blueprint. Composites are total functions in the formalization, with value
`x` when the two cells are not composable (`rem:ops-composites-encoding`), so `conjugateUpTo_mem`
has no hypothesis on the faces of `x` or on the compatibility of the family of middle cells
(`rem:composites-in-submodel-encoding`).

## Background

*Composition operations* `O` on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`,
blueprint `def:composition-operations`) consist of left and right whiskering operations
`w^L_{j,b}` and `w^R_{j,b}`, and, for every `j`, a reversal operation `r_j` and an identity
operation `e_j`, all cells of `E` with prescribed source and target. For `j < b`, a `(j+1)`-cell `m`
and a `b`-cell `x` of `Y`, the composite `m ∗_j x` (`CompositionOps.whiskerL`, in
`Coherator/Composites.lean`, `def:ops-composites`) is the restriction along `w^L_{j,b}` of the
element `⟨m, x⟩` of `Y(D_{j+1} ⨿_j D_b)` with components `m` and `x`; it is defined when
`s(m) = t_j(x)`. The composite `x ∗_j m` (`CompositionOps.whiskerR`) is the restriction of
`⟨x, m⟩ ∈ Y(D_b ⨿_j D_{j+1})` along `w^R_{j,b}`, defined when `s_j(x) = t(m)`. Here `s_j(x)` and
`t_j(x)` are the faces of `x` in dimension `j`, and `s(m)`, `t(m)` the source and target of `m`. In
the formalization both composites are total, with the value `x` on cells that are not composable
(`rem:ops-composites-encoding`). The reversal `m⁻¹` of a `(j+1)`-cell `m` (`CompositionOps.reversal`)
is the restriction of `m` along `r_j`.

A *sub-presheaf* `P` of `Y` (`SubPresheaf`, in `Prerequisites/SubPresheaf.lean`,
`def:sub-presheaf`) is a family of subsets of the sets `Y(a)` closed under restriction; `P.mem a y`
says that `y ∈ Y(a)` lies in `P`. The sub-presheaf `P` is *closed under amalgamation* in `Y`
(`IsClosedUnderAmalgamation Y.val P`, in `Models/Submodel.lean`, `def:submodel`) if, for every
table `T`, every colimit cocone `c` under `ι ∘ Δ_T` with vertex `Z` and every `z ∈ Y(Z)`, the
element `z` lies in `P` as soon as its restrictions along all the legs of `c` do. A *submodel* of
`Y` is a sub-presheaf of `Y` closed under amalgamation in `Y`.

Let `W` be a globular set and `A` a sub-presheaf of `W`. A *family of middle cells below `n`*
(`def:middle-cells`) assigns to every `k < n` and every `k`-cell `v` of `W` outside `A` a
`(k+1)`-cell `h(v)` of `Y`; in Lean it is a function of `k`, a proof of `k < n`, `v` and a proof of
`v ∉ A`. For `n ≤ b`, an `n`-cell `w` of `W` and a `b`-cell `x` of `Y`, the partial conjugates
`x^{h,w}_{<j}`, `j ≤ n` (`conjugateUpTo`, in `ConjugateDefs.lean`, `def:conjugate-along`), are
defined by `x^{h,w}_{<0} = x` and, for `j < n`,
`x^{h,w}_{<j+1} = (h(t_j w) ∗_j x^{h,w}_{<j}) ∗_j h(s_j w)⁻¹`, where a factor over a face of `w`
that lies in `A` is left out. For `k < n` and a label `ε ∈ {σ, τ}`, `gsFace W hk ε w` (in
`Globular/GlobeFace.lean`, `def:gs-faces`) is the face `s_k(w)` for `σ` and `t_k(w)` for `τ`; these
are the proper faces of `w`. Finally, `Y.val.Cell b` is the set of `b`-cells of `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- Conjugates of cells of a submodel (blueprint `lem:conjugates-in-submodel`). Let `O` be
composition operations on `E`, `W` a globular set, `A` a sub-presheaf of `W`, `Y` a model of `E`
and `P` a submodel of `Y`. Let `n ≤ b`, `w` an `n`-cell of `W`, `x` a `b`-cell of `Y` that lies in
`P`, and `h` a family of middle cells below `n` such that `h(c)` lies in `P` for every proper face
`c` of `w` outside `A`. Then the partial conjugate `x^{h,w}_{<j}` lies in `P` for every `j ≤ n`.
In the hypothesis `hh` the proper faces of `w` are the faces `s_k(w)` and `t_k(w)` for `k < n`, and
`h k hk v hv` is the cell `h(v)`. -/
theorem conjugateUpTo_mem (O : CompositionOps E) (W : Presheaf Globe.category) (A : SubPresheaf W)
    {Y : Mod E} {P : SubPresheaf Y.val} (hP : IsClosedUnderAmalgamation Y.val P) {n b : Nat}
    (hnb : n ≤ b) (w : W.obj n) {x : Y.val.Cell b} (hx : P.mem _ x)
    (h : MiddleCellsBelow W A Y n)
    (hh : ∀ (k : Nat) (hk : k < n) (ε : Globe.Face) (hv : ¬ A.mem k (gsFace W hk ε w)),
      P.mem _ (h k hk _ hv))
    (j : Nat) (hj : j ≤ n) : P.mem _ (conjugateUpTo O W A Y hnb w x h j hj) := by
  -- Induction on `j`; for `j = 0` the partial conjugate is `x`.
  revert hj
  induction j with
  | zero =>
    intro _
    exact hx
  | succ j ih =>
    intro hj
    have hjn : j < n := Nat.lt_of_succ_le hj
    have hy := ih (Nat.le_of_succ_le hj)
    show P.mem _ (conjStep O W A Y hnb w h j hjn (conjugateUpTo O W A Y hnb w x h j _))
    rw [conjStep_def]
    -- The left factor over `t_j(w)`: when `t_j(w) ∉ A`, the composite with `h(t_j(w))`, by
    -- `whiskerL_mem`.
    have hL : P.mem _ (conjLeft O W A Y (Nat.lt_of_lt_of_le hjn hnb) (gsFace W hjn Globe.Face.tau w)
        (h j hjn (gsFace W hjn Globe.Face.tau w)) (conjugateUpTo O W A Y hnb w x h j
          (Nat.le_of_succ_le hj))) := by
      by_cases hu : A.mem j (gsFace W hjn Globe.Face.tau w)
      · rw [conjLeft_of_mem Y _ _ hu]
        exact hy
      · rw [conjLeft_of_not_mem Y _ _ hu]
        exact O.whiskerL_mem hP _ (hh j hjn Globe.Face.tau hu) hy
    -- The right factor over `s_j(w)`: when `s_j(w) ∉ A`, the composite with `h(s_j(w))⁻¹`, by
    -- `whiskerR_mem` and `reversal_mem`.
    by_cases hv : A.mem j (gsFace W hjn Globe.Face.sigma w)
    · rw [conjRight_of_mem Y _ _ hv]
      exact hL
    · rw [conjRight_of_not_mem Y _ _ hv]
      exact O.whiskerR_mem hP _ hL (O.reversal_mem (hh j hjn Globe.Face.sigma hv))

end HomotopyHypothesis.Model
