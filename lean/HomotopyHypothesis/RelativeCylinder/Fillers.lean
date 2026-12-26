import HomotopyHypothesis.RelativeCylinder.CanonicalCells

/-!
# Fillers relative to a filler set

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
`E` and `Φ` a filler set on `E` for `O`. Let `T` be a table and `S` a marking of `T`, with chosen
relative cylinder `J_S`, its datum `(β, θ, μ)`, the datum `δ_{J_S}` of `J_S` for the pair
`(D^T, indices(S))` and the canonical conjugate `ξ_S` (CanonicalCells.lean, `def:canonical-cells`). This
file defines fillers of a marked generator relative to `Φ` (`def:filler-relative`, `IsFiller`) and
consistent filler sets (`def:consistent-filler-set`, `IsConsistent`), and proves
`lem:filler-faces`: under clause (i) of the definition of a filler, the faces of `ξ_S(φ_X)` below its
dimension are the images under `θ` of the faces of `φ_X` (`cellFace_canonicalConj_output`); and if
every proper face of `φ_X` lies in `⟨⟨S⟩⟩`, then `ξ_S(φ_X) = β(φ_X)`
(`canonicalConj_output_of_faces`).

## Background

A generator `X ∈ Gen_{T,n}` (`E.Gen T n`) of a presented extension `E` has an output
`φ_X = E.output X`, an `(n+1)`-cell of the representable `D^T`. A filler set `Φ` (`FillerSet`,
`def:filler-set`) assigns to a marked generator `(X, S)` either nothing or an `(n+2)`-cell of `J_S`;
`Φ.val X S = some x` says that `Φ` is defined at `(X, S)` with `Φ(X, S) = x`. The datum `δ_{J_S}`
is compatible at `z` and its faces (`IsCompatibleAtFaces`, `def:pair-compatible` (1)) if its
values are compatible with it at `z`, when `z` lies outside `⟨⟨S⟩⟩`, and at every proper face of
`z` outside `⟨⟨S⟩⟩`. For `i < k`, a label `ε` and a `k`-cell `z`, `cellFace _ hi ε z`
(`Coherator/FacesAndElements.lean`) is the face `s_i(z)` for `ε = σ` and `t_i(z)` for `ε = τ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Filler relative to a filler set** (blueprint `def:filler-relative`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a filler set
on `E` for `O`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking of `T`, `(β, θ, μ)` the datum
of `J_S` and `x` an `(n+2)`-cell of `J_S`. The cell `x` is a filler of `(X, S)` relative to `Φ` if

(i) for every `i ≤ n`, the datum `δ_{J_S}` is compatible relative to `Φ` at each of the cells
`s_i(φ_X)` and `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its faces; and

(ii) `x : ξ_S(φ_X) ⇒ θ(φ_X)`.

In Lean, `i ≤ n` is written `i < n + 1`, and clause (ii) is the pair of equations
`s(x) = ξ_S(φ_X)` and `t(x) = θ(φ_X)`. -/
def IsFiller (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {T : Table} {n : Nat} (X : E.Gen T n)
    (S : T.Marking) (x : (relCyl O S).cx.model.val.Cell (n + 2)) : Prop :=
  (∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) →
        IsCompatibleAtFaces hΘ Φ (relCyl O S).pairDatum (cellFace _ hi ε (E.output X))) ∧
    (relCyl O S).cx.model.val.src x = canonicalConj hΘ Φ S (E.output X) ∧
    (relCyl O S).cx.model.val.tgt x = (relCyl O S).datum.top.app _ (E.output X)

/-- **Consistent filler set** (blueprint `def:consistent-filler-set`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` and `O` composition operations on `E`. A filler set
`Φ` on `E` for `O` is consistent if, for every marked generator `(X, S)` at which `Φ` is defined,
the cell `Φ(X, S)` is a filler of `(X, S)` relative to `Φ`. -/
def IsConsistent (hΘ : IsCompletion Θ) (Φ : FillerSet E O) : Prop :=
  ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (x : (relCyl O S).cx.model.val.Cell (n + 2)), Φ.val X S = some x → IsFiller hΘ Φ X S x

/-- **The canonical conjugate of an output**, part (a) (blueprint `lem:filler-faces`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a
filler set on `E` for `O`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking of `T` and
`(β, θ, μ)` the datum of `J_S`. Suppose that, for every `i ≤ n`, the datum `δ_{J_S}` is compatible
relative to `Φ` at each of the cells `s_i(φ_X)` and `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its
faces (the hypothesis `hc`, clause (i) of `def:filler-relative`). Then for every `i ≤ n`

  `s_i(ξ_S(φ_X)) = θ(s_i(φ_X))`  and  `t_i(ξ_S(φ_X)) = θ(t_i(φ_X))`.

With `i = n` this says that `ξ_S(φ_X)` and `θ(φ_X)` are parallel (`rem:filler-faces`). -/
theorem cellFace_canonicalConj_output (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {T : Table}
    {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (hc : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) →
        IsCompatibleAtFaces hΘ Φ (relCyl O S).pairDatum (cellFace _ hi ε (E.output X)))
    {i : Nat} (hi : i < n + 1) (ε : Globe.Face) :
    cellFace _ hi ε (canonicalConj hΘ Φ S (E.output X))
      = (relCyl O S).datum.top.app _ (cellFace _ hi ε (E.output X)) := by
  -- `cor:conjugate-parallel` for the underlying globular set of `D^T`, its sub-presheaf of
  -- cells in `⟨⟨S⟩⟩`, the maps of globular sets underlying `β` and `θ`, and the extended family of
  -- canonical cells.
  -- Step 1: `β` and `θ` agree on `⟨⟨S⟩⟩` (`lem:marking-cylinder-datum` (a)).
  have hagree : ∀ (k : Nat) (v : (globCells (tableRep E.ext T).val).obj k),
      (globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
        (tableSubmodelPair E.ext T S.cells).sub)).mem k v →
      (PresheafHom.restrictAlong E.ext.incl (relCyl O S).datum.bot).app k v
        = (PresheafHom.restrictAlong E.ext.incl (relCyl O S).datum.top).app k v :=
    fun _ _ hv => (relCyl O S).datum.agree_tableSubmodel hv
  -- Step 2: the extended family is compatible at every proper face of `φ_X` outside `⟨⟨S⟩⟩`:
  -- by `hc` the canonical cell there is defined and compatible, which is compatibility of the
  -- extended family.
  have hcomp : ∀ (k : Nat) (hk : k < n + 1) (ε' : Globe.Face)
      (hv : ¬ (globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
        (tableSubmodelPair E.ext T S.cells).sub)).mem k
          (gsFace (globCells (tableRep E.ext T).val) hk ε' (E.output X))),
      Model.IsCompatibleAt O (globCells (tableRep E.ext T).val)
        (globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
          (tableSubmodelPair E.ext T S.cells).sub))
        (PresheafHom.restrictAlong E.ext.incl (relCyl O S).datum.bot).app
        (PresheafHom.restrictAlong E.ext.incl (relCyl O S).datum.top).app
        (fun _ v _ => (value hΘ Φ (relCyl O S).pairDatum v).getD
          (O.identity _ ((relCyl O S).pairDatum.bot.app _ v))) _ hv :=
    fun k hk ε' hv => Exists.elim ((hc k hk ε' hv).1 hv) (fun _ hw => hw.2)
  -- Step 3: `cor:conjugate-parallel`.
  exact cellFace_conjugate hagree (E.output X) hcomp hi ε

/-- **The canonical conjugate of an output**, part (b) (blueprint `lem:filler-faces`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a
filler set on `E` for `O`, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking of `T` and
`(β, θ, μ)` the datum of `J_S`. Suppose that, for every `i ≤ n`, the cells `s_i(φ_X)` and
`t_i(φ_X)` lie in `⟨⟨S⟩⟩`. Then `ξ_S(φ_X) = β(φ_X)`. -/
theorem canonicalConj_output_of_faces (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {T : Table}
    {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (h : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X))) :
    canonicalConj hΘ Φ S (E.output X) = (relCyl O S).datum.bot.app _ (E.output X) := by
  -- Induction on `j ≤ n + 1`: the partial conjugate of `β(φ_X)` along `φ_X` below `j` is `β(φ_X)`.
  -- Step `j` forms a factor over `t_j(φ_X)` and one over `s_j(φ_X)` only when these lie outside
  -- `⟨⟨S⟩⟩`; by `h` both lie in it, so both factors are left out.
  have hall : ∀ (j : Nat) (hj : j ≤ n + 1),
      conjugateUpTo O (globCells (tableRep E.ext T).val)
        (globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
          (tableSubmodelPair E.ext T S.cells).sub)) (relCyl O S).cx.model (Nat.le_refl (n + 1))
        (E.output X) ((relCyl O S).datum.bot.app _ (E.output X))
        (fun _ _ v _ => (value hΘ Φ (relCyl O S).pairDatum v).getD
          (O.identity _ ((relCyl O S).pairDatum.bot.app _ v))) j hj
        = (relCyl O S).datum.bot.app _ (E.output X) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hjn : j < n + 1 := Nat.lt_of_succ_le hj
      refine Eq.trans (conjugateUpTo_succ _ _ _ _ _ _ _ _ j hj) ?_
      refine Eq.trans (conjRight_of_mem _ _ _ (h j hjn Globe.Face.sigma) _ _) ?_
      refine Eq.trans (conjLeft_of_mem _ _ _ (h j hjn Globe.Face.tau) _ _) ?_
      exact ih (Nat.le_of_succ_le hj)
  exact hall (n + 1) (Nat.le_refl (n + 1))

end HomotopyHypothesis.Globular.FillerSet
