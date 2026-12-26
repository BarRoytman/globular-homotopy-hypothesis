import HomotopyHypothesis.VerticalTable.MiddleCells

/-!
# The middle cells are over the formal coherences

This file proves part (b) of `lem:vertical-datum` (blueprint `sec:verticaltable-vertical`):
every middle cell `γ_v` of the vertical datum is over the formal coherences
(`isOverFormal_midCell`). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, and
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`.
Composites, reversals and identity cells are those of the operations `O^υ`, and chosen fillers are
taken for `χ` and `ι`. Let `S` be a marking of a table `T`, `d = ℓ(S)` and `U_S` the vertical
table.

As in the blueprint, part (b) of `lem:vertical-datum` is proved first and without part (a), by a
strong induction of its own on the dimension of the mark. At a mark of dimension `k > d` the proof
follows the case distinction "parallel or not" of the pair whose chosen filler is `γ_v`: on a
parallel pair over the formal coherences the chosen filler is over the formal coherences
(`lem:chosen-filler` (b)), and on a pair that is not parallel it is an identity cell, which is over
the formal coherences by `lem:formal-closure` (b). Steps of the blueprint proof are lemmas of their
own: `isOverFormal_returnPath` for the return path, `isOverFormal_conjugateUpTo` for the partial
conjugates, and `isOverFormal_bottom_tableGen`, `isOverFormal_map_whiskerL` and `isOverFormal_dite`
for the images under `β_U` of cells of `[T]`, the images of composites under a morphism, and cells
defined by a case split.

## Background

The middle cells `γ_v` are `midCell hΘ hA χ ι S v hv` (`MiddleCells.lean`,
`def:vertical-middle-cells`), with the formulas `midCell_lowest` and `midCell_higher`. A cell `z`
of a model of `E` is over the formal coherences (`AraCoherator.IsOverFormal ι ⟨k, z⟩`,
`AraCoherator/Generators.lean`, `def:formal-coherences-of-extension`) if every generator of `E`
occurring in `z` is the image under `ι` of a generator of `𝒜`. The bottom `β_U` is `bottom E.ext S`,
the top `θ_U` is `top hΘ hA χ ι S`, the return path `Ĝ_u` is `returnPath O S u`, and the partial
conjugates `x^{h,w}_{<j}` are `conjugateUpTo` (`def:conjugate-along`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

variable {Θ : GlobularExtension}

/-- A step of the blueprint proof of `lem:vertical-datum` (b): for every cell `c` of `[T]`, the cell
`β_U(c)` of `D^{U_S}_E` is over the formal coherences, since it is a generating cell
(`lem:vertical-bottom-generating`, `lem:formal-closure` (b)). -/
theorem isOverFormal_bottom_tableGen (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {a : Nat}
    (c : T.Cells a) :
    AraCoherator.IsOverFormal ι ⟨a, (bottom E.ext S).app _ ((tableGen E.ext T).app a c)⟩ := by
  rw [bottom_tableGen]
  exact VerticalTable.isOverFormal_tableGen hΘ ι S.verticalTable _

/-- A step of the blueprint proof of `lem:vertical-datum` (b). Let `g : D^T_E → D^U_E` be a morphism
of models between representables, `j < b`, `m` a `(j + 1)`-cell and `x` a `b`-cell of `D^T_E`. If
`g(m)` and `g(x)` are over the formal coherences, so is `g(m ∗_j x)`. If `m` and `x` are composable,
`g(m ∗_j x) = g(m) ∗_j g(x)` (`lem:ops-composites-natural` (1)) and `lem:formal-closure` (b)
applies; otherwise `m ∗_j x = x` (`rem:ops-composites-encoding`). -/
theorem isOverFormal_map_whiskerL (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T U : Table}
    (g : (modelCat E.ext).Hom (tableRep E.ext T) (tableRep E.ext U)) {j b : Nat} (h : j < b)
    (m : (tableRep E.ext T).val.Cell (j + 1)) (x : (tableRep E.ext T).val.Cell b)
    (hm : AraCoherator.IsOverFormal ι ⟨j + 1, g.app _ m⟩) (hx : AraCoherator.IsOverFormal ι ⟨b, g.app _ x⟩) :
    AraCoherator.IsOverFormal ι ⟨b, g.app _ ((AraCoherator.extensionOps χ ι).whiskerL _ h m x)⟩ := by
  cases Classical.em (cellFace (tableRep E.ext T).val (Nat.lt_succ_self j) Globe.Face.sigma m
      = cellFace (tableRep E.ext T).val h Globe.Face.tau x) with
  | inl hc =>
    rw [(AraCoherator.extensionOps χ ι).whiskerL_map g h m x hc]
    exact (VerticalTable.isOverFormal_tableRep_ops hΘ χ ι U).1 h _ _ hm hx
  | inr hc =>
    exact Eq.subst (motive := fun z => AraCoherator.IsOverFormal ι ⟨b, g.app _ z⟩) (dite_eq_right hc).symm hx

/-- A cell defined by a case split on a proposition is over the formal coherences when both of its
cases are. The return path, the steps of the conjugates and the chosen filler are such case splits.
-/
theorem isOverFormal_dite {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    {Y : Mod E.ext} {a : Nat} (P : Prop) (d : Decidable P) (t : P → Y.val.Cell a) (f : ¬ P → Y.val.Cell a)
    (ht : ∀ h, AraCoherator.IsOverFormal ι ⟨a, t h⟩) (hf : ∀ h, AraCoherator.IsOverFormal ι ⟨a, f h⟩) :
    AraCoherator.IsOverFormal ι ⟨a, @dite _ P d t f⟩ := by
  cases d with
  | isTrue h => exact ht h
  | isFalse h => exact hf h

/-- **The return path is over the formal coherences** (a step of the blueprint proof of
`lem:vertical-datum` (b), case `k = d`). Let `Θ` be a globular completion, `𝒜` a presented extension
over `Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, and `S` a marking of a
table `T` with `d = ℓ(S)`. For every `d`-cell `u` of `[T]`, in particular every lowest mark of `S`, the
return path `Ĝ_u`, a `(d + 1)`-cell of `D^{U_S}_E`, is over the formal coherences. -/
theorem isOverFormal_returnPath (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking)
    (u : T.Cells S.leastDim) :
    AraCoherator.IsOverFormal ι ⟨S.leastDim + 1, returnPath (AraCoherator.extensionOps χ ι) S u⟩ := by
  have hops := VerticalTable.isOverFormal_tableRep_ops hΘ χ ι S.verticalTable
  -- For a lowest main disk, `Ĝ_u = 1_{β_U(u)}`; in a chain, `Ĝ_u = (β_U(Π_l))⁻¹ ∗_d Λ̂_i`.
  refine isOverFormal_dite ι _ _ _ _ (fun h => ?_) (fun _ => hops.2.2.2 _ (isOverFormal_bottom_tableGen hΘ ι S u))
  -- Step 1: the return paths `Λ̂_i` along the chain, by induction on `i`; each factor is the
  -- reversal of an inserted disk, or of an identity cell past the end of the chain.
  have hret : ∀ i : Nat, AraCoherator.IsOverFormal ι
      ⟨S.leastDim + 1, chainReturn (AraCoherator.extensionOps χ ι) S h i⟩ := by
    intro i
    induction i with
    | zero => exact hops.2.2.2 _ (isOverFormal_bottom_tableGen hΘ ι S _)
    | succ i ih =>
      exact hops.1 _ _ _ ih (hops.2.2.1 _ (isOverFormal_dite ι _ _ _ _
        (fun _ => VerticalTable.isOverFormal_tableGen hΘ ι S.verticalTable _)
        (fun _ => hops.2.2.2 _ (isOverFormal_bottom_tableGen hΘ ι S _))))
  -- Step 2: the images under `β_U` of the chain paths, by induction on the length
  -- (`lem:ops-composites-natural` (1), through `isOverFormal_map_whiskerL`).
  have hchain : ∀ k i : Nat, AraCoherator.IsOverFormal ι
      ⟨S.leastDim + 1, (bottom E.ext S).app _ (chainPath (AraCoherator.extensionOps χ ι) h k i)⟩ := by
    intro k
    induction k with
    | zero => exact fun i => isOverFormal_bottom_tableGen hΘ ι S _
    | succ k ih =>
      exact fun i => isOverFormal_map_whiskerL hΘ χ ι (bottom E.ext S) (Nat.lt_succ_self _) _ _
        (isOverFormal_bottom_tableGen hΘ ι S _) (ih (i + 1))
  -- Step 3: the image under `β_U` of the extended chain path `Π_l`; for `l = 0` it is
  -- `β_U(1_{c_0}) = 1_{β_U(c_0)}` (`lem:ops-identity-faces` (2)).
  have hpath : ∀ l : Nat, AraCoherator.IsOverFormal ι
      ⟨S.leastDim + 1, (bottom E.ext S).app _ (extendedChainPath (AraCoherator.extensionOps χ ι) h l)⟩ := by
    intro l
    cases l with
    | zero =>
      exact Eq.subst (motive := fun z => AraCoherator.IsOverFormal ι ⟨_, z⟩) ((AraCoherator.extensionOps
        χ ι).identity_map (bottom E.ext S) _).symm (hops.2.2.2 _ (isOverFormal_bottom_tableGen hΘ ι S _))
    | succ l => exact hchain l 0
  exact hops.1 _ _ _ (hops.2.2.1 _ (hpath _)) (hret _)

/-- **Partial conjugates over the formal coherences** (a step of the blueprint proof of
`lem:vertical-datum` (b), case `k > d`). Let `Θ` be a globular completion, `𝒜` a presented extension
over `Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, `W` a presheaf on the
globe category, `A` a sub-presheaf of `W`, `U` a table, `n ≤ b`, `w` an `n`-cell of `W`, `x` a
`b`-cell of `D^U_E` over the formal coherences, and `h` a family sending each `k`-cell `v` of `W`
outside `A`, for `k < n`, to a `(k + 1)`-cell `h(v)` of `D^U_E` over the formal coherences. Then for
every `j ≤ n` the partial conjugate `x^{h,w}_{<j}` of `x` along `w` by `h`, formed with `O^υ`, is
over the formal coherences. The proof is an induction on `j`, by `lem:formal-closure` (b). -/
theorem isOverFormal_conjugateUpTo (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (W : Presheaf Globe.category)
    (A : SubPresheaf W) (U : Table) {n b : Nat} (hnb : n ≤ b) (w : W.obj n) (x : (tableRep E.ext U).val.Cell b)
    (h : Model.MiddleCellsBelow W A (tableRep E.ext U) n)
    (hx : AraCoherator.IsOverFormal ι ⟨b, x⟩)
    (hh : ∀ (k : Nat) (hk : k < n) (v : W.obj k) (hv : ¬ A.mem k v),
      AraCoherator.IsOverFormal ι ⟨k + 1, h k hk v hv⟩) (j : Nat) (hj : j ≤ n) :
    AraCoherator.IsOverFormal ι
      ⟨b, conjugateUpTo (AraCoherator.extensionOps χ ι) W A (tableRep E.ext U) hnb w x h j hj⟩ := by
  have hops := VerticalTable.isOverFormal_tableRep_ops hΘ χ ι U
  revert hj
  induction j with
  | zero => exact fun _ => hx
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    -- Step `j` applies the left factor over `t_j(w)`, then the right factor over `s_j(w)`; each
    -- leaves its argument unchanged when its face lies in `A`.
    exact isOverFormal_dite ι _ _ _ _
      (fun _ => isOverFormal_dite ι _ _ _ _ (fun _ => hprev) (fun hu => hops.1 _ _ _ (hh _ _ _ hu) hprev))
      (fun hv => hops.2.1 _ _ _
        (isOverFormal_dite ι _ _ _ _ (fun _ => hprev) (fun hu => hops.1 _ _ _ (hh _ _ _ hu) hprev))
        (hops.2.2.1 _ (hh _ _ _ hv)))

/-- **The vertical datum is a cylinder datum**, formality (blueprint `lem:vertical-datum`
(b)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, and `S` a
marking of a table `T` with `d = ℓ(S)`. For every mark `v` of `S`, the middle cell `γ_v` is over the
formal coherences. The proof is a strong induction on the dimension `k` of `v`, and does not use
part (a). -/
theorem isOverFormal_midCell (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) {T : Table} (S : T.Marking) {k : Nat}
    (v : T.Cells k) (hv : S.IsMark v) :
    AraCoherator.IsOverFormal ι ⟨k + 1, midCell hΘ hA χ ι S v hv⟩ := by
  have hops := VerticalTable.isOverFormal_tableRep_ops hΘ χ ι S.verticalTable
  revert v hv
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv
    cases Classical.em (k = S.leastDim) with
    | inl h =>
      -- Case `k = d`: `γ_u = û ∗_d (Ĝ_u)⁻¹`, with `û` a generating cell.
      subst h
      rw [midCell_lowest]
      exact hops.1 _ _ _ (VerticalTable.isOverFormal_tableGen hΘ ι S.verticalTable _)
        (hops.2.2.1 _ (isOverFormal_returnPath hΘ χ ι S v))
    | inr h =>
      rw [midCell_higher hΘ hA χ ι S v hv (Nat.lt_of_le_of_ne (S.leastDim_le_of_isMark hv) (fun he => h he.symm))]
      -- Case `k > d`. First, the conjugate `(β_U(v))^γ` is over the formal coherences, by the
      -- induction hypothesis.
      have hc := isOverFormal_conjugateUpTo hΘ χ ι T.cellSet S.cells S.verticalTable (Nat.le_refl k) v
        ((bottom E.ext S).app _ ((tableGen E.ext T).app k v)) (fun _ _ v' hv' => midCell hΘ hA χ ι S v' hv')
        (isOverFormal_bottom_tableGen hΘ ι S v) (fun k' hk' v' hv' => ih k' hk' v' hv') k (Nat.le_refl k)
      -- The top `θ_U(v)` is over the formal coherences (`lem:vertical-top-cells` (b)).
      have ht : AraCoherator.IsOverFormal ι
          ⟨k, (top hΘ hA χ ι S).app _ ((tableGen E.ext T).app k v)⟩ := by
        rw [top_tableGen]
        exact isOverFormal_topCell hΘ hA χ ι S k v
      -- Then the chosen filler: on a parallel pair over the formal coherences it is over the
      -- formal coherences (`lem:chosen-filler` (b)); on a pair that is not parallel it is the
      -- identity cell of the conjugate (`def:chosen-filler`, case (2)).
      by_cases hp : Parallel E.ext k
          (conjugate (AraCoherator.extensionOps χ ι) T.cellSet S.cells
            (tableRep E.ext S.verticalTable) v ((bottom E.ext S).app _ ((tableGen E.ext T).app k v))
            (fun _ _ v' hv' => midCell hΘ hA χ ι S v' hv'))
          ((top hΘ hA χ ι S).app _ ((tableGen E.ext T).app k v))
      · exact AraCoherator.isOverFormal_chosenFiller hΘ hA χ ι S.verticalTable _ _ hp hc ht
      · rw [AraCoherator.chosenFiller_of_not_parallel χ ι S.verticalTable _ _ hp]
        exact hops.2.2.2 _ hc

end VerticalTable

end HomotopyHypothesis.Globular
