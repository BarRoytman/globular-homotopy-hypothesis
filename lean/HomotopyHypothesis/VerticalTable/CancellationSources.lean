import HomotopyHypothesis.VerticalTable.FormalCells
import HomotopyHypothesis.AraCoherator.Images
import HomotopyHypothesis.Globular.TableLabels

/-!
# Cancellation sources

Let `Θ` be a globular extension, `𝒜` a presented extension over `Θ`, `χ` an admissible
contraction of `𝒜`, `E` a presented extension over `Θ` and `ι : 𝒜 → E` a morphism of presented
extensions; its morphism of globular extensions `ι.map` is written `υ` in the blueprint, and
composites and reversals are those of the operations `O^υ`. This file formalizes the first part of
the first subsection of the blueprint section "Squares of cells" (`sec:verticaltable-squares`): the
table `(n+1, n, n+1, n, n+1)` (`Table.triple`, with the family `tripleCells` over it and the main
disks `tripleDisk` of its representable) and the cancellation sources `C_2` and `C_3`
(`def:cancellation-sources`: `cancellationSource`, `cancellationSourceThree`), which are parallel to
the first main disk `D_0` and over the formal coherences (`lem:cancellation-sources`:
`parallel_cancellationSource`, `parallel_cancellationSourceThree`; these need `Θ` to be a globular
completion). Each part of
`lem:cancellation-sources` is one theorem whose conclusion is the conjunction of the parallelism and
of the two statements "over the formal coherences". The number written `j` in the blueprint is `n`
here. The cancellation cells are in `Cancellation.lean`.

## Background

For a table `U`, `tableRep E.ext U` is the representable `D^U_E` and `tableDisk E.ext U i` its main
disk at the position `i` (`PresentedComplexes/Representables.lean`, `def:table-representable`). For
the binary table `T^{p,q}_j = (p, j, q)` (`Table.pair`, in `Coherator/PairSum.lean`,
`def:pair-table`) the main disks `D_0`, `D_1` are written `pairLeg0`, `pairLeg1` (`def:pair-sum`).
Two `(n+1)`-cells are parallel (`Parallel`, `def:parallel-pair`) if they have the same source and
the same target. A cell `x`, given with its dimension as `⟨k, x⟩`, is over the formal coherences
(`IsOverFormal ι`, in `AraCoherator/Generators.lean`, `def:formal-coherences-of-extension`) if the
generator of every generated cell that is a subterm of `x` is the image under `ι` of a generator of
`𝒜`. In the operations `O^υ` (`extensionOps χ ι`, `def:extension-ops`), `whiskerL`, `reversal` and
`identity` give the composite `m ∗_n x`, the reversal `m⁻¹` and the identity cell `1_y`
(`def:ops-composites`); the composites take the proof `Nat.lt_succ_self n` of `n < n + 1` as an
argument. For a family `y` over a table `U` in a model `Y` (`Table.IsFamily`, `def:table-family`),
`familyMap` is the morphism of models `⟨y⟩ : D^U_E → Y` named by `y` through a colimit cocone
(`def:family-morphism`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

/-- **The triple table** (blueprint `def:triple-table` (1)): for `n ≥ 0`, the table
`(n+1, n, n+1, n, n+1)` of width `2` with these labels (`def:table-of-labels`). -/
def Table.triple (n : Nat) : Table :=
  Table.ofLabels 2 (fun _ => n + 1) (fun _ => n) (fun _ _ => Nat.lt_succ_self n)
    (fun _ _ => Nat.lt_succ_self n)

/-- Unfolding equation of `Table.triple`, for rewriting. -/
theorem Table.triple_def (n : Nat) :
    Table.triple n = Table.ofLabels 2 (fun _ => n + 1) (fun _ => n) (fun _ _ => Nat.lt_succ_self n)
      (fun _ _ => Nat.lt_succ_self n) := rfl

namespace VerticalTable

open AraCoherator

variable {E : GlobularExtension}

/-- **The triple of three cells** (blueprint `def:triple-table` (3)). For a model `Y` of a globular
extension and three `(n+1)`-cells `c`, `b`, `a` of `Y`, the tuple over the triple table
`(n+1, n, n+1, n, n+1)` with the entries `c`, `b` and `a` at the positions `0`, `1` and `2`. -/
def tripleCells (Y : Mod E) {n : Nat} (c b a : Y.val.Cell (n + 1)) :
    (i : Fin ((Table.triple n).width + 1)) → Y.val.Cell ((Table.triple n).label (Sum.inl i))
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => b
  | ⟨_ + 2, _⟩ => a

/-- If `s(c) = t(b)` and `s(b) = t(a)`, then `(c, b, a)` is a family over `(n+1, n, n+1, n, n+1)`:
these are its gluing equations at the two short vertices. -/
theorem isFamily_tripleCells (Y : Mod E) {n : Nat} (c b a : Y.val.Cell (n + 1))
    (h₁ : Y.val.src c = Y.val.tgt b) (h₂ : Y.val.src b = Y.val.tgt a) :
    (Table.triple n).IsFamily (globCells Y.val) (tripleCells Y c b a) := by
  intro j
  cases j with
  | mk j hj =>
    cases j with
    | zero => exact h₁
    | succ j =>
      cases j with
      | zero => exact h₂
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (Nat.not_lt_zero j)

variable {Θ : GlobularExtension}

/-- **The cancellation source of two cells** (blueprint `def:cancellation-sources` (1)). Let
`Θ` be a globular extension, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of
`𝒜`, `E` a presented extension over `Θ` and `ι : 𝒜 → E` a morphism of presented extensions, with
morphism of globular extensions `υ`, and let `n ≥ 0`. For the main disks `D_0`, `D_1` of the
representable `D^{(n+1,n,n+1)}_E` (the legs `pairLeg0`, `pairLeg1`), it is the `(n+1)`-cell
`C_2 = (D_0 ∗_n D_1) ∗_n D_1⁻¹` of `D^{(n+1,n,n+1)}_E`, for the operations `O^υ`. -/
noncomputable def cancellationSource {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (n : Nat) :
    (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))).val.Cell
      (n + 1) :=
  (extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n)
    ((extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n)
      (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
      (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)))
    ((extensionOps χ ι).reversal _
      (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)))

/-- **The main disks of the triple table** (blueprint `def:triple-table` (2)). For a globular
extension `E`, `n ≥ 0` and `i ≤ 2`, the main disk `D_i` of `D^{(n+1,n,n+1,n,n+1)}_E` at the position
`i`, read as an `(n+1)`-cell. -/
noncomputable def tripleDisk (E : GlobularExtension) (n : Nat) (i : Fin 3) :
    (tableRep E (Table.triple n)).val.Cell (n + 1) :=
  tableDisk E (Table.triple n) i

/-- The gluing equations `s(D_0) = t(D_1)` and `s(D_1) = t(D_2)` of the main disks of the
representable of `(n+1, n, n+1, n, n+1)` (`lem:cocone-glue`), used for the composites of `C_3`. -/
theorem tripleDisk_glue (E : GlobularExtension) (n : Nat) :
    (tableRep E (Table.triple n)).val.src (tripleDisk E n 0)
        = (tableRep E (Table.triple n)).val.tgt (tripleDisk E n 1) ∧
      (tableRep E (Table.triple n)).val.src (tripleDisk E n 1)
        = (tableRep E (Table.triple n)).val.tgt (tripleDisk E n 2) :=
  ⟨cocone_glue E.incl (Table.triple n) (chosenCocone E (Table.triple n)) ⟨0, Nat.zero_lt_succ 1⟩,
    cocone_glue E.incl (Table.triple n) (chosenCocone E (Table.triple n)) ⟨1, Nat.lt_succ_self 1⟩⟩

/-- **The cancellation source of three cells** (blueprint `def:cancellation-sources` (2)).
Let `Θ` be a globular extension, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction
of `𝒜`, `E` a presented extension over `Θ` and `ι : 𝒜 → E` a morphism of presented extensions, with
morphism of globular extensions `υ`, and let `n ≥ 0`. For the main disks `D_0`, `D_1`, `D_2` of
`D^{(n+1,n,n+1,n,n+1)}_E`, it is the `(n+1)`-cell
`C_3 = (((D_0 ∗_n D_1) ∗_n D_2) ∗_n D_2⁻¹) ∗_n D_1⁻¹` of that representable, for the operations
`O^υ`, where the last composite is a right composite (`whiskerR`). -/
noncomputable def cancellationSourceThree {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (n : Nat) :
    (tableRep E.ext (Table.triple n)).val.Cell (n + 1) :=
  (extensionOps χ ι).whiskerR _ (Nat.lt_succ_self n)
    ((extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n)
      ((extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n)
        ((extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n) (tripleDisk E.ext n 0) (tripleDisk E.ext n 1))
        (tripleDisk E.ext n 2))
      ((extensionOps χ ι).reversal _ (tripleDisk E.ext n 2)))
    ((extensionOps χ ι).reversal _ (tripleDisk E.ext n 1))

/-- **The cancellation source of two cells is parallel to the first disk** (blueprint
`lem:cancellation-sources` (a)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ` and `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, and let `n ≥ 0`. In
`D^{(n+1,n,n+1)}_E`, the `(n+1)`-cells `C_2` and `D_0` are parallel, and both are over the formal
coherences. -/
theorem parallel_cancellationSource (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (n : Nat) :
    Parallel E.ext (n + 1) (cancellationSource χ ι n)
        (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)) ∧
      IsOverFormal ι ⟨n + 1, cancellationSource χ ι n⟩ ∧
      IsOverFormal ι (Y := tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n))) ⟨n + 1, pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n)
          (Nat.lt_succ_self n)⟩ := by
  -- First, `s(D_0) = t(D_1)` (`lem:pair-sum-glue`), and `s(D_0 ∗_n D_1) = s(D_1) = t(D_1⁻¹)`
  -- (`lem:ops-composites-faces` (1), `lem:ops-reversal-faces` (1)): the composites of `C_2` exist.
  have hcomposable₁ : (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n))).val.src (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
      = (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n))).val.tgt (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)) :=
    pairLeg_glue E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)
  have hcomposable₂ := Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ hcomposable₁)
    ((extensionOps χ ι).reversal_tgt
      (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)))
      (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))).symm
  -- The main disks are generating cells (`lem:table-cell-leg`), hence over the formal coherences.
  have hD₀ : IsOverFormal ι (Y := tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
      (Nat.lt_succ_self n))) ⟨n + 1, pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n)⟩ :=
    Eq.subst (motive := fun t => IsOverFormal ι ⟨n + 1, t⟩)
      (tableGen_disk (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
        ⟨0, Nat.zero_lt_succ 1⟩)
      (isOverFormal_tableGen hΘ ι _ _)
  have hD₁ : IsOverFormal ι (Y := tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
      (Nat.lt_succ_self n))) ⟨n + 1, pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n)⟩ :=
    Eq.subst (motive := fun t => IsOverFormal ι ⟨n + 1, t⟩)
      (tableGen_disk (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
        ⟨1, Nat.lt_succ_self 1⟩)
      (isOverFormal_tableGen hΘ ι _ _)
  have hops := isOverFormal_tableRep_ops hΘ χ ι
    (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
  -- Finally `s(C_2) = t(D_1) = s(D_0)`, `t(C_2) = t(D_0)`, and closure (`lem:formal-closure` (b)).
  refine ⟨⟨?_, ?_⟩, ?_, hD₀⟩
  · refine Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ hcomposable₂) ?_
    exact Eq.trans ((extensionOps χ ι).reversal_src _ _) hcomposable₁.symm
  · exact Eq.trans ((extensionOps χ ι).whiskerL_tgt_base _ _ _ hcomposable₂)
      ((extensionOps χ ι).whiskerL_tgt_base _ _ _ hcomposable₁)
  · exact hops.1 _ _ _ (hops.1 _ _ _ hD₀ hD₁) (hops.2.2.1 _ hD₁)

/-- **The cancellation source of three cells is parallel to the first disk** (blueprint
`lem:cancellation-sources` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ`, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ` and `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, and let `n ≥ 0`. In
`D^{(n+1,n,n+1,n,n+1)}_E`, the `(n+1)`-cells `C_3` and `D_0` are parallel, and both are over the
formal coherences. -/
theorem parallel_cancellationSourceThree (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (n : Nat) :
    Parallel E.ext (n + 1) (cancellationSourceThree χ ι n) (tripleDisk E.ext n 0) ∧
      IsOverFormal ι ⟨n + 1, cancellationSourceThree χ ι n⟩ ∧
      IsOverFormal ι (Y := tableRep E.ext (Table.triple n)) ⟨n + 1, tripleDisk E.ext n 0⟩ := by
  -- First, the composability of the composites of `C_3` (`composableB`, `composableC`, `composableR`), the targets
  -- of its first factors (`tA`, `tB`, `tC`), and the main disks over the formal coherences.
  have hs := tripleDisk_glue E.ext n
  have sA := (extensionOps χ ι).whiskerL_src_base _ _ _ hs.left
  have tA := (extensionOps χ ι).whiskerL_tgt_base _ _ _ hs.left
  have composableB := Eq.trans sA hs.right
  have sB := (extensionOps χ ι).whiskerL_src_base _ _ _ composableB
  have tB := (extensionOps χ ι).whiskerL_tgt_base _ _ _ composableB
  have composableC := Eq.trans sB ((extensionOps χ ι).reversal_tgt (tableRep E.ext (Table.triple n))
    (tripleDisk E.ext n 2)).symm
  have sC := Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ composableC)
    ((extensionOps χ ι).reversal_src (tableRep E.ext (Table.triple n)) (tripleDisk E.ext n 2))
  have tC := (extensionOps χ ι).whiskerL_tgt_base _ _ _ composableC
  have composableR := Eq.trans sC (Eq.trans hs.right.symm
    ((extensionOps χ ι).reversal_tgt (tableRep E.ext (Table.triple n)) (tripleDisk E.ext n 1)).symm)
  have hD : ∀ i : Fin 3, IsOverFormal ι (Y := tableRep E.ext (Table.triple n)) ⟨n + 1, tripleDisk E.ext n i⟩ :=
    fun i => Eq.subst (motive := fun t => IsOverFormal ι ⟨n + 1, t⟩)
      (tableGen_disk (Table.triple n) i) (isOverFormal_tableGen hΘ ι _ _)
  have hops := isOverFormal_tableRep_ops hΘ χ ι (Table.triple n)
  -- Finally `s(C_3) = t(D_1) = s(D_0)`, `t(C_3) = t(D_0)`, and closure (`lem:formal-closure` (b)).
  refine ⟨⟨?_, ?_⟩, ?_, hD 0⟩
  · refine Eq.trans ((extensionOps χ ι).whiskerR_src_base _ _ _ composableR) ?_
    exact Eq.trans ((extensionOps χ ι).reversal_src _ _) hs.left.symm
  · exact Eq.trans ((extensionOps χ ι).whiskerR_tgt_base _ _ _ composableR) (Eq.trans tC (Eq.trans tB tA))
  · exact hops.2.1 _ _ _ (hops.1 _ _ _ (hops.1 _ _ _ (hops.1 _ _ _ (hD 0) (hD 1)) (hD 2))
      (hops.2.2.1 _ (hD 2))) (hops.2.2.1 _ (hD 1))

end VerticalTable

end HomotopyHypothesis.Globular
