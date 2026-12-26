import HomotopyHypothesis.VerticalTable.CancellationSources
import HomotopyHypothesis.AraCoherator.DoubleReversal

/-!
# Cancellation cells

Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ` and
`ι : 𝒜 → E` a morphism of presented extensions; its morphism of globular extensions `ι.map` is
written `υ` in the blueprint, and composites and reversals are those of the operations `O^υ`. This
file formalizes the second part of the first subsection of the blueprint section "Squares of cells"
(`sec:verticaltable-squares`): the cancellation cells `cancel(c, g) : (c ∗_n g) ∗_n g⁻¹ ⇒ c` and
`cancel(c, b, a) : (((c ∗_n b) ∗_n a) ∗_n a⁻¹) ∗_n b⁻¹ ⇒ c` (`def:cancellation-cells`,
`lem:cancellation-cells`), built from the cancellation sources of `CancellationSources.lean`. The
number written `j` in the blueprint is `n` here. The declarations used outside this file are
`cancellationCell`, `cancellationCellThree`, `cancellationCell_src_tgt` and
`cancellationCellThree_src_tgt` (in `Squares.lean`, `StraighteningHomotopy.lean` and
`StraighteningCompatible.lean`).

The proofs are those of the blueprint, with two differences of encoding.
* The cancellation cells are functions of every two, and of every three, `(n+1)`-cells; when a
  gluing equation fails the value is `1_c`, and no result concerns it
  (`rem:cancellation-cells-encoding`).
* The composites of `O^υ` are total functions (`rem:ops-composites-encoding`), so the statements
  of `lem:cancellation-cells` omit the assertion that the composites in the source are defined.

## Background

The cancellation sources `C_2`, `C_3` (`cancellationSource χ ι n`, `cancellationSourceThree χ ι n`)
and the main disks `D_0` of `D^{(n+1,n,n+1)}_E` and of `D^{(n+1,n,n+1,n,n+1)}_E` (`pairLeg0`,
`tripleDisk E.ext n 0`) are in `CancellationSources.lean`. For parallel `m`-cells `z`, `z'` of
`D^U_E` over the formal coherences, the chosen filler `fill_U(z, z')` (`chosenFiller χ ι U z z'`, in
`AraCoherator/ChosenFillers.lean`, `def:chosen-filler`) is an `(m+1)`-cell from `z` to `z'` when the
generators of `𝒜` have the dimension property (`lem:chosen-filler`), and the
pair morphism `⟨c, g⟩` (`pairMap`, `def:pair-morphism`) and the family morphism `⟨c, b, a⟩`
(`familyMap` through the chosen cocone, `def:family-morphism`) carry it into a model `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

open AraCoherator

variable {Θ : GlobularExtension}

/-- **The cancellation cell of two cells** (blueprint `def:cancellation-cells` (1)). Let `Θ`
be a globular extension, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of `𝒜`,
`E` a presented extension over `Θ` and `ι : 𝒜 → E` a morphism of presented extensions, with morphism
of globular extensions `υ`, `Y` a model of `E`, `n ≥ 0`, and `c`, `g` two `(n+1)`-cells of `Y` with
`s(c) = t(g)`. The cancellation cell is the `(n+2)`-cell `cancel(c, g) = ⟨c, g⟩(fill(C_2, D_0))` of
`Y`, the image of the chosen filler of `(C_2, D_0)` under the morphism of models named by `c` and
`g`. When `s(c) ≠ t(g)` the value is the identity cell `1_c`, and no result concerns it
(`rem:cancellation-cells-encoding`). -/
noncomputable def cancellationCell {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {n : Nat} (c g : Y.val.Cell (n + 1)) :
    Y.val.Cell (n + 2) :=
  @dite _ (Y.val.src c = Y.val.tgt g) (Classical.propDecidable _)
    (fun h => (pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).app _
      (chosenFiller χ ι _ (cancellationSource χ ι n)
        (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))))
    (fun _ => (extensionOps χ ι).identity Y c)

/-- **The cancellation cell of three cells** (blueprint `def:cancellation-cells` (2)). Let
`Θ` be a globular extension, `𝒜` a presented extension over `Θ`, `χ` an admissible contraction of
`𝒜`, `E` a presented extension over `Θ` and `ι : 𝒜 → E` a morphism of presented extensions, with
morphism of globular extensions `υ`, `Y` a model of `E`, `n ≥ 0`, and `c`, `b`, `a` three
`(n+1)`-cells of `Y` with `s(c) = t(b)` and `s(b) = t(a)`. The cancellation cell is the `(n+2)`-cell
`cancel(c, b, a) = ⟨c, b, a⟩(fill(C_3, D_0))` of `Y`, the image of the chosen filler of `(C_3, D_0)`
under the morphism of models named by the family `(c, b, a)` through the chosen cocone. When one of
the two equations fails the value is `1_c`, and no result concerns it
(`rem:cancellation-cells-encoding`). -/
noncomputable def cancellationCellThree {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {n : Nat} (c b a : Y.val.Cell (n + 1)) :
    Y.val.Cell (n + 2) :=
  @dite _ (Y.val.src c = Y.val.tgt b ∧ Y.val.src b = Y.val.tgt a) (Classical.propDecidable _)
    (fun h => (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
        (isFamily_tripleCells Y c b a h.left h.right)).app _
      (chosenFiller χ ι _ (cancellationSourceThree χ ι n) (tripleDisk E.ext n 0)))
    (fun _ => (extensionOps χ ι).identity Y c)

/-- **Cancellation cells cancel**, the case of two cells (blueprint `lem:cancellation-cells`
(a)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ` and
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, `Y` a
model of `E`, `n ≥ 0`, and `c`, `g` two `(n+1)`-cells of `Y` with `s(c) = t(g)`. Then, for the
operations `O^υ`, `s(cancel(c, g)) = (c ∗_n g) ∗_n g⁻¹` and `t(cancel(c, g)) = c`. -/
theorem cancellationCell_src_tgt (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {n : Nat} (c g : Y.val.Cell (n + 1))
    (h : Y.val.src c = Y.val.tgt g) :
    Y.val.src (cancellationCell χ ι Y c g)
        = (extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
            ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n) c g) ((extensionOps χ ι).reversal Y g) ∧
      Y.val.tgt (cancellationCell χ ι Y c g) = c := by
  -- The chosen filler of `(C_2, D_0)` runs from `C_2` to `D_0` (`lem:cancellation-sources` (a)).
  have hp := parallel_cancellationSource hΘ χ ι n
  have hcomposable₁ : (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n))).val.src (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
      = (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n)
        (Nat.lt_succ_self n))).val.tgt (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)) :=
    pairLeg_glue E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)
  have hcomposable₂ := Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ hcomposable₁)
    ((extensionOps χ ι).reversal_tgt
      (tableRep E.ext (Table.pair (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)))
      (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))).symm
  have he : cancellationCell χ ι Y c g = (pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).app _
      (chosenFiller χ ι _ (cancellationSource χ ι n)
        (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))) := dite_eq_left h
  rw [he]
  refine ⟨?_, ?_⟩
  -- Source: the chosen filler starts at `C_2`, and `⟨c, g⟩` carries its composites and reversal
  -- to those of `c = ⟨c, g⟩(D_0)` and `g = ⟨c, g⟩(D_1)` (`lem:ops-composites-natural`).
  · refine Eq.trans ((pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).naturality _ _).symm ?_
    have hsrc := chosenFiller_src hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2
    refine Eq.trans (congrArg ((pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).app _) hsrc) ?_
    show (pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).app _
      ((extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n)
        ((extensionOps χ ι).whiskerL _ (Nat.lt_succ_self n)
          (pairLeg0 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
          (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)))
        ((extensionOps χ ι).reversal _
          (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)))) = _
    rw [(extensionOps χ ι).whiskerL_map _ _ _ _ hcomposable₂, (extensionOps χ ι).whiskerL_map _ _ _ _ hcomposable₁]
    have hr := (extensionOps χ ι).reversal_map (pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h)
      (pairLeg1 E.ext (n + 1) n (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n))
    have h0 := pairMap_leg0 Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h
    have h1 := pairMap_leg1 Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h
    exact congr (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n))
        (congr (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)) h0) h1))
      (Eq.trans hr (congrArg ((extensionOps χ ι).reversal Y) h1))
  -- Target: the chosen filler ends at `D_0`, which `⟨c, g⟩` sends to `c`.
  · refine Eq.trans ((pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).naturality _ _).symm ?_
    have htgt := chosenFiller_tgt hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2
    refine Eq.trans (congrArg ((pairMap Y (Nat.lt_succ_self n) (Nat.lt_succ_self n) c g h).app _) htgt) ?_
    exact pairMap_leg0 _ _ _ _ _ _

/-- **Cancellation cells cancel**, the case of three cells (blueprint
`lem:cancellation-cells` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ`
whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ` and `ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular
extensions `υ`, `Y` a model of `E`, `n ≥ 0`, and `c`, `b`, `a` three `(n+1)`-cells of `Y` with
`s(c) = t(b)` and `s(b) = t(a)`. Then, for the operations `O^υ`,
`s(cancel(c, b, a)) = (((c ∗_n b) ∗_n a) ∗_n a⁻¹) ∗_n b⁻¹`, whose last composite is a right
composite, and `t(cancel(c, b, a)) = c`. -/
theorem cancellationCellThree_src_tgt (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (Y : Mod E.ext) {n : Nat} (c b a : Y.val.Cell (n + 1))
    (h₁ : Y.val.src c = Y.val.tgt b) (h₂ : Y.val.src b = Y.val.tgt a) :
    Y.val.src (cancellationCellThree χ ι Y c b a)
        = (extensionOps χ ι).whiskerR Y (Nat.lt_succ_self n)
            ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
              ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)
                ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n) c b) a)
              ((extensionOps χ ι).reversal Y a))
            ((extensionOps χ ι).reversal Y b) ∧
      Y.val.tgt (cancellationCellThree χ ι Y c b a) = c := by
  have hs := tripleDisk_glue E.ext n
  have composableB := Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ hs.left) hs.right
  have composableC := Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ composableB)
    ((extensionOps χ ι).reversal_tgt (tableRep E.ext (Table.triple n)) (tripleDisk E.ext n 2)).symm
  have composableR := Eq.trans (Eq.trans ((extensionOps χ ι).whiskerL_src_base _ _ _ composableC)
      ((extensionOps χ ι).reversal_src (tableRep E.ext (Table.triple n)) (tripleDisk E.ext n 2)))
    (Eq.trans hs.right.symm
      ((extensionOps χ ι).reversal_tgt (tableRep E.ext (Table.triple n)) (tripleDisk E.ext n 1)).symm)
  have hp := parallel_cancellationSourceThree hΘ χ ι n
  have he : cancellationCellThree χ ι Y c b a
      = (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
          (isFamily_tripleCells Y c b a h₁ h₂)).app _
        (chosenFiller χ ι _ (cancellationSourceThree χ ι n) (tripleDisk E.ext n 0)) :=
    dite_eq_left ⟨h₁, h₂⟩
  rw [he]
  -- The values of `⟨c, b, a⟩` at the main disks (`thm:table-representable-families` (b)).
  have l0 : (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
      (isFamily_tripleCells Y c b a h₁ h₂)).app _ (tripleDisk E.ext n 0) = c :=
    familyMap_leg _ Y _ _ 0
  have l1 : (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
      (isFamily_tripleCells Y c b a h₁ h₂)).app _ (tripleDisk E.ext n 1) = b :=
    familyMap_leg _ Y _ _ 1
  have l2 : (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
      (isFamily_tripleCells Y c b a h₁ h₂)).app _ (tripleDisk E.ext n 2) = a :=
    familyMap_leg _ Y _ _ 2
  have hr1 := (extensionOps χ ι).reversal_map (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y
    (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)) (tripleDisk E.ext n 1)
  have hr2 := (extensionOps χ ι).reversal_map (familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y
    (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)) (tripleDisk E.ext n 2)
  refine ⟨?_, ?_⟩
  -- Source: the chosen filler starts at `C_3`; `⟨c, b, a⟩` carries the right composite, then the
  -- other composites, and the reversals (`lem:ops-composites-natural` (2), (1) and (3)).
  · refine Eq.trans ((familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
      (isFamily_tripleCells Y c b a h₁ h₂)).naturality _ _).symm ?_
    refine Eq.trans (congrArg ((familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y
      (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)).app _)
      (chosenFiller_src hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2)) ?_
    refine Eq.trans ((extensionOps χ ι).whiskerR_map (familyMap (chosenCocone_isColimit E.ext (Table.triple n))
      Y (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)) _ _ _ composableR) ?_
    refine congr (congrArg ((extensionOps χ ι).whiskerR Y (Nat.lt_succ_self n)) ?_)
      (Eq.trans hr1 (congrArg ((extensionOps χ ι).reversal Y) l1))
    refine Eq.trans ((extensionOps χ ι).whiskerL_map (familyMap (chosenCocone_isColimit E.ext (Table.triple n))
      Y (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)) _ _ _ composableC) ?_
    refine congr (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)) ?_)
      (Eq.trans hr2 (congrArg ((extensionOps χ ι).reversal Y) l2))
    refine Eq.trans ((extensionOps χ ι).whiskerL_map (familyMap (chosenCocone_isColimit E.ext (Table.triple n))
      Y (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)) _ _ _ composableB) ?_
    refine congr (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)) ?_) l2
    refine Eq.trans ((extensionOps χ ι).whiskerL_map (familyMap (chosenCocone_isColimit E.ext (Table.triple n))
      Y (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)) _ _ _ hs.left) ?_
    exact congr (congrArg ((extensionOps χ ι).whiskerL Y (Nat.lt_succ_self n)) l0) l1
  -- Target: the chosen filler ends at `D_0`, which `⟨c, b, a⟩` sends to `c`.
  · refine Eq.trans ((familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y (tripleCells Y c b a)
      (isFamily_tripleCells Y c b a h₁ h₂)).naturality _ _).symm ?_
    refine Eq.trans (congrArg ((familyMap (chosenCocone_isColimit E.ext (Table.triple n)) Y
      (tripleCells Y c b a) (isFamily_tripleCells Y c b a h₁ h₂)).app _)
      (chosenFiller_tgt hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2)) ?_
    exact l0

end VerticalTable

end HomotopyHypothesis.Globular
