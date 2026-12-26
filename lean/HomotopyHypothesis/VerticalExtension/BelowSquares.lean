import HomotopyHypothesis.VerticalExtension.BelowOps
import HomotopyHypothesis.VerticalExtension.BelowOpsFormal

/-!
# Squares of cells below an ancestor

Let `Θ` be a globular completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `χ` an admissible contraction of
`𝓐`, `υ : 𝓐 → E` a morphism of presented extensions, `lv` a level function on `𝓜`, `A` an ancestry of `E`
over `𝓜` with bounded faces, and `Z` a complex over `E` with formal faces. This file proves, in section
`sec:verticalext-below`, that the cells of `Z` below a pair `(g, h)` are closed under fourth sides and cancellation
cells of squares (`lem:below-squares`, `VerticalExt.Ancestry.isBelow_fourthSide` and
`VerticalExt.Ancestry.isBelow_squareCancellationCell`).

The proofs follow the blueprint. A fourth side is a composite of the given cells and a reversal, so
`lem:below-images` (b)(1) (`Ancestry.isBelow_ops`, in `BelowOps.lean`) applies. A cancellation cell of a square is a
composite of a cancellation cell of two or three cells, the double reversal filler, the fourth side and a reversal;
the cancellation cells and the double reversal filler are images of chosen fillers over the formal coherences, and
`lem:below-images` (a) (`Ancestry.isBelow_app_of_gen`) applies to them, with its hypothesis obtained from the values
at the main disks (`Ancestry.isBelow_tableGen_of_disks`, in `BelowOps.lean`).

## Background

The blueprint's `υ` is the argument `ι : PresentedExt.Hom 𝓐 E` (`def:presented-hom`); `hΘ : IsCompletion Θ` says that
`Θ` is a globular completion (`def:completion`). A cell is below `(g, h)` (`A.IsBelow lv ι g h`, `def:below`, in
`Below.lean`) if every occurrence `W[f]` of it has `W` a formal coherence, or an ancestor of level less than `lv g`,
or the ancestor `g`, a generation less than `h` and `f` formal; the ancestry has bounded faces (`A.BoundedFaces lv ι`,
`def:bounds` (1), in `BelowAlong.lean`), and `Z` has formal faces (`VerticalExt.HasFormalFaces ι Z`,
`def:formal-morphism` (2), in `Below.lean`). For `(n+1)`-cells `c`, `a` and an optional `(n+1)`-cell `b`, `none` when
`b` is absent, `fourthSide Z.model c b a` is the fourth side `side(c, b, a)` and
`squareCancellationCell χ ι Z.model c b a` is the cancellation cell `cancel_□(c, b, a)` of the square (`def:square`,
in `VerticalTable/Squares.lean`), both formed with the operations `𝒪^υ` (`AraCoherator.extensionOps χ ι`,
`def:extension-ops`). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

variable {𝓜 E : PresentedExt Θ}

/-- **Fourth sides of squares below an ancestor** (blueprint `lem:below-squares` (a)). Let `Θ` be a globular
completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a
morphism of presented extensions (the argument `ι`), `lv` a level function on `𝓜`, `A` an ancestry of `E` over `𝓜`
with bounded faces (for `lv` and `υ`), `Z` a complex over `E` with formal faces, `g` a generator of `𝓜` and `h` a
natural number. Let `c` and `a` be `(n+1)`-cells of `Z` below `(g, h)`, and let `b` be absent (`none`) or an
`(n+1)`-cell of `Z` below `(g, h)`. Then the fourth side `side(c, b, a)`, formed with `𝒪^υ`, is below `(g, h)`. -/
theorem Ancestry.isBelow_fourthSide (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (hFaces :
        A.BoundedFaces lv ι)
    (Z : CellComplex E.ext) (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) {n : Nat} (c : Z.model.val.Cell (n + 1)) (b : Option (Z.model.val.Cell (n + 1)))
    (a : Z.model.val.Cell (n + 1)) (hc : A.IsBelow lv ι g h ⟨n + 1, c⟩)
    (hb : ∀ b' : Z.model.val.Cell (n + 1), b = some b' → A.IsBelow lv ι g h ⟨n + 1, b'⟩)
    (ha : A.IsBelow lv ι g h ⟨n + 1, a⟩) :
    A.IsBelow lv ι g h ⟨n + 1, (AraCoherator.extensionOps χ ι).fourthSide Z.model c b a⟩ := by
  have hops := Ancestry.isBelow_ops hΘ lv A χ ι hFaces Z hZ g h
  have hrev := hops.2.2.1 a ha
  cases b with
  | none => exact hops.1 _ _ _ hc hrev
  | some b' => exact hops.1 _ _ _ (hops.1 _ _ _ hc (hb b' rfl)) hrev

/-- **Cancellation cells of squares below an ancestor** (blueprint `lem:below-squares` (b)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `E` and `𝓜` presented
extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a morphism of presented extensions (the argument
`ι`), `lv` a level function on `𝓜`, `A` an ancestry of `E` over `𝓜` with bounded faces (for `lv` and `υ`), `Z` a complex
over `E` with formal faces, `g` a generator of `𝓜` and `h` a natural number. Let `c` and `a` be `(n+1)`-cells of `Z`
below `(g, h)`, and let `b` be absent (`none`) or an `(n+1)`-cell of `Z` below `(g, h)`. Then the cancellation cell
`cancel_□(c, b, a)` of the square, formed along `υ`, is below `(g, h)`. -/
theorem Ancestry.isBelow_squareCancellationCell (hΘ : IsCompletion Θ)
    (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E)
    {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι :
        PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι) (Z : CellComplex E.ext)
    (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (h : Nat) {n : Nat}
    (c : Z.model.val.Cell (n + 1)) (b : Option (Z.model.val.Cell (n + 1))) (a : Z.model.val.Cell (n + 1))
    (hc : A.IsBelow lv ι g h ⟨n + 1, c⟩)
    (hb : ∀ b' : Z.model.val.Cell (n + 1), b = some b' → A.IsBelow lv ι g h ⟨n + 1, b'⟩)
    (ha : A.IsBelow lv ι g h ⟨n + 1, a⟩) :
    A.IsBelow lv ι g h ⟨n + 2, VerticalTable.squareCancellationCell χ ι Z.model c b a⟩ := by
  -- Step 2 of the blueprint proof: `hgen` is `lem:below-images` (a) (`isBelow_app_of_gen`), with its hypothesis
  -- obtained from the values at the main disks (`isBelow_tableGen_of_disks`).
  have hops := Ancestry.isBelow_ops hΘ lv A χ ι hFaces Z hZ g h
  have key : ∀ {k : Nat} {t t' : Z.model.val.Cell k}, t = t' →
      A.IsBelow lv ι g h ⟨k, t'⟩ → A.IsBelow lv ι g h ⟨k, t⟩ :=
    fun he ht => Eq.subst (motive := fun s => A.IsBelow lv ι g h ⟨_, s⟩) he.symm ht
  have hgen : ∀ {T : Table} (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model),
      (∀ i : Fin (T.width + 1), A.IsBelow lv ι g h ⟨_, f.app _ (tableDisk E.ext T i)⟩) →
      ∀ {k : Nat} (x : (tableRep E.ext T).val.Cell k), AraCoherator.IsOverFormal ι ⟨k, x⟩ →
        A.IsBelow lv ι g h ⟨k, f.app _ x⟩ :=
    fun f hf _ x hx => Ancestry.isBelow_app_of_gen hΘ lv A ι Z f g h
      (Ancestry.isBelow_tableGen_of_disks hΘ lv A ι hFaces Z hZ g h f hf) x hx
  -- The double reversal filler `ω_a`, an image of a chosen filler over the formal coherences (`lem:chosen-filler` (b)).
  have hδ : A.IsBelow lv ι g h ⟨n + 2, AraCoherator.doubleReversalFiller χ ι Z.model a⟩ := by
    refine hgen (globeMap Z.model a) (fun i => ?_) _ (AraCoherator.isOverFormal_chosenFiller hΘ hA χ ι _ _ _
      (AraCoherator.parallel_genericDisk_reversal _ n) (AraCoherator.isOverFormal_genericDisk hΘ ι n)
      (AraCoherator.isOverFormal_genericDisk_reversal hΘ χ ι n))
    obtain ⟨_ | i, hi⟩ := i
    · exact key (globeMap_disk Z.model a) ha
    · exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
  -- The cancellation cell `cancel(x, y)`; it is the identity cell `1_x` when `x` and `y` are not composable.
  have hcan2 : ∀ x y : Z.model.val.Cell (n + 1),
      A.IsBelow lv ι g h ⟨n + 1, x⟩ → A.IsBelow lv ι g h ⟨n + 1, y⟩ →
      A.IsBelow lv ι g h ⟨n + 2, VerticalTable.cancellationCell χ ι Z.model x y⟩ := by
    intro x y hx hy
    by_cases hxy : Z.model.val.src x = Z.model.val.tgt y
    · have hp := VerticalTable.parallel_cancellationSource hΘ χ ι n
      refine key (dite_eq_left hxy) (hgen _ (fun i => ?_) _
        (AraCoherator.isOverFormal_chosenFiller hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2))
      obtain ⟨_ | _ | i, hi⟩ := i
      · exact key (pairMap_leg0 _ _ _ x y hxy) hx
      · exact key (pairMap_leg1 _ _ _ x y hxy) hy
      · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
    · exact key (dite_eq_right hxy) (hops.2.2.2 x hx)
  -- The cancellation cell `cancel(x, y, z)`; it is `1_x` when the three cells are not composable.
  have hcan3 : ∀ x y z : Z.model.val.Cell (n + 1), A.IsBelow lv ι g h ⟨n + 1, x⟩ →
      A.IsBelow lv ι g h ⟨n + 1, y⟩ → A.IsBelow lv ι g h ⟨n + 1, z⟩ →
        A.IsBelow lv ι g h ⟨n + 2, VerticalTable.cancellationCellThree χ ι Z.model x y z⟩ := by
    intro x y z hx hy hz
    by_cases hxyz : Z.model.val.src x = Z.model.val.tgt y ∧ Z.model.val.src y = Z.model.val.tgt z
    · have hp := VerticalTable.parallel_cancellationSourceThree hΘ χ ι n
      refine key (dite_eq_left hxyz) (hgen _ (fun i => ?_) _
        (AraCoherator.isOverFormal_chosenFiller hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2))
      obtain ⟨_ | _ | _ | i, hi⟩ := i
      · exact key (familyMap_leg _ Z.model _ _ ⟨0, hi⟩) hx
      · exact key (familyMap_leg _ Z.model _ _ ⟨1, hi⟩) hy
      · exact key (familyMap_leg _ Z.model _ _ ⟨2, hi⟩) hz
      · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
          (Nat.not_lt_zero i)
    · exact key (dite_eq_right hxyz) (hops.2.2.2 x hx)
  -- Step 3 of the blueprint proof, with Step 1 (`a⁻¹`, `b⁻¹` and the fourth side) inline: `cancel_□(c, b, a)` is
  -- `cancel(c, b, a⁻¹) ∗_{n+1} ((side(c, b, a) ∗_n ω_a) ∗_n b⁻¹)`, or `cancel(c, a⁻¹) ∗_{n+1} (side(c, b, a) ∗_n ω_a)`
  -- if `b` is absent.
  cases b with
  | none =>
    exact hops.1 _ _ _ (hcan2 c _ hc (hops.2.2.1 a ha))
      (hops.1 _ _ _ (Ancestry.isBelow_fourthSide hΘ lv A χ ι hFaces Z hZ g h c none a hc hb ha) hδ)
  | some b' =>
    exact hops.1 _ _ _ (hcan3 c b' _ hc (hb b' rfl) (hops.2.2.1 a ha))
      (hops.2.1 _ _ _
        (hops.1 _ _ _ (Ancestry.isBelow_fourthSide hΘ lv A χ ι hFaces Z hZ g h c (some b') a hc hb ha) hδ)
        (hops.2.2.1 b' (hb b' rfl)))

end VerticalExt

end HomotopyHypothesis.Globular
