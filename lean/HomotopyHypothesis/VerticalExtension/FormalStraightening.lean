import HomotopyHypothesis.VerticalExtension.BelowConjugate
import HomotopyHypothesis.VerticalTable.Straightening
import HomotopyHypothesis.RelativeCylinder.SubPairs

/-!
# The straightening homotopy is formal

Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ`
an admissible contraction of `𝓐`, `E` a presented extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions
(the blueprint writes this morphism `υ`), and `Φ` a filler set on `E` for
the composition operations `𝒪^ι = extensionOps χ ι` with formal fillers. Cells over the formal coherences are taken
along `ι`. This file proves that, for every table `T` and every marking `S` of `T`, the straightening homotopy `Ω` of
`S` relative to `Φ` is a formal cylinder datum for the pair `(J_S, E^L_S)` in the relative cylinder `J_S`
(`isFormalDatum_straighteningHomotopy`, blueprint `lem:formal-straightening` in `sec:verticalext-bounds`).

The proof is the blueprint's. Every iterate `Ω_r` of `def:straightening` (1) is shown to be formal by induction on
`r`, with no restriction to sub-pairs on closed sets of indices (`isFormalDatum_straighteningHomotopyUpTo`), and
`Ω = Ω_{dim T + 1}`. The components of `Ω_0` are identity cells `1_{Ψ(z_a)}`, and if a cylinder datum `D` for
`(J_S, E^L_S)` in `J_S` is formal, then so is `D⁺` (`isFormalDatum_straighteningStep`): its components are formed from
values of `D` itself, which are over the formal coherences by `lem:below-values` (a). The top, the identity of `J_S`,
is shown to be formal through the formal datum of `J_S` (`isFormalHom_id_relCyl`).

The components of `D⁺` are treated case by case (`isOverFormal_straighteningComponent`, after
`lem:straightening-components`), with closure results in a complex with formal faces, the formal counterparts of those
of `BelowOps.lean`: `isOverFormal_tableGen_of_disks`, `isOverFormal_ops_of_hasFormalFaces`,
`isOverFormal_fourthSide`, `isOverFormal_cancellationCell` and `isOverFormal_squareCancellationCell`, and, for partial
conjugates, `isOverFormal_conjugateUpTo_faces` of `BelowConjugate.lean`. The blueprint does not state them as nodes (`rem:below-formal`,
`rem:formal-straightening`) and argues them inside the proof of `lem:formal-straightening`; their proofs are those of
`lem:below-images` (b) and `lem:below-squares` with `lem:formal-images` (b) in place of `lem:below-images` (b) (1).

## Background

A *formal coherence* of `E` is a generator `ι X₀` for a generator `X₀` of `𝓐`; a cell is *over the formal coherences*
(`IsOverFormal`, `AraCoherator/Generators.lean`, `def:formal-coherences-of-extension`) if `W` is a formal coherence
for every occurrence `(W, f)` of it, the cell being given with its dimension, as an element of `Σ k, Y.val.Cell k`. By
`def:formal-morphism` (`Below.lean`), a morphism of models out of a complex is *formal* (`IsFormalHom`) if it sends
every attached cell to a cell over the formal coherences; a complex *has formal faces* (`HasFormalFaces`) if every
proper face of every attached cell is over the formal coherences; and a cylinder datum `(f₀, f₁, x)` for a pair
`(Z, A)` is *formal* (`IsFormalDatum`) if `f₀` and `f₁` are formal and every component `x_a`, `a ∉ A`, is over the
formal coherences. The filler set `Φ` *has formal fillers* (`HasFormalFillers`, `BelowAlong.lean`, `def:bounds` (2))
if every defined value `Φ(ι X₀, S)` is over the formal coherences.

The relative cylinder `J_S` (`relCyl`) is the chosen one over `E` and `𝒪^ι`, with datum `(β, θ, μ)`; its attached
cells are the cells `β e`, `θ v`, `μ_v` of the datum at the cylinder cells of `S` (`CylinderCell`,
`lem:relative-cylinder-cells`). The pair `(J_S, E^L_S)` is `partialEndsPair`, and the datum `D⁺` (`straighteningStep`)
with its components (`straighteningComponent`), the iterates `Ω_r` (`straighteningHomotopyUpTo`) and `Ω`
(`straighteningHomotopy`) are those of `VerticalTable/StraighteningHomotopy.lean`, cylinder data for this pair in
`J_S` with bottom the vertical homotopy `Ψ = λ ∘ Γ` and top the identity. Finally, `conjugateUpTo` is the partial
conjugate (`def:conjugate-along`), and `fourthSide`, `cancellationCell`, `squareCancellationCell` are `side(c, b, a)`,
`cancel(x, y)` and `cancel_□(c, b, a)` (`def:square`, `def:cancellation-cells`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

open AraCoherator VerticalTable

variable {E : PresentedExt Θ}

/-- Transport of the property of being over the formal coherences along an equation of cells given with their
dimensions; it absorbs the casts that a component or a value carries. -/
theorem isOverFormal_of_sigma_eq {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {Y : Mod E.ext}
    {s s' : Σ k : Nat, Y.val.Cell k} (he : s = s') (h : IsOverFormal ι s') : IsOverFormal ι s := by
  subst he
  exact h

/-- A cell `x` of dimension `s.1 + 1`, cast along an equation `s = s'` of cells with their dimensions, is the cell `x`
with its dimension. It removes the cast in the components of `D⁺` (`straighteningStep`). -/
theorem sigma_cast_succ_of_eq {Y : Mod E.ext} {s s' : Σ k : Nat, Y.val.Cell k} (he : s = s')
    (x : Y.val.Cell (s.1 + 1)) :
    (⟨s'.1 + 1, cast (congrArg (fun t : Σ k : Nat, Y.val.Cell k => Y.val.Cell (t.1 + 1)) he) x⟩ :
      Σ k : Nat, Y.val.Cell k) = ⟨s.1 + 1, x⟩ := by
  subst he
  rfl

/-- Let `Z` be a complex over `E` with formal faces, `T` a table and `f : D^T → Z` a morphism of models whose values
at the main disks of `T` (`tableDisk`) are over the formal coherences. Then the value of `f` at the generating cell of
every cell `e` of `[T]` is over the formal coherences: `e` is a restriction of a main disk (`lem:table-cell-main-disk`
(a)), and faces of cells over the formal coherences are over the formal coherences (`lem:below-faces` (a)). This is
the formal counterpart of `Ancestry.isBelow_tableGen_of_disks`. -/
theorem isOverFormal_tableGen_of_disks (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) (hZ : HasFormalFaces ι Z) {T : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : ∀ i : Fin (T.width + 1), IsOverFormal ι ⟨_, f.app _ (tableDisk E.ext T i)⟩) (k : Nat)
    (e : T.Cells k) : IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  obtain ⟨i, y, hy⟩ := T.exists_eq_restrict_disk e
  subst hy
  have h₁ : (tableGen E.ext T).app k (T.cellSet.restrict y (T.disk i))
      = (tableRep E.ext T).val.restrict (E.ext.incl.map y) (tableDisk E.ext T i) :=
    Eq.trans ((tableGen E.ext T).naturality y (T.disk i)) (congrArg _ (tableGen_disk T i))
  rw [h₁, f.naturality]
  exact isOverFormal_restrict hΘ ι Z (hZ.upTo _) (Nat.le_refl _) _ (hf i) y

/-- In a complex `Z` with formal faces, composites `m' ∗_j x` and `x ∗_j m'`, reversals and identity cells (of `𝒪^ι`)
of cells over the formal coherences are over the formal coherences. This is `isOverFormal_ops` (`lem:formal-images`
(b)) with the bound `m` taken to be the dimension of the cells. -/
theorem isOverFormal_ops_of_hasFormalFaces (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction
    𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) (hZ : HasFormalFaces ι Z) :
    (∀ {j b : Nat} (h : j < b) (m' : Z.model.val.Cell (j + 1)) (x : Z.model.val.Cell b),
      IsOverFormal ι ⟨j + 1, m'⟩ → IsOverFormal ι ⟨b, x⟩ →
        IsOverFormal ι ⟨b, (extensionOps χ ι).whiskerL Z.model h m' x⟩) ∧
    (∀ {j b : Nat} (h : j < b) (x : Z.model.val.Cell b) (m' : Z.model.val.Cell (j + 1)),
      IsOverFormal ι ⟨b, x⟩ → IsOverFormal ι ⟨j + 1, m'⟩ →
        IsOverFormal ι ⟨b, (extensionOps χ ι).whiskerR Z.model h x m'⟩) ∧
    (∀ {j : Nat} (m' : Z.model.val.Cell (j + 1)), IsOverFormal ι ⟨j + 1, m'⟩ →
        IsOverFormal ι ⟨j + 1, (extensionOps χ ι).reversal Z.model m'⟩) ∧
    (∀ {j : Nat} (y : Z.model.val.Cell j), IsOverFormal ι ⟨j, y⟩ →
        IsOverFormal ι ⟨j + 1, (extensionOps χ ι).identity Z.model y⟩) :=
  ⟨fun h m' x hm hx => (isOverFormal_ops hΘ χ ι Z (hZ.upTo _)).1 h (Nat.le_refl _) m' x hm hx,
    fun h x m' hx hm => (isOverFormal_ops hΘ χ ι Z (hZ.upTo _)).2.1 h (Nat.le_refl _) x m' hx hm,
    fun m' hm => (isOverFormal_ops hΘ χ ι Z (hZ.upTo _)).2.2.1 (Nat.le_refl _) m' hm,
    fun y hy => (isOverFormal_ops hΘ χ ι Z (hZ.upTo _)).2.2.2 (Nat.le_refl _) y hy⟩

/-- Fourth sides of cells over the formal coherences. Let `Z` be a complex over `E` with formal faces, `n ≥ 0`, `c`
and `a` two `(n+1)`-cells of `Z` over the formal coherences, and `b` either absent (`none`) or an `(n+1)`-cell of `Z`
over the formal coherences. Then the fourth side `side(c, b, a)` (`def:square` (1)) is over the formal coherences.
This is the formal counterpart of `Ancestry.isBelow_fourthSide` (`lem:below-squares` (a)). -/
theorem isOverFormal_fourthSide (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) (hZ : HasFormalFaces ι Z) {n : Nat} (c : Z.model.val.Cell (n + 1))
    (b : Option (Z.model.val.Cell (n + 1))) (a : Z.model.val.Cell (n + 1)) (hc : IsOverFormal ι ⟨n + 1, c⟩)
    (hb : ∀ b' : Z.model.val.Cell (n + 1), b = some b' → IsOverFormal ι ⟨n + 1, b'⟩)
    (ha : IsOverFormal ι ⟨n + 1, a⟩) :
    IsOverFormal ι ⟨n + 1, (extensionOps χ ι).fourthSide Z.model c b a⟩ := by
  have hops := isOverFormal_ops_of_hasFormalFaces hΘ χ ι Z hZ
  have hrev := hops.2.2.1 a ha
  cases b with
  | none => exact hops.1 _ _ _ hc hrev
  | some b' => exact hops.1 _ _ _ (hops.1 _ _ _ hc (hb b' rfl)) hrev

/-- Cancellation cells of two cells over the formal coherences. Let `Z` be a complex over `E` with formal faces,
`n ≥ 0`, and `x`, `y` two `(n+1)`-cells of `Z` over the formal coherences. Then the cancellation cell `cancel(x, y)`
(`def:cancellation-cells` (1)) is over the formal coherences. When `s(x) = t(y)` it is the image of a chosen filler,
over the formal coherences by `lem:chosen-filler` (b), under the morphism of models named by `x` and `y`; otherwise it
is the identity cell `1_x` (`rem:cancellation-cells-encoding`). This is the formal counterpart of Step 2 of the proof
of `lem:below-squares` (b). -/
theorem isOverFormal_cancellationCell (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _
    _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) (hZ : HasFormalFaces ι Z) {n : Nat} (x y : Z.model.val.Cell (n + 1))
    (hx : IsOverFormal ι ⟨n + 1, x⟩) (hy : IsOverFormal ι ⟨n + 1, y⟩) :
    IsOverFormal ι ⟨n + 2, cancellationCell χ ι Z.model x y⟩ := by
  have hops := isOverFormal_ops_of_hasFormalFaces hΘ χ ι Z hZ
  refine Or.elim (Classical.em (Z.model.val.src x = Z.model.val.tgt y)) (fun hxy => ?_) (fun hxy => ?_)
  · have hp := parallel_cancellationSource hΘ χ ι n
    refine isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk (n + 2)) (dite_eq_left hxy))
      (isOverFormal_app_of_gen hΘ ι Z _ (isOverFormal_tableGen_of_disks hΘ ι Z hZ _ (fun i => ?_)) _
        (isOverFormal_chosenFiller hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2))
    obtain ⟨_ | _ | i, hi⟩ := i
    · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk _) (pairMap_leg0 _ _ _ x y hxy)) hx
    · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk _) (pairMap_leg1 _ _ _ x y hxy)) hy
    · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
  · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk (n + 2)) (dite_eq_right hxy)) (hops.2.2.2 x hx)

/-- Cancellation cells of squares of cells over the formal coherences. Let `Z` be a complex over `E` with formal
faces, `n ≥ 0`, `c` and `a` two `(n+1)`-cells of `Z` over the formal coherences, and `b` either absent (`none`) or an
`(n+1)`-cell of `Z` over the formal coherences. Then the cancellation cell `cancel_□(c, b, a)` of the square
(`def:square` (2)) is over the formal coherences. This is the formal counterpart of
`Ancestry.isBelow_squareCancellationCell` (`lem:below-squares` (b)), with the same three steps. -/
theorem isOverFormal_squareCancellationCell (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty
    (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) (hZ : HasFormalFaces ι Z) {n : Nat} (c : Z.model.val.Cell (n + 1))
    (b : Option (Z.model.val.Cell (n + 1))) (a : Z.model.val.Cell (n + 1)) (hc : IsOverFormal ι ⟨n + 1, c⟩)
    (hb : ∀ b' : Z.model.val.Cell (n + 1), b = some b' → IsOverFormal ι ⟨n + 1, b'⟩)
    (ha : IsOverFormal ι ⟨n + 1, a⟩) :
    IsOverFormal ι ⟨n + 2, squareCancellationCell χ ι Z.model c b a⟩ := by
  have hops := isOverFormal_ops_of_hasFormalFaces hΘ χ ι Z hZ
  -- Step 1: the double reversal filler `ω_a`, an image of a chosen filler under the morphism of models named by
  -- `a`.
  have hδ : IsOverFormal ι ⟨n + 2, doubleReversalFiller χ ι Z.model a⟩ := by
    refine isOverFormal_app_of_gen hΘ ι Z (globeMap Z.model a)
      (isOverFormal_tableGen_of_disks hΘ ι Z hZ _ (fun i => ?_)) _ (isOverFormal_chosenFiller hΘ hA χ ι _ _ _
        (parallel_genericDisk_reversal _ n) (isOverFormal_genericDisk hΘ ι n)
        (isOverFormal_genericDisk_reversal hΘ χ ι n))
    obtain ⟨_ | i, hi⟩ := i
    · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk _) (globeMap_disk Z.model a)) ha
    · exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
  -- Step 2: the cancellation cell of three cells, as in `isOverFormal_cancellationCell`.
  have hcan3 : ∀ x y z : Z.model.val.Cell (n + 1), IsOverFormal ι ⟨n + 1, x⟩ →
      IsOverFormal ι ⟨n + 1, y⟩ → IsOverFormal ι ⟨n + 1, z⟩ →
        IsOverFormal ι ⟨n + 2, cancellationCellThree χ ι Z.model x y z⟩ := by
    intro x y z hx hy hz
    refine Or.elim (Classical.em (Z.model.val.src x = Z.model.val.tgt y ∧ Z.model.val.src y = Z.model.val.tgt z))
      (fun hxyz => ?_) (fun hxyz => ?_)
    · have hp := parallel_cancellationSourceThree hΘ χ ι n
      refine isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk (n + 2)) (dite_eq_left hxyz))
        (isOverFormal_app_of_gen hΘ ι Z _ (isOverFormal_tableGen_of_disks hΘ ι Z hZ _ (fun i => ?_)) _
          (isOverFormal_chosenFiller hΘ hA χ ι _ _ _ hp.1 hp.2.1 hp.2.2))
      obtain ⟨_ | _ | _ | i, hi⟩ := i
      · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk _) (familyMap_leg _ Z.model _ _ ⟨0, hi⟩)) hx
      · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk _) (familyMap_leg _ Z.model _ _ ⟨1, hi⟩)) hy
      · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk _) (familyMap_leg _ Z.model _ _ ⟨2, hi⟩)) hz
      · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
          (Nat.not_lt_zero i)
    · exact isOverFormal_of_sigma_eq ι (congrArg (Sigma.mk (n + 2)) (dite_eq_right hxyz)) (hops.2.2.2 x hx)
  -- Step 3: `cancel_□(c, b, a)` composes a cancellation cell with `side(c, b, a) ∗_n ω_a` (and `b⁻¹`).
  cases b with
  | none =>
    exact hops.1 _ _ _ (isOverFormal_cancellationCell hΘ hA χ ι Z hZ c _ hc (hops.2.2.1 a ha))
      (hops.1 _ _ _ (isOverFormal_fourthSide hΘ χ ι Z hZ c none a hc hb ha) hδ)
  | some b' =>
    exact hops.1 _ _ _ (hcan3 c b' _ hc (hb b' rfl) (hops.2.2.1 a ha))
      (hops.2.1 _ _ _ (hops.1 _ _ _ (isOverFormal_fourthSide hΘ χ ι Z hZ c (some b') a hc hb ha) hδ)
        (hops.2.2.1 b' (hb b' rfl)))

/-- For a table `T` and a marking `S` of `T`, the identity of the relative cylinder `J_S` over `E` and `𝒪^ι` is a
formal morphism. Every attached cell of `J_S` is the cell of its datum at a cylinder cell
(`lem:relative-cylinder-cells` (1)), which is over the formal coherences by `isOverFormal_relCyl_cellOf`. -/
theorem isFormalHom_id_relCyl (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) {T : Table}
    (S : T.Marking) :
    IsFormalHom ι (relCyl (extensionOps χ ι) S).cx ((modelCat E.ext).id _) := by
  intro a
  have h := ((Classical.choose_spec (relCyl (extensionOps χ ι) S).attaches).2.2 a).1
  show IsOverFormal ι ((relCyl (extensionOps χ ι) S).cx.pres.cellOf a)
  rw [← h]
  exact isOverFormal_relCyl_cellOf hΘ χ ι S _

/-- An optional cell `o`, read with a default cell `d` (the cell of `o` if present, `d` otherwise), is over the formal
coherences when the cell of `o`, if present, and `d` are. It reads the identity cells that `conjByValues` puts in
place of undefined values. -/
theorem isOverFormal_getD {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {Y : Mod E.ext} {k : Nat}
    (o : Option (Y.val.Cell k)) (d : Y.val.Cell k) (ho : ∀ y : Y.val.Cell k, o = some y → IsOverFormal ι ⟨k, y⟩)
    (hd : IsOverFormal ι ⟨k, d⟩) : IsOverFormal ι ⟨k, o.getD d⟩ := by
  cases o with
  | none => exact hd
  | some y => exact ho y rfl

/-- Let `Φ` be a filler set on `E` for `𝒪^ι` with formal fillers, `T` a table, `S` a marking of `T`, and `D` a formal
cylinder datum for `(J_S, E^L_S)` in `J_S`. Then the component of `D⁺` at every cylinder cell `c` of `S`
(`straighteningComponent`) is over the formal coherences. Besides the components of `lem:straightening-components`,
this covers the identity cells it returns at the partial ends `β e` and `θ(u)`, for `u` a lowest mark. -/
theorem isOverFormal_straighteningComponent (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty
    (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (extensionOps χ ι)) (hF : HasFormalFillers χ ι Φ) {T : Table} (S : T.Marking)
    (D : PairCylDatum ((relCyl (extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (extensionOps χ ι) S).cx.model) (hD : IsFormalDatum ι D) (c : CylinderCell S) :
    IsOverFormal ι ⟨_, FillerSet.straighteningComponent hΘ hA χ ι Φ S D c⟩ := by
  -- Step 1: the cells the components are formed from. `J_S` has formal faces, the cells of its datum are over the
  -- formal coherences, and the vertical homotopy `Ψ` and the folding map `λ` are formal (`lem:formal-structure`).
  have hZ := hasFormalFaces_relCyl hΘ χ ι S
  have hops := isOverFormal_ops_of_hasFormalFaces hΘ χ ι _ hZ
  have hV := isFormal_verticalMaps hΘ hA χ ι S
  have hμ : ∀ {k : Nat} (v : T.Cells k) (hv : S.IsMark v),
      IsOverFormal ι ⟨k + 1, (relCyl (extensionOps χ ι) S).datum.mid v hv⟩ :=
    fun v hv => isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.mid v hv)
  have hΨ : ∀ {k : Nat} (v : T.Cells k) (hv : S.IsMark v), IsOverFormal ι
      ⟨k + 1, (VerticalTable.verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (extensionOps χ ι) S).datum.mid v hv)⟩ :=
    fun v hv => isOverFormal_app hΘ ι _ hV.2.2.2.2.2 _ (hμ v hv)
  -- Step 2: the correction `M_v`, the value of `D` at `s(μ_v)`, is over the formal coherences when it is defined
  -- (`lem:below-values` (a), applied to `D` itself).
  have hM : ∀ {k : Nat} (v : T.Cells k) (hv : S.IsMark v) (M : (relCyl (extensionOps χ ι) S).cx.model.val.Cell (k + 1)),
      FillerSet.value hΘ Φ D ((relCyl (extensionOps χ ι) S).cx.model.val.src
        ((relCyl (extensionOps χ ι) S).datum.mid v hv)) = some M → IsOverFormal ι ⟨k + 1, M⟩ := by
    intro k v hv M hval
    have hsrc : IsOverFormal ι ⟨k, (relCyl (extensionOps χ ι) S).cx.model.val.src
        ((relCyl (extensionOps χ ι) S).datum.mid v hv)⟩ :=
      isOverFormal_face hΘ ι _ (hZ.upTo (k + 1)) (Nat.le_refl _) _ (hμ v hv) (Nat.lt_succ_self k) Globe.Face.sigma
    exact isOverFormal_value hΘ χ ι Φ hF _ D hD _ hval hsrc
  -- Step 3: the conjugated vertical cell `x_v`, the conjugate of `Ψ(μ_v)` along `μ_v` by the values of `D` below
  -- `k`. The values at the faces of `μ_v` are over the formal coherences by `lem:below-values` (a), and so are the
  -- identity cells `1_{f₀(z')}` that replace undefined values.
  have hx : ∀ {k : Nat} (v : T.Cells k) (hv : S.IsMark v), IsOverFormal ι ⟨k + 1,
      FillerSet.conjByValues hΘ Φ D (Nat.le_refl _) ((relCyl (extensionOps χ ι) S).datum.mid v hv)
        ((VerticalTable.verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (extensionOps χ ι) S).datum.mid v hv))
        k (Nat.le_succ k)⟩ := by
    intro k v hv
    refine isOverFormal_conjugateUpTo_faces hΘ χ ι _ hZ _ _ _ _ _ _ (hΨ v hv) (fun i hi ε _ => ?_) k (Nat.le_succ k)
    have hface : IsOverFormal ι ⟨i, gsFace (globCells (relCyl (extensionOps χ ι) S).cx.model.val) hi ε
        ((relCyl (extensionOps χ ι) S).datum.mid v hv)⟩ :=
      isOverFormal_face hΘ ι _ (hZ.upTo (k + 1)) (Nat.le_refl _) _ (hμ v hv) hi ε
    exact isOverFormal_getD ι _ _ (fun _ hval => isOverFormal_value hΘ χ ι Φ hF _ D hD _ hval hface)
      (hops.2.2.2 _ (isOverFormal_app hΘ ι D.bot hD.1 _ hface))
  -- Step 4: the components, case by case as in `lem:straightening-components`.
  cases c with
  | bot e => exact hops.2.2.2 _ (isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.bot e))
  | top v hv =>
    exact VerticalTable.isOverFormal_dite ι _ _ _ _
      (fun _ => isOverFormal_fourthSide hΘ χ ι _ hZ _ _ _ (hμ v hv) (hM v hv) (hx v hv))
      (fun _ => hops.2.2.2 _ (isOverFormal_relCyl_cellOf hΘ χ ι S (CylinderCell.top v hv)))
  | mid v hv =>
    refine VerticalTable.isOverFormal_dite ι _ _ _ _ (fun h => ?_)
      (fun _ => isOverFormal_squareCancellationCell hΘ hA χ ι _ hZ _ _ _ (hμ v hv) (hM v hv) (hx v hv))
    -- At `μ_u` for a lowest mark `u`: the return path `G_u = λ(Ĝ_u)`, restricted along an identity of globes.
    have hfold := isOverFormal_app hΘ ι (Z' := tableRepComplex E.ext S.verticalTable) _ hV.2.2.2.2.1 _
      (VerticalTable.isOverFormal_returnPath hΘ χ ι S (S.lowestPoint v h))
    exact isOverFormal_cancellationCell hΘ hA χ ι _ hZ _ _ (hμ v hv)
      (isOverFormal_restrict hΘ ι _ (hZ.upTo _) (Nat.le_refl _) _ hfold _)

/-- The step of the proof of `lem:formal-straightening`. Let `Φ` be a filler set on `E` for `𝒪^ι` with formal fillers,
`T` a table, `S` a marking of `T`, and `D` a formal cylinder datum for `(J_S, E^L_S)` in `J_S`. Then the cylinder
datum `D⁺` of `def:straightening-components` (`straighteningStep`) is formal: its bottom `Ψ` is formal by
`lem:formal-structure` (b), its top, the identity, by `isFormalHom_id_relCyl`, and its components by
`isOverFormal_straighteningComponent`. -/
theorem isFormalDatum_straighteningStep (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _
    _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (extensionOps χ ι)) (hF : HasFormalFillers χ ι Φ) {T : Table} (S : T.Marking)
    (D : PairCylDatum ((relCyl (extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
      (relCyl (extensionOps χ ι) S).cx.model) (hD : IsFormalDatum ι D) :
    IsFormalDatum ι (FillerSet.straighteningStep hΘ hA χ ι Φ S D) :=
  ⟨(isFormal_verticalMaps hΘ hA χ ι S).2.2.2.2.2, isFormalHom_id_relCyl hΘ χ ι S, fun a _ =>
    isOverFormal_of_sigma_eq ι
      (sigma_cast_succ_of_eq ((Classical.choose_spec (relCyl (extensionOps χ ι) S).attaches).2.2 a).1 _)
      (isOverFormal_straighteningComponent hΘ hA χ ι Φ hF S D hD _)⟩

/-- Let `Φ` be a filler set on `E` for `𝒪^ι` with formal fillers, `T` a table and `S` a marking of `T`. For every
natural number `e`, the iterate `Ω_e` of `def:straightening` (1) (`straighteningHomotopyUpTo`) is a formal cylinder
datum for `(J_S, E^L_S)` in `J_S`. The proof is by induction on `e`: the components of `Ω_0` are the identity cells
`1_{Ψ(z_a)}`, and `Ω_{e+1} = (Ω_e)⁺` is formal by `isFormalDatum_straighteningStep`. -/
theorem isFormalDatum_straighteningHomotopyUpTo (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty
    (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (extensionOps χ ι)) (hF : HasFormalFillers χ ι Φ) {T : Table} (S : T.Marking) (e : Nat) :
    IsFormalDatum ι (FillerSet.straighteningHomotopyUpTo hΘ hA χ ι Φ S e) := by
  induction e with
  | zero =>
    have hZ := hasFormalFaces_relCyl hΘ χ ι S
    have hΨ := (isFormal_verticalMaps hΘ hA χ ι S).2.2.2.2.2
    exact ⟨hΨ, isFormalHom_id_relCyl hΘ χ ι S, fun a _ =>
      (isOverFormal_ops_of_hasFormalFaces hΘ χ ι _ hZ).2.2.2 _ (hΨ a)⟩
  | succ e ih => exact isFormalDatum_straighteningStep hΘ hA χ ι Φ hF S _ ih

/-- **The straightening homotopy is formal** (blueprint `lem:formal-straightening`). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `E` a presented extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions (the blueprint's
`υ`), and `Φ` a filler set on `E` for `𝒪^ι` with formal fillers. Let `T` be a table and `S` a marking of
`T`. Then the straightening homotopy `Ω` of `S` relative to `Φ` (`def:straightening`) is a formal cylinder datum for
the pair `(J_S, E^L_S)` in `J_S`. -/
theorem isFormalDatum_straighteningHomotopy (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty
    (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (extensionOps χ ι)) (hF : HasFormalFillers χ ι Φ) {T : Table} (S : T.Marking) :
    IsFormalDatum ι (FillerSet.straighteningHomotopy hΘ hA χ ι Φ S) := by
  -- `Ω = Ω_{dim T + 1}`; the iterates are formal by induction on their index, not on the dimension of the marks.
  exact isFormalDatum_straighteningHomotopyUpTo hΘ hA χ ι Φ hF S (T.dim + 1)

end VerticalExt

end HomotopyHypothesis.Globular
