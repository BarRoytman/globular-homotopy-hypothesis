import HomotopyHypothesis.VerticalExtension.BelowClosure

/-!
# Composites of cells over the formal coherences

Let `Θ` be a globular completion, `𝓐` and `E` presented extensions over `Θ`, `χ` an admissible contraction of
`𝓐`, `υ : 𝓐 → E` a morphism of presented extensions, and `Z` a complex over `E` with formal faces up to dimension
`m`; composites, reversals and identity cells are those of the operations `𝒪^υ = υ_♯O(χ)`. This file proves, in
section `sec:verticalext-below`, that the cells of `Z` over the formal coherences are closed under composites,
reversals and identity cells (`lem:formal-images` (b), `VerticalExt.isOverFormal_ops`). Part (a) of
`lem:formal-images` is proved in `BelowClosure.lean`; the same closure of the cells below a pair `(g, h)`
(`lem:below-images` (b)) is in `BelowOps.lean`.

The proof follows the blueprint. A composite, a reversal or an identity cell of composable cells is an image
`F(υ(w))` of an operation cell `w` of `O(χ)` (`lem:extension-ops-images`), and `υ(w)` is over the formal coherences
(`lem:faces-over-image` (a)). That such an image is over the formal coherences when the values of `F` at the main
disks are is the separate lemma `isOverFormal_image_formal` (by `lem:image-over`). It rests on a lemma without
blueprint node: the restriction of a cell along a morphism of globes `D_k → D_l` is the cell or one of its proper
faces, so it is over the formal coherences when the cell is (`isOverFormal_restrict`). The operations are total
functions (`rem:below-total`): a composite `u ∗_j x` or `x ∗_j u` of cells that are not composable is the `b`-cell
`x`, and the proof splits on composability.

## Background

The blueprint's `υ` is the argument `ι : PresentedExt.Hom 𝓐 E` (`def:presented-hom`); `hΘ : IsCompletion Θ` says
that `Θ` is a globular completion (`def:completion`). A complex over `E` (`CellComplex E.ext`,
`def:presented-complex`) is a model `Z.model` with a presentation `Z.pres` as a relative cell complex from the empty
model. The predicates below take a `k`-cell `x` as the pair `⟨k, x⟩`.

A cell is over the formal coherences (`AraCoherator.IsOverFormal ι`, `def:formal-coherences-of-extension` (2), in
`AraCoherator/Generators.lean`) if the generator of each of its occurrences is of the form `υX₀` for a generator `X₀`
of `𝓐`. A complex `Z` has formal faces up to dimension `m` (`HasFormalFacesUpTo ι Z m`, `def:formal-faces-up-to`, in
`Below.lean`) if every proper face of every attached cell of `Z` of dimension at most `m` is over the formal
coherences.

The operations `𝒪^υ` are `AraCoherator.extensionOps χ ι` (`def:extension-ops`). For `j < b` (the proof `hjb`), a
`(j+1)`-cell `u` and a `b`-cell `x`, the composites `u ∗_j x` and `x ∗_j u` are `whiskerL Z.model hjb u x` and
`whiskerR Z.model hjb x u` (`def:ops-composites`); `reversal Z.model u` is `u⁻¹`, and `identity Z.model y` is the
identity cell `1_y` of a `j`-cell `y` (`def:ops-identity-cells`). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model AraCoherator

variable {Θ : GlobularExtension}

namespace VerticalExt

variable {E : PresentedExt Θ}

/-- In a complex `Z` with formal faces up to dimension `m`, the restriction of an `l`-cell `x` over the formal
coherences, with `l ≤ m`, along a morphism of globes `y : D_k → D_l` is over the formal coherences. It has no blueprint
node; it is the step "`F(e)` is a given cell or one of its proper faces" of the proof of `lem:formal-images` (b). -/
theorem isOverFormal_restrict (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex
    E.ext)
    {m : Nat} (hZ : HasFormalFacesUpTo ι Z m) {k l : Nat} (hl : l ≤ m) (x : Z.model.val.Cell l)
    (hx : IsOverFormal ι ⟨l, x⟩) (y : Globe.Hom k l) : IsOverFormal ι ⟨k, Z.model.val.restrict (E.ext.incl.map y)
        x⟩ := by
  -- `y` is a face if `k < l` (`lem:globe-hom` (2)), handled by `lem:below-faces` (a); there is no `y` if `k > l`
  -- (`lem:globe-hom-descend`), and `y` is the identity if `k = l` (`lem:globe-hom` (1)).
  cases Nat.lt_or_ge k l with
  | inl hlt =>
    obtain ⟨ε, hy⟩ := Globe.hom_eq_face_of_lt y hlt
    subst hy
    exact isOverFormal_face hΘ ι Z hZ hl x hx hlt ε
  | inr hge =>
    cases Nat.lt_or_ge l k with
    | inl hlk => exact (Globe.hom_elim_of_lt hlk y).elim
    | inr hle =>
      have hkl : k = l := Nat.le_antisymm hle hge
      subst hkl
      have hy : y = Globe.id k := Globe.eq_id k y
      subst hy
      have h1 : E.ext.incl.map (Globe.id k) = E.ext.cat.id _ := E.ext.incl.map_id k
      have hid : Z.model.val.restrict (E.ext.incl.map (Globe.id k)) x = x :=
        Eq.trans (congrArg (fun t => Z.model.val.restrict t x) h1) (Z.model.val.restrict_id _ x)
      rw [hid]
      exact hx

/-- In a complex `Z` with formal faces up to dimension `m`, let `T` be a table and `f : D^T → Z` a morphism of models
whose value at the generating cell of every main disk `i` of `T` (of dimension `T.label (Sum.inl i)`) has dimension at
most `m` and is over the formal coherences. Then `f(z)` is over the formal coherences for every cell `z` of `D^T` over
the formal coherences. It has no blueprint node; it is `lem:image-over`, for the set `H` of the formal coherences, in
the proof of `lem:formal-images` (b), its hypothesis on the cells `e` of `[T]` holding because `f(e)` is a value at a
main disk or one of its proper faces (`lem:table-cell-main-disk` (a)). -/
theorem isOverFormal_image_formal (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    (Z : CellComplex E.ext) {m : Nat} (hZ : HasFormalFacesUpTo ι Z m) {T : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : ∀ i : Fin (T.width + 1), T.label (Sum.inl i) ≤ m ∧ IsOverFormal ι ⟨_, f.app _ (tableDisk E.ext T i)⟩)
    {k : Nat} (z : (tableRep E.ext T).val.Cell k) (hz : IsOverFormal ι ⟨k, z⟩) :
    IsOverFormal ι ⟨k, f.app _ z⟩ := by
  refine E.isOver_image_tableRep hΘ Z f (fun l e => ?_) ⟨k, z⟩ hz
  obtain ⟨i, y, hy⟩ := T.exists_eq_restrict_disk e
  subst hy
  have h₁ : (tableGen E.ext T).app l (T.cellSet.restrict y (T.disk i))
      = (tableRep E.ext T).val.restrict (E.ext.incl.map y) (tableDisk E.ext T i) :=
    Eq.trans ((tableGen E.ext T).naturality y (T.disk i)) (congrArg _ (tableGen_disk T i))
  rw [h₁, f.naturality]
  exact isOverFormal_restrict hΘ ι Z hZ (hf i).1 _ (hf i).2 y

/-- **Composites of cells over the formal coherences** (blueprint `lem:formal-images` (b)). Let `Θ` be a
globular completion, `𝓐` a presented extension over `Θ`, `χ` an admissible contraction of `𝓐`, `E` a presented
extension over `Θ`, `υ : 𝓐 → E` a morphism of presented extensions, `Z` a complex over `E` with formal faces up to
dimension `m`, and take the operations `𝒪^υ`. The four conjuncts say: for `j < b ≤ m`, a `(j+1)`-cell `u` (the
argument `m'`) and a `b`-cell `x` of `Z` over the formal coherences, `u ∗_j x` and `x ∗_j u` are over the formal
coherences; for `j + 1 ≤ m` and a `(j+1)`-cell `u` over the formal coherences, `u⁻¹` is; for `j ≤ m` and a `j`-cell
`y` over the formal coherences, `1_y` is. The composites carry no composability hypothesis. -/
theorem isOverFormal_ops (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι :
    PresentedExt.Hom 𝓐 E) (Z : CellComplex E.ext)
    {m : Nat} (hZ : HasFormalFacesUpTo ι Z m) :
    (∀ {j b : Nat} (h : j < b) (_ : b ≤ m) (m' : Z.model.val.Cell (j + 1)) (x : Z.model.val.Cell b),
      IsOverFormal ι ⟨j + 1, m'⟩ → IsOverFormal ι ⟨b, x⟩ →
        IsOverFormal ι ⟨b, (extensionOps χ ι).whiskerL Z.model h m' x⟩) ∧
    (∀ {j b : Nat} (h : j < b) (_ : b ≤ m) (x : Z.model.val.Cell b) (m' : Z.model.val.Cell (j + 1)),
      IsOverFormal ι ⟨b, x⟩ → IsOverFormal ι ⟨j + 1, m'⟩ →
        IsOverFormal ι ⟨b, (extensionOps χ ι).whiskerR Z.model h x m'⟩) ∧
    (∀ {j : Nat} (_ : j + 1 ≤ m) (m' : Z.model.val.Cell (j + 1)), IsOverFormal ι ⟨j + 1, m'⟩ →
        IsOverFormal ι ⟨j + 1, (extensionOps χ ι).reversal Z.model m'⟩) ∧
    (∀ {j : Nat} (_ : j ≤ m) (y : Z.model.val.Cell j), IsOverFormal ι ⟨j, y⟩ →
        IsOverFormal ι ⟨j + 1, (extensionOps χ ι).identity Z.model y⟩) := by
  have key : ∀ {a : Nat} {t t' : Z.model.val.Cell a}, t = t' →
      IsOverFormal ι ⟨a, t'⟩ → IsOverFormal ι ⟨a, t⟩ := by
    intro a t t' he ht
    subst he
    exact ht
  -- On composable cells each operation is an image `F(υ(w))` of an operation cell `w` of `O(χ)`
  -- (`lem:extension-ops-images`), `υ(w)` is over the formal coherences (`lem:faces-over-image` (a)), and the values
  -- of `F` at the main disks are the given cells (`lem:pair-morphism-legs`, `lem:family-morphism-point` (a)); then
  -- `lem:image-over` applies.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j b h hb m' x hm hx
    cases b with
    | zero => exact absurd h (Nat.not_lt_zero j)
    | succ b =>
      by_cases hc : cellFace Z.model.val (Nat.lt_succ_self j) Globe.Face.sigma m'
          = cellFace Z.model.val h Globe.Face.tau x
      · rw [extensionOps_whiskerL_eq_image χ ι _ h m' x hc]
        refine isOverFormal_image_formal hΘ ι Z hZ _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
        obtain ⟨_ | _ | i, hi⟩ := i
        · exact ⟨Nat.le_trans (Nat.succ_le_of_lt h) hb, key (pairMap_leg0 _ (Nat.lt_succ_self j) h m' x hc) hm⟩
        · exact ⟨hb, key (pairMap_leg1 _ (Nat.lt_succ_self j) h m' x hc) hx⟩
        · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
      · have he : (extensionOps χ ι).whiskerL Z.model h m' x = x := dite_eq_right hc
        rw [he]
        exact hx
  · intro j b h hb x m' hx hm
    cases b with
    | zero => exact absurd h (Nat.not_lt_zero j)
    | succ b =>
      by_cases hc : cellFace Z.model.val h Globe.Face.sigma x
          = cellFace Z.model.val (Nat.lt_succ_self j) Globe.Face.tau m'
      · rw [extensionOps_whiskerR_eq_image χ ι _ h x m' hc]
        refine isOverFormal_image_formal hΘ ι Z hZ _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
        obtain ⟨_ | _ | i, hi⟩ := i
        · exact ⟨hb, key (pairMap_leg0 _ h (Nat.lt_succ_self j) x m' hc) hx⟩
        · exact ⟨Nat.le_trans (Nat.succ_le_of_lt h) hb, key (pairMap_leg1 _ h (Nat.lt_succ_self j) x m' hc) hm⟩
        · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
      · have he : (extensionOps χ ι).whiskerR Z.model h x m' = x := dite_eq_right hc
        rw [he]
        exact hx
  · intro j hj m' hm
    rw [(extensionOps_reversal_identity_eq_image χ ι _ m' (Z.model.val.src m')).left]
    refine isOverFormal_image_formal hΘ ι Z hZ _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
    obtain ⟨_ | i, hi⟩ := i
    · exact ⟨hj, key (globeMap_disk _ m') hm⟩
    · exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
  · intro j hj y hy
    rw [(extensionOps_reversal_identity_eq_image χ ι _ ((extensionOps χ ι).identity Z.model y) y).right]
    refine isOverFormal_image_formal hΘ ι Z hZ _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
    obtain ⟨_ | i, hi⟩ := i
    · exact ⟨hj, key (globeMap_disk _ y) hy⟩
    · exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)

end VerticalExt

end HomotopyHypothesis.Globular
