import HomotopyHypothesis.AraCoherator.FormalOps
import HomotopyHypothesis.AraCoherator.ChosenFillers
import HomotopyHypothesis.AraCoherator.ChosenPersist
import HomotopyHypothesis.AraCoherator.ImageOccurrences
import HomotopyHypothesis.PresentedComplexes.Subterms
import HomotopyHypothesis.PresentedComplexes.Enlarge

/-!
# Cells of a representable over the formal coherences

Let `Θ` be a globular completion, `𝒜` and `E` presented extensions over `Θ`, and
`ι : 𝒜 → E` a morphism of presented extensions. Its morphism of globular extensions `ι.map` is the
morphism written `υ` in the blueprint, and its map of generators `ι.gen` is `γ`. This file
formalizes the first subsection of the section on the top and the folding map (blueprint
`sec:verticaltable-folding`), which describes the cells over the formal coherences of the
representable `D^U_E` of a table `U`. Part (a) of `lem:formal-closure` says that these are exactly
the images `υ(z₀)` of the cells `z₀` of `D^U_𝒜` (`isOverFormal_tableRep_iff`). Part (b) says that
they contain the generating cells (`isOverFormal_tableGen`) and, for an admissible contraction `χ`
of `𝒜`, are closed under the composites, reversals and identity cells of the operations `O^υ`
(`isOverFormal_tableRep_ops`). `lem:formal-closure-faces` says that they are closed under faces
(`isOverFormal_tableRep_face`). These four theorems are the results of the file. The blueprint
states them in this chapter because it is the first to use them (`rem:formal-closure`).

The proofs follow the blueprint. Four points are particular to the formalization. Parts (b)(2) to
(b)(5) of `lem:formal-closure` are one theorem, whose conclusion is the conjunction of the four
closure statements. Parts (b)(2) and (b)(3) carry no hypothesis that `m` and `x` are composable:
the composites are total functions whose value at a pair that is not composable is `x`
(`rem:ops-composites-encoding`), and `x` is over the formal coherences by hypothesis. The source
`s_i(z)` and the target `t_i(z)` of `lem:formal-closure-faces` are one theorem, whose argument
`ε : Globe.Face` chooses between them. Finally, three steps of the blueprint proof of part (b)
are lemmas of their own: `isOverFormal_tableRep_restrict` is the note that restrictions along
morphisms of globes preserve the property, `isOverFormal_members` passes from the main disks of a
table to all its cells by `lem:table-cell-main-disk` (a), and `isOverFormal_image_of_disks` is the
application of `lem:image-over` to a morphism out of a representable.

## Background

Recall from `AraCoherator/Generators.lean` that a cell `x` of a model `Y` of `E` is *over the
formal coherences* (`IsOverFormal ι`, blueprint `def:formal-coherences-of-extension`) if for every
occurrence `(X', f)` of `x`, that is, every generated cell `X'[f]` that is a subterm of `x`, the
generator `X'` is a formal coherence: `X' = γ(X)` for some generator `X` of `𝒜`. The cell is given
together with its dimension, as a pair `⟨k, z⟩`. The image `υ(z)` of a `k`-cell `z` of `D^U_𝒜`
(`repCompareCell`, in `PresentedComplexes/RepCellImage.lean`, blueprint `def:repcell-image`) is its image
under the comparison morphism `D^U_𝒜 → υ^* D^U_E`, read as a `k`-cell of `D^U_E`. The operations
`O^υ` (`extensionOps χ ι`, in `AraCoherator/FormalOps.lean`, blueprint `def:extension-ops`) are
the image along `υ` of the operations `O(χ)` of an admissible contraction `χ` of `𝒜`; their
composites `m ∗_j x` and `x ∗_j m`, reversals `m⁻¹` and identity cells `1_y` are `whiskerL`,
`whiskerR`, `reversal` and `identity`. For a `k`-cell `e` of the globular set `[U]`,
`(tableGen E.ext U).app k e` is its generating cell in `D^U_E`, and `tableDisk E.ext U i` is the
main disk of `D^U_E` at the position `i` (blueprint `def:table-representable`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

namespace VerticalTable

open AraCoherator

variable {Θ : GlobularExtension}

/-- **Cells of a representable over the formal coherences**, part (a) (blueprint
`lem:formal-closure` (a)). Let `Θ` be a globular completion, `𝒜` and `E` presented extensions over
`Θ`, `ι : 𝒜 → E` a morphism of presented extensions with morphism of globular extensions `υ`, and
`U` a table. A `k`-cell `z` of `D^U_E` is over the formal coherences if and only if `z = υ(z₀)` for
some `k`-cell `z₀` of `D^U_𝒜`. -/
theorem isOverFormal_tableRep_iff (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {k : Nat} (z : (tableRep E.ext U).val.Cell k) :
    IsOverFormal ι ⟨k, z⟩ ↔
      ∃ z₀ : (tableRep 𝓐.ext U).val.Cell k, repCompareCell ι.map U z₀ = z := by
  have h := ι.mem_range_freeUnit_iff hΘ (tableRepComplex 𝓐.ext U)
    (isFreeModel_repCompare ι.map U) ⟨k, z⟩
  -- `h` is `thm:enlarge` (c) for the free model `D^U_E` on `D^U_𝒜` of
  -- `thm:representable-comparison-free` (b); it remains to match its images with `υ(z₀)`.
  constructor
  · intro hz
    refine Exists.elim (h.2 hz) (fun z₀ hz₀ => ?_)
    cases z₀ with
    | mk j w =>
      cases hz₀
      exact ⟨w, rfl⟩
  · intro hz
    refine Exists.elim hz (fun z₀ hz₀ => ?_)
    refine h.1 ⟨⟨k, z₀⟩, ?_⟩
    rw [← hz₀]
    rfl

/-- **Cells of a representable over the formal coherences**, part (b)(1) (blueprint
`lem:formal-closure` (b)(1)). Let `Θ` be a globular completion, `𝒜` and `E` presented extensions
over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, and `U` a table. For every `k`-cell `x`
of `[U]`, the generating cell of `x` in `D^U_E` is over the formal coherences. -/
theorem isOverFormal_tableGen (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {k : Nat} (x : U.Cells k) :
    IsOverFormal ι (Y := tableRep E.ext U) ⟨k, (tableGen E.ext U).app k x⟩ :=
  (isOverFormal_tableRep_iff hΘ ι U _).2
    ⟨(tableGen 𝓐.ext U).app k x, repCompareCell_tableGen ι.map U x⟩

/-- **Faces of cells over the formal coherences** (blueprint `lem:formal-closure-faces`). Let
`Θ` be a globular completion, `𝒜` and `E` presented extensions over `Θ`, `ι : 𝒜 → E` a morphism of
presented extensions, `U` a table, and `z` a `k`-cell of `D^U_E` that is over the formal
coherences. Then for every `i < k` the faces `s_i(z)` and `t_i(z)` are over the formal coherences.
The argument `ε` selects the source (`Globe.Face.sigma`) or the target (`Globe.Face.tau`). -/
theorem isOverFormal_tableRep_face (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {k : Nat}
    (z : (tableRep E.ext U).val.Cell k) (hz : IsOverFormal ι ⟨k, z⟩) {i : Nat} (hi : i < k)
    (ε : Globe.Face) : IsOverFormal ι ⟨i, cellFace (tableRep E.ext U).val hi ε z⟩ := by
  refine Exists.elim ((isOverFormal_tableRep_iff hΘ ι U z).1 hz) (fun z₀ hz₀ => ?_)
  refine (isOverFormal_tableRep_iff hΘ ι U _).2 ⟨cellFace _ hi ε z₀, ?_⟩
  rw [← hz₀]
  exact repCompareCell_cellFace ι.map U hi ε z₀

/-- A restriction of a cell of `D^U_E` over the formal coherences along a morphism of globes
`g : D_k → D_m` is over the formal coherences. This is the note at the start of the blueprint
proof of `lem:formal-closure` (b)(2)–(5), which has no node of its own. -/
theorem isOverFormal_tableRep_restrict (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {k m : Nat}
    (z : (tableRep E.ext U).val.Cell m) (hz : IsOverFormal ι ⟨m, z⟩) (g : Globe.Hom k m) :
    IsOverFormal ι ⟨k, (tableRep E.ext U).val.restrict (E.ext.incl.map g) z⟩ := by
  refine Exists.elim ((isOverFormal_tableRep_iff hΘ ι U z).1 hz) (fun z₀ hz₀ => ?_)
  refine (isOverFormal_tableRep_iff hΘ ι U _).2 ⟨(tableRep 𝓐.ext U).val.restrict
    (𝓐.ext.incl.map g) z₀, ?_⟩
  rw [← hz₀]
  exact repCompareCell_restrict ι.map U g z₀

/-- A morphism of models `f : D^{T'}_E → D^U_E` that sends every main disk of `D^{T'}_E` to a
cell over the formal coherences sends every generating cell to one, since every cell of `[T']` is
a restriction of a main disk (`lem:table-cell-main-disk` (a)). A step of the blueprint proof of
`lem:formal-closure` (b)(2)–(5). -/
theorem isOverFormal_members (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {T' : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T') (tableRep E.ext U))
    (hf : ∀ i : Fin (T'.width + 1), IsOverFormal ι ⟨_, f.app _ (tableDisk E.ext T' i)⟩)
    (k : Nat) (e : T'.Cells k) : IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T').app k e)⟩ := by
  refine Exists.elim (T'.exists_eq_restrict_disk e) (fun i hi => Exists.elim hi (fun y hy => ?_))
  subst hy
  -- `e = y^* m_i`, so `f(e)` is the restriction along `y` of `f` at the main disk at `i`.
  have h₁ : (tableGen E.ext T').app k (T'.cellSet.restrict y (T'.disk i))
      = (tableRep E.ext T').val.restrict (E.ext.incl.map y) (tableDisk E.ext T' i) :=
    Eq.trans ((tableGen E.ext T').naturality y (T'.disk i))
      (congrArg _ (tableGen_disk T' i))
  rw [h₁, f.naturality]
  exact isOverFormal_tableRep_restrict hΘ ι U _ (hf i) y

/-- Let `f : D^{T'}_E → D^U_E` be a morphism of models that sends every main disk of
`D^{T'}_E` to a cell over the formal coherences. Then `f(z)` is over the formal coherences for
every cell `z` of `D^{T'}_E` over the formal coherences. This is the application of
`lem:image-over` (for `H = im γ` and the representable complex of `U`) in the blueprint proof of
`lem:formal-closure` (b)(2)–(5); its hypothesis on the cells of `[T']` is `isOverFormal_members`. -/
theorem isOverFormal_image_of_disks (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (U : Table) {T' : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T') (tableRep E.ext U))
    (hf : ∀ i : Fin (T'.width + 1), IsOverFormal ι ⟨_, f.app _ (tableDisk E.ext T' i)⟩)
    {k : Nat} (z : (tableRep E.ext T').val.Cell k) (hz : IsOverFormal ι ⟨k, z⟩) :
    IsOverFormal ι ⟨k, f.app _ z⟩ :=
  E.isOver_image_tableRep hΘ (tableRepComplex E.ext U) f (isOverFormal_members hΘ ι U f hf)
    ⟨k, z⟩ hz

/-- **Cells of a representable over the formal coherences**, parts (b)(2) to (b)(5)
(blueprint `lem:formal-closure` (b)(2)–(5)). Let `Θ` be a globular completion, `𝒜` and `E`
presented extensions over `Θ`, `χ` an admissible contraction of `𝒜`, `ι : 𝒜 → E` a morphism of
presented extensions with morphism of globular extensions `υ`, and `U` a table. Composites,
reversals and identity cells are those of the operations `O^υ`. Let `j < b`.
(2) If a `(j+1)`-cell `m` and a `b`-cell `x` of `D^U_E` are over the formal coherences, so is
`m ∗_j x`.
(3) If a `b`-cell `x` and a `(j+1)`-cell `m` of `D^U_E` are over the formal coherences, so is
`x ∗_j m`.
(4) If a `(j+1)`-cell `m` of `D^U_E` is over the formal coherences, so is `m⁻¹`.
(5) If a `j`-cell `y` of `D^U_E` is over the formal coherences, so is `1_y`.
The blueprint assumes `s(m) = t_j(x)` in (2) and `s_j(x) = t(m)` in (3). The formalization does
not: at a pair that is not composable the composite is `x` (`rem:ops-composites-encoding`). -/
theorem isOverFormal_tableRep_ops (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (U : Table) :
    (∀ {j b : Nat} (h : j < b) (m : (tableRep E.ext U).val.Cell (j + 1))
        (x : (tableRep E.ext U).val.Cell b), IsOverFormal ι ⟨j + 1, m⟩ → IsOverFormal ι ⟨b, x⟩ →
        IsOverFormal ι ⟨b, (extensionOps χ ι).whiskerL (tableRep E.ext U) h m x⟩) ∧
    (∀ {j b : Nat} (h : j < b) (x : (tableRep E.ext U).val.Cell b)
        (m : (tableRep E.ext U).val.Cell (j + 1)), IsOverFormal ι ⟨b, x⟩ →
        IsOverFormal ι ⟨j + 1, m⟩ →
        IsOverFormal ι ⟨b, (extensionOps χ ι).whiskerR (tableRep E.ext U) h x m⟩) ∧
    (∀ {j : Nat} (m : (tableRep E.ext U).val.Cell (j + 1)), IsOverFormal ι ⟨j + 1, m⟩ →
        IsOverFormal ι ⟨j + 1, (extensionOps χ ι).reversal (tableRep E.ext U) m⟩) ∧
    (∀ {j : Nat} (y : (tableRep E.ext U).val.Cell j), IsOverFormal ι ⟨j, y⟩ →
        IsOverFormal ι ⟨j + 1, (extensionOps χ ι).identity (tableRep E.ext U) y⟩) := by
  have key : ∀ {a : Nat} {t t' : (tableRep E.ext U).val.Cell a}, t = t' →
      IsOverFormal ι ⟨a, t'⟩ → IsOverFormal ι ⟨a, t⟩ := by
    intro a t t' he ht
    subst he
    exact ht
  refine ⟨?_, ?_, ?_, ?_⟩
  -- The four parts have the blueprint's common proof: the cell is the image `f(υ(w))` of an
  -- operation cell `w` of `O(χ)` (`lem:extension-ops-images`), `υ(w)` is over `im γ`
  -- (`lem:faces-over-image` (a)), and `f` sends the main disks to the given cells
  -- (`lem:pair-morphism-legs`, `lem:family-morphism-point` (a)); `lem:image-over` concludes.
  · intro j b h m x hm hx
    cases b with
    | zero => exact absurd h (Nat.not_lt_zero j)
    | succ b =>
      -- Case split on composability; a pair that is not composable has composite `x`.
      by_cases hc : cellFace (tableRep E.ext U).val (Nat.lt_succ_self j) Globe.Face.sigma m
          = cellFace (tableRep E.ext U).val h Globe.Face.tau x
      · rw [extensionOps_whiskerL_eq_image χ ι _ h m x hc]
        refine isOverFormal_image_of_disks hΘ ι U _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
        cases i with
        | mk i hi =>
          cases i with
          | zero => exact key (pairMap_leg0 _ (Nat.lt_succ_self j) h m x hc) hm
          | succ i =>
            cases i with
            | zero => exact key (pairMap_leg1 _ (Nat.lt_succ_self j) h m x hc) hx
            | succ i => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
      · have he : (extensionOps χ ι).whiskerL (tableRep E.ext U) h m x = x := dite_eq_right hc
        rw [he]
        exact hx
  · intro j b h x m hx hm
    cases b with
    | zero => exact absurd h (Nat.not_lt_zero j)
    | succ b =>
      -- The mirror image of part (2).
      by_cases hc : cellFace (tableRep E.ext U).val h Globe.Face.sigma x
          = cellFace (tableRep E.ext U).val (Nat.lt_succ_self j) Globe.Face.tau m
      · rw [extensionOps_whiskerR_eq_image χ ι _ h x m hc]
        refine isOverFormal_image_of_disks hΘ ι U _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
        cases i with
        | mk i hi =>
          cases i with
          | zero => exact key (pairMap_leg0 _ h (Nat.lt_succ_self j) x m hc) hx
          | succ i =>
            cases i with
            | zero => exact key (pairMap_leg1 _ h (Nat.lt_succ_self j) x m hc) hm
            | succ i => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
      · have he : (extensionOps χ ι).whiskerR (tableRep E.ext U) h x m = x := dite_eq_right hc
        rw [he]
        exact hx
  · intro j m hm
    rw [(extensionOps_reversal_identity_eq_image χ ι _ m ((tableRep E.ext U).val.src m)).left]
    refine isOverFormal_image_of_disks hΘ ι U _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
    cases i with
    | mk i hi =>
      cases i with
      | zero => exact key (globeMap_disk _ m) hm
      | succ i => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
  · intro j y hy
    rw [(extensionOps_reversal_identity_eq_image χ ι _
      ((extensionOps χ ι).identity (tableRep E.ext U) y) y).right]
    refine isOverFormal_image_of_disks hΘ ι U _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
    cases i with
    | mk i hi =>
      cases i with
      | zero => exact key (globeMap_disk _ y) hy
      | succ i => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)

end VerticalTable

end HomotopyHypothesis.Globular
