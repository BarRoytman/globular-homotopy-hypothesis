import HomotopyHypothesis.VerticalExtension.BelowAlong
import HomotopyHypothesis.VerticalTable.FormalCells
import HomotopyHypothesis.VerticalTable.Cancellation
import HomotopyHypothesis.VerticalTable.Squares
import HomotopyHypothesis.RelativeCylinder.ConjugateFaces

/-!
# Faces and images of cells below an ancestor

Let `Θ` be a globular completion, `E` and `𝓜` presented extensions over `Θ`, and `ι : 𝓐 → E` a morphism of
presented extensions out of a presented extension `𝓐`; the blueprint writes this morphism `υ`. Cells over the formal
coherences are taken along `ι`. This file proves four results of the section "Cells below an ancestor"
(`sec:verticalext-below`) of the chapter "The vertical extension".

The first two concern faces in a complex `Z` over `E`. If `Z` has formal faces up to dimension
`m`, then the faces of a cell of `Z` of dimension at most `m` over the formal coherences are over
the formal coherences (`VerticalExt.isOverFormal_face`, `lem:below-faces` (a)). If `Z` has
formal faces and the ancestry has bounded faces, then the faces of a cell of `Z` below `(g, h)` are
below `(g, h)` (`VerticalExt.Ancestry.isBelow_face`, `lem:below-faces` (b)).

The other two concern images under a morphism of models `f : D^{T'} → Z` out of a representable.
If the values of `f` at the generating cells are over the formal coherences, then `f` sends cells
over the formal coherences to cells over the formal coherences
(`VerticalExt.isOverFormal_app_of_gen`, `lem:formal-images` (a)). If those values are below
`(g, h)`, then `f` sends cells over the formal coherences to cells below `(g, h)`
(`VerticalExt.Ancestry.isBelow_app_of_gen`, `lem:below-images` (a)). The remaining parts of
`lem:formal-images` and `lem:below-images`, on composites, reversals, identity cells and
conjugates, are in `BelowOpsFormal.lean` and `BelowOps.lean`.

The four results are used in `BelowOpsFormal.lean`, `BelowOps.lean`, `FormalStructure.lean`,
`FormalStraightening.lean` and `Bounds.lean`. The proofs are those of the blueprint. The two
results on faces split on the normal form of the cell (`thm:presented-normal-form`,
`PresentedExt.nfMap_bijective`) and use no induction; the two results on images split the
occurrences of an image by `lem:subterms-image` (b) (`PresentedExt.isOccurrence_image`).

## Background

A *formal coherence* of `E` is a generator `ι X₀` for a generator `X₀` of `𝓐` (`AraCoherator.FormalGen`), and a cell
is *over the formal coherences* (`AraCoherator.IsOverFormal`, `AraCoherator/Generators.lean`,
`def:formal-coherences-of-extension`) if `W` is a formal coherence for every occurrence `(W, f)` of the cell, that is,
for every generator `W` and morphism of models `f : D^T → Y` such that the generated cell `W[f]` is a subterm of the
cell (`def:subterm`). A morphism of models out of a complex is *formal* (`VerticalExt.IsFormalHom`, `Below.lean`,
`def:formal-morphism` (1)) if it sends every attached cell to a cell over the formal coherences; a morphism out of
`D^T` is read on the representable complex `tableRepComplex E.ext T`, whose attached cells are the generating cells. A
complex *has formal faces* (`VerticalExt.HasFormalFaces`, `def:formal-morphism` (2)), or *has formal faces up to
dimension `m`* (`VerticalExt.HasFormalFacesUpTo`, `def:formal-faces-up-to`), if every proper face of every attached
cell, or of every attached cell of dimension at most `m`, is over the formal coherences.

An *ancestry* `A` of `E` over `𝓜` (`VerticalExt.Ancestry`, `Ancestry.lean`, `def:ancestry`)
assigns to every generator `W` of `E` an ancestor `ancestor(W)`, a generator of `𝓜` given with its
arity table and dimension, or none, and a generation `generation(W)`, a natural number. A *level
function* `lv` assigns a natural number to every generator of `𝓜`. For a generator `g` of `𝓜` and
a natural number `h`, a cell is *below `(g, h)`* (`VerticalExt.Ancestry.IsBelow`, `Below.lean`,
`def:below`) if every occurrence `(W, f)` of it satisfies one of three conditions: `W` is a formal
coherence; `ancestor(W)` is a generator `g'` with `lv g' < lv g`; or `ancestor(W) = g`,
`generation(W) < h` and `f` is formal. The ancestry has *bounded faces*
(`VerticalExt.Ancestry.BoundedFaces`, `BelowAlong.lean`, `def:bounds` (1)) if, for every generator
`W` with ancestor `g`, every proper face of the output `φ_W` is below `(g, generation(W))`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

open AraCoherator VerticalTable

variable {E : PresentedExt Θ}

/-- **Faces of cells below an ancestor**, part (a): faces of cells over the formal coherences (blueprint
`lem:below-faces` (a)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ`, `E` a presented
extension over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions out of `𝓐`, `Z` a complex over `E` and `m` a
natural number such that `Z` has formal faces up to dimension `m`. Let `k ≤ m` and let `z` be a `k`-cell of `Z` over
the formal coherences. Then for every `i < k` and every label `ε` the face `ε_{i,k}^* z` is over the formal
coherences. Here `cellFace Z.model.val hi ε z` is this face (`def:iterated-face`): the source face of `z` in dimension
`i` for `ε = Globe.Face.sigma`, and the target face for `ε = Globe.Face.tau`. -/
theorem isOverFormal_face (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex E.ext)
    {m : Nat} (hZ : HasFormalFacesUpTo ι Z m) {k : Nat} (hkm : k ≤ m) (z : Z.model.val.Cell k)
    (hz : IsOverFormal ι ⟨k, z⟩) {i : Nat} (hi : i < k) (ε : Globe.Face) :
    IsOverFormal ι ⟨i, cellFace Z.model.val hi ε z⟩ := by
  -- Case split on the normal form of `z` (`thm:presented-normal-form`), with no induction. The
  -- cell is first restated over all cells of `Z`, so that its normal form can be substituted for it.
  suffices hall : ∀ zz : Σ k : Nat, Z.model.val.Cell k, zz.1 ≤ m → IsOverFormal ι zz →
      ∀ (i : Nat) (hi : i < zz.1) (ε : Globe.Face), IsOverFormal ι ⟨i, cellFace Z.model.val hi ε zz.2⟩ from
    hall ⟨k, z⟩ hkm hz i hi ε
  intro zz hzm hzz i hi ε
  obtain ⟨c, hc⟩ := (E.nfMap_bijective hΘ Z).2 zz
  subst hc
  cases c with
  | inl a =>
    -- An attached cell `z_a`: the hypothesis on `Z`, applicable since `k ≤ m`; its only use.
    exact hZ a hzm i hi ε
  | inr t =>
    -- A generated cell `X[f]`: `X = ι X₀` is a formal coherence and `f` is formal
    -- (`lem:formal-generated`); the face of `φ_X` is over the formal coherences by
    -- `lem:formal-closure` (a) and `lem:formal-closure-faces`, and so is its image under `f`, the
    -- face of `X[f]`, by `lem:formal-morphisms` (a).
    obtain ⟨T, n, X, f⟩ := t
    have hzz' : IsOverFormal ι ⟨n + 1, E.generated X f⟩ := hzz
    obtain ⟨X₀, hX₀⟩ := hzz' T n X f (PresentedExt.IsSubterm.refl _)
    have hf := isFormalHom_of_isOverFormal_generated ι X f hzz'
    have hout : IsOverFormal ι ⟨n + 1, E.output X⟩ := by
      rw [← hX₀]
      exact (isOverFormal_tableRep_iff hΘ ι T _).2 ⟨_, (ι.output_gen X₀).symm⟩
    have hy := isOverFormal_tableRep_face hΘ ι T (E.output X) hout hi ε
    have happ := isOverFormal_app hΘ ι (Z' := tableRepComplex E.ext T) (Z := Z) f hf _ hy
    have hface : cellFace Z.model.val hi ε (E.generated X f)
        = f.app _ (cellFace (tableRep E.ext T).val hi ε (E.output X)) :=
      (Model.cellFace_map f hi ε (E.output X)).symm
    show IsOverFormal ι ⟨i, cellFace Z.model.val hi ε (E.generated X f)⟩
    rw [hface]
    exact happ

/-- **Images of cells over the formal coherences** (blueprint `lem:formal-images` (a)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ`, `E` a presented extension over `Θ`, `ι : 𝓐 → E` a morphism of
presented extensions out of `𝓐`, `Z` a complex over `E`, `T'` a table and `f : D^{T'} → Z` a morphism of models such
that `f(e)` is over the formal coherences for every cell `e` of `[T']`, read in `D^{T'}` as its generating cell
`(tableGen E.ext T').app k e`. Then `f(c)` is over the formal coherences for every cell `c` of `D^{T'}` over the
formal coherences. -/
theorem isOverFormal_app_of_gen (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex
    E.ext)
    {T' : Table} (f : (modelCat E.ext).Hom (tableRep E.ext T') Z.model)
    (hf : ∀ (k : Nat) (e : T'.Cells k), IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T').app k e)⟩) {k : Nat}
    (c : (tableRep E.ext T').val.Cell k) (hc : IsOverFormal ι ⟨k, c⟩) : IsOverFormal ι ⟨k, f.app _ c⟩ := by
  -- The attached cells of the representable complex of `T'` are its generating cells
  -- (`lem:representable-complex-cells`), so `f` is formal; then `lem:formal-morphisms` (a).
  have hfo : IsFormalHom ι (tableRepComplex E.ext T') f := by
    intro a
    rw [((tableRepCell_spec E.ext T').2.2 a).1]
    exact hf _ _
  exact isOverFormal_app hΘ ι (Z' := tableRepComplex E.ext T') f hfo c hc

end VerticalExt

namespace VerticalExt

variable {𝓜 E : PresentedExt Θ}

/-- **Faces of cells below an ancestor**, part (b) (blueprint `lem:below-faces` (b)). Let `Θ` be a globular
completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `lv` a level function on `𝓜`, `A` an ancestry of `E` over
`𝓜`, `ι : 𝓐 → E` a morphism of presented extensions out of `𝓐` such that `A` has bounded faces (for `lv` and `ι`), and
`Z` a complex over `E` with formal faces. Let `g` be a generator of `𝓜`, `h` a natural number and `z` a `k`-cell of
`Z` below `(g, h)` (for `lv`, `A` and `ι`). Then for every `i < k` and every label `ε` the face `ε_{i,k}^* z`, written
`cellFace Z.model.val hi ε z`, is below `(g, h)`. -/
theorem Ancestry.isBelow_face (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι)
    (Z : CellComplex E.ext) (hZ : VerticalExt.HasFormalFaces ι Z) {k : Nat} (z : Z.model.val.Cell k)
    {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (h : Nat) (hz : A.IsBelow lv ι g h ⟨k, z⟩) {i : Nat} (hi : i < k)
    (ε : Globe.Face) : A.IsBelow lv ι g h ⟨i, cellFace Z.model.val hi ε z⟩ := by
  -- Case split on the normal form of `z` (`thm:presented-normal-form`), with no induction, as
  -- in `isOverFormal_face`.
  suffices hall : ∀ zz : Σ k : Nat, Z.model.val.Cell k, A.IsBelow lv ι g h zz →
      ∀ (i : Nat) (hi : i < zz.1) (ε : Globe.Face), A.IsBelow lv ι g h ⟨i, cellFace Z.model.val hi ε zz.2⟩ from
    hall ⟨k, z⟩ hz i hi ε
  intro zz hzz i hi ε
  obtain ⟨c, hc⟩ := (E.nfMap_bijective hΘ Z).2 zz
  subst hc
  cases c with
  | inl a =>
    -- An attached cell: its face is over the formal coherences because `Z` has formal faces, hence
    -- below `(g, h)` by `lem:below-basic` (a).
    exact Ancestry.isBelow_of_isOverFormal g h _ (hZ a i hi ε)
  | inr t =>
    -- A generated cell `X[f]`: its face is `f(y)` for the face `y` of `φ_X`. The occurrences
    -- `(W', g')` of `f(y)` are split into two cases by `lem:subterms-image` (b).
    obtain ⟨T, n, X, f⟩ := t
    have hzz' : A.IsBelow lv ι g h ⟨n + 1, E.generated X f⟩ := hzz
    have hface : cellFace Z.model.val hi ε (E.generated X f)
        = f.app _ (cellFace (tableRep E.ext T).val hi ε (E.output X)) :=
      (Model.cellFace_map f hi ε (E.output X)).symm
    show A.IsBelow lv ι g h ⟨i, cellFace Z.model.val hi ε (E.generated X f)⟩
    rw [hface]
    intro T' n' W' g' hocc
    cases E.isOccurrence_image hΘ (tableRepComplex E.ext T) Z f
        ⟨i, cellFace (tableRep E.ext T).val hi ε (E.output X)⟩ W' g' hocc with
    | inr hatt =>
      -- First case: `(W', g')` is an occurrence of `f(e)` for a generating cell `e`, a member of
      -- `X[f]`, so it is an occurrence of `z`.
      obtain ⟨a, _, ha⟩ := hatt
      have hcell := ((tableRepCell_spec E.ext T).2.2 a).1
      rw [hcell] at ha
      have hm : E.IsSubterm ⟨(tableRepCell E.ext T a).1,
          f.app _ ((tableGen E.ext T).app _ (tableRepCell E.ext T a).2)⟩ ⟨n + 1, E.generated X f⟩ :=
        PresentedExt.IsSubterm.member X f (PresentedExt.IsSubterm.refl _) _
      exact hzz' T' n' W' g' (ha.trans hm)
    | inl hocc' =>
      -- Second case: `g' = f ∘ u` for an occurrence `(W', u)` of `y`. Split on the condition of
      -- `def:below` that the occurrence `(X, f)` of `z` satisfies.
      obtain ⟨u, hu, hg'⟩ := hocc'
      subst hg'
      cases hzz' T n X f (PresentedExt.IsSubterm.refl _) with
      | inl hX =>
        -- `X` is a formal coherence: `y` is over the formal coherences, as in
        -- `isOverFormal_face`, so `W'` is a formal coherence.
        obtain ⟨X₀, hX₀⟩ := hX
        have hout : AraCoherator.IsOverFormal ι ⟨n + 1, E.output X⟩ := by
          rw [← hX₀]
          exact (VerticalTable.isOverFormal_tableRep_iff hΘ ι T _).2 ⟨_, (ι.output_gen X₀).symm⟩
        exact Or.inl (VerticalTable.isOverFormal_tableRep_face hΘ ι T (E.output X) hout hi ε T' n' W' u hu)
      | inr hX =>
        cases hX with
        | inl hlow =>
          -- The ancestor of `X` is `g₁` with `lv g₁ < lv g`: `y` is below `(g₁, generation(X))`
          -- because `A` has bounded faces. So `W'` is a formal coherence, or its ancestor has level
          -- below `lv g₁`, or its ancestor is `g₁`; in the last two cases the level is below `lv g`.
          obtain ⟨T₁, n₁, g₁, hanc, hlt⟩ := hlow
          cases hFaces X g₁ hanc i hi ε T' n' W' u hu with
          | inl hf => exact Or.inl hf
          | inr hr =>
            cases hr with
            | inl hl =>
              obtain ⟨T₂, n₂, g₂, hanc₂, hlt₂⟩ := hl
              exact Or.inr (Or.inl ⟨T₂, n₂, g₂, hanc₂, Nat.lt_trans hlt₂ hlt⟩)
            | inr hs => exact Or.inr (Or.inl ⟨T₁, n₁, g₁, hs.1, hlt⟩)
        | inr hsame =>
          -- The ancestor of `X` is `g`, `generation(X) < h` and `f` is formal: `y` is below
          -- `(g, generation(X))` because `A` has bounded faces; when the ancestor of `W'` is `g`,
          -- `generation(W') < generation(X) < h` and `f ∘ u` is formal by `lem:formal-morphisms` (b).
          obtain ⟨hanc, hgen, hfor⟩ := hsame
          cases hFaces X g hanc i hi ε T' n' W' u hu with
          | inl hf => exact Or.inl hf
          | inr hr =>
            cases hr with
            | inl hl => exact Or.inr (Or.inl hl)
            | inr hs =>
              exact Or.inr (Or.inr ⟨hs.1, Nat.lt_trans hs.2.1 hgen,
                VerticalExt.IsFormalHom.comp_tableRep hΘ ι hfor hs.2.2⟩)

/-- **Images of cells below an ancestor** (blueprint `lem:below-images` (a)). Let `Θ` be a globular completion,
`𝓐`, `E` and `𝓜` presented extensions over `Θ`, `lv` a level function on `𝓜`, `A` an ancestry of `E` over `𝓜`,
`ι : 𝓐 → E` a morphism of presented extensions out of `𝓐`, `Z` a complex over `E`, `g` a generator of `𝓜` and `h` a
natural number; cells below `(g, h)` are taken for `lv`, `A` and `ι`. Let `T'` be a table and `f : D^{T'} → Z` a
morphism of models such that `f(e)` is below `(g, h)` for every cell `e` of `[T']`, read in `D^{T'}` as its generating
cell. Then `f(c)` is below `(g, h)` for every cell `c` of `D^{T'}` over the formal coherences. -/
theorem Ancestry.isBelow_app_of_gen (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex E.ext) {T' : Table}
    (f : (modelCat E.ext).Hom (tableRep E.ext T') Z.model) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (h : Nat)
    (hf : ∀ (k : Nat) (e : T'.Cells k), A.IsBelow lv ι g h ⟨k, f.app _ ((tableGen E.ext T').app k e)⟩) {k : Nat}
    (c : (tableRep E.ext T').val.Cell k) (hc : AraCoherator.IsOverFormal ι ⟨k, c⟩) :
    A.IsBelow lv ι g h ⟨k, f.app _ c⟩ := by
  -- An occurrence of `f(c)` is split into two cases by `lem:subterms-image` (b).
  intro T n W g' hocc
  cases E.isOccurrence_image hΘ (tableRepComplex E.ext T') Z f ⟨k, c⟩ W g' hocc with
  | inl h₁ =>
    -- It is `(W, f ∘ u)` for an occurrence `(W, u)` of `c`, so `W` is a formal coherence.
    obtain ⟨u, hu, _⟩ := h₁
    exact Or.inl (hc T n W u hu)
  | inr h₁ =>
    -- It is an occurrence of `f(e)` for a generating cell `e`, which is below `(g, h)`.
    obtain ⟨a, _, ha⟩ := h₁
    have hcell := ((tableRepCell_spec E.ext T').2.2 a).1
    rw [hcell] at ha
    exact hf _ _ T n W g' ha

end VerticalExt

end HomotopyHypothesis.Globular
