import HomotopyHypothesis.Globular.FillerCast
import HomotopyHypothesis.Cellular.Lift

/-!
# The extension condition with packaged cells, and a filling step after an isomorphism

This file formalizes rem:extends-packaged (a remark on an encoding), def:filler-data-precomp-iso
and lem:filling-precomp-iso of the section "Adjoining fillers" (`sec:adjoining-fillers`,
chapter/cellular/filling.tex) of the blueprint chapter "Cellular globular extensions".

Let `F : E → E'` and `G : E → D` be morphisms of globular extensions, `K = (I, p, h)` filler data
over `F`, `p_i` at the object `X_i`, `k` a family of fillers for `K` along `G`, and
`U : E' → D` a morphism. Condition (ii) of def:extends, for `U` to extend `G` along `F` carrying
`h` to `k`, compares `k_i` with the image cell `U(h_i)` read through the transport of the
equation `U(F(X_i)) = G(X_i)` (rem:extends-transport). Equivalently, `U ∘ F = G` and the packaged
cells of `U(h_i)` and `k_i` are equal (`extends_iff_cellT`, rem:extends-packaged), so that no
transport is written. In this form: if `U ∘ F = G`, then `U` extends `G` along `F`, carrying `h`
to the image fillers `U(h_i)` carried along the equation (`extends_of_eq`).

A filling step after an isomorphism is a filling step (`IsFillingBy.precompIso`,
lem:filling-precomp-iso). Let `F : X → Y` adjoin exactly the fillers of `K = (I, p, h)`, and let
`e : X₀ ≅ X` be an isomorphism of the category of globular extensions. The image of the pair
`e⁻¹(p_i)` of `X₀` under `F ∘ e` is the image of `p_i` under `F`, read along `(F ∘ e) ∘ e⁻¹ = F`
(`iso_comp_hom_inv`), so `h_i` is a filler of it; these are the carried-back filler data `K^e`
(`FillerData.precompIso`), and `F ∘ e` adjoins exactly their fillers. For a morphism `G₀ : X₀ → D`
and fillers `k_i` of the pairs `G₀(e⁻¹(p_i))`, a morphism `U : Y → D` extends `G₀` along `F ∘ e`,
carrying the `h_i` to the `k_i`, exactly when it extends `G₀ ∘ e⁻¹` along `F`, carrying the `h_i` to
the `k_i` read as fillers of the pairs `(G₀ ∘ e⁻¹)(p_i)`; the universal property of `F` then gives
that of `F ∘ e`.

## Background

Recall from Cellular/Filling.lean the filler data `FillerData F` over a morphism `F`, written
`K = (I, p, h)` (def:filler-data), the families `FillerFamily K G` of fillers for `K` along `G`
(def:filler-family), the condition `Extends K k U` that `U` extends `G` along `F`, carrying `h` to
`k` (def:extends), and the property `IsFillingBy K` that `F` adjoins exactly the fillers of `K`
(def:is-filling-by); and from Cellular/Lift.lean the image fillers `imageFillers K U`, the family
of the image cells `U(h_i)`, fillers for `K` along `U ∘ F` (def:carried-fillers). Recall from
Globular/CellTriple.lean that the packaged cell `D.cellT c` of an `n`-cell `c` at an object `y` is
the triple `(n, y, c)` (rem:packaged-cells), so that cells at objects that are equal only through
an equation are compared as equal triples; and from Globular/FillerCast.lean that `Filler.cast`
carries a filler along an equation of morphisms and keeps its packaged cell, and that
`Filler.ofComp` and `Filler.toComp` pass, with the same cell, between fillers of the image of a
pair under a composite and fillers of its iterated image (rem:filler-moves). An isomorphism
`e : X₀ ≅ X` of the category `extCat` of globular extensions (def:ext-cat) has morphisms
`e.hom : X₀ → X` and `e.inv : X → X₀` with `e.inv ∘ e.hom = id` and `e.hom ∘ e.inv = id`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The extension condition with packaged cells (blueprint rem:extends-packaged). For morphisms
`F : E → E'`, `G : E → D` and `U : E' → D` of globular extensions, filler data `K = (I, p, h)` over
`F` and a family `k` of fillers for `K` along `G`, `U` extends `G` along `F`, carrying `h` to `k`
(def:extends), if and only if `U ∘ F = G` as morphisms of globular extensions and, for every
`i ∈ I`, the packaged cells of `U(h_i)` and of `k_i` are equal (rem:packaged-cells). The two cells
lie at the objects `U(F(X_i))` and `G(X_i)`, which are equal only through the first condition; in
this form no transport morphism is written. -/
theorem extends_iff_cellT {E E' D : GlobularExtension} {F : GlobularFunctor E E'}
    (K : FillerData F) {G : GlobularFunctor E D} (k : FillerFamily K G) (U : GlobularFunctor E' D) :
    Extends K k U ↔ GlobularFunctor.comp U F = G ∧
      ∀ i : K.Index, D.cellT (U.cell (K.filler i).cell) = D.cellT (k i).cell := by
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · obtain ⟨h, hf⟩ := hU
    exact ⟨GlobularFunctor.ext h, fun i => cellT_eq_of_eqToHom _ _ _ (hf i)⟩
  · exact ⟨congrArg GlobularFunctor.functor hU.left,
      fun i => eqToHom_of_cellT_eq (hU.right i) _⟩

/-- A morphism extends every morphism equal to its composite. For morphisms `F : E → E'`,
`U : E' → D` and `G : E → D` of globular extensions with `U ∘ F = G`, and filler data
`K = (I, p, h)` over `F`, the morphism `U` extends `G` along `F`, carrying `h` to the image
fillers `U(h_i)` carried along the equation `U ∘ F = G` (rem:filler-moves). This is
lem:extends-image-fillers read along an equation; it has no blueprint node of its own. It is used,
among others, in the proofs of lem:insert-legs and lem:insert-colimit. -/
theorem extends_of_eq {E E' D : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F)
    {G : GlobularFunctor E D} (U : GlobularFunctor E' D) (h : GlobularFunctor.comp U F = G) :
    Extends K (fun j => Filler.cast h (imageFillers K U j)) U :=
  (extends_iff_cellT _ _ _).mpr ⟨h, fun j => (Filler.cast_cellT h (imageFillers K U j)).symm⟩

/-! ### A filling step after an isomorphism -/

section PrecompIso

variable {X₀ X Y : GlobularExtension} {F : GlobularFunctor X Y} (K : FillerData F)
  (e : Iso (C := extCat) X₀ X)

/-- A morphism after an isomorphism and its inverse. For an isomorphism `e : X₀ ≅ X` of the
category of globular extensions and a morphism `F : X → Y` of globular extensions,
`(F ∘ e) ∘ e⁻¹ = F`. It has no blueprint node of its own; it is used in def:filler-data-precomp-iso
and in the proof of lem:filling-precomp-iso. -/
theorem iso_comp_hom_inv : GlobularFunctor.comp (GlobularFunctor.comp F e.hom) e.inv = F :=
  congrArg (fun t => GlobularFunctor.comp F t) e.hom_inv

/-- Filler data carried back along an isomorphism (blueprint def:filler-data-precomp-iso). For a
morphism `F : X → Y` of globular extensions, filler data `K = (I, p, h)` over `F` and an
isomorphism `e : X₀ ≅ X` of the category of globular extensions, the filler data `K^e` over
`F ∘ e` with index set `I`, pairs `e⁻¹(p_i)` of `X₀`, and fillers the `h_i`, carried along the
equation `(F ∘ e)(e⁻¹(p_i)) = F(p_i)` of parallel pairs (def:filler-composite-image,
def:filler-along-equations). -/
def FillerData.precompIso : FillerData (GlobularFunctor.comp F e.hom) where
  Index := K.Index
  pair i := ParallelPair.map e.inv (K.pair i)
  filler i := Filler.ofComp (Filler.cast (iso_comp_hom_inv e).symm (K.filler i))

/-- The carried-back fillers have the packaged cells of the original ones. For a morphism
`F : X → Y` of globular extensions, filler data `K = (I, p, h)` over `F`, an isomorphism
`e : X₀ ≅ X` of the category of globular extensions and `i ∈ I`, the packaged cell of the `i`-th
filler of `K^e` is that of `h_i` (rem:packaged-cells). It has no blueprint node of its own; it is
used in the proof of lem:filling-precomp-iso. -/
theorem FillerData.precompIso_cellT (i : K.Index) :
    Y.cellT ((K.precompIso e).filler i).cell = Y.cellT (K.filler i).cell :=
  Filler.cast_cellT (iso_comp_hom_inv e).symm (K.filler i)

/-- A filling step after an isomorphism (blueprint lem:filling-precomp-iso). Let `F : X → Y` be a
morphism of globular extensions that adjoins exactly the fillers of filler data `K = (I, p, h)`
(def:is-filling-by), and let `e : X₀ ≅ X` be an isomorphism of the category of globular
extensions. Then `F ∘ e` adjoins exactly the fillers of `K^e`: the fillers `h_i` of the pairs
`e⁻¹(p_i)` of `X₀`. For `G₀ : X₀ → D` and fillers `k_i` of the pairs `G₀(e⁻¹(p_i))`, a morphism
`U : Y → D` extends `G₀` along `F ∘ e`, carrying the `h_i` to the `k_i`, exactly when it extends
`G₀ ∘ e⁻¹` along `F`, carrying the `h_i` to the `k_i` read as fillers of the pairs
`(G₀ ∘ e⁻¹)(p_i)` (rem:filler-moves); the universal property of `F` applies. The proof works with
the extension condition in the packaged form of rem:extends-packaged. -/
theorem IsFillingBy.precompIso {K : FillerData F} (hK : IsFillingBy K) :
    IsFillingBy (K.precompIso e) := by
  intro D G₀ k₀
  -- The fillers `k_i`, read as fillers of the pairs `(G₀ ∘ e⁻¹)(p_i)`; an extension along
  -- `F ∘ e` carrying `h` to `k₀` extends `G₀ ∘ e⁻¹` along `F` carrying `h` to these.
  let k : FillerFamily K (GlobularFunctor.comp G₀ e.inv) := fun i => Filler.toComp (k₀ i)
  have hback : ∀ U : GlobularFunctor Y D, Extends (K.precompIso e) k₀ U → Extends K k U := by
    intro U hU
    obtain ⟨h1, h2⟩ := (extends_iff_cellT _ _ _).mp hU
    refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun i => ?_⟩
    · exact Eq.trans (congrArg (fun t => GlobularFunctor.comp U t) (iso_comp_hom_inv e).symm)
        (congrArg (fun t => GlobularFunctor.comp t e.inv) h1)
    · exact Eq.trans (U.cellT_congr (K.precompIso_cellT e i)).symm (h2 i)
  refine ⟨?_, fun U U' hU hU' => (hK D _ k).right U U' (hback U hU) (hback U' hU')⟩
  obtain ⟨U, hU⟩ := (hK D _ k).left
  obtain ⟨h1, h2⟩ := (extends_iff_cellT _ _ _).mp hU
  refine ⟨U, (extends_iff_cellT _ _ _).mpr ⟨?_, fun i => ?_⟩⟩
  · show GlobularFunctor.comp (GlobularFunctor.comp U F) e.hom = G₀
    exact Eq.trans (congrArg (fun t => GlobularFunctor.comp t e.hom) h1)
      (congrArg (fun t => GlobularFunctor.comp G₀ t) e.inv_hom)
  · exact Eq.trans (U.cellT_congr (K.precompIso_cellT e i)) (h2 i)

end PrecompIso

end HomotopyHypothesis.Globular
