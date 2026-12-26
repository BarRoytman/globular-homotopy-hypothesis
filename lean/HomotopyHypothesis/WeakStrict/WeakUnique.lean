import HomotopyHypothesis.WeakStrict.Notions
import HomotopyHypothesis.Globular.FillerCast
import HomotopyHypothesis.Globular.ClassIso

/-!
# Uniqueness of weak filling extensions, and precomposition with an equivalence

This file formalizes `lem:weak-filling-unique`, `def:filler-data-precomp` and
`lem:weak-filling-precomp` of the blueprint section "The weak notions" (`sec:weak-notions`,
chapter/weakstrict/notions.tex) of the chapter "Weak and strict".

Uniqueness (`weakFilling_unique`). Let `p_j` be parallel pairs of a globular extension `X`, let
`G : X → Y` adjoin up to two-cells fillers `φ_j` of the image pairs `G(p_j)`, and let
`G' : X → Y'` adjoin up to two-cells fillers `φ'_j` of the image pairs `G'(p_j)`. Then there are
morphisms `w : Y → Y'` and `w' : Y' → Y` with `w ∘ G` joined to `G'`, `w' ∘ w` joined to `id_Y`
and `w ∘ w'` joined to `id_{Y'}`. The existence half for `G`, against `G'` with the fillers `φ'`,
gives `w` and a two-cell `w ∘ G ⇒ G'` carrying `φ` to `φ'`, and the existence half for `G'` gives
`w'` in the same way. The round trip `w' ∘ w`, with the composite two-cell, carries `φ` to itself,
and so does `id_Y` with the identity two-cell; the uniqueness half for `G` joins them. The other
round trip is symmetric. There is no hypothesis on `X`.

Precomposition with an equivalence (`IsWeakFillingBy.precomp`). Let `G : X → Y` adjoin up to
two-cells the fillers of filler data `K`, with pairs `p_j` at the objects `S_j` and fillers `φ_j`,
and let `V : X₀ → X` and `V' : X → X₀` be morphisms with two-cells `η : V' ∘ V ⇒ id_{X₀}` and
`ε : V ∘ V' ⇒ id_X`. Then `G ∘ V` adjoins up to two-cells the fillers `G(ε_{S_j})⁻¹ ∘ φ_j` of the
images of the pairs `V'(p_j)` of `X₀` (`FillerData.precomp`). The proof first assumes the
triangle identity `η_{V'(x)} = V'(ε_x)` for every object `x` of `X`
(`IsWeakFillingBy.precomp_of_triangle`), and then obtains it by replacing `η` with the adjusted
unit (`def:adjusted-unit`, `lem:adjusted-unit`), so that there is no hypothesis on `X` or `X₀`.
Existence: for a morphism `H : X₀ → D` and fillers `k_j` of the image pairs `H(V'(p_j))`, the
existence half for `G` against `H ∘ V'` gives a morphism `U` and a two-cell
`α : U ∘ G ⇒ H ∘ V'` carrying `φ` to `k`; the two-cell `(Hη) ∘ (αV) : U ∘ G ∘ V ⇒ H` carries
the moved fillers to `k`, by naturality of `α` at `ε_{S_j}⁻¹` and the triangle identity at
`S_j`. Uniqueness: a two-cell `β : U ∘ G ∘ V ⇒ H`
carrying the moved fillers to `k` gives the two-cell `(βV') ∘ (UGε)⁻¹ : U ∘ G ⇒ H ∘ V'` carrying
the fillers `φ_j` to `k`, and the uniqueness half for `G` applies.

## Background

Recall from Cellular/Filling.lean that filler data `K` over `G : X → Y` (`FillerData G`,
`def:filler-data`) consists of an index type, parallel pairs `K.pair j` of `X` at the objects
`(K.pair j).obj` and fillers `K.filler j` of the image pairs `G(K.pair j)` (`ParallelPair.map`,
`def:image-pair`); the filler data with index type `I`, pairs `pair` and fillers `φ` is written
`⟨I, pair, φ⟩`. A filler (`Filler`, `def:filler`) has a cell `φ.cell`. Two-cells (`TwoCell`,
`def:two-cell`) have components `α.app x`, with inverses `(α.iso.app x).inv`; the whiskered
two-cells `αK` and `Hα` of `def:two-cell-whiskering` are `α.whiskerRight K` and `α.whiskerLeft H`
(Globular/Whisker.lean). A filler moves back along a two-cell (`Filler.backAlong`), and a filler
of the image of a pair under a composite `A ∘ B` is a filler of the iterated image, and conversely
(`Filler.ofComp`, `Filler.toComp`), with the same cells (`rem:filler-moves`,
Globular/FillerCast.lean). The adjusted unit `TwoCell.adjUnit` of `def:adjusted-unit` is that of
Globular/ClassIso.lean. The weak notions (`CarriesFillers`, `def:carries-fillers`;
`IsWeakFillingBy`, `def:weak-filling`) and "joined" (`Joined`, `def:joined`) are those of
WeakStrict/Notions.lean and Globular/Whisker.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### Uniqueness of weak filling extensions -/

/-- **Uniqueness of weak filling extensions** (blueprint `lem:weak-filling-unique`). Let `X` be
a globular extension, `I` a type and `p_j` (`j ∈ I`) parallel pairs of `X`. Let `G : X → Y` and
`G' : X → Y'` be morphisms of globular extensions, `φ_j` fillers of the image pairs `G(p_j)` and
`φ'_j` fillers of the image pairs `G'(p_j)`, such that `G` adjoins the fillers `φ_j` up to
two-cells and `G'` adjoins the fillers `φ'_j` up to two-cells (`def:weak-filling`). Then there are
morphisms `w : Y → Y'` and `w' : Y' → Y` such that `w ∘ G` is joined to `G'`, `w' ∘ w` is joined
to `id_Y` and `w ∘ w'` is joined to `id_{Y'}`. There is no hypothesis on `X`. -/
theorem weakFilling_unique {X Y Y' : GlobularExtension} {I : Type} {pair : I → ParallelPair X}
    {G : GlobularFunctor X Y} {G' : GlobularFunctor X Y'}
    (φ : (j : I) → Filler Y (ParallelPair.map G (pair j)))
    (φ' : (j : I) → Filler Y' (ParallelPair.map G' (pair j)))
    (h : IsWeakFillingBy (⟨I, pair, φ⟩ : FillerData G))
    (h' : IsWeakFillingBy (⟨I, pair, φ'⟩ : FillerData G')) :
    ∃ (w : GlobularFunctor Y Y') (w' : GlobularFunctor Y' Y),
      Joined (GlobularFunctor.comp w G) G' ∧
        Joined (GlobularFunctor.comp w' w) (GlobularFunctor.id Y) ∧
        Joined (GlobularFunctor.comp w w') (GlobularFunctor.id Y') := by
  refine Exists.elim (h Y' G' φ').left (fun w hw => Exists.elim hw (fun α hα => ?_))
  refine Exists.elim (h' Y G φ).left (fun w' hw' => Exists.elim hw' (fun α' hα' => ?_))
  -- The two round trips carry the fillers to themselves, as the identities do.
  have hround : ∀ {A B : GlobularExtension} {GA : GlobularFunctor X A} {GB : GlobularFunctor X B}
      (ψA : (j : I) → Filler A (ParallelPair.map GA (pair j)))
      (ψB : (j : I) → Filler B (ParallelPair.map GB (pair j)))
      (u : GlobularFunctor A B) (u' : GlobularFunctor B A)
      (β : TwoCell (GlobularFunctor.comp u GA) GB) (β' : TwoCell (GlobularFunctor.comp u' GB) GA),
      CarriesFillers (⟨I, pair, ψA⟩ : FillerData GA) ψB β →
      CarriesFillers (⟨I, pair, ψB⟩ : FillerData GB) ψA β' →
      CarriesFillers (U := GlobularFunctor.comp u' u) (⟨I, pair, ψA⟩ : FillerData GA) ψA
        ((β.whiskerLeft u').trans β') := by
    intro A B GA GB ψA ψB u u' β β' hβ hβ' j
    show A.cat.comp (A.cat.comp (β'.app _) (u'.functor.map (β.app _)))
      ((GlobularFunctor.comp u' u).cell (ψA j).cell) = (ψA j).cell
    refine Eq.trans (A.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => A.cat.comp (β'.app _) t)
      (Eq.trans (congrArg (fun t => A.cat.comp (u'.functor.map (β.app _)) t)
        (GlobularFunctor.comp_cell u' u _)) (GlobularFunctor.cell_postcomp u' (β.app _) _).symm)) ?_
    refine Eq.trans (congrArg (fun t => A.cat.comp (β'.app _) (u'.cell t)) (hβ j)) ?_
    exact hβ' j
  have hid : ∀ {A : GlobularExtension} {GA : GlobularFunctor X A}
      (ψA : (j : I) → Filler A (ParallelPair.map GA (pair j))),
      CarriesFillers (⟨I, pair, ψA⟩ : FillerData GA) ψA
        (TwoCell.refl (GlobularFunctor.comp (GlobularFunctor.id A) GA)) := by
    intro A GA ψA j
    exact Eq.trans (A.cat.id_comp _) (GlobularFunctor.id_cell A _)
  refine ⟨w, w', ⟨α⟩, ?_, ?_⟩
  · exact (h Y G φ).right _ _ _ _ (hround φ φ' w w' α α' hα hα') (hid φ)
  · exact (h' Y' G' φ').right _ _ _ _ (hround φ' φ w' w α' α hα' hα) (hid φ')

/-! ### Weak filling extensions precomposed with an equivalence -/

section Precomp

variable {X₀ X Y : GlobularExtension} {G : GlobularFunctor X Y} (K : FillerData G)
  (V : GlobularFunctor X₀ X) (V' : GlobularFunctor X X₀)

/-- **Filler data carried back along an equivalence** (blueprint `def:filler-data-precomp`).
For filler data `K` over a morphism `G : X → Y` of globular extensions, with pairs `p_j` of `X`
at the objects `S_j` and fillers `φ_j` of the image pairs `G(p_j)`, morphisms `V : X₀ → X` and
`V' : X → X₀`, and a two-cell `ε : V ∘ V' ⇒ id_X`: the filler data over `G ∘ V` with the pairs
`V'(p_j)` of `X₀` and the fillers `G(ε_{S_j})⁻¹ ∘ φ_j` of their images under `G ∘ V`. The filler
`φ_j` is moved back along the whiskered two-cell `Gε : G ∘ V ∘ V' ⇒ G`
(`def:two-cell-whiskering`, `def:filler-back-along`) and then read as a filler of the image of
`V'(p_j)` under `G ∘ V` (`def:filler-composite-image`). -/
def FillerData.precomp (ε : TwoCell (GlobularFunctor.comp V V') (GlobularFunctor.id X)) :
    FillerData (GlobularFunctor.comp G V) where
  Index := K.Index
  pair j := ParallelPair.map V' (K.pair j)
  filler j := Filler.ofComp (A := GlobularFunctor.comp G V) (B := V')
    (Filler.backAlong (ε.whiskerLeft G) (K.filler j))

/-- The cell of the `j`-th filler of the filler data carried back along an equivalence is
`G(ε_{S_j}⁻¹) ∘ φ_j`, by definition (`def:filler-data-precomp`; no blueprint node of its
own). -/
theorem FillerData.precomp_cell (ε : TwoCell (GlobularFunctor.comp V V') (GlobularFunctor.id X))
    (j : K.Index) : ((K.precomp V V' ε).filler j).cell
      = Y.cat.comp (G.functor.map (ε.iso.app (K.pair j).obj).inv) (K.filler j).cell := rfl

/-- A weak filling extension precomposed with an equivalence whose unit satisfies a triangle
identity. Let `K` be filler data over a morphism `G : X → Y` of globular extensions that `G`
adjoins up to two-cells (`def:weak-filling`), let `V : X₀ → X` and `V' : X → X₀` be morphisms,
and let `η : V' ∘ V ⇒ id_{X₀}` and `ε : V ∘ V' ⇒ id_X` be two-cells with `η_{V'(x)} = V'(ε_x)` for
every object `x` of `X`. Then `G ∘ V` adjoins up to two-cells the fillers of the filler data
`K.precomp V V' ε` over `G ∘ V`. No blueprint node of its own: it is the main step of the proof
of `lem:weak-filling-precomp`. -/
theorem IsWeakFillingBy.precomp_of_triangle (hK : IsWeakFillingBy K)
    (η : TwoCell (GlobularFunctor.comp V' V) (GlobularFunctor.id X₀))
    (ε : TwoCell (GlobularFunctor.comp V V') (GlobularFunctor.id X))
    (htri : ∀ x : X.cat.Obj, η.app (V'.obj x) = V'.functor.map (ε.app x)) :
    IsWeakFillingBy (K.precomp V V' ε) := by
  intro D H k
  let k' : FillerFamily K (GlobularFunctor.comp H V') := fun j => Filler.toComp (k j)
  refine ⟨?_, fun U₁ U₂ β₁ β₂ hβ₁ hβ₂ => ?_⟩
  · refine Exists.elim (hK D (GlobularFunctor.comp H V') k').left
      (fun U hU => Exists.elim hU (fun α hα => ?_))
    let β : TwoCell (GlobularFunctor.comp U (GlobularFunctor.comp G V)) H :=
      (α.whiskerRight V).trans (η.whiskerLeft H)
    refine ⟨U, β, fun j => ?_⟩
    have hη : η.app (V'.obj (K.pair j).obj) = V'.functor.map (ε.app (K.pair j).obj) :=
      htri (K.pair j).obj
    let S := (K.pair j).obj
    let e := ε.iso.app S
    have hnat := α.iso.naturality e.inv
    show D.cat.comp (D.cat.comp (H.functor.map (η.app (V'.obj S))) (α.app (V.obj (V'.obj S))))
        (U.cell (Y.cat.comp (G.functor.map e.inv) (K.filler j).cell)) = (k j).cell
    refine Eq.trans (D.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp (H.functor.map (η.app (V'.obj S))) t)
      (congrArg (fun t => D.cat.comp (α.app (V.obj (V'.obj S))) t)
        (GlobularFunctor.cell_postcomp U (G.functor.map e.inv) (K.filler j).cell))) ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp (H.functor.map (η.app (V'.obj S))) t)
      (D.cat.assoc _ _ _).symm) ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp (H.functor.map (η.app (V'.obj S)))
      (D.cat.comp t (U.cell (K.filler j).cell))) hnat) ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp (H.functor.map (η.app (V'.obj S))) t)
      (D.cat.assoc _ _ _)) ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp (H.functor.map (η.app (V'.obj S)))
      (D.cat.comp (H.functor.map (V'.functor.map e.inv)) t)) (hα j)) ?_
    refine Eq.trans (D.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp t (k j).cell)
      (H.functor.map_comp (η.app (V'.obj S)) (V'.functor.map e.inv)).symm) ?_
    have hid : X₀.cat.comp (η.app (V'.obj S)) (V'.functor.map e.inv) = X₀.cat.id _ := by
      rw [hη]
      exact Eq.trans (V'.functor.map_comp e.hom e.inv).symm
        (Eq.trans (congrArg V'.functor.map e.hom_inv) (V'.functor.map_id _))
    refine Eq.trans (congrArg (fun t => D.cat.comp (H.functor.map t) (k j).cell) hid) ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp t (k j).cell) (H.functor.map_id _)) ?_
    exact D.cat.id_comp _
  · let α₁ : TwoCell (GlobularFunctor.comp U₁ G) (GlobularFunctor.comp H V') :=
      ((ε.whiskerLeft (GlobularFunctor.comp U₁ G)).symm).trans (β₁.whiskerRight V')
    let α₂ : TwoCell (GlobularFunctor.comp U₂ G) (GlobularFunctor.comp H V') :=
      ((ε.whiskerLeft (GlobularFunctor.comp U₂ G)).symm).trans (β₂.whiskerRight V')
    have hc : ∀ (U : GlobularFunctor Y D)
        (β : TwoCell (GlobularFunctor.comp U (GlobularFunctor.comp G V)) H),
        CarriesFillers (K.precomp V V' ε) k β →
        CarriesFillers (U := U) K k'
          (((ε.whiskerLeft (GlobularFunctor.comp U G)).symm).trans (β.whiskerRight V')) := by
      intro U β hβ j
      show D.cat.comp (D.cat.comp (β.app (V'.obj (K.pair j).obj))
          (U.functor.map (G.functor.map (ε.iso.app (K.pair j).obj).inv)))
          (U.cell (K.filler j).cell) = (k j).cell
      refine Eq.trans (D.cat.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => D.cat.comp (β.app (V'.obj (K.pair j).obj)) t)
        (GlobularFunctor.cell_postcomp U _ _).symm) ?_
      exact hβ j
    exact (hK D (GlobularFunctor.comp H V') k').right U₁ U₂ α₁ α₂ (hc U₁ β₁ hβ₁) (hc U₂ β₂ hβ₂)

/-- **A weak filling extension after an equivalence** (blueprint `lem:weak-filling-precomp`).
Let `K` be filler data over a morphism `G : X → Y` of globular extensions, with pairs `p_j` of `X`
at the objects `S_j` and fillers `φ_j` of the image pairs `G(p_j)`, that `G` adjoins up to
two-cells (`def:weak-filling`). Let `V : X₀ → X` and `V' : X → X₀` be morphisms and
`η : V' ∘ V ⇒ id_{X₀}` and `ε : V ∘ V' ⇒ id_X` two-cells. Then `G ∘ V` adjoins up to two-cells
the fillers `G(ε_{S_j})⁻¹ ∘ φ_j` of the images of the pairs `V'(p_j)` of `X₀` (the filler data
`K.precomp V V' ε`). There is no hypothesis on `X` or `X₀`: the triangle identity the proof needs
holds for the adjusted unit (`lem:adjusted-unit`). -/
theorem IsWeakFillingBy.precomp (hK : IsWeakFillingBy K)
    (η : TwoCell (GlobularFunctor.comp V' V) (GlobularFunctor.id X₀))
    (ε : TwoCell (GlobularFunctor.comp V V') (GlobularFunctor.id X)) :
    IsWeakFillingBy (K.precomp V V' ε) :=
  IsWeakFillingBy.precomp_of_triangle K V V' hK (TwoCell.adjUnit V V' η ε) ε
    (TwoCell.adjUnit_triangle V V' η ε)

end Precomp

end HomotopyHypothesis.Globular
