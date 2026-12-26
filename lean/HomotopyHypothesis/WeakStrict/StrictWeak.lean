import HomotopyHypothesis.WeakStrict.Notions
import HomotopyHypothesis.Globular.Correct
import HomotopyHypothesis.Cellular.Objects
import HomotopyHypothesis.Cellular.Lift

/-!
# Strict implies weak for filling extensions

This file formalizes `thm:strict-weak-filling` and `rem:no-cylinder` of the blueprint section
"Strict implies weak" (`sec:strict-weak`, chapter/weakstrict/strictweak.tex) of the chapter
"Weak and strict": a morphism that adjoins exactly the fillers of filler data adjoins them up to
two-cells.

Let `K` be filler data over a morphism `F : E → E'` of globular extensions, with pairs `p_j` of `E`
at the objects `S_j` and fillers `φ_j` of the image pairs `F(p_j)`. If `F` adjoins exactly the
fillers of `K`, it adjoins them up to two-cells (`isWeakFillingBy_of_isFillingBy`); there is no
hypothesis on `E`.

Existence: for a morphism `G : E → D` and a family `k` of fillers `k_j` of the image pairs
`G(p_j)`, the strict extension `U : E' → D`, with `U ∘ F = G` and `U(φ_j) = k_j`, carries the
fillers of `K` to `k` with the two-cell of the equation `U ∘ F = G` (`def:two-cell-of-equation`).
Uniqueness: let `α : U ∘ F ⇒ G` and `α' : U' ∘ F ⇒ G` be two-cells that carry the fillers of `K`
to `k`. The morphism `F` is bijective on objects (`lem:filling-bijective`). Correcting `U'`
along `F` by the two-cell `δ = α⁻¹ ∘ α' : U' ∘ F ⇒ U ∘ F` (`lem:correction`) gives a morphism
`M' : E' → D` with `M' ∘ F = U ∘ F` and a two-cell `β : U' ⇒ M'` with `β_{F(x)} = δ_x` for every
object `x` of `E`. Then `M'(φ_j) = β_{F(S_j)} ∘ U'(φ_j) = α_{S_j}⁻¹ ∘ α'_{S_j} ∘ U'(φ_j)`, which
is `α_{S_j}⁻¹ ∘ k_j = U(φ_j)`, read through `M'(F(S_j)) = U(F(S_j))`. So `M'` and `U` both extend
`U ∘ F` along `F`, carrying the fillers `φ_j` to their images `U(φ_j)`, and the strict uniqueness
gives `M' = U`.
Hence `β` joins `U'` to `U`.

The proof uses no cylinder, that is, no globular extension of the isomorphisms of `D` through
which two-cells into `D` become morphisms: the correction along `F` replaces it
(`rem:no-cylinder`).

## Background

Recall from Cellular/Filling.lean that filler data `K` over `F : E → E'` (`FillerData F`,
`def:filler-data`) consists of pairs `K.pair j` of `E` and fillers `K.filler j` of their images
under `F`; that `U : E' → D` extends `G : E → D` along `F`, carrying the fillers of `K` to a
family `k` (`Extends K k U`, `def:extends`), when `U ∘ F = G` and `U` carries each filler
`K.filler j` to `k j`, read through the identification of objects that the equation gives; and
that `F` adjoins exactly the fillers of `K` (`IsFillingBy K`, `def:is-filling-by`) when every
morphism `G` out of `E` with a family `k` of fillers of the image pairs has exactly one such
extension. The weak notions (`CarriesFillers`, `def:carries-fillers`; `IsWeakFillingBy`,
`def:weak-filling`) are those of WeakStrict/Notions.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Strict implies weak for filling extensions** (blueprint `thm:strict-weak-filling`). For
filler data `K` over a morphism `F : E → E'` of globular extensions, if `F` adjoins exactly the
fillers of `K` (`def:is-filling-by`), then `F` adjoins the fillers of `K` up to two-cells
(`def:weak-filling`). There is no hypothesis on `E`. The existence half takes the strict
extension with the two-cell of its equation. The uniqueness half corrects one of the two
morphisms along `F`, which is bijective on objects (`lem:filling-bijective`, `lem:correction`),
until it agrees with the other after `F` and on the fillers; the strict uniqueness then makes
them equal. -/
theorem isWeakFillingBy_of_isFillingBy {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    {K : FillerData F} (hK : IsFillingBy K) : IsWeakFillingBy K := by
  intro D G k
  refine ⟨?_, fun U U' α α' hα hα' => ?_⟩
  · -- Existence: the strict extension, with the two-cell of its equation.
    refine Exists.elim (hK D G k).left (fun U hU => Exists.elim hU (fun h hfill => ?_))
    refine ⟨U, TwoCell.ofEq (GlobularFunctor.ext h), fun j => ?_⟩
    refine Eq.trans (congrArg (fun t => D.cat.comp t (U.cell (K.filler j).cell))
      (TwoCell.ofEq_app (GlobularFunctor.ext h) (K.pair j).obj)) ?_
    exact hfill j
  · -- Uniqueness: correct `U'` along `F` by `α'` followed by `α⁻¹`. The corrected morphism
    -- extends `U ∘ F` with the fillers `U(φ_j)`, so it is `U`.
    have hFi : Function.Injective F.functor.obj := IsFilling.obj_injective ⟨K, hK⟩
    have hFs : Function.Surjective F.functor.obj := IsFilling.obj_surjective ⟨K, hK⟩
    obtain ⟨M', hM'F, β, hβ⟩ := exists_comp_eq_twoCell hFi hFs U' (GlobularFunctor.comp U F)
      (α'.trans α.symm)
    have hext : Extends K (imageFillers K U) M' := by
      refine ⟨congrArg GlobularFunctor.functor hM'F, fun j => ?_⟩
      -- The cell condition of `β` at the filler, then the two carrying conditions.
      show D.cat.comp (eqToHom _) (M'.cell (K.filler j).cell) = U.cell (K.filler j).cell
      refine Eq.trans (congrArg (fun t => D.cat.comp (eqToHom _) t)
        (β.cell (K.filler j).cell).symm) ?_
      refine Eq.trans (D.cat.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => D.cat.comp t (U'.cell (K.filler j).cell))
        (hβ (K.pair j).obj)) ?_
      show D.cat.comp (D.cat.comp (α.iso.app (K.pair j).obj).inv (α'.app (K.pair j).obj))
        (U'.cell (K.filler j).cell) = U.cell (K.filler j).cell
      refine Eq.trans (D.cat.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => D.cat.comp (α.iso.app (K.pair j).obj).inv t)
        (Eq.trans (hα' j) (hα j).symm)) ?_
      refine Eq.trans (D.cat.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => D.cat.comp t (U.cell (K.filler j).cell))
        (α.iso.app (K.pair j).obj).inv_hom) ?_
      exact D.cat.id_comp _
    have hM'U : M' = U :=
      (hK D (GlobularFunctor.comp U F) (imageFillers K U)).right M' U hext
        (extends_imageFillers K U)
    rw [hM'U] at β
    exact ⟨β.symm⟩

end HomotopyHypothesis.Globular
