import HomotopyHypothesis.WeakStrict.StrictTower
import HomotopyHypothesis.WeakStrict.ColimitClasses
import HomotopyHypothesis.Globular.ReindexReflect
import HomotopyHypothesis.Prerequisites.ChainColimitUnique

/-!
# Weak is essentially strict

This file formalizes `thm:weak-strict` of the blueprint section "Weak is essentially strict"
(`sec:weak-essential`, chapter/weakstrict/essential.tex) of the chapter "Weak and strict": out
of a tabular globular extension, a weakly relative cellular class is the class of a relative
cellular morphism followed by an isomorphism up to two-cells.

Let `E` be a tabular globular extension and `f : E → E'` a weakly relative cellular class
(`def:weakly-rel-cellular`): the leg at `0` of a weak colimit `cc`, with vertex `E'`, of an
omega-chain `c` up to two-cells starting at `E` whose steps are classes of weak filling
extensions. Then `f = w ∘ [F']` for a relative cellular morphism `F' : E → E''` and an
isomorphism `w : E'' ≅ E'` of the category of globular extensions up to two-cells
(`exists_relCellular_of_isWeaklyRelCellular`). The proof has five steps.
1. The strict tower `T` over `c`, with the comparisons `[W_n]`, an isomorphism of chains from the
   chain of classes of `T` to `c` (`rem:weak-strict-tower`, WeakStrict/StrictTower.lean).
2. The weak colimit read over the strict tower: the cocone `e` with legs `cc_n ∘ [W_n]` over the
   chain of classes of `T` is a weak colimit (`lem:chain-colimit-of-chain-iso`), with `e_0 = f`.
3. Rectification into the image. For a representative `F : E → E'` of `f`, let `L = im F` be its
   image, with `F = P ∘ I` for the factor `I : E → L` and the comparison `P : L → E'`
   (`def:image-factorization`); `P` reflects fillers, as the comparison of a re-indexing
   (`lem:image-comparison`). Rectification (`lem:rectify`) gives a cocone `d` of globular
   extensions over `T` with vertex `L`, with `d_0 = I` and `[P ∘ d_n] = e_n` for every `n`.
4. `[P]` is an isomorphism up to two-cells. The weak colimit `e` gives a class `q : E' → L` with
   `q ∘ e_n = [d_n]` for every `n`; then `[P] ∘ q = [id_{E'}]` by the uniqueness of mediating
   classes (`lem:chain-colimit-hom-ext`), and `q ∘ [P] = [id_L]` since the comparison of a
   re-indexing with a right inverse up to two-cells is an isomorphism up to two-cells
   (`lem:image-comparison`). So `w = [P]` is an isomorphism, and the cocone of the classes `[d_n]`,
   which is `e` pushed along `w⁻¹` (`lem:chain-cocone-ext`), is a weak colimit
   (`lem:chain-colimit-push`).
5. Strictness. The bottom leg `d_0 = I` is bijective on objects and the steps of `T` are
   surjective on objects, so `d` is a colimit cocone of globular extensions
   (`lem:weak-colimit-strict`). Hence `F' = I` is relative cellular, presented by `T` and `d`, and
   `w ∘ [I] = [P ∘ I] = [F] = f`.

No colimit of a chain of globular extensions is constructed: the strict colimit is the image of a
representative of `f`, shown to be a colimit by `lem:weak-colimit-strict`. The image is used only in
this proof, through `def:image-factorization` and the statements of Globular/ReindexReflect.lean
about it: the factorization `F = P ∘ I` and the factor `I` bijective on objects
(`lem:image-factor`), and the comparison `P` reflecting fillers and invertible up to two-cells when
it has a right inverse up to two-cells (`lem:image-comparison`, the cases of
`lem:reindex-reflects-fillers` and `lem:reindex-iso` for the image). No statement mentions it.

## Background

Recall from Prerequisites/Chain.lean the chains (`ChainFrom`, `def:chain`), their cocones
(`CoconeAt`, `def:chain-cocone`, with legs `leg n` and the equations `leg_step`), colimit cocones
(`IsColimit`, `def:chain-colimit`), and a cocone pushed along a morphism of its vertex (`push`,
`def:chain-cocone-push`); from Prerequisites/ChainIso.lean a cocone read along an isomorphism of
chains (`ChainFrom.CoconeAt.ofChainIso`), which is a colimit cocone when the given one is
(`ChainFrom.CoconeAt.IsColimit.ofChainIso`, `lem:chain-colimit-of-chain-iso`), and cocones with
equal legs (`ChainFrom.CoconeAt.ext'`). The category of globular extensions up to two-cells
(`extClassCat`, `def:ext-up-to`), the classes `[F]` (`F.cls`), with `[G] ∘ [F] = [G ∘ F]`
(`extClassCat_comp_cls`), representatives (`ExtClass.exists_rep`) and the chain and cocone of
classes (`c.cls`, `d.cls`, `def:class-functor`) are those of Globular/ClassCat.lean. The image
`im F` (`imageExt`), its factor `imageIncl` and its comparison `imageComparison` are those of
Globular/ReindexReflect.lean, with the factorization (`imageComparison_comp_imageIncl`), the
factor bijective on objects (`imageIncl_obj_injective`, `imageIncl_obj_surjective`), and the
comparison reflecting fillers and invertible up to two-cells when it has a right inverse up to
two-cells (`imageComparison_reflectsFillers`, `imageComparison_iso_of_rightInverse`). A
presentation of a relative cellular morphism (`RelCellular`, `def:rel-cellular`) is a cellular tower
with a colimit cocone whose leg at `0` is the morphism (Cellular/Tower.lean); `ReflectsFillers`
and `exists_rectified` are those of WeakStrict/Rectify.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Weak is essentially strict** (blueprint `thm:weak-strict`). Let `E` be a tabular
globular extension (`def:tabular`), `E'` a globular extension and `f : E → E'` a weakly relative
cellular class (`def:weakly-rel-cellular`). Then there are a globular extension `E''`, a relative
cellular morphism `F' : E → E''` (`def:is-rel-cellular`) and an isomorphism `w : E'' ≅ E'` of the
category of globular extensions up to two-cells (`def:ext-up-to`) with `w ∘ [F'] = f`. -/
theorem exists_relCellular_of_isWeaklyRelCellular {E E' : GlobularExtension} (hE : IsTabular E)
    {f : ExtClass E E'} (hf : f.IsWeaklyRelCellular) :
    ∃ (E'' : GlobularExtension) (F' : GlobularFunctor E E'') (w : Iso (C := extClassCat) E'' E'),
      IsRelativeCellular F' ∧ extClassCat.comp w.hom F'.cls = f := by
  refine Exists.elim hf (fun c hc => Exists.elim hc (fun cc hcc => ?_))
  let T := strictTower c hcc.left
  -- Steps 1 and 2: the weak colimit, read over the strict tower.
  let e : (ChainFrom.cls T.chain).CoconeAt E' :=
    cc.ofChainIso (strictIso c hcc.left) (strictIso_step c hcc.left)
  have he : e.IsColimit :=
    ChainFrom.CoconeAt.IsColimit.ofChainIso (strictIso c hcc.left) (strictIso_step c hcc.left)
      hcc.right.left
  -- Step 3: the image factorization of a representative of the bottom leg, and rectification.
  refine Exists.elim (ExtClass.exists_rep f) (fun F hF => ?_)
  let L := imageExt F
  let P := imageComparison F
  have hP : ReflectsFillers P := fun q φ => imageComparison_reflectsFillers F q φ
  have h₀ : (GlobularFunctor.comp P (imageIncl F)).cls = e.leg 0 :=
    Eq.trans (congrArg GlobularFunctor.cls (imageComparison_comp_imageIncl F))
      (Eq.trans hF (Eq.trans hcc.right.right.symm (extClassCat.comp_id _).symm))
  refine Exists.elim (exists_rectified T P hP e (imageIncl F) h₀) (fun d hd => ?_)
  -- Step 4: the comparison `P` is an isomorphism up to two-cells.
  refine Exists.elim (he L (ChainFrom.CoconeAt.cls d)) (fun q hq => ?_)
  have hPq : extClassCat.comp P.cls q = extClassCat.id E' := by
    refine ChainFrom.CoconeAt.IsColimit.hom_ext he _ _ (fun n => ?_)
    refine Eq.trans (extClassCat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => extClassCat.comp P.cls t) (hq.left n)) ?_
    exact Eq.trans (hd.right n) (extClassCat.id_comp _).symm
  refine Exists.elim (ExtClass.exists_rep q) (fun Q hQ => ?_)
  have hJ : Joined (GlobularFunctor.comp P Q) (GlobularFunctor.id E') := by
    refine (GlobularFunctor.cls_eq_iff _ _).mp ?_
    exact Eq.trans (congrArg (fun t => extClassCat.comp P.cls t) hQ) hPq
  have hJ' := imageComparison_iso_of_rightInverse F Q hJ
  let w : Iso (C := extClassCat) L E' :=
    { hom := P.cls, inv := q
      inv_hom := Eq.trans (congrArg (fun t => extClassCat.comp t P.cls) hQ.symm)
        (Quotient.sound hJ')
      hom_inv := hPq }
  -- Step 5: the strict cocone is a colimit up to two-cells, hence a colimit.
  have hdc : (ChainFrom.CoconeAt.cls d).IsColimit := by
    have heq : ChainFrom.CoconeAt.cls d = e.push q :=
      ChainFrom.CoconeAt.ext' (fun n => (hq.left n).symm)
    rw [heq]
    exact he.push (Iso.symm w)
  have hds : d.IsColimit :=
    isColimit_of_isWeakColimit_cls hE T.chain T.step_surjective
      (by rw [hd.left]; exact imageIncl_obj_injective F)
      (by rw [hd.left]; exact imageIncl_obj_surjective F) hdc
  refine ⟨L, imageIncl F, w, ⟨⟨T, d, hd.left, hds⟩⟩, ?_⟩
  -- `w ∘ [I] = [P ∘ I] = [F] = f`.
  exact Eq.trans (extClassCat_comp_cls P (imageIncl F))
    (Eq.trans (congrArg GlobularFunctor.cls (imageComparison_comp_imageIncl F)) hF)

end HomotopyHypothesis.Globular
