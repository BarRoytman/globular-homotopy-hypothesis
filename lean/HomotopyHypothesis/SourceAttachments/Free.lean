import HomotopyHypothesis.SourceAttachments.Existence
import HomotopyHypothesis.PresentedComplexes.FreeStages

/-!
# Free models of attachments along sources

This file formalizes the first part of the section "Free models" (`sec:sourceattach-free`) of the
blueprint chapter "Attaching cells along their sources" (`ch:sourceattach`): source data of a
restriction read in the presheaf (`SourceData.ofRestrict`, `def:source-data-read`), and free
models of an attachment along sources (`AttachesAlongSources.freeLift`,
`lem:free-source-attachment`). Let `σ : E → E'` be a morphism of globular extensions, `i : X → X'`
an attachment of cells `c_a` along source data `K`, and let `η_X : X → σ^*F_X` and
`η_{X'} : X' → σ^*F_{X'}` exhibit free models along `σ`. The factorization
`F(i) = lift(η_{X'} ∘ i) : F_X → F_{X'}` through `η_X` attaches the cells `η_{X'}(c_a)`, read in
`F_{X'}`, along the source data `η_X(K)`, read in `F_X`.

The proof is that of the blueprint: it writes `i` as two attachments along cell data, the targets
along the boundaries of the sources and then the cells along the pairs of the sources and the
targets (`lem:source-attachment-target-step`, `Existence.lean`), applies to each the lemma on free
models of an attachment along cell data (`IsAttachment.freeLift`, `lem:free-complex-attach`, in
`PresentedComplexes/FreeStages.lean`), and composes (`attachesAlongSources_comp`,
`lem:source-attachment-two-steps`). The cell data that `IsAttachment.freeLift` gives are, up to
equal boundary data, the two cell data of `lem:source-attachment-two-steps` for the source data
`η_X(K)` read in `F_X`; the lemma `IsAttachment.congr_bdry` (`Models/Attach.lean`), which has no
blueprint node, carries an attachment across such an equality.

## Background

For a morphism of globular extensions `σ : E → E'` (`GlobularFunctor E E'`, `def:globular-functor`)
and a model `Z` of `E'`, `restrictModel σ Z` is the restriction `σ^*Z` (`Restriction/Restrict.lean`,
`def:restrict-model`), whose underlying presheaf is `Z.val.restrictAlong σ.functor`
(`def:presheaf-restrict-along`); `restrictModelHom σ u` is the restriction `σ^*u` of a morphism.
An `n`-cell of `σ^*Y` is read as an `n`-cell of `Y` by `Presheaf.cellOfRestrict σ Y`, and an
`n`-cell of `Y` as one of `σ^*Y` by `Presheaf.cellToRestrict` (`Globular/RestrictCell.lean`,
`def:cell-to-restrict`). A morphism of models `η : X → σ^*Z` exhibits `Z` as a free model of `E'` on
`X` along `σ` (`IsFreeModel σ η`, `Restriction/FreeModel.lean`, `def:free-model`) if every morphism
of models `X → σ^*W` is `σ^*u ∘ η` for exactly one morphism of models `u : Z → W`; for
`hX : IsFreeModel σ η`, `hX.lift W f` is that `u` for `f` (`def:free-model-lift`). Cell data `L`
on a presheaf (`CellData`, `Models/Attach.lean`, `def:cell-data`) are a set `L.Index`, dimensions
`L.dim a` and boundary data `L.bdry a`; `IsAttachment i L t` says that `i` attaches the cells `t_a`
along `L` (`def:is-attachment`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- **Source data of a restriction read in the presheaf** (blueprint `def:source-data-read`). For
a morphism of globular extensions `σ : E → E'`, a presheaf `Y` on `E'` and source data `K` on the
restriction `σ^*Y`, with set `A`, dimensions `n_a` and sources `s_a`, the source data `K̄` on `Y`
with the set `A`, the dimensions `n_a` and the sources `s_a` read as `n_a`-cells of `Y`. -/
def SourceData.ofRestrict (σ : GlobularFunctor E E') (Y : Presheaf E'.cat)
    (K : SourceData (Y.restrictAlong σ.functor)) : SourceData Y where
  Index := K.Index
  dim := K.dim
  source a := Y.cellOfRestrict σ (K.source a)

/-- **Free models of an attachment along sources** (blueprint `lem:free-source-attachment`). Let
`σ : E → E'` be a morphism of globular extensions, let `i : X → X'` be a morphism of models of `E`
that attaches cells `c_a` to `X` along source data `K` on `X`, and let `η_X : X → σ^*F_X` and
`η_{X'} : X' → σ^*F_{X'}` be morphisms of models that exhibit `F_X` and `F_{X'}` as free models of
`E'` on `X` and on `X'` along `σ`. Then the factorization `F(i) = lift(η_{X'} ∘ i) : F_X → F_{X'}`
of `η_{X'} ∘ i` through `η_X` attaches the cells `η_{X'}(c_a)`, read as cells of `F_{X'}`, to `F_X`
along the source data `η_X(K)` read in `F_X`. -/
theorem AttachesAlongSources.freeLift {σ : GlobularFunctor E E'} {X X' : Mod E}
    {i : (modelCat E).Hom X X'} {K : SourceData X.val}
    {c : (a : K.Index) → X'.val.Cell (K.dim a + 1)} (h : AttachesAlongSources i K c)
    {FX FX' : Mod E'} {ηX : (modelCat E).Hom X (restrictModel σ FX)}
    {ηX' : (modelCat E).Hom X' (restrictModel σ FX')} (hX : IsFreeModel σ ηX)
    (hX' : IsFreeModel σ ηX') :
    AttachesAlongSources (hX.lift FX' ((modelCat E).comp ηX' i))
      ((K.map ηX).ofRestrict σ FX.val)
      (fun a => FX'.val.cellOfRestrict σ (ηX'.app _ (c a))) := by
  -- The two steps of `i`: `i₀ : X → X₁` attaches cells `t_a` along `∂K` (thm:attachment-exists),
  -- and `k = ⟨i, (tgt c_a)_a⟩ : X₁ → X'` attaches the cells `c_a` along `K[i₀, t]`, with
  -- `k ∘ i₀ = i` (lem:source-attachment-target-step, lem:attachment-lift).
  refine Exists.elim (exists_attachment X K.bdryData) (fun X₁ hX₁ => ?_)
  refine Exists.elim hX₁ (fun i₀ hi₀ => ?_)
  refine Exists.elim hi₀ (fun t h₀ => ?_)
  have hk : IsAttachment (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)
      (K.pairData i₀ t h₀.bdry_cell) c := h.isAttachment_targetLift h₀
  have hki : (modelCat E).comp (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt) i₀ = i :=
    h₀.lift_comp X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt
  -- The free model `F_1 = σ_!X₁` with its unit `η_1` (thm:free-model-exists), and the squares
  -- `σ^*F(i₀) ∘ η_X = η_1 ∘ i₀` and `σ^*F(k) ∘ η_1 = η_{X'} ∘ k` (lem:free-model-lift (1)).
  have h₁ : IsFreeModel σ (freeModelUnit σ X₁) := isFreeModel_freeModelUnit σ X₁
  have hsq₀ : (modelCat E).comp (restrictModelHom σ
        (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀))) ηX
      = (modelCat E).comp (freeModelUnit σ X₁) i₀ := hX.lift_unit _ _
  have hsq₁ : (modelCat E).comp (restrictModelHom σ
        (h₁.lift FX' ((modelCat E).comp ηX'
          (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)))) (freeModelUnit σ X₁)
      = (modelCat E).comp ηX' (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt) :=
    h₁.lift_unit _ _
  -- First step: by lem:free-complex-attach, `F(i₀)` attaches the cells `η_1(t_a)`, read in `F_1`,
  -- along `η_X(∂K)` read in `F_X`; these cell data are the boundaries of the sources of `η_X(K)`
  -- read in `F_X` (lem:presheaf-bdry-of-map, lem:bdry-to-restrict-bdry (3)).
  have hA₀ : IsAttachment
      (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀))
      ((K.map ηX).ofRestrict σ FX.val).bdryData
      (fun a => (freeModel σ X₁).val.cellOfRestrict σ ((freeModelUnit σ X₁).app _ (t a))) := by
    refine IsAttachment.congr_bdry (h₀.freeLift hX h₁) (fun a => ?_)
    refine Eq.trans (congrArg (bdryOfRestrict σ FX.val (K.dim a))
      (Presheaf.bdryOf_map ηX (K.dim a) (K.source a))) ?_
    exact (Presheaf.bdryOf_cellOfRestrict σ FX.val (K.dim a) _ (ηX.app _ (K.source a))
      (bdryToRestrict_bdryOfRestrict σ FX.val (K.dim a) _).symm).symm
  -- Second step: by lem:free-complex-attach, `F(k)` attaches the cells `η_{X'}(c_a)`, read in
  -- `F_{X'}`, along `η_1(K[i₀, t])` read in `F_1`; at `a` the source of the pair is
  -- `η_1(i₀(s_a))` read in `F_1`, which is `F(i₀)` of `η_X(s_a)` read in `F_X` by the square
  -- and lem:cell-of-restrict-map.
  have hA₁ : IsAttachment
      (h₁.lift FX' ((modelCat E).comp ηX'
          (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)))
      (((K.map ηX).ofRestrict σ FX.val).pairData
        (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀))
        (fun a => (freeModel σ X₁).val.cellOfRestrict σ ((freeModelUnit σ X₁).app _ (t a)))
        hA₀.bdry_cell)
      (fun a => FX'.val.cellOfRestrict σ (ηX'.app _ (c a))) := by
    refine IsAttachment.congr_bdry (hk.freeLift h₁ hX') (fun a => Presheaf.PairOf.ext ?_ rfl)
    show (freeModel σ X₁).val.cellOfRestrict σ ((freeModelUnit σ X₁).app _ (i₀.app _ (K.source a)))
      = (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀)).app _
          (FX.val.cellOfRestrict σ (ηX.app _ (K.source a)))
    refine Eq.trans ?_ (Presheaf.cellOfRestrict_map σ _ _).symm
    exact congrArg (fun u : (modelCat E).Hom X (restrictModel σ (freeModel σ X₁)) =>
      (freeModel σ X₁).val.cellOfRestrict σ (u.app _ (K.source a))) hsq₀.symm
  -- The two steps compose to an attachment along sources (lem:source-attachment-two-steps).
  have hcomp : AttachesAlongSources
      ((modelCat E').comp
        (h₁.lift FX' ((modelCat E).comp ηX'
          (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)))
        (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀)))
      ((K.map ηX).ofRestrict σ FX.val) (fun a => FX'.val.cellOfRestrict σ (ηX'.app _ (c a))) :=
    attachesAlongSources_comp hA₀ hA₁
  -- Finally, `F(k) ∘ F(i₀) = F(i)`: both composed with `η_X` give `η_{X'} ∘ k ∘ i₀ = η_{X'} ∘ i`
  -- (lem:free-model-lift (2)).
  have he : (modelCat E').comp
        (h₁.lift FX' ((modelCat E).comp ηX'
          (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt)))
        (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀))
      = hX.lift FX' ((modelCat E).comp ηX' i) := by
    refine hX.lift_unique FX' _ _ ?_
    show (modelCat E).comp (restrictModelHom σ (h₁.lift FX' ((modelCat E).comp ηX'
          (h₀.lift X' i (fun a => X'.val.tgt (c a)) h.bdryOf_tgt))))
        ((modelCat E).comp (restrictModelHom σ
          (hX.lift (freeModel σ X₁) ((modelCat E).comp (freeModelUnit σ X₁) i₀))) ηX)
      = (modelCat E).comp ηX' i
    refine Eq.trans (congrArg ((modelCat E).comp _) hsq₀) ?_
    refine Eq.trans (congrArg (fun u => (modelCat E).comp u i₀) hsq₁) ?_
    exact congrArg ((modelCat E).comp ηX') hki
  exact Eq.subst (motive := fun j => AttachesAlongSources j ((K.map ηX).ofRestrict σ FX.val)
    (fun a => FX'.val.cellOfRestrict σ (ηX'.app _ (c a)))) he hcomp

end HomotopyHypothesis.Model
