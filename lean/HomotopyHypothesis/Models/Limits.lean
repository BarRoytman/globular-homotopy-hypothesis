import HomotopyHypothesis.Models.Model
import HomotopyHypothesis.Prerequisites.PresheafLimits
import HomotopyHypothesis.Prerequisites.FullSub
import HomotopyHypothesis.Prerequisites.Initial

/-!
# Limits of models and the terminal model

This file formalizes the first part of the section "Limits and directed colimits of models"
(`sec:models-limits`) of the chapter on models: the terminal model (blueprint
`def:terminal-model`, `lem:terminal-model-terminal`), and limits of models (`thm:model-limits`):
the vertex of a limit cone in presheaves of a diagram of models is a model, so the category of
models is complete.

A model is a presheaf that sends the chosen colimit cocones of the table diagrams to limits of
sets (`isModel_iff_sendsAllToLimits`). Limits of presheaves are computed objectwise
(`IsLimit.presheaf_exists_unique`, `thm:presheaf-limits`), and limits commute with limits: a
compatible family over a table diagram in the vertex gives one in every model of the diagram, whose
amalgamations form a family of the kind that the vertex amalgamates. With the inclusion of models
into presheaves (`fullSubIncl`), a limit cone in presheaves whose vertex is a model is a limit cone
of models (`fullSub_isLimit`, `lem:fullsub-limit`).

## Background

Recall from `Models/Model.lean` that the category of models `modelCat E` is the full subcategory
of presheaves on `E` on the models (`def:model-cat`), with objects `X : Mod E` pairs of a presheaf
`X.val` and a proof `X.property` of the model condition, and that the chosen cocones of the table
diagrams form finite cocone data `tableCoconeData E`. Recall from `Prerequisites/CoconeData.lean`
that a family `p` over cocone data in a presheaf `Y` sending them to limits has an amalgamation
`p.fill` (`def:cocone-data-fill`), which restricts to the family (`fill_leg`) and is the only such
element (`eq_fill`), and that a morphism of presheaves carries families to families
(`CoconeData.Family.map`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The terminal model** (blueprint `def:terminal-model`): the presheaf on `E` with one element at
every object, which is a model since every compatible family over a table diagram has exactly one
amalgamation, the element at the vertex. -/
def terminalModel (E : GlobularExtension) : Mod E :=
  ⟨{ obj := fun _ => Unit
     restrict := fun _ _ => ()
     restrict_id := fun _ _ => rfl
     restrict_comp := fun _ _ _ => rfl },
   (isModel_iff_sendsAllToLimits E _).mpr (fun _ _ _ => ⟨(), fun _ => rfl, fun _ _ => rfl⟩)⟩

/-- **The terminal model is terminal** (blueprint `lem:terminal-model-terminal`): every model `Y`
has exactly one morphism of models `Y → 1`, with every component the constant map. -/
theorem terminalModel_isTerminal (E : GlobularExtension) :
    IsTerminal (modelCat E) (terminalModel E) :=
  fun _ => ⟨{ app := fun _ _ => (), naturality := fun _ _ => rfl },
    fun _ => PresheafHom.ext (fun _ _ => rfl)⟩

/-- **Limits of models** (blueprint `thm:model-limits`, part (1)): for a functor `F : K → Mod(E)`
from a small category and a limit cone `c` of `incl ∘ F` in presheaves, the vertex of `c` is a
model. Proof: a compatible family `s` over the diagram of a table `T` in the vertex gives, through
each leg `c_k`, a family over the cocone data in the model `F(k)`, with amalgamation `a_k`; the
`a_k` form a family that the morphisms `F(φ)` respect, since `F(φ)(a_k)` restricts to the image of
`s` under `c_{k'}`, and so (`IsLimit.presheaf_exists_unique`) they are the images of exactly one
element `y` of the vertex at the table's object. The element `y` restricts to `s`, since both
restrictions have the same images under all the legs; and it is the only such element, since the
image under `c_k` of another is an amalgamation in `F(k)`, hence `a_k`. -/
theorem isModel_of_isLimit {K : SmallCategory} {F : Functor K (modelCat E)}
    {c : Cone (Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F)} (hc : IsLimit c) :
    IsModel E c.pt := by
  have hk : ∀ k : K.Obj, (F.obj k).val.SendsAllToLimits (tableCoconeData E) :=
    fun k => (isModel_iff_sendsAllToLimits E _).mp (F.obj k).property
  refine (isModel_iff_sendsAllToLimits E c.pt).mpr (fun T s hs => ?_)
  let p₀ : (tableCoconeData E).Family c.pt := ⟨T, s, hs⟩
  let p : (k : K.Obj) → (tableCoconeData E).Family (F.obj k).val := fun k => p₀.map (c.leg k)
  let a : (k : K.Obj) → (F.obj k).val.obj ((tableCoconeData E).cocone T).pt :=
    fun k => (p k).fill (hk k T)
  -- The images of `s` under the legs are respected by the `F(φ)`, at every vertex of the diagram.
  have hleg : ∀ {k k' : K.Obj} (φ : K.Hom k k') {b : E.cat.Obj} (z : c.pt.obj b),
      (F.map φ).app b ((c.leg k).app b z) = (c.leg k').app b z := fun {_ _} φ {b} z =>
    congrArg (fun t : PresheafHom c.pt (F.obj _).val => t.app b z) (c.comp_leg φ)
  -- The amalgamations `a_k` are respected by the `F(φ)`.
  have ha : ∀ {k k' : K.Obj} (φ : K.Hom k k'), (F.map φ).app _ (a k) = a k' := by
    intro k k' φ
    refine (p k').eq_fill (hk k' T) _ (fun v => ?_)
    refine Eq.trans ((F.map φ).naturality _ (a k)).symm ?_
    refine Eq.trans (congrArg ((F.map φ).app _) ((p k).fill_leg (hk k T) v)) ?_
    exact hleg φ (s v)
  obtain ⟨y, hy, hyu⟩ := hc.presheaf_exists_unique _ a ha
  -- An element of the vertex at a vertex `v` of the diagram is determined by its images.
  have hdet : ∀ (v : ((tableCoconeData E).graph T).Vert)
      (z z' : c.pt.obj (((tableCoconeData E).diagram T).obj v)),
      (∀ k : K.Obj, (c.leg k).app _ z = (c.leg k).app _ z') → z = z' := by
    intro v z z' hzz
    obtain ⟨w, _, hwu⟩ := hc.presheaf_exists_unique _ (fun k => (c.leg k).app _ z')
      (fun φ => hleg φ z')
    exact Eq.trans (hwu z hzz) (hwu z' (fun _ => rfl)).symm
  refine ⟨y, fun v => ?_, fun y' hy' => ?_⟩
  · refine hdet v _ _ (fun k => ?_)
    refine Eq.trans ((c.leg k).naturality _ y) ?_
    refine Eq.trans (congrArg ((F.obj k).val.restrict _) (hy k)) ?_
    exact (p k).fill_leg (hk k T) v
  · refine hyu y' (fun k => ?_)
    refine (p k).eq_fill (hk k T) _ (fun v => ?_)
    refine Eq.trans ((c.leg k).naturality _ y').symm ?_
    exact congrArg ((c.leg k).app _) (hy' v)

/-- **Limits of models** (blueprint `thm:model-limits`, part (2)): the category of models of a
globular extension is complete. A limit cone in presheaves of `incl ∘ F` exists
(`isComplete_presheafCat`), its vertex is a model (`isModel_of_isLimit`), and it is then a limit
cone of models (`fullSub_isLimit`). -/
theorem isComplete_modelCat (E : GlobularExtension) : IsComplete (modelCat E) := by
  intro K F
  obtain ⟨c, hc⟩ := isComplete_presheafCat E.cat K
    (Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F)
  exact ⟨_, fullSub_isLimit hc (isModel_of_isLimit hc)⟩

end HomotopyHypothesis.Model
