import HomotopyHypothesis.Models.Model
import HomotopyHypothesis.Prerequisites.DirectedAmalgam
import HomotopyHypothesis.Prerequisites.FullSub

/-!
# Colimits of models over a directed set

This file formalizes the theorem `thm:model-directed-colimit` of the section "Limits and directed
colimits of models" (`sec:models-limits`) of the chapter on models: the vertex of a colimit cocone
in presheaves of a diagram of models over a directed set is a model (`isModel_of_isColimit_directed`),
and every colimit cocone in models of such a diagram is a colimit cocone in presheaves
(`isColimit_presheaf_of_isColimit_directed`). With `lem:fullsub-colimit` (`fullSub_isColimit`), the
first part says that the colimit in presheaves is a colimit in models; so colimits of models over a
directed set exist and are computed objectwise. The colimits of chains of models
(`Models/ChainColimit.lean`) are the case of the directed set ℕ.

The first part is the case of `thm:directed-colimit-sends-to-limits`
(`IsColimit.presheaf_sendsAllToLimits`) for the finite cocone data of the table cocones, whose two
conditions every model of the diagram supplies at its own stage: amalgamations exist there, and two
elements with equal restrictions are equal there. For the second, a colimit cocone in models is
isomorphic to the one in presheaves (`lem:colimit-unique`), and an isomorphism of models is one of
presheaves, along which colimit cocones move (`lem:colimit-push`).

## Background

Recall from `Models/Model.lean` that a presheaf is a model exactly when it sends the finite cocone
data `tableCoconeData E` to limits (`isModel_iff_sendsAllToLimits`), and from
`Prerequisites/FullSub.lean` that `fullSubIncl` is the inclusion of a full subcategory, here of the
models into the presheaves. The morphism `i → j` of the category of a directed set given by a proof
`h` of `i ≤ j` is `PLift.up h`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {I : Type} {O : DirectedOrder I}

/-- **Colimits of models over a directed set** (blueprint `thm:model-directed-colimit`, part (1)):
for a diagram `F` of presheaves on `E` over a directed set whose objects are all models, the vertex
of every colimit cocone of `F` is a model. It is `thm:directed-colimit-sends-to-limits` for the
table cocone data, with the later stage the same one: (fill) a family over the cocone data in the
model `F(i)` has its amalgamation in `F(i)`, and `F(i ≤ i)` is the identity; (identify) two
elements of `F(i)` at the vertex of a table cocone with equal restrictions are equal. -/
theorem isModel_of_isColimit_directed {F : Functor O.cat (presheafCat E.cat)}
    (hF : ∀ i : I, IsModel E (F.obj i)) {c : Cocone F} (hc : IsColimit c) : IsModel E c.pt := by
  have hi : ∀ i : I, (F.obj i).SendsAllToLimits (tableCoconeData E) :=
    fun i => (isModel_iff_sendsAllToLimits E _).mp (hF i)
  -- The component of `F(i ≤ i)` is the identity.
  have hid : ∀ (i : I) {b : E.cat.Obj} (x : (F.obj i).obj b),
      (F.map (PLift.up (O.le_refl i))).app b x = x := fun i {b} x =>
    congrArg (fun t : PresheafHom (F.obj i) (F.obj i) => t.app b x) (F.map_id i)
  refine (isModel_iff_sendsAllToLimits E c.pt).mpr ?_
  refine hc.presheaf_sendsAllToLimits (tableCoconeData E) (tableCoconeData_isFinite E) ?_ ?_
  · intro i p
    refine ⟨i, O.le_refl i, p.fill (hi i p.index), fun v => ?_⟩
    exact Eq.trans (p.fill_leg (hi i p.index) v) (hid i (p.family v)).symm
  · intro i k y y' hyy
    exact ⟨i, O.le_refl i, congrArg _ ((hi i k).ext y y' hyy)⟩

/-- **Colimits of models over a directed set** (blueprint `thm:model-directed-colimit`, part (2)):
for a diagram `F : I → Mod(E)` over a directed set and a colimit cocone `d` of `F` in the category
of models, the cocone with the same vertex and the same legs under `incl ∘ F` is a colimit cocone in
presheaves. Proof: the colimit cocone in presheaves of `incl ∘ F` (`presheafColimCocone`) has a
model as vertex (part (1)) and is a colimit in models (`fullSub_isColimit`); it is isomorphic to `d`
in models, compatibly with the legs (`IsColimit.exists_iso_leg`), the isomorphism is one of
presheaves, and pushing the colimit cocone in presheaves along it gives `d`
(`IsColimit.push`). -/
theorem isColimit_presheaf_of_isColimit_directed {F : Functor O.cat (modelCat E)}
    {d : Cocone F} (hd : IsColimit d) :
    IsColimit (F := Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F)
      { pt := d.pt.val, leg := d.leg, leg_comp := d.leg_comp } := by
  let G := Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F
  have hc₀ : IsColimit (presheafColimCocone G) := presheafColimCocone_isColimit G
  have hP : IsModel E (presheafColimCocone G).pt :=
    isModel_of_isColimit_directed (fun i => (F.obj i).property) hc₀
  obtain ⟨e, he⟩ := IsColimit.exists_iso_leg (fullSub_isColimit hc₀ hP) hd
  let e' : Iso (C := presheafCat E.cat) (presheafColimCocone G).pt d.pt.val :=
    { hom := e.hom, inv := e.inv, inv_hom := e.inv_hom, hom_inv := e.hom_inv }
  have hpush : (presheafColimCocone G).push e'.hom
      = { pt := d.pt.val, leg := d.leg, leg_comp := d.leg_comp } :=
    Cocone.ext _ _ rfl (fun i => Eq.trans (PresheafHom.ext (fun _ _ => rfl)) (he i))
  exact Eq.subst (motive := fun t => IsColimit t) hpush (hc₀.push e')

end HomotopyHypothesis.Model
