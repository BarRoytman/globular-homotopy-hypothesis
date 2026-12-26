import HomotopyHypothesis.WeakStrict.WeakUnique
import HomotopyHypothesis.Prerequisites.ChainIso
import HomotopyHypothesis.Prerequisites.ChainColimitUnique

/-!
# Weakly relative cellular classes and isomorphisms

This file formalizes `lem:weakly-rel-cellular-iso` and `prop:weakly-cellular-any-completion` of
the blueprint section "The weak notions" (`sec:weak-notions`, chapter/weakstrict/notions.tex) of
the chapter "Weak and strict": weakly relative cellular classes composed with isomorphisms up to
two-cells, and the independence of weak cellularity from the completion.

Let `f : E → E'` be a weakly relative cellular class (`def:weakly-rel-cellular`). For an
isomorphism `w : E' ≅ E''` of the category of globular extensions up to two-cells, `w ∘ f` is
weakly relative cellular (`ExtClass.IsWeaklyRelCellular.postcomp`): the weak colimit pushed along
`w` (`lem:chain-colimit-push`) is a weak colimit of the same chain, with leg `w ∘ f` at `0`. For an
isomorphism `v : E₀ ≅ E` up to two-cells, `f ∘ v` is weakly relative cellular
(`ExtClass.IsWeaklyRelCellular.precomp`): the chain with its first step precomposed with `v`
(`def:chain-precomp-iso`) has a weak colimit with first leg `f ∘ v`
(`lem:chain-precomp-iso-colimit`), and its first step is the class of `G ∘ V`, for the weak filling
extension `G` whose class is the first step of the given chain and a representative `V` of `v`.
With a representative `V'` of `v⁻¹`, the equations `[V' ∘ V] = [id_{E₀}]` and `[V ∘ V'] = [id_E]`
give two-cells `V' ∘ V ⇒ id_{E₀}` and `V ∘ V' ⇒ id_E`, so `G ∘ V` is a weak filling extension
(`lem:weak-filling-precomp`). Neither part needs a hypothesis on `E`.

A globular extension `C` is weakly cellular if and only if, for every globular completion `Θ`,
the class `Θ → C` (there is exactly one, `prop:completion-initial`) is weakly relative cellular
(`isWeaklyCellular_iff_forall`). If the class of a morphism `Θ₁ → C` out of a completion `Θ₁`
is weakly relative cellular, then any completion `Θ` is isomorphic to `Θ₁` up to two-cells, both
being initial objects up to two-cells (`prop:completion-initial`, `lem:initial-unique`), and
precomposition with that isomorphism gives a weakly relative cellular class `Θ → C`, which is the
only one (`IsWeaklyCellular.isWeaklyRelCellular`). Conversely, the globular completion `Θ₀`
(`thm:theta-zero-completion`) has a morphism to `C`.

## Background

Recall from Prerequisites/Iso.lean that an isomorphism `w : X ≅ Y` of a category (`Iso`, `def:iso`)
has the forward morphism `w.hom` and the inverse `w.inv`; here the category is that of globular
extensions up to two-cells (`extClassCat`, `def:ext-up-to`, Globular/ClassCat.lean), whose
morphisms `E → E'` are the classes `ExtClass E E'`, with composite `ExtClass.comp g f`, written
`g.comp f`, and identities `[id_E]` (`(GlobularFunctor.id E).cls`). A globular completion
(`IsCompletion`, `def:completion`) is that of Globular/Completion.lean, and the weak notions
(`ExtClass.IsWeaklyRelCellular`, `def:weakly-rel-cellular`; `IsWeaklyCellular`,
`def:weakly-cellular`) are those of WeakStrict/Notions.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### Composition with isomorphisms up to two-cells -/

/-- **Weakly relative cellular morphisms composed with isomorphisms**, on the left (blueprint
`lem:weakly-rel-cellular-iso` (1)). For a weakly relative cellular class `f : E → E'`
(`def:weakly-rel-cellular`) and an isomorphism `w : E' ≅ E''` of the category of globular
extensions up to two-cells, the composite `w ∘ f` is weakly relative cellular. The weak colimit
pushed along `w` (`lem:chain-colimit-push`) is a weak colimit of the same chain. There is no
hypothesis on `E`. -/
theorem ExtClass.IsWeaklyRelCellular.postcomp {E E' E'' : GlobularExtension} {f : ExtClass E E'}
    (hf : f.IsWeaklyRelCellular) (w : Iso (C := extClassCat) E' E'') :
    (ExtClass.comp w.hom f).IsWeaklyRelCellular :=
  Exists.elim hf (fun c hc => Exists.elim hc (fun cc hcc =>
    ⟨c, cc.push w.hom, hcc.left, hcc.right.left.push w,
      congrArg (fun g => extClassCat.comp w.hom g) hcc.right.right⟩))

/-- **Weakly relative cellular morphisms composed with isomorphisms**, on the right (blueprint
`lem:weakly-rel-cellular-iso` (2)). For a weakly relative cellular class `f : E → E'`
(`def:weakly-rel-cellular`) and an isomorphism `v : E₀ ≅ E` of the category of globular
extensions up to two-cells, the composite `f ∘ v` is weakly relative cellular. The chain with its
first step precomposed with `v` (`def:chain-precomp-iso`, `lem:chain-precomp-iso-colimit`) has a
weak colimit with first leg `f ∘ v`, and its first step is the class of a weak filling extension
precomposed with an equivalence (`lem:weak-filling-precomp`). There is no hypothesis on `E₀` or
`E`. -/
theorem ExtClass.IsWeaklyRelCellular.precomp {E₀ E E' : GlobularExtension}
    {f : ExtClass E E'} (hf : f.IsWeaklyRelCellular) (v : Iso (C := extClassCat) E₀ E) :
    (ExtClass.comp f v.hom).IsWeaklyRelCellular := by
  refine Exists.elim hf (fun c hc => Exists.elim hc (fun cc hcc => ?_))
  refine ⟨c.precompIso v, cc.precompIso c v, fun n => ?_, hcc.right.left.precompIso c v,
    congrArg (fun g => extClassCat.comp g v.hom) hcc.right.right⟩
  match n with
  | 0 =>
    refine Exists.elim (hcc.left 0) (fun G hG => Exists.elim hG (fun K hK => ?_))
    refine Exists.elim (ExtClass.exists_rep v.hom) (fun V hV => ?_)
    refine Exists.elim (ExtClass.exists_rep v.inv) (fun V' hV' => ?_)
    have hη : Joined (GlobularFunctor.comp V' V) (GlobularFunctor.id E₀) :=
      Quotient.exact (Eq.trans (congrArg (fun t => ExtClass.comp t V.cls) hV')
        (Eq.trans (congrArg (fun t => ExtClass.comp v.inv t) hV) v.inv_hom))
    have hε : Joined (GlobularFunctor.comp V V') (GlobularFunctor.id E) :=
      Quotient.exact (Eq.trans (congrArg (fun t => ExtClass.comp t V'.cls) hV)
        (Eq.trans (congrArg (fun t => ExtClass.comp v.hom t) hV') v.hom_inv))
    refine Nonempty.elim hη (fun η => Nonempty.elim hε (fun ε => ?_))
    refine ⟨GlobularFunctor.comp G V, K.precomp V V' ε,
      IsWeakFillingBy.precomp K V V' hK.left η ε, ?_⟩
    show extClassCat.comp (c.step 0) v.hom = (GlobularFunctor.comp G V).cls
    rw [hK.right, ← hV]
    rfl
  | k + 1 => exact hcc.left (k + 1)

/-! ### Independence of the completion -/

/-- **Weak cellularity does not depend on the completion**, direction "only if" (blueprint
`prop:weakly-cellular-any-completion`; restated as `isWeaklyRelCellular_of_isWeaklyCellular` in
WeakStrict/Main.lean). Let `C` be a weakly cellular globular extension (`def:weakly-cellular`),
`Θ` a globular completion and `f : Θ → C` a class of morphisms up to two-cells (there is exactly
one, `prop:completion-initial`). Then `f` is weakly relative cellular. The completion `Θ₁` of the
definition of weak cellularity is isomorphic to `Θ` up to two-cells (`prop:completion-initial`,
`lem:initial-unique`), and `lem:weakly-rel-cellular-iso` (2) moves the weakly relative cellular
class `Θ₁ → C` along that isomorphism to a class `Θ → C`, which is `f`. -/
theorem IsWeaklyCellular.isWeaklyRelCellular {C : GlobularExtension} (hC : IsWeaklyCellular C)
    {Θ : GlobularExtension} (hΘ : IsCompletion Θ) (f : ExtClass Θ C) : f.IsWeaklyRelCellular := by
  obtain ⟨Θ₁, F₁, hΘ₁, hF₁⟩ := hC
  obtain ⟨v⟩ := ((isCompletion_iff_isInitial Θ).mp hΘ).nonempty_iso
    ((isCompletion_iff_isInitial Θ₁).mp hΘ₁)
  have h := hF₁.precomp v
  obtain ⟨g, hg⟩ := (isCompletion_iff_isInitial Θ).mp hΘ C
  rw [hg f, ← hg (ExtClass.comp F₁.cls v.hom)]
  exact h

/-- **Weak cellularity does not depend on the completion** (blueprint
`prop:weakly-cellular-any-completion`). A globular extension `C` is weakly cellular
(`def:weakly-cellular`) if and only if, for every globular completion `Θ`, every class
`f : Θ → C` of morphisms up to two-cells (there is exactly one, `prop:completion-initial`) is
weakly relative cellular (`def:weakly-rel-cellular`). For "if", the globular completion `Θ₀`
(`thm:theta-zero-completion`) has a morphism to `C`. -/
theorem isWeaklyCellular_iff_forall (C : GlobularExtension) :
    IsWeaklyCellular C ↔ ∀ (Θ : GlobularExtension), IsCompletion Θ →
      ∀ f : ExtClass Θ C, f.IsWeaklyRelCellular :=
  ⟨fun hC _ hΘ f => hC.isWeaklyRelCellular hΘ f, fun h =>
    Nonempty.elim (thetaZero_isCompletion.exists_hom C) (fun F =>
      ⟨thetaZero, F, thetaZero_isCompletion, h thetaZero thetaZero_isCompletion F.cls⟩)⟩

end HomotopyHypothesis.Globular
