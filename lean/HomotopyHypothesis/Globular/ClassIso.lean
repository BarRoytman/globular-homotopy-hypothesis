import HomotopyHypothesis.Globular.ClassCat
import HomotopyHypothesis.Prerequisites.Initial

/-!
# Isomorphisms up to two-cells, completions as initial objects, and the adjusted unit

This file formalizes the propositions and the adjusted unit of the blueprint section "Globular
extensions up to two-cells" (`sec:ext-up-to`): blueprint `prop:iso-up-to-equiv`,
`prop:completion-initial`, `def:adjusted-unit` and `lem:adjusted-unit`.

For a morphism `W : E → E'` of globular extensions, the class `[W]` is the forward morphism of an
isomorphism up to two-cells if and only if `W` is the first morphism of an equivalence of globular
extensions (`exists_iso_cls_iff`); hence `E` and `E'` are isomorphic up to two-cells if and only if
there is an equivalence from `E` to `E'` (`nonempty_globularEquiv_iff`). The consequence that a
globular extension isomorphic up to two-cells to a tabular one is tabular, which the blueprint draws
after `prop:iso-up-to-equiv`, has no declaration of its own: the components `ε_x : F(G(x)) ≅ x` of
the counit make the first morphism `F` of an equivalence `(F, G, η, ε)` essentially surjective, and
`IsTabular.of_essSurj` (blueprint `lem:tabular-of-ess-surj`, in `Globular/TableCocone.lean`)
applies.

A globular extension is a globular completion if and only if it is an initial object of the category
of globular extensions up to two-cells (`isCompletion_iff_isInitial`). Being initial says that every
globular extension receives a morphism from it and that any two such morphisms are joined, which are
the first two conditions of a completion. These make the extension tabular
(`isTabular_of_exists_hom_twoCell`, blueprint `lem:completion-tabular-two`, in
`Globular/Completion.lean`), and the third condition, uniqueness of two-cells, then holds because
two-cells out of a tabular extension are unique (blueprint `lem:two-cell-unique`).

For morphisms `V : X₀ → X`, `V' : X → X₀` and two-cells `η : V' ∘ V ⇒ id` and `ε : V ∘ V' ⇒ id`, the
adjusted unit `η'` (`TwoCell.adjUnit`) satisfies the triangle identity `η'_{V'(x)} = V'(ε_x)` for
every object `x` of `X` (`TwoCell.adjUnit_triangle`), with no hypothesis on `X` or `X₀`. It is used
in `WeakStrict/WeakUnique.lean`, where a weak filling is precomposed with an equivalence.

## Background

Recall from `Globular/Completion.lean` that `Θ` is a globular completion (`IsCompletion Θ`,
blueprint `def:completion`) when every globular extension `E` receives a morphism `Θ → E`
(`exists_hom`), any two morphisms `F, G : Θ → E` are joined by a two-cell (`exists_twoCell`), and
any two two-cells `F ⇒ G` are equal (`twoCell_unique`); and that an equivalence of globular
extensions (`GlobularEquiv E E'`, blueprint `def:globular-equiv`) is a quadruple `(F, G, η, ε)`
(fields `hom`, `inv`, `unit`, `counit`) of morphisms `F : E → E'` and `G : E' → E` and two-cells
`η : G ∘ F ⇒ id_E` and `ε : F ∘ G ⇒ id_{E'}`, with no triangle identity. Recall from
`Globular/TableCocone.lean` that `E` is tabular (`IsTabular E`, blueprint `def:tabular`) when every
object of `E` is a globular sum of some table. Recall from `Prerequisites/Initial.lean` that an
object `X` of a category `C` is initial (`IsInitial C X`, blueprint `def:initial-object`) when every
object of `C` receives exactly one morphism from `X`, and from `Prerequisites/Iso.lean` that an
isomorphism `e` (`Iso`, blueprint `def:iso`) has the forward morphism `e.hom` and the inverse
`e.inv`. The category of globular extensions up to two-cells (`extClassCat`, blueprint
`def:ext-up-to`) and the classes `[F]` (`F.cls`) are those of `Globular/ClassCat.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### Isomorphisms up to two-cells are equivalences -/

/-- Globular extensions are isomorphic up to two-cells if and only if they are equivalent (blueprint
`prop:iso-up-to-equiv` (2)): for globular extensions `E` and `E'`, there is an equivalence of
globular extensions from `E` to `E'` if and only if `E` and `E'` are isomorphic in the category of
globular extensions up to two-cells. An equivalence `(F, G, η, ε)` gives the isomorphism `[F]` with
inverse `[G]`; an isomorphism gives an equivalence from representatives `F` and `G` of its two
morphisms, the equations `[G ∘ F] = [id_E]` and `[F ∘ G] = [id_{E'}]` providing the two-cells. -/
theorem nonempty_globularEquiv_iff {E E' : GlobularExtension} :
    Nonempty (GlobularEquiv E E') ↔ Nonempty (Iso (C := extClassCat) E E') := by
  refine ⟨fun h => Nonempty.elim h (fun e => ⟨{
      hom := e.hom.cls
      inv := e.inv.cls
      inv_hom := Quotient.sound ⟨e.unit⟩
      hom_inv := Quotient.sound ⟨e.counit⟩ }⟩), fun h => ?_⟩
  refine Nonempty.elim h (fun e => ?_)
  refine Exists.elim (ExtClass.exists_rep e.hom) (fun F hF => ?_)
  refine Exists.elim (ExtClass.exists_rep e.inv) (fun G hG => ?_)
  have h1 : (GlobularFunctor.comp G F).cls = (GlobularFunctor.id E).cls := by
    have := e.inv_hom
    rw [← hF, ← hG] at this
    exact this
  have h2 : (GlobularFunctor.comp F G).cls = (GlobularFunctor.id E').cls := by
    have := e.hom_inv
    rw [← hF, ← hG] at this
    exact this
  exact Nonempty.elim (Quotient.exact h1) (fun η => Nonempty.elim (Quotient.exact h2)
    (fun ε => ⟨{ hom := F, inv := G, unit := η, counit := ε }⟩))

/-! ### The globular completions are the initial objects -/

/-- The globular completions are the initial objects up to two-cells (blueprint
`prop:completion-initial`): a globular extension `Θ` is a globular completion if and only if it is
an initial object of the category of globular extensions up to two-cells. A completion has a
morphism to every `E`, and any two such morphisms are joined. Conversely, an initial object up to
two-cells satisfies the first two conditions of a completion; they make `Θ` tabular (blueprint
`lem:completion-tabular-two`), and two two-cells between morphisms out of a tabular extension are
equal (blueprint `lem:two-cell-unique`), which is the third condition. -/
theorem isCompletion_iff_isInitial (Θ : GlobularExtension) :
    IsCompletion Θ ↔ IsInitial extClassCat Θ := by
  refine ⟨fun h E => ?_, fun h => ?_⟩
  · refine Nonempty.elim (h.exists_hom E) (fun F => ⟨F.cls, fun g => ?_⟩)
    refine Quotient.inductionOn g (fun G => ?_)
    exact Quotient.sound (h.exists_twoCell G F)
  · have hhom : ∀ E : GlobularExtension, Nonempty (GlobularFunctor Θ E) := fun E =>
      Exists.elim (h E) (fun f _ => Exists.elim (ExtClass.exists_rep f) (fun F _ => ⟨F⟩))
    have hcell : ∀ {E : GlobularExtension} (F G : GlobularFunctor Θ E),
        Nonempty (TwoCell F G) := fun {E} F G =>
      Exists.elim (h E) (fun f hf => Quotient.exact (Eq.trans (hf F.cls) (hf G.cls).symm))
    exact ⟨hhom, hcell, fun α β => TwoCell.eq_of_isTabular
      (isTabular_of_exists_hom_twoCell hhom hcell) α β⟩

/-- A morphism whose class is invertible up to two-cells is the first morphism of an equivalence
(blueprint `prop:iso-up-to-equiv` (1)): for a morphism `W : E → E'` of globular extensions, there is
an isomorphism of the category of globular extensions up to two-cells with forward morphism `[W]` if
and only if there is an equivalence of globular extensions `(W, V, η, ε)` from `E` to `E'` with
first morphism `W`. The inverse of the isomorphism has a representative `V`, and the equations
`[V ∘ W] = [id_E]` and `[W ∘ V] = [id_{E'}]` provide the two-cells `η` and `ε`. -/
theorem exists_iso_cls_iff {E E' : GlobularExtension} (W : GlobularFunctor E E') :
    (∃ w : Iso (C := extClassCat) E E', w.hom = W.cls) ↔ ∃ e : GlobularEquiv E E', e.hom = W := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := h
    obtain ⟨V, hV⟩ := ExtClass.exists_rep w.inv
    have h1 : (GlobularFunctor.comp V W).cls = (GlobularFunctor.id E).cls := by
      have := w.inv_hom
      rw [hw, ← hV] at this
      exact this
    have h2 : (GlobularFunctor.comp W V).cls = (GlobularFunctor.id E').cls := by
      have := w.hom_inv
      rw [hw, ← hV] at this
      exact this
    obtain ⟨η⟩ := Quotient.exact h1
    obtain ⟨ε⟩ := Quotient.exact h2
    exact ⟨{ hom := W, inv := V, unit := η, counit := ε }, rfl⟩
  · obtain ⟨e, he⟩ := h
    subst he
    exact ⟨{ hom := e.hom.cls
             inv := e.inv.cls
             inv_hom := Quotient.sound ⟨e.unit⟩
             hom_inv := Quotient.sound ⟨e.counit⟩ }, rfl⟩

/-! ### The adjusted unit of an equivalence -/

section Adjoint

variable {X₀ X : GlobularExtension} (V : GlobularFunctor X₀ X) (V' : GlobularFunctor X X₀)
  (η : TwoCell (GlobularFunctor.comp V' V) (GlobularFunctor.id X₀))
  (ε : TwoCell (GlobularFunctor.comp V V') (GlobularFunctor.id X))

/-- The adjusted unit (blueprint `def:adjusted-unit`): for morphisms `V : X₀ → X` and `V' : X → X₀`
of globular extensions and two-cells `η : V' ∘ V ⇒ id_{X₀}` and `ε : V ∘ V' ⇒ id_X`, the two-cell
`η' = η ∘ V'(εV) ∘ (η(V' ∘ V))⁻¹ : V' ∘ V ⇒ id_{X₀}`, a composite of whiskered two-cells and the
inverse of one (blueprint `def:two-cell-whiskering`, `def:two-cell-ops`). It satisfies one triangle
identity (`TwoCell.adjUnit_triangle`). -/
def TwoCell.adjUnit : TwoCell (GlobularFunctor.comp V' V) (GlobularFunctor.id X₀) :=
  ((η.whiskerRight (GlobularFunctor.comp V' V)).symm.trans
    ((ε.whiskerRight V).whiskerLeft V')).trans η

/-- The components of the adjusted unit (blueprint `def:adjusted-unit`): for morphisms `V : X₀ → X`
and `V' : X → X₀` of globular extensions, two-cells `η : V' ∘ V ⇒ id_{X₀}` and `ε : V ∘ V' ⇒ id_X`,
and an object `a` of `X₀`, the component of the adjusted unit `η'` at `a` is
`η_a ∘ V'(ε_{V(a)}) ∘ η_{V'(V(a))}⁻¹`. -/
theorem TwoCell.adjUnit_app (a : X₀.cat.Obj) :
    (TwoCell.adjUnit V V' η ε).app a
      = X₀.cat.comp (η.app a) (X₀.cat.comp (V'.functor.map (ε.app (V.obj a)))
          (η.iso.app (V'.obj (V.obj a))).inv) := rfl

/-- The triangle identity of the adjusted unit (blueprint `lem:adjusted-unit`): for morphisms
`V : X₀ → X` and `V' : X → X₀` of globular extensions, two-cells `η : V' ∘ V ⇒ id_{X₀}` and
`ε : V ∘ V' ⇒ id_X`, and an object `x` of `X`, the component of the adjusted unit `η'` at `V'(x)` is
`V'(ε_x)`. -/
theorem TwoCell.adjUnit_triangle (x : X.cat.Obj) :
    (TwoCell.adjUnit V V' η ε).app (V'.obj x) = V'.functor.map (ε.app x) := by
  -- First step of the blueprint proof: `ε_{V(V'(x))} = V(V'(ε_x))`, by naturality of `ε` at `ε_x`
  -- and invertibility of `ε_x`.
  have hε : ε.app (V.obj (V'.obj x)) = V.functor.map (V'.functor.map (ε.app x)) := by
    have hn := ε.iso.naturality (ε.app x)
    exact (Eq.trans ((ε.iso.app x).eq_inv_comp _ _ hn)
      ((ε.iso.app x).eq_inv_comp _ _ rfl).symm).symm
  -- Second step: naturality of `η` at `V'(ε_x)`; the remaining factors cancel.
  have hη := η.iso.naturality (V'.functor.map (ε.app x))
  rw [TwoCell.adjUnit_app, hε]
  show X₀.cat.comp (η.app (V'.obj x)) (X₀.cat.comp
      ((GlobularFunctor.comp V' V).functor.map (V'.functor.map (ε.app x)))
      (η.iso.app (V'.obj (V.obj (V'.obj x)))).inv) = V'.functor.map (ε.app x)
  refine Eq.trans (X₀.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => X₀.cat.comp t _) hη) ?_
  refine Eq.trans (X₀.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => X₀.cat.comp (V'.functor.map (ε.app x)) t)
    (η.iso.app (V'.obj (V.obj (V'.obj x)))).hom_inv) ?_
  exact X₀.cat.comp_id _

end Adjoint

end HomotopyHypothesis.Globular
