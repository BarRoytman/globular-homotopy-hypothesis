import HomotopyHypothesis.Prerequisites.ColimitNatIso
import HomotopyHypothesis.Prerequisites.NatIso

/-!
# Equivalences of categories

This file formalizes the section "Equivalences of categories" (`sec:equivalences`) of the
Prerequisites chapter: full, faithful and essentially surjective functors (blueprint
`def:full-faithful`, `def:ess-surj`), equivalences of categories (`def:equivalence`,
`rem:equivalence`), their characterization (`thm:equivalence-iff`), and the functor back and
composites of equivalences (`lem:equivalence-symm`, `lem:equivalence-comp`).

A functor `F : C → D` is faithful (`Functor.Faithful`) when it is injective on every hom-set,
full (`Functor.Full`) when it is surjective on every hom-set, and essentially surjective
(`Functor.EssSurj`) when every object of `D` is isomorphic to an object `F(X)`. It is an
equivalence of categories (`Functor.IsEquivalence`) when there are a functor `G : D → C` and
natural isomorphisms `G ∘ F ≅ id_C` and `F ∘ G ≅ id_D`. Both round trips are part of the
definition, and no triangle identity is asked. Being an equivalence is a property of `F`: the
functor `G` and the two natural isomorphisms are asserted to exist, not carried as data.

A functor is an equivalence if and only if it is full, faithful and essentially surjective
(`thm:equivalence-iff`, in two declarations, `Functor.isEquivalence_of_full_faithful_essSurj` and
`Functor.IsEquivalence.full_faithful_essSurj`); the functor back is built by choice. The functor
back of an equivalence is an equivalence (`Functor.IsEquivalence.symm`), and the composite of two
equivalences is an equivalence (`Functor.IsEquivalence.comp`). The chapter "Free models on
globular sets" concludes that restriction to the globes, from the models of a globular completion
to globular sets, is an equivalence (`restrictGlobes_isEquivalence`,
`FreeModels/Completion.lean`).

## Background

Recall from `Prerequisites/Category.lean` that `Functor.comp G F` is the composite `G ∘ F`, `G`
after `F` (`def:functor`), and `Functor.id C` the identity functor. Recall from
`Prerequisites/NatIso.lean` that a natural isomorphism `η : F ≅ G` (`NatIso F G`, `def:nat-iso`)
is an isomorphism `η_X = η.app X : F(X) ≅ G(X)` for every object `X`, with
`η_Y ∘ F(f) = G(f) ∘ η_X` for every morphism `f : X → Y`. An isomorphism `e` (`Iso`, `def:iso`)
has the forward morphism `e.hom`, written `e`, and the inverse `e.inv`, written `e⁻¹`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v w

section Defs

variable {C : Category.{u}} {D : Category.{v}}

/-- **Faithful functor** (blueprint `def:full-faithful`): a functor `F : C → D` such that
`F(f) = F(g)` implies `f = g` for any two morphisms `f, g : X → Y` of `C`; that is, `F` is
injective on every hom-set. -/
def Functor.Faithful (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map f = F.map g → f = g

/-- **Full functor** (blueprint `def:full-faithful`): a functor `F : C → D` such that every
morphism `h : F(X) → F(Y)` of `D` is `F(f)` for some morphism `f : X → Y` of `C`; that is, `F` is
surjective on every hom-set. -/
def Functor.Full (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (h : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = h

/-- **Essentially surjective functor** (blueprint `def:ess-surj`): a functor `F : C → D` such that
every object `Y` of `D` is isomorphic to `F(X)` for some object `X` of `C`. -/
def Functor.EssSurj (F : Functor C D) : Prop :=
  ∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso (C := D) (F.obj X) Y)

/-- **Equivalence of categories** (blueprint `def:equivalence`): a functor `F : C → D` for which
there are a functor `G : D → C` and natural isomorphisms `G ∘ F ≅ id_C` and `F ∘ G ≅ id_D`. Both
round trips are part of the definition, and no triangle identity is asked (`rem:equivalence`). -/
def Functor.IsEquivalence (F : Functor C D) : Prop :=
  ∃ G : Functor D C, Nonempty (NatIso (Functor.comp G F) (Functor.id C)) ∧
    Nonempty (NatIso (Functor.comp F G) (Functor.id D))

/-- **Full, faithful and essentially surjective functors are equivalences** (blueprint
`thm:equivalence-iff`, one direction): if a functor `F : C → D` is full, faithful and essentially
surjective, then `F` is an equivalence. Proof: choose for every object `Y` of `D` an object `G(Y)`
of `C` and an isomorphism `ε_Y : F(G(Y)) ≅ Y`. For `h : Y → Y'`, let `G(h)` be a morphism with
`F(G(h)) = ε_{Y'}⁻¹ ∘ h ∘ ε_Y` (fullness); `G` is a functor because `F` is faithful, and `ε` is
natural by this choice of `G(h)`. The isomorphism `G(F(X)) ≅ X` consists of morphisms whose
images under `F` are `ε_{F(X)}` and its inverse (fullness); they are inverse to each other, and
natural in `X`, because `F` is faithful. -/
theorem Functor.isEquivalence_of_full_faithful_essSurj (F : Functor C D) (hfull : F.Full)
    (hfaith : F.Faithful) (hess : F.EssSurj) : F.IsEquivalence := by
  let g : D.Obj → C.Obj := fun Y => Classical.choose (hess Y)
  let e : (Y : D.Obj) → Iso (C := D) (F.obj (g Y)) Y := fun Y =>
    Classical.choice (Classical.choose_spec (hess Y))
  let gm : {Y Y' : D.Obj} → D.Hom Y Y' → C.Hom (g Y) (g Y') := fun {Y Y'} h =>
    Classical.choose (hfull (D.comp (e Y').inv (D.comp h (e Y).hom)))
  have hgm : ∀ {Y Y' : D.Obj} (h : D.Hom Y Y'),
      F.map (gm h) = D.comp (e Y').inv (D.comp h (e Y).hom) := fun h =>
    Classical.choose_spec (hfull _)
  let G : Functor D C :=
    { obj := g
      map := gm
      map_id := fun Y => hfaith _ _ (Eq.trans (hgm _) (Eq.trans
        (congrArg (fun t => D.comp (e Y).inv t) (D.id_comp _)) (Eq.trans (e Y).inv_hom
          (F.map_id _).symm)))
      map_comp := fun {Y Y' Y''} h' h => hfaith _ _ (by
        refine Eq.trans (hgm _) ?_
        refine Eq.trans ?_ (F.map_comp _ _).symm
        refine Eq.trans ?_ (congrArg (fun t => D.comp t (F.map (gm h))) (hgm h')).symm
        refine Eq.trans ?_ (congrArg (fun t => D.comp (D.comp (e Y'').inv
          (D.comp h' (e Y').hom)) t) (hgm h)).symm
        refine Eq.trans (congrArg (fun t => D.comp (e Y'').inv t) (D.assoc _ _ _)) ?_
        refine Eq.trans (D.assoc _ _ _).symm ?_
        refine Eq.trans (Iso.hom_inv_cancel' (e Y') _ _).symm ?_
        exact congrArg (fun t => D.comp t _) (D.assoc _ _ _)) }
  -- The isomorphism `G(F(X)) ≅ X`: the morphisms of `C` whose images under `F` are the chosen
  -- isomorphism `ε_{F(X)}` and its inverse.
  let uh : (X : C.Obj) → C.Hom (g (F.obj X)) X := fun X =>
    Classical.choose (hfull (e (F.obj X)).hom)
  let ui : (X : C.Obj) → C.Hom X (g (F.obj X)) := fun X =>
    Classical.choose (hfull (e (F.obj X)).inv)
  have huh : ∀ X, F.map (uh X) = (e (F.obj X)).hom := fun X => Classical.choose_spec (hfull _)
  have hui : ∀ X, F.map (ui X) = (e (F.obj X)).inv := fun X => Classical.choose_spec (hfull _)
  refine ⟨G, ⟨{ app := fun X => { hom := uh X, inv := ui X
                                  inv_hom := hfaith _ _ ?_
                                  hom_inv := hfaith _ _ ?_ }
                naturality := fun {X X'} f => hfaith _ _ ?_ }⟩,
    ⟨{ app := e, naturality := fun {Y Y'} h => ?_ }⟩⟩
  · refine Eq.trans (F.map_comp (ui X) (uh X)) ?_
    refine Eq.trans (congrArg (fun t => D.comp t (F.map (uh X))) (hui X)) ?_
    refine Eq.trans (congrArg (fun t => D.comp (e (F.obj X)).inv t) (huh X)) ?_
    exact Eq.trans (e (F.obj X)).inv_hom (F.map_id _).symm
  · refine Eq.trans (F.map_comp (uh X) (ui X)) ?_
    refine Eq.trans (congrArg (fun t => D.comp t (F.map (ui X))) (huh X)) ?_
    refine Eq.trans (congrArg (fun t => D.comp (e (F.obj X)).hom t) (hui X)) ?_
    exact Eq.trans (e (F.obj X)).hom_inv (F.map_id _).symm
  · show F.map (C.comp (uh X') (gm (F.map f))) = F.map (C.comp f (uh X))
    refine Eq.trans (F.map_comp _ _) ?_
    refine Eq.trans (congrArg (fun t => D.comp t _) (huh X')) ?_
    refine Eq.trans (congrArg (fun t => D.comp (e (F.obj X')).hom t) (hgm (F.map f))) ?_
    refine Eq.trans (Iso.hom_inv_comp (e (F.obj X')) _) ?_
    refine Eq.trans ?_ (F.map_comp _ _).symm
    exact congrArg (fun t => D.comp (F.map f) t) (huh X).symm
  · show D.comp (e Y').hom (F.map (gm h)) = D.comp h (e Y).hom
    refine Eq.trans (congrArg (fun t => D.comp (e Y').hom t) (hgm h)) ?_
    exact Iso.hom_inv_comp (e Y') _

/-- **Equivalences are full, faithful and essentially surjective** (blueprint
`thm:equivalence-iff`, the other direction): if `F : C → D` is an equivalence, with a functor
`G : D → C` and natural isomorphisms `η : G ∘ F ≅ id_C` and `ε : F ∘ G ≅ id_D`, then `F` is full,
faithful and essentially surjective. Proof: `F` and `G` are faithful by the naturality of `η` and
of `ε`, cancelling an isomorphism on the right; `ε_Y : F(G(Y)) ≅ Y` gives essential
surjectivity; and for `h : F(X) → F(Y)` the morphism `f = η_Y ∘ G(h) ∘ η_X⁻¹` has
`G(F(f)) = G(h)` by the naturality of `η`, hence `F(f) = h` because `G` is faithful. -/
theorem Functor.IsEquivalence.full_faithful_essSurj {F : Functor C D} (h : F.IsEquivalence) :
    F.Full ∧ F.Faithful ∧ F.EssSurj := by
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := h
  -- Faithfulness of `F` and of `G`, from the natural isomorphisms `η` and `ε` to the identities.
  have faithF : F.Faithful := by
    intro X Y f f' hff
    have h1 := η.naturality f
    have h2 := η.naturality f'
    have hG : G.map (F.map f) = G.map (F.map f') := congrArg G.map hff
    have h3 : C.comp f (η.app X).hom = C.comp f' (η.app X).hom :=
      Eq.trans h1.symm (Eq.trans (congrArg (fun t => C.comp (η.app Y).hom t) hG) h2)
    exact Iso.cancel_hom (η.app X) f f' h3
  have faithG : G.Faithful := by
    intro X Y f f' hff
    have h1 := ε.naturality f
    have h2 := ε.naturality f'
    have hF : F.map (G.map f) = F.map (G.map f') := congrArg F.map hff
    have h3 : D.comp f (ε.app X).hom = D.comp f' (ε.app X).hom :=
      Eq.trans h1.symm (Eq.trans (congrArg (fun t => D.comp (ε.app Y).hom t) hF) h2)
    exact Iso.cancel_hom (ε.app X) f f' h3
  refine ⟨fun {X Y} h => ⟨C.comp (η.app Y).hom (C.comp (G.map h) (η.app X).inv), faithG _ _ ?_⟩,
    faithF, fun Y => ⟨G.obj Y, ⟨ε.app Y⟩⟩⟩
  -- Fullness: `G(F(f)) = G(h)`, by the naturality of `η` at `f`.
  have hn := η.naturality (C.comp (η.app Y).hom (C.comp (G.map h) (η.app X).inv))
  show G.map (F.map (C.comp (η.app Y).hom (C.comp (G.map h) (η.app X).inv))) = G.map h
  have hc : C.comp (η.app Y).hom (G.map (F.map (C.comp (η.app Y).hom (C.comp (G.map h)
      (η.app X).inv)))) = C.comp (η.app Y).hom (G.map h) := by
    refine Eq.trans hn ?_
    show C.comp (C.comp (η.app Y).hom (C.comp (G.map h) (η.app X).inv)) (η.app X).hom
      = C.comp (η.app Y).hom (G.map h)
    refine Eq.trans (C.assoc _ _ _) ?_
    refine congrArg (fun t => C.comp (η.app Y).hom t) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    exact Eq.trans (congrArg (fun t => C.comp (G.map h) t) (η.app X).inv_hom) (C.comp_id _)
  exact Eq.trans (Iso.inv_hom_comp (η.app Y) _).symm (Eq.trans
    (congrArg (fun t => C.comp (η.app Y).inv t) hc) (Iso.inv_hom_comp (η.app Y) _))

end Defs

/-- **The functor back of an equivalence is an equivalence** (blueprint `lem:equivalence-symm`): if
`F : C → D` and `G : D → C` are functors with natural isomorphisms `G ∘ F ≅ id_C` and
`F ∘ G ≅ id_D`, then `G` is an equivalence of categories, with `F` as its functor back. The
definition is symmetric in the two functors. -/
theorem Functor.IsEquivalence.symm {C : Category.{u}} {D : Category.{v}} {F : Functor C D}
    {G : Functor D C} (hη : Nonempty (NatIso (Functor.comp G F) (Functor.id C)))
    (hε : Nonempty (NatIso (Functor.comp F G) (Functor.id D))) : G.IsEquivalence :=
  ⟨F, hε, hη⟩

/-- **Composites of equivalences are equivalences** (blueprint `lem:equivalence-comp`): if
`F : C → D` and `G : D → E` are equivalences of categories, then so is `G ∘ F`. Proof: both are
full, faithful and essentially surjective (`thm:equivalence-iff`), hence so is `G ∘ F`: a
morphism `G(F(X)) → G(F(Y))` is `G(h')` for some `h' : F(X) → F(Y)`, and `h' = F(h'')`;
faithfulness composes; and every object `Z` of `E` has `Z ≅ G(Y)` and `Y ≅ F(X)` for some `Y`
and `X`, so `Z ≅ G(F(X))`. Then `thm:equivalence-iff` applies in the other direction. -/
theorem Functor.IsEquivalence.comp {C : Category.{u}} {D : Category.{v}} {E : Category.{w}}
    {F : Functor C D} {G : Functor D E} (hF : F.IsEquivalence) (hG : G.IsEquivalence) :
    (Functor.comp G F).IsEquivalence := by
  obtain ⟨fF, fa, eF⟩ := hF.full_faithful_essSurj
  obtain ⟨fG, ga, eG⟩ := hG.full_faithful_essSurj
  refine Functor.isEquivalence_of_full_faithful_essSurj _ (fun {X Y} h => ?_)
    (fun f g hfg => fa f g (ga _ _ hfg)) (fun Z => ?_)
  · obtain ⟨h', hh'⟩ := fG h
    obtain ⟨h'', hh''⟩ := fF h'
    exact ⟨h'', Eq.trans (congrArg G.map hh'') hh'⟩
  · obtain ⟨Y, ⟨eY⟩⟩ := eG Z
    obtain ⟨X, ⟨eX⟩⟩ := eF Y
    exact ⟨X, ⟨Iso.trans (G.mapIso eX) eY⟩⟩

end HomotopyHypothesis.CategoryTheory
