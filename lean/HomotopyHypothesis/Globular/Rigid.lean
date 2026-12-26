import HomotopyHypothesis.Globular.Whisker
import HomotopyHypothesis.Prerequisites.ColimitNatIso

/-!
# Rigidity, and transport along a natural isomorphism

This file formalizes two lemmas of the section "Rigidity and correction" (`sec:rigidity`) of the
blueprint chapter on globular extensions: rigidity of joined morphisms after a morphism out of a
tabular extension (`lem:rigidity`), and morphisms transported along a natural isomorphism that is
the identity at the globes (`lem:transport-nat-iso`). The correction lemma of the same section is in
`Globular/Correct.lean`.

Rigidity (`eq_of_joined_of_comp_eq`): let `X` be a tabular globular extension, `H : X → Y` a
morphism of globular extensions surjective on objects, and `A, B : Y → Z` joined morphisms with
`A ∘ H = B ∘ H`. Then `A = B`. For a two-cell `α : A ⇒ B`, the whiskered two-cell `αH` out of the
tabular `X` is the two-cell of the equation `A ∘ H = B ∘ H`, by uniqueness of two-cells
(`lem:two-cell-unique`). Every object of `Y` is some `H(x)`, so every component of `α` is the
transport morphism of `A(y) = B(y)`, and the naturality of `α` gives `A(f) = B(f)` for every
morphism `f`, read through these transport morphisms.

Transport (`GlobularFunctor.ofNatIso`, `TwoCell.toOfNatIso`): let `M : Y → Z` be a morphism of
globular extensions, `M'` a functor between the underlying categories with `M'(ι(D_n)) = ι(D_n)` for
every `n`, and `κ : M ≅ M'` a natural isomorphism whose component at every globe is the identity of
`ι(D_n)`, read through `M(ι(D_n)) = ι(D_n) = M'(ι(D_n))`. Then `M'` underlies a morphism of globular
extensions, and `κ` is a two-cell from `M` to it. Colimits of table diagrams go over along `κ`
(`lem:colimit-of-nat-iso`), the equation with the functors from the globes follows from the
naturality of `κ` at the images of morphisms of globes, and the two-cell from the condition at the
globes (`lem:two-cell-of-globes`). The correction lemma (`Globular/Correct.lean`) builds its
corrected morphism this way.

## Background

Recall from `Globular/TwoCell.lean` that a two-cell `α : F ⇒ G` (`TwoCell F G`, `def:two-cell`) is a
natural isomorphism between the underlying functors with `α_Z ∘ F(y) = G(y)` for every cell `y` of
every object `Z`, where `F(y)` and `G(y)` are image cells. Recall from `Globular/Whisker.lean` that
`F` and `G` are joined (`Joined F G`, `def:joined`) when there is a two-cell `F ⇒ G`, and that an
equation `F = G` gives a two-cell (`TwoCell.ofEq`, `def:two-cell-of-equation`); and from
`Globular/TableCocone.lean` that `X` is tabular (`IsTabular X`, `def:tabular`) when every object of
`X` is a globular sum of some table. A morphism of globular extensions `M` (`def:globular-functor`)
has an underlying functor `M.functor`, which commutes with the functors from the globes
(`M.globes`, so that `M.obj_incl n` is the equation `M(ι(D_n)) = ι(D_n)`) and carries colimit
cocones of table diagrams to colimit cocones (`M.preserves`). Recall from
`Prerequisites/NatIso.lean` that a natural isomorphism `κ : M ≅ M'` (`NatIso`, `def:nat-iso`) has
components `κ.app y : M(y) ≅ M'(y)`, natural in `y`, and from `Prerequisites/Iso.lean` that
`eqToHom h` is the transport morphism of an equation `h` of objects.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### Rigidity -/

/-- **Rigidity** (blueprint `lem:rigidity`): let `X` be a tabular globular extension, `H : X → Y` a
morphism of globular extensions that is surjective on objects, and `A, B : Y → Z` morphisms of
globular extensions with `A ∘ H = B ∘ H`. If `A` and `B` are joined, then `A = B`.

The proof is that of the blueprint. For a two-cell `α : A ⇒ B`, the whiskered two-cell `αH` and the
two-cell of the equation `A ∘ H = B ∘ H` are two-cells out of the tabular `X` between the same
morphisms, so they are equal (`lem:two-cell-unique`). So at every object `y = H(x)` the component
`α_y` is the transport morphism of `A(y) = B(y)`, and the naturality of `α` at a morphism `f` gives
`A(f) = B(f)`, read through these transport morphisms (`lem:functor-ext`). -/
theorem eq_of_joined_of_comp_eq {X Y Z : GlobularExtension} (hX : IsTabular X)
    {H : GlobularFunctor X Y} (hH : Function.Surjective H.functor.obj)
    {A B : GlobularFunctor Y Z}
    (hAB : GlobularFunctor.comp A H = GlobularFunctor.comp B H) (hJ : Joined A B) : A = B := by
  refine Nonempty.elim hJ (fun α => ?_)
  have hobj : ∀ y : Y.cat.Obj, A.obj y = B.obj y := by
    intro y
    refine Exists.elim (hH y) (fun x hx => ?_)
    subst hx
    exact Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor hAB) x
  have happ : ∀ y : Y.cat.Obj, α.app y = eqToHom (hobj y) := by
    intro y
    refine Exists.elim (hH y) (fun x hx => ?_)
    subst hx
    have hw : α.whiskerRight H = TwoCell.ofEq hAB := TwoCell.eq_of_isTabular hX _ _
    have := congrArg (fun β : TwoCell _ _ => β.app x) hw
    exact Eq.trans this (TwoCell.ofEq_app hAB x)
  refine GlobularFunctor.ext (Functor.ext_eqToHom _ _ hobj (fun {y y'} f => ?_))
  rw [← happ y, ← happ y']
  exact α.iso.naturality f

/-! ### Morphisms transported along a natural isomorphism that is the identity at the globes -/

/-- **Transport along a natural isomorphism that is the identity at the globes**, the morphism
(blueprint `lem:transport-nat-iso`): let `M : Y → Z` be a morphism of globular extensions, `M'` a
functor between the underlying categories with `M'(ι(D_n)) = ι(D_n)` for every `n` (`hob`), and
`κ : M ≅ M'` a natural isomorphism such that, for every `n`, the component `κ_{ι(D_n)}` followed by
the transport morphism of `M'(ι(D_n)) = ι(D_n)` is the transport morphism of `M(ι(D_n)) = ι(D_n)`
(`hκ`). This is the morphism of globular extensions with underlying functor `M'`. It commutes with
the functors from the globes by the naturality of `κ` at the images of morphisms of globes, and it
carries colimit cocones of table diagrams to colimit cocones because `M` does and `κ` relates the
two images (`lem:colimit-of-nat-iso`). -/
def GlobularFunctor.ofNatIso {Y Z : GlobularExtension} (M : GlobularFunctor Y Z)
    (M' : Functor Y.cat Z.cat) (κ : NatIso M.functor M')
    (hob : ∀ n : Nat, M'.obj (Y.incl.obj n) = Z.incl.obj n)
    (hκ : ∀ n : Nat, Z.cat.comp (eqToHom (hob n)) (κ.app (Y.incl.obj n)).hom
      = eqToHom (M.obj_incl n)) : GlobularFunctor Y Z where
  functor := M'
  globes := Functor.ext_eqToHom _ _ hob (fun {n m} g => by
    -- Both sides agree after composing with `κ` at `ι(D_n)`: by the naturality of `κ`, the
    -- equation of `M` with the functors from the globes, and `hκ` at `n` and at `m`.
    refine Iso.cancel_hom (κ.app (Y.incl.obj n)) _ _ ?_
    show Z.cat.comp (Z.cat.comp (eqToHom (hob m)) (M'.map (Y.incl.map g))) (κ.app _).hom
      = Z.cat.comp (Z.cat.comp (Z.incl.map g) (eqToHom (hob n))) (κ.app _).hom
    refine Eq.trans (Z.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => Z.cat.comp (eqToHom (hob m)) t)
      (κ.naturality (Y.incl.map g)).symm) ?_
    refine Eq.trans (Z.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => Z.cat.comp t (M.functor.map (Y.incl.map g))) (hκ m)) ?_
    refine Eq.trans (Functor.map_eq_of_eq M.globes g) ?_
    refine Eq.trans (congrArg (fun t => Z.cat.comp (Z.incl.map g) t) (hκ n).symm) ?_
    exact (Z.cat.assoc _ _ _).symm)
  preserves T c hc := IsColimit.of_natIso (NatIso.whiskerRight κ _)
    (M.preserves T c hc) (Cocone.map M' c) (κ.app c.pt) (fun j => (κ.naturality (c.leg j)))


/-- **Transport along a natural isomorphism that is the identity at the globes**, the two-cell
(blueprint `lem:transport-nat-iso`): under the hypotheses of `GlobularFunctor.ofNatIso`, `κ` is a
two-cell from `M` to the morphism of globular extensions with underlying functor `M'`. Its
condition at the identity cells of the globes, whose image cells are transport morphisms, is the
hypothesis `hκ` (`lem:two-cell-of-globes`). -/
def TwoCell.toOfNatIso {Y Z : GlobularExtension} (M : GlobularFunctor Y Z)
    (M' : Functor Y.cat Z.cat) (κ : NatIso M.functor M')
    (hob : ∀ n : Nat, M'.obj (Y.incl.obj n) = Z.incl.obj n)
    (hκ : ∀ n : Nat, Z.cat.comp (eqToHom (hob n)) (κ.app (Y.incl.obj n)).hom
      = eqToHom (M.obj_incl n)) : TwoCell M (GlobularFunctor.ofNatIso M M' κ hob hκ) :=
  TwoCell.ofGlobes κ (fun n => by
    show Z.cat.comp (κ.app (Y.incl.obj n)).hom
        (Z.cat.comp (M.functor.map (Y.cat.id _)) (eqToHom (M.obj_incl n).symm))
      = Z.cat.comp (M'.map (Y.cat.id _)) (eqToHom (hob n).symm)
    rw [M.functor.map_id, M'.map_id, Z.cat.id_comp, Z.cat.id_comp]
    refine eqToHom_comp_inj (hob n) _ _ ?_
    refine Eq.trans (Z.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => Z.cat.comp t _) (hκ n)) ?_
    exact Eq.trans (eqToHom_comp_symm _) (eqToHom_comp_symm (hob n)).symm)

end HomotopyHypothesis.Globular
