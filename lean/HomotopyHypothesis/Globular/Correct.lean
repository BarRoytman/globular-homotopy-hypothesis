import HomotopyHypothesis.Globular.Rigid

/-!
# Correction along a morphism bijective on objects

This file formalizes blueprint `lem:correction` of the section "Rigidity and correction"
(`sec:rigidity`). Let `P : X → Y` be a morphism of globular extensions that is injective and
surjective on objects, `M : Y → Z` and `N : X → Z` morphisms of globular extensions, and
`δ : M ∘ P ⇒ N` a two-cell. Then there are a morphism `M' : Y → Z` with `M' ∘ P = N` and a two-cell
`β : M ⇒ M'` whose component at `P(x)` is `δ_x`, read through the equation `M'(P(x)) = N(x)`
(`exists_comp_eq_twoCell`, part (1)). In particular, if `M ∘ P` is joined to `N`, then some `M'`
joined to `M` has `M' ∘ P = N` (`exists_comp_eq_of_joined`, part (2)).

The proof is that of the blueprint. Let `r` be a section of `P` on objects, chosen by surjectivity.
The corrected morphism `M'` is the conjugate of `M` by the isomorphisms `κ_y : M(y) ≅ N(r(y))`, the
transport morphism of `M(y) = M(P(r(y)))` followed by `δ_{r(y)}` (`conjFunctor`, blueprint
`def:conj-functor`), so that `M'(y) = N(r(y))`. Injectivity gives `r(ι(D_n)) = ι(D_n)`, and the
components of `δ` at the globes are transport morphisms (blueprint `lem:two-cell-globe`); so `κ` is
a transport morphism at the globes, and blueprint `lem:transport-nat-iso`
(`GlobularFunctor.ofNatIso`, `TwoCell.toOfNatIso`) makes `M'` a morphism of globular extensions and
`κ` a two-cell. Injectivity again gives `r(P(x)) = x`, so `κ_{P(x)}` is `δ_x`, and naturality of `δ`
gives `M' ∘ P = N`.

## Background

Recall from `Globular/TwoCell.lean` that a two-cell `δ : F ⇒ G` (`TwoCell F G`, blueprint
`def:two-cell`) is a natural isomorphism between the underlying functors with `δ_Z ∘ F(y) = G(y)`
for every cell `y` at every object `Z`, image cells being meant, and that `δ.app x` is the forward
morphism of its component at `x`; and from `Globular/Whisker.lean` that `F` and `G` are joined
(`Joined F G`, blueprint `def:joined`) when there is a two-cell `F ⇒ G`. A morphism `P` is injective
and surjective on objects when the object function `P.functor.obj` of its underlying functor is. The
composite `M ∘ P` is `GlobularFunctor.comp M P`, and `eqToHom h` is the transport morphism of an
equation `h` of objects (blueprint `rem:transport`). The conjugate functor and the natural
isomorphism to it (`conjFunctor`, `conjNatIso`, blueprint `def:conj-functor`) are those of
`Prerequisites/ColimitNatIso.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Correction along a morphism bijective on objects, with components (blueprint `lem:correction`
(1)): let `P : X → Y` be a morphism of globular extensions that is injective and surjective on
objects, `M : Y → Z` and `N : X → Z` morphisms of globular extensions, and `δ : M ∘ P ⇒ N` a
two-cell. Then there are a morphism `M' : Y → Z` of globular extensions with `M' ∘ P = N` and a
two-cell `β : M ⇒ M'` such that for every object `x` of `X` the component
`β_{P(x)} : M(P(x)) → M'(P(x))`, followed by the transport morphism of the equation
`M'(P(x)) = N(x)` that `M' ∘ P = N` gives, is `δ_x`. -/
theorem exists_comp_eq_twoCell {X Y Z : GlobularExtension} {P : GlobularFunctor X Y}
    (hPi : Function.Injective P.functor.obj) (hPs : Function.Surjective P.functor.obj)
    (M : GlobularFunctor Y Z) (N : GlobularFunctor X Z)
    (δ : TwoCell (GlobularFunctor.comp M P) N) :
    ∃ (M' : GlobularFunctor Y Z) (h : GlobularFunctor.comp M' P = N) (β : TwoCell M M'),
      ∀ x : X.cat.Obj, Z.cat.comp (eqToHom (Functor.obj_eq_of_eq
        (congrArg GlobularFunctor.functor h) x)) (β.app (P.obj x)) = δ.app x := by
  let r : Y.cat.Obj → X.cat.Obj := fun y => Classical.choose (hPs y)
  have hr : ∀ y : Y.cat.Obj, P.obj (r y) = y := fun y => Classical.choose_spec (hPs y)
  let κ : (y : Y.cat.Obj) → Iso (C := Z.cat) (M.obj y) (N.obj (r y)) := fun y =>
    (M.functor.mapIso (isoOfEq (hr y).symm)).trans (δ.iso.app (r y))
  -- For an object `x₀` equal to `x`, the component `κ` built from `δ_{x₀}`, read through
  -- `N(x₀) = N(x)`, is `δ_x`.
  have hκx : ∀ (x x₀ : X.cat.Obj) (h0 : x₀ = x) (hx : P.obj x₀ = P.obj x),
      Z.cat.comp (eqToHom (congrArg N.obj h0))
          (Z.cat.comp (δ.app x₀) (M.functor.map (eqToHom hx.symm))) = δ.app x := by
    intro x x₀ h0 hx
    subst h0
    have h1 : M.functor.map (eqToHom hx.symm) = Z.cat.id _ :=
      Eq.trans (congrArg M.functor.map (eqToHom_of_refl hx.symm)) (M.functor.map_id _)
    exact Eq.trans (Z.cat.id_comp _)
      (Eq.trans (congrArg (fun t => Z.cat.comp (δ.app x₀) t) h1) (Z.cat.comp_id _))
  -- At a globe, the component `κ` is a transport morphism (blueprint `lem:two-cell-globe`).
  have hκn : ∀ (n : Nat) (x₀ : X.cat.Obj) (h0 : x₀ = X.incl.obj n)
      (hx : P.obj x₀ = Y.incl.obj n),
      Z.cat.comp (eqToHom (Eq.trans (congrArg N.obj h0) (N.obj_incl n)))
          (Z.cat.comp (δ.app x₀) (M.functor.map (eqToHom hx.symm)))
        = eqToHom (M.obj_incl n) := by
    intro n x₀ h0 hx
    subst h0
    refine Eq.trans (Z.cat.assoc _ _ _).symm ?_
    have ha := δ.app_incl n
    refine Eq.trans (congrArg (fun t => Z.cat.comp t (M.functor.map (eqToHom hx.symm))) ha) ?_
    refine Eq.trans (congrArg (fun t => Z.cat.comp (eqToHom _) t)
      (Functor.map_eqToHom M.functor hx.symm)) ?_
    exact eqToHom_trans _ _
  have hrinc : ∀ n : Nat, r (Y.incl.obj n) = X.incl.obj n := fun n =>
    hPi (Eq.trans (hr _) (P.obj_incl n).symm)
  -- The corrected functor: `M` conjugated by `κ` (blueprint `def:conj-functor`).
  let M'f : Functor Y.cat Z.cat := conjFunctor M.functor (fun y => N.obj (r y)) κ
  let κN : NatIso M.functor M'f := conjNatIso M.functor (fun y => N.obj (r y)) κ
  have hob : ∀ n : Nat, M'f.obj (Y.incl.obj n) = Z.incl.obj n := fun n =>
    Eq.trans (congrArg N.obj (hrinc n)) (N.obj_incl n)
  have hκ : ∀ n : Nat, Z.cat.comp (eqToHom (hob n)) (κN.app (Y.incl.obj n)).hom
      = eqToHom (M.obj_incl n) := fun n => hκn n _ (hrinc n) (hr _)
  -- `M' ∘ P = N`: since `r(P(x)) = x`, the component `κ_{P(x)}` is `δ_x`, read through
  -- `M'(P(x)) = N(x)`; naturality of `δ` gives the equation on morphisms.
  have hobj : ∀ x : X.cat.Obj, M'f.obj (P.obj x) = N.obj x := fun x =>
    congrArg N.obj (hPi (hr (P.obj x)))
  have hκP : ∀ x : X.cat.Obj,
      Z.cat.comp (eqToHom (hobj x)) (κ (P.obj x)).hom = δ.app x := fun x =>
    hκx x _ (hPi (hr (P.obj x))) (hr (P.obj x))
  have hext : GlobularFunctor.comp (GlobularFunctor.ofNatIso M M'f κN hob hκ) P = N := by
    refine GlobularFunctor.ext (Functor.ext_eqToHom _ _ hobj (fun {x x'} f => ?_))
    show Z.cat.comp (eqToHom (hobj x'))
        (Z.cat.comp (κ (P.obj x')).hom (Z.cat.comp (M.functor.map (P.functor.map f))
          (κ (P.obj x)).inv)) = Z.cat.comp (N.functor.map f) (eqToHom (hobj x))
    refine Eq.trans (Z.cat.assoc _ _ _).symm ?_
    rw [hκP x']
    refine Iso.cancel_hom (κ (P.obj x)) _ _ ?_
    refine Eq.trans (Z.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => Z.cat.comp (δ.app x') t)
      (Eq.trans (Z.cat.assoc _ _ _) (Eq.trans (congrArg
        (fun t => Z.cat.comp (M.functor.map (P.functor.map f)) t) (κ (P.obj x)).inv_hom)
        (Z.cat.comp_id _)))) ?_
    refine Eq.trans (δ.iso.naturality f) ?_
    refine Eq.trans ?_ (Z.cat.assoc _ _ _).symm
    exact congrArg (fun t => Z.cat.comp (N.functor.map f) t) (hκP x).symm
  exact ⟨GlobularFunctor.ofNatIso M M'f κN hob hκ, hext, TwoCell.toOfNatIso M M'f κN hob hκ,
    fun x => hκP x⟩

/-- Correction along a morphism bijective on objects (blueprint `lem:correction` (2)): let
`P : X → Y` be a morphism of globular extensions that is injective and surjective on objects, and
`M : Y → Z` and `N : X → Z` morphisms of globular extensions such that `M ∘ P` is joined to `N`.
Then there is a morphism `M' : Y → Z` of globular extensions with `M' ∘ P = N` that is joined to
`M`: the morphism of part (1) for a two-cell `M ∘ P ⇒ N`. -/
theorem exists_comp_eq_of_joined {X Y Z : GlobularExtension} {P : GlobularFunctor X Y}
    (hPi : Function.Injective P.functor.obj) (hPs : Function.Surjective P.functor.obj)
    (M : GlobularFunctor Y Z) (N : GlobularFunctor X Z)
    (h : Joined (GlobularFunctor.comp M P) N) :
    ∃ M' : GlobularFunctor Y Z, GlobularFunctor.comp M' P = N ∧ Joined M M' :=
  Nonempty.elim h (fun δ => Exists.elim (exists_comp_eq_twoCell hPi hPs M N δ)
    (fun M' hM' => Exists.elim hM' (fun h hβ => Exists.elim hβ (fun β _ => ⟨M', h, ⟨β⟩⟩))))

end HomotopyHypothesis.Globular
