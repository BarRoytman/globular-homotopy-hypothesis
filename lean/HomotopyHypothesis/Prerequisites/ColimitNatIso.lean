import HomotopyHypothesis.Prerequisites.Colimit
import HomotopyHypothesis.Prerequisites.NatIso

/-!
# Colimits along natural isomorphisms, cancellation of isomorphisms, conjugate functors

This file formalizes one result of the section "Colimits" (`sec:colimits`) of the Prerequisites
chapter, colimits along a natural isomorphism of diagrams (blueprint `lem:colimit-of-nat-iso`),
and two of the section "Isomorphisms" (`sec:isomorphisms`): cancellation of an isomorphism on the
right (`lem:iso-cancel-right`) and the conjugate of a functor by isomorphisms
(`def:conj-functor`).

Let `θ : K ≅ K'` be a natural isomorphism of diagrams `K, K' : J → C`, let `c` be a colimit
cocone under `K` and `c'` a cocone under `K'`. If an isomorphism `e` from the vertex of `c` to the
vertex of `c'` satisfies `e ∘ c_j = c'_j ∘ θ_j` for every object `j` of `J`, then `c'` is a
colimit cocone (`IsColimit.of_natIso`). The results of `Prerequisites/Colimit.lean` keep the
diagram fixed: `IsColimit.push` moves the vertex along an isomorphism, and `IsColimit.map_of_map`
passes from one colimit of a diagram to another under a functor.

An isomorphism `e` can be cancelled on the right: `f ∘ e = g ∘ e` implies `f = g`
(`Iso.cancel_hom`; the left cancellation is `Iso.eq_inv_comp`, `lem:iso-cancel`). The identities
`(x ∘ e) ∘ (e⁻¹ ∘ y) = x ∘ y`, `e ∘ (e⁻¹ ∘ z) = z` and `e⁻¹ ∘ (e ∘ z) = z`
(`Iso.hom_inv_cancel'`, `Iso.hom_inv_comp`, `Iso.inv_hom_comp`) have no blueprint node of their
own; they serve the proof of `thm:equivalence-iff` (`Prerequisites/Equivalence.lean`).

For a functor `M : A → B` of small categories, a function `m` from the objects of `A` to the
objects of `B`, and isomorphisms `κ_a : M(a) ≅ m(a)`, the conjugate functor `conjFunctor M m κ`
is `a ↦ m(a)` on objects and `f ↦ κ_{a'} ∘ M(f) ∘ κ_a⁻¹` on a morphism `f : a → a'`; the
isomorphisms `κ_a` form a natural isomorphism from `M` to it (`conjNatIso`). It moves a functor
onto prescribed objects without changing it up to natural isomorphism.

## Background

Recall from `Prerequisites/Colimit.lean` that a cocone `c` under a diagram `K : J → C`
(`Cocone K`, `def:cocone`) is a vertex `c.pt` with legs `c_j = c.leg j : K(j) → c.pt` such that
`c_{j'} ∘ K(f) = c_j` for every morphism `f : j → j'` of `J`, and that `c` is a colimit cocone
(`IsColimit c`, `def:colimit`) when every cocone `d` under `K` is reached from `c` by exactly one
morphism `m : c.pt → d.pt` with `m ∘ c_j = d_j` for every `j`. Recall from
`Prerequisites/NatIso.lean` that a natural isomorphism `θ : K ≅ K'` (`NatIso K K'`, `def:nat-iso`)
is an isomorphism `θ_j = θ.app j : K(j) ≅ K'(j)` for every object `j`, with
`θ_{j'} ∘ K(f) = K'(f) ∘ θ_j` for every morphism `f : j → j'`. An isomorphism `e` (`Iso`,
`def:iso`) has the forward morphism `e.hom`, written `e`, and the inverse `e.inv`, written `e⁻¹`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v

/-- **Colimits along a natural isomorphism of diagrams** (blueprint `lem:colimit-of-nat-iso`): let
`θ : K ≅ K'` be a natural isomorphism of diagrams `K, K' : J → C`, `c` a colimit cocone under `K`,
`c'` a cocone under `K'`, and `e : c.pt ≅ c'.pt` an isomorphism of the vertices with
`e ∘ c_j = c'_j ∘ θ_j` for every object `j` of `J`. Then `c'` is a colimit cocone. Proof: a cocone
`d'` under `K'` gives the cocone `d` with legs `d'_j ∘ θ_j` under `K`; if `m` is the mediating
morphism from `c` to `d`, then `m ∘ e⁻¹` is a mediating morphism from `c'` to `d'`, and the only
one, since every such `m'` has `m' ∘ e = m` by the uniqueness of mediating morphisms out of `c`. -/
theorem IsColimit.of_natIso {J : Category.{v}} {C : Category.{u}} {K K' : Functor J C}
    (θ : NatIso K K') {c : Cocone K} (hc : IsColimit c) (c' : Cocone K')
    (e : Iso (C := C) c.pt c'.pt)
    (he : ∀ j : J.Obj, C.comp e.hom (c.leg j) = C.comp (c'.leg j) (θ.app j).hom) :
    IsColimit c' := by
  intro d'
  let d : Cocone K :=
    { pt := d'.pt
      leg := fun j => C.comp (d'.leg j) (θ.app j).hom
      leg_comp := fun {i j} f => by
        refine Eq.trans (C.assoc _ _ _) ?_
        refine Eq.trans (congrArg (fun t => C.comp (d'.leg j) t) (θ.naturality f)) ?_
        refine Eq.trans (C.assoc _ _ _).symm ?_
        exact congrArg (fun t => C.comp t (θ.app i).hom) (d'.leg_comp f) }
  have hleg' : ∀ j : J.Obj, C.comp e.inv (c'.leg j) = C.comp (c.leg j) (θ.app j).inv := by
    intro j
    refine (e.eq_inv_comp _ _ ?_).symm
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (θ.app j).inv) (he j)) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    exact Eq.trans (congrArg (fun t => C.comp (c'.leg j) t) (θ.app j).hom_inv) (C.comp_id _)
  refine ⟨C.comp (hc.desc d) e.inv, fun j => ?_, fun m hm => ?_⟩
  · refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (hc.desc d) t) (hleg' j)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (θ.app j).inv) (hc.desc_leg d j)) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    exact Eq.trans (congrArg (fun t => C.comp (d'.leg j) t) (θ.app j).hom_inv) (C.comp_id _)
  · have h1 : C.comp m e.hom = hc.desc d := hc.desc_unique d _ (fun j => by
      refine Eq.trans (C.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => C.comp m t) (he j)) ?_
      refine Eq.trans (C.assoc _ _ _).symm ?_
      exact congrArg (fun t => C.comp t (θ.app j).hom) (hm j))
    refine Eq.trans (C.comp_id m).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp m t) e.hom_inv.symm) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    exact congrArg (fun t => C.comp t e.inv) h1

/-- **Cancelling an isomorphism on the right** (blueprint `lem:iso-cancel-right`): if `e : X ≅ Y`
is an isomorphism and `f, g : Y → Z` are morphisms with `f ∘ e = g ∘ e`, then `f = g`. Proof:
compose both sides with `e⁻¹` on the right. The left cancellation is `Iso.eq_inv_comp`
(`lem:iso-cancel`). -/
theorem Iso.cancel_hom {C : Category.{u}} {X Y Z : C.Obj} (e : Iso (C := C) X Y)
    (f g : C.Hom Y Z) (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  refine Eq.trans (C.comp_id f).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp f t) e.hom_inv.symm) ?_
  refine Eq.trans (C.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp t e.inv) h) ?_
  refine Eq.trans (C.assoc _ _ _) ?_
  exact Eq.trans (congrArg (fun t => C.comp g t) e.hom_inv) (C.comp_id g)

/-- An isomorphism and its inverse cancel between two morphisms: for an isomorphism `e : A ≅ B`
and morphisms `x : B → Z` and `y : W → B`, `(x ∘ e) ∘ (e⁻¹ ∘ y) = x ∘ y`. No blueprint node of its
own; used in the proof of `thm:equivalence-iff`. -/
theorem Iso.hom_inv_cancel' {E : Category.{u}} {A B Z W : E.Obj} (e : Iso (C := E) A B)
    (x : E.Hom B Z) (y : E.Hom W B) :
    E.comp (E.comp x e.hom) (E.comp e.inv y) = E.comp x y :=
  Eq.trans (E.assoc _ _ _) (congrArg (fun t => E.comp x t) (Eq.trans (E.assoc _ _ _).symm
    (Eq.trans (congrArg (fun t => E.comp t y) e.hom_inv) (E.id_comp y))))

/-- An isomorphism after its inverse cancels: for an isomorphism `e : A ≅ B` and a morphism
`z : W → B`, `e ∘ (e⁻¹ ∘ z) = z`. No blueprint node of its own; used in the proof of
`thm:equivalence-iff`. -/
theorem Iso.hom_inv_comp {E : Category.{u}} {A B W : E.Obj} (e : Iso (C := E) A B)
    (z : E.Hom W B) : E.comp e.hom (E.comp e.inv z) = z :=
  Eq.trans (E.assoc _ _ _).symm (Eq.trans (congrArg (fun t => E.comp t z) e.hom_inv) (E.id_comp z))

/-- The inverse of an isomorphism after the isomorphism cancels: for an isomorphism `e : A ≅ B`
and a morphism `z : W → A`, `e⁻¹ ∘ (e ∘ z) = z`. No blueprint node of its own; used in the proof
of `thm:equivalence-iff`. -/
theorem Iso.inv_hom_comp {E : Category.{u}} {A B W : E.Obj} (e : Iso (C := E) A B)
    (z : E.Hom W A) : E.comp e.inv (E.comp e.hom z) = z :=
  Eq.trans (E.assoc _ _ _).symm (Eq.trans (congrArg (fun t => E.comp t z) e.inv_hom) (E.id_comp z))

/-- **The conjugate of a functor by isomorphisms** (blueprint `def:conj-functor`): for a functor
`M : A → B` of small categories, a function `m` from the objects of `A` to the objects of `B`, and
an isomorphism `κ_a : M(a) ≅ m(a)` for every object `a` of `A`, the functor `A → B` that is
`a ↦ m(a)` on objects and `f ↦ κ_{a'} ∘ M(f) ∘ κ_a⁻¹` on a morphism `f : a → a'`. It preserves
identities because `κ_a ∘ κ_a⁻¹ = id`, and composites because the middle factor
`κ_{a'}⁻¹ ∘ κ_{a'}` cancels. -/
def conjFunctor {A B : SmallCategory} (M : Functor A B) (m : A.Obj → B.Obj)
    (κ : (a : A.Obj) → Iso (C := B) (M.obj a) (m a)) : Functor A B where
  obj := m
  map {a a'} f := B.comp (κ a').hom (B.comp (M.map f) (κ a).inv)
  map_id a := by
    show B.comp (κ a).hom (B.comp (M.map (A.id a)) (κ a).inv) = B.id (m a)
    rw [M.map_id, B.id_comp]
    exact (κ a).hom_inv
  map_comp {a a' a''} g f := by
    show B.comp (κ a'').hom (B.comp (M.map (A.comp g f)) (κ a).inv)
      = B.comp (B.comp (κ a'').hom (B.comp (M.map g) (κ a').inv))
          (B.comp (κ a').hom (B.comp (M.map f) (κ a).inv))
    rw [M.map_comp, B.assoc, B.assoc, B.assoc]
    refine congrArg (fun t => B.comp (κ a'').hom t) ?_
    refine congrArg (fun t => B.comp (M.map g) t) ?_
    rw [← B.assoc (κ a').inv, (κ a').inv_hom, B.id_comp]

/-- **The natural isomorphism from a functor to its conjugate** (blueprint `def:conj-functor`):
for a functor `M : A → B` of small categories, a function `m` from the objects of `A` to the
objects of `B`, and isomorphisms `κ_a : M(a) ≅ m(a)`, the isomorphisms `κ_a` form a natural
isomorphism from `M` to `conjFunctor M m κ`; naturality at `f : a → a'` is
`κ_{a'} ∘ M(f) = (κ_{a'} ∘ M(f) ∘ κ_a⁻¹) ∘ κ_a`. -/
def conjNatIso {A B : SmallCategory} (M : Functor A B) (m : A.Obj → B.Obj)
    (κ : (a : A.Obj) → Iso (C := B) (M.obj a) (m a)) : NatIso M (conjFunctor M m κ) where
  app := κ
  naturality {a a'} f := by
    show B.comp (κ a').hom (M.map f) = B.comp (B.comp (κ a').hom (B.comp (M.map f) (κ a).inv))
      (κ a).hom
    rw [B.assoc, B.assoc, (κ a).inv_hom, B.comp_id]

end HomotopyHypothesis.CategoryTheory
