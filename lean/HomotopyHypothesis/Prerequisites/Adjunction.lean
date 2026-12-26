import HomotopyHypothesis.Prerequisites.Category

/-!
# Adjunctions

This file formalizes the section "Adjunctions" (`sec:adjunctions`) of the Prerequisites chapter.
An adjunction `F ⊣ G` between functors `F : C → D` and `G : D → C` (`Adjunction F G`,
`def:adjunction`) consists of, for every object `X` of `C` and every object `Y` of `D`, a function
`φ_{X,Y} : Hom_D(F X, Y) → Hom_C(X, G Y)` (`transpose X Y`) and an inverse function
`ψ_{X,Y}` (`transposeInv X Y`), with `φ` natural in `X` and in `Y`:
`φ(g ∘ F f) = φ(g) ∘ f` and `φ(h ∘ g) = G(h) ∘ φ(g)`. The inverses are then natural as well
(`lem:adjunction-inverse-natural`, `Adjunction.transposeInv_naturality_left`,
`Adjunction.transposeInv_naturality_right`).

The unit `η_X = φ(id_{F X}) : X → G(F X)` and the counit `ε_Y = ψ(id_{G Y}) : F(G Y) → Y`
(`def:adjunction-unit-counit`, `Adjunction.unit`, `Adjunction.counit`) recover the bijections,
`φ(g) = G(g) ∘ η_X` and `ψ(k) = ε_Y ∘ F(k)` (`lem:adjunction-unit-counit`,
`Adjunction.transpose_eq`, `Adjunction.transposeInv_eq`), and satisfy the triangle identities
`ε_{F X} ∘ F(η_X) = id_{F X}` and `G(ε_Y) ∘ η_{G Y} = id_{G Y}` (`lem:adjunction-triangle`,
`Adjunction.left_triangle`, `Adjunction.right_triangle`). Conversely, a unit and a counit
satisfying the triangle identities (`UnitCounitAdjunction F G`, `def:unit-counit-adjunction`) give
an adjunction (`Adjunction.ofUnitCounit`, `def:adjunction-of-unit-counit`) whose unit and counit
are the given ones (`lem:adjunction-of-unit-counit`, `Adjunction.ofUnitCounit_unit`,
`Adjunction.ofUnitCounit_counit`).

The natural bijections are the primary form of an adjunction, and an adjunction is data, not a
property (`rem:adjunction`). The triangle identities are stated at every object, since the library
whiskers natural isomorphisms (`Prerequisites/NatIso.lean`) but not natural transformations
(`rem:adjunction-forms`). No opposite category is used: the naturality of `ψ` is proved directly.

## Background

Recall from `Prerequisites/Category.lean` that `Functor.comp G F` is the composite `G ∘ F`, `G`
after `F`, and `Functor.id C` the identity functor; their values on an object `X` and a morphism
`f` are `G(F X)`, `G(F f)` and `X`, `f` by definition. `C.comp g f` is the composite `g ∘ f`. A
natural transformation `α : F ⇒ G` (`NatTrans F G`, `def:nat-trans`) has components
`α.app X : F X → G X` with `α_Y ∘ F(f) = G(f) ∘ α_X`, and is determined by its components
(`NatTrans.ext`, `lem:nat-trans-ext`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v

/-- **Adjunction** (blueprint `def:adjunction`). An adjunction `F ⊣ G` between functors
`F : C → D` and `G : D → C` consists of, for every object `X` of `C` and every object `Y` of `D`,
a function `φ = transpose X Y : Hom_D(F X, Y) → Hom_C(X, G Y)` and a function
`ψ = transposeInv X Y` in the other direction, inverse to each other, with `φ` natural in `X`,
`φ(g ∘ F(f)) = φ(g) ∘ f` for `f : X' → X`, and in `Y`, `φ(h ∘ g) = G(h) ∘ φ(g)` for `h : Y → Y'`.
`F` is the left adjoint and `G` the right adjoint; `φ(g)` is the transpose of `g`. -/
structure Adjunction {C : Category.{u}} {D : Category.{v}} (F : Functor C D)
    (G : Functor D C) where
  transpose : (X : C.Obj) → (Y : D.Obj) → D.Hom (F.obj X) Y → C.Hom X (G.obj Y)
  transposeInv : (X : C.Obj) → (Y : D.Obj) → C.Hom X (G.obj Y) → D.Hom (F.obj X) Y
  transposeInv_transpose : ∀ (X : C.Obj) (Y : D.Obj) (g : D.Hom (F.obj X) Y),
    transposeInv X Y (transpose X Y g) = g
  transpose_transposeInv : ∀ (X : C.Obj) (Y : D.Obj) (f : C.Hom X (G.obj Y)),
    transpose X Y (transposeInv X Y f) = f
  transpose_naturality_left : ∀ {X' X : C.Obj} {Y : D.Obj} (f : C.Hom X' X)
    (g : D.Hom (F.obj X) Y), transpose X' Y (D.comp g (F.map f)) = C.comp (transpose X Y g) f
  transpose_naturality_right : ∀ {X : C.Obj} {Y Y' : D.Obj} (h : D.Hom Y Y')
    (g : D.Hom (F.obj X) Y), transpose X Y' (D.comp h g) = C.comp (G.map h) (transpose X Y g)

namespace Adjunction

variable {C : Category.{u}} {D : Category.{v}} {F : Functor C D} {G : Functor D C}

/-- The inverse `ψ` of the bijection of an adjunction is determined by `φ`: if `φ(g) = k`, then
`ψ(k) = g`. A step of the proof of `lem:adjunction-inverse-natural`, with no blueprint node of its
own. -/
theorem transposeInv_eq_of_transpose_eq (adj : Adjunction F G) {X : C.Obj} {Y : D.Obj}
    (g : D.Hom (F.obj X) Y) (k : C.Hom X (G.obj Y)) (h : adj.transpose X Y g = k) :
    adj.transposeInv X Y k = g := by
  subst h
  exact adj.transposeInv_transpose X Y g

/-- **The inverses of an adjunction are natural**, first equation (blueprint
`lem:adjunction-inverse-natural`): `ψ(k ∘ f) = ψ(k) ∘ F(f)` for `f : X' → X` and `k : X → G Y`.
Proof: apply `φ`; by the naturality of `φ` in `X`, `φ(ψ(k) ∘ F(f)) = φ(ψ(k)) ∘ f = k ∘ f`. -/
theorem transposeInv_naturality_left (adj : Adjunction F G) {X' X : C.Obj} {Y : D.Obj}
    (f : C.Hom X' X) (k : C.Hom X (G.obj Y)) :
    adj.transposeInv X' Y (C.comp k f) = D.comp (adj.transposeInv X Y k) (F.map f) := by
  have h : adj.transpose X' Y (D.comp (adj.transposeInv X Y k) (F.map f)) = C.comp k f :=
    Eq.trans (adj.transpose_naturality_left f (adj.transposeInv X Y k))
      (congrArg (fun t => C.comp t f) (adj.transpose_transposeInv X Y k))
  exact adj.transposeInv_eq_of_transpose_eq _ _ h

/-- **The inverses of an adjunction are natural**, second equation (blueprint
`lem:adjunction-inverse-natural`): `ψ(G(h) ∘ k) = h ∘ ψ(k)` for `h : Y → Y'` and `k : X → G Y`.
Proof: apply `φ`; by the naturality of `φ` in `Y`, `φ(h ∘ ψ(k)) = G(h) ∘ φ(ψ(k)) = G(h) ∘ k`. -/
theorem transposeInv_naturality_right (adj : Adjunction F G) {X : C.Obj} {Y Y' : D.Obj}
    (h : D.Hom Y Y') (k : C.Hom X (G.obj Y)) :
    adj.transposeInv X Y' (C.comp (G.map h) k) = D.comp h (adj.transposeInv X Y k) := by
  have h' : adj.transpose X Y' (D.comp h (adj.transposeInv X Y k)) = C.comp (G.map h) k :=
    Eq.trans (adj.transpose_naturality_right h (adj.transposeInv X Y k))
      (congrArg (fun t => C.comp (G.map h) t) (adj.transpose_transposeInv X Y k))
  exact adj.transposeInv_eq_of_transpose_eq _ _ h'

/-- **Unit of an adjunction** (blueprint `def:adjunction-unit-counit`): the natural transformation
`η : id_C ⇒ G ∘ F` with components `η_X = φ(id_{F X}) : X → G(F X)`. It is natural because, for
`f : X → X'`, both `η_{X'} ∘ f` and `G(F(f)) ∘ η_X` equal `φ(F(f))`, by the naturality of `φ` in
`X` and in `Y`. -/
def unit (adj : Adjunction F G) : NatTrans (Functor.id C) (Functor.comp G F) where
  app X := adj.transpose X (F.obj X) (D.id (F.obj X))
  naturality {X X'} f := by
    show C.comp (adj.transpose X' (F.obj X') (D.id (F.obj X'))) f
      = C.comp (G.map (F.map f)) (adj.transpose X (F.obj X) (D.id (F.obj X)))
    have h₁ : C.comp (adj.transpose X' (F.obj X') (D.id (F.obj X'))) f
        = adj.transpose X (F.obj X') (F.map f) :=
      Eq.trans (adj.transpose_naturality_left f (D.id (F.obj X'))).symm
        (congrArg (adj.transpose X (F.obj X')) (D.id_comp (F.map f)))
    have h₂ : C.comp (G.map (F.map f)) (adj.transpose X (F.obj X) (D.id (F.obj X)))
        = adj.transpose X (F.obj X') (F.map f) :=
      Eq.trans (adj.transpose_naturality_right (F.map f) (D.id (F.obj X))).symm
        (congrArg (adj.transpose X (F.obj X')) (D.comp_id (F.map f)))
    exact Eq.trans h₁ h₂.symm

/-- The component of the unit at `X` is `φ(id_{F X})`, by definition
(`def:adjunction-unit-counit`; no blueprint node of its own). -/
theorem unit_app (adj : Adjunction F G) (X : C.Obj) :
    adj.unit.app X = adj.transpose X (F.obj X) (D.id (F.obj X)) := rfl

/-- **Counit of an adjunction** (blueprint `def:adjunction-unit-counit`): the natural
transformation `ε : F ∘ G ⇒ id_D` with components `ε_Y = ψ(id_{G Y}) : F(G Y) → Y`. It is natural
because, for `h : Y → Y'`, both `ε_{Y'} ∘ F(G(h))` and `h ∘ ε_Y` equal `ψ(G(h))`, by the
naturality of `ψ` in `X` and in `Y` (`lem:adjunction-inverse-natural`). -/
def counit (adj : Adjunction F G) : NatTrans (Functor.comp F G) (Functor.id D) where
  app Y := adj.transposeInv (G.obj Y) Y (C.id (G.obj Y))
  naturality {Y Y'} h := by
    show D.comp (adj.transposeInv (G.obj Y') Y' (C.id (G.obj Y'))) (F.map (G.map h))
      = D.comp h (adj.transposeInv (G.obj Y) Y (C.id (G.obj Y)))
    have h₁ : D.comp (adj.transposeInv (G.obj Y') Y' (C.id (G.obj Y'))) (F.map (G.map h))
        = adj.transposeInv (G.obj Y) Y' (G.map h) :=
      Eq.trans (adj.transposeInv_naturality_left (G.map h) (C.id (G.obj Y'))).symm
        (congrArg (adj.transposeInv (G.obj Y) Y') (C.id_comp (G.map h)))
    have h₂ : D.comp h (adj.transposeInv (G.obj Y) Y (C.id (G.obj Y)))
        = adj.transposeInv (G.obj Y) Y' (G.map h) :=
      Eq.trans (adj.transposeInv_naturality_right h (C.id (G.obj Y))).symm
        (congrArg (adj.transposeInv (G.obj Y) Y') (C.comp_id (G.map h)))
    exact Eq.trans h₁ h₂.symm

/-- The component of the counit at `Y` is `ψ(id_{G Y})`, by definition
(`def:adjunction-unit-counit`; no blueprint node of its own). -/
theorem counit_app (adj : Adjunction F G) (Y : D.Obj) :
    adj.counit.app Y = adj.transposeInv (G.obj Y) Y (C.id (G.obj Y)) := rfl

/-- **An adjunction through its unit**, first equation (blueprint `lem:adjunction-unit-counit`):
`φ(g) = G(g) ∘ η_X` for `g : F X → Y`. Proof: `g = g ∘ id_{F X}`, and `φ` is natural in `Y`. -/
theorem transpose_eq (adj : Adjunction F G) {X : C.Obj} {Y : D.Obj} (g : D.Hom (F.obj X) Y) :
    adj.transpose X Y g = C.comp (G.map g) (adj.unit.app X) :=
  Eq.trans (congrArg (adj.transpose X Y) (D.comp_id g).symm)
    (adj.transpose_naturality_right g (D.id (F.obj X)))

/-- **An adjunction through its counit**, second equation (blueprint
`lem:adjunction-unit-counit`): `ψ(k) = ε_Y ∘ F(k)` for `k : X → G Y`. Proof: `k = id_{G Y} ∘ k`,
and `ψ` is natural in `X` (`transposeInv_naturality_left`, `lem:adjunction-inverse-natural`). -/
theorem transposeInv_eq (adj : Adjunction F G) {X : C.Obj} {Y : D.Obj} (k : C.Hom X (G.obj Y)) :
    adj.transposeInv X Y k = D.comp (adj.counit.app Y) (F.map k) :=
  Eq.trans (congrArg (adj.transposeInv X Y) (C.id_comp k).symm)
    (adj.transposeInv_naturality_left k (C.id (G.obj Y)))

/-- **First triangle identity** (blueprint `lem:adjunction-triangle`):
`ε_{F X} ∘ F(η_X) = id_{F X}` for every object `X` of `C`. Proof: by `transposeInv_eq`
(`lem:adjunction-unit-counit`) the left side is `ψ(η_X) = ψ(φ(id_{F X})) = id_{F X}`. -/
theorem left_triangle (adj : Adjunction F G) (X : C.Obj) :
    D.comp (adj.counit.app (F.obj X)) (F.map (adj.unit.app X)) = D.id (F.obj X) :=
  Eq.trans (adj.transposeInv_eq (X := X) (Y := F.obj X) (adj.unit.app X)).symm
    (adj.transposeInv_transpose X (F.obj X) (D.id (F.obj X)))

/-- **Second triangle identity** (blueprint `lem:adjunction-triangle`):
`G(ε_Y) ∘ η_{G Y} = id_{G Y}` for every object `Y` of `D`. Proof: by `transpose_eq`
(`lem:adjunction-unit-counit`) the left side is `φ(ε_Y) = φ(ψ(id_{G Y})) = id_{G Y}`. -/
theorem right_triangle (adj : Adjunction F G) (Y : D.Obj) :
    C.comp (G.map (adj.counit.app Y)) (adj.unit.app (G.obj Y)) = C.id (G.obj Y) :=
  Eq.trans (adj.transpose_eq (X := G.obj Y) (Y := Y) (adj.counit.app Y)).symm
    (adj.transpose_transposeInv (G.obj Y) Y (C.id (G.obj Y)))

end Adjunction

/-- **Unit-counit adjunction** (blueprint `def:unit-counit-adjunction`). For functors
`F : C → D` and `G : D → C`, natural transformations `η : id_C ⇒ G ∘ F` and `ε : F ∘ G ⇒ id_D`
satisfying the triangle identities `ε_{F X} ∘ F(η_X) = id_{F X}` for every object `X` of `C` and
`G(ε_Y) ∘ η_{G Y} = id_{G Y}` for every object `Y` of `D`. The unit and counit of an adjunction
form one (`Adjunction.left_triangle`, `Adjunction.right_triangle`, `lem:adjunction-triangle`), and
conversely one gives an adjunction (`Adjunction.ofUnitCounit`, `def:adjunction-of-unit-counit`). -/
structure UnitCounitAdjunction {C : Category.{u}} {D : Category.{v}} (F : Functor C D)
    (G : Functor D C) where
  unit : NatTrans (Functor.id C) (Functor.comp G F)
  counit : NatTrans (Functor.comp F G) (Functor.id D)
  left_triangle : ∀ X : C.Obj,
    D.comp (counit.app (F.obj X)) (F.map (unit.app X)) = D.id (F.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (G.map (counit.app Y)) (unit.app (G.obj Y)) = C.id (G.obj Y)

namespace Adjunction

variable {C : Category.{u}} {D : Category.{v}} {F : Functor C D} {G : Functor D C}

/-- **The adjunction of a unit and a counit** (blueprint `def:adjunction-of-unit-counit`): for
natural transformations `η : id_C ⇒ G ∘ F` and `ε : F ∘ G ⇒ id_D` satisfying the triangle
identities, the functions `φ(g) = G(g) ∘ η_X` and `ψ(k) = ε_Y ∘ F(k)` form an adjunction. The
equation `ψ(φ(g)) = g` follows from `F(G(g) ∘ η_X) = F(G(g)) ∘ F(η_X)`, the naturality of `ε` at
`g` and the first triangle identity; the equation `φ(ψ(k)) = k` from the naturality of `η` at `k`
and the second triangle identity. `φ` is natural in `X` by the naturality of `η`, and in `Y`
because `G` preserves composites. -/
def ofUnitCounit (adj : UnitCounitAdjunction F G) : Adjunction F G where
  transpose X _ g := C.comp (G.map g) (adj.unit.app X)
  transposeInv _ Y k := D.comp (adj.counit.app Y) (F.map k)
  transposeInv_transpose X Y g := by
    show D.comp (adj.counit.app Y) (F.map (C.comp (G.map g) (adj.unit.app X))) = g
    have h₁ : F.map (C.comp (G.map g) (adj.unit.app X))
        = D.comp (F.map (G.map g)) (F.map (adj.unit.app X)) :=
      F.map_comp (G.map g) (adj.unit.app X)
    have h₂ : D.comp (adj.counit.app Y) (F.map (G.map g))
        = D.comp g (adj.counit.app (F.obj X)) :=
      adj.counit.naturality g
    refine Eq.trans (congrArg (D.comp (adj.counit.app Y)) h₁) ?_
    refine Eq.trans (D.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => D.comp t (F.map (adj.unit.app X))) h₂) ?_
    refine Eq.trans (D.assoc _ _ _) ?_
    refine Eq.trans (congrArg (D.comp g) (adj.left_triangle X)) ?_
    exact D.comp_id g
  transpose_transposeInv X Y k := by
    show C.comp (G.map (D.comp (adj.counit.app Y) (F.map k))) (adj.unit.app X) = k
    have h₁ : G.map (D.comp (adj.counit.app Y) (F.map k))
        = C.comp (G.map (adj.counit.app Y)) (G.map (F.map k)) :=
      G.map_comp (adj.counit.app Y) (F.map k)
    have h₂ : C.comp (G.map (F.map k)) (adj.unit.app X) = C.comp (adj.unit.app (G.obj Y)) k :=
      (adj.unit.naturality k).symm
    refine Eq.trans (congrArg (fun t => C.comp t (adj.unit.app X)) h₁) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (C.comp (G.map (adj.counit.app Y))) h₂) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t k) (adj.right_triangle Y)) ?_
    exact C.id_comp k
  transpose_naturality_left {X' X _} f g := by
    show C.comp (G.map (D.comp g (F.map f))) (adj.unit.app X')
      = C.comp (C.comp (G.map g) (adj.unit.app X)) f
    have h₁ : G.map (D.comp g (F.map f)) = C.comp (G.map g) (G.map (F.map f)) :=
      G.map_comp g (F.map f)
    have h₂ : C.comp (G.map (F.map f)) (adj.unit.app X') = C.comp (adj.unit.app X) f :=
      (adj.unit.naturality f).symm
    refine Eq.trans (congrArg (fun t => C.comp t (adj.unit.app X')) h₁) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (C.comp (G.map g)) h₂) ?_
    exact (C.assoc _ _ _).symm
  transpose_naturality_right {X _ _} h g := by
    show C.comp (G.map (D.comp h g)) (adj.unit.app X)
      = C.comp (G.map h) (C.comp (G.map g) (adj.unit.app X))
    exact Eq.trans (congrArg (fun t => C.comp t (adj.unit.app X)) (G.map_comp h g))
      (C.assoc _ _ _)

/-- The bijection of the adjunction of a unit and a counit is `φ(g) = G(g) ∘ η_X`, by definition
(`def:adjunction-of-unit-counit`; no blueprint node of its own). -/
theorem ofUnitCounit_transpose (adj : UnitCounitAdjunction F G) (X : C.Obj) (Y : D.Obj)
    (g : D.Hom (F.obj X) Y) :
    (ofUnitCounit adj).transpose X Y g = C.comp (G.map g) (adj.unit.app X) := rfl

/-- The inverse bijection of the adjunction of a unit and a counit is `ψ(k) = ε_Y ∘ F(k)`, by
definition (`def:adjunction-of-unit-counit`; no blueprint node of its own). -/
theorem ofUnitCounit_transposeInv (adj : UnitCounitAdjunction F G) (X : C.Obj) (Y : D.Obj)
    (k : C.Hom X (G.obj Y)) :
    (ofUnitCounit adj).transposeInv X Y k = D.comp (adj.counit.app Y) (F.map k) := rfl

/-- **The unit of the adjunction of a unit and a counit** (blueprint
`lem:adjunction-of-unit-counit`): the unit of `Adjunction.ofUnitCounit` is the given `η`, since its
component at `X` is `G(id_{F X}) ∘ η_X = η_X`. -/
theorem ofUnitCounit_unit (adj : UnitCounitAdjunction F G) :
    (ofUnitCounit adj).unit = adj.unit := by
  refine NatTrans.ext _ _ ?_
  funext X
  show C.comp (G.map (D.id (F.obj X))) (adj.unit.app X) = adj.unit.app X
  exact Eq.trans (congrArg (fun t => C.comp t (adj.unit.app X)) (G.map_id (F.obj X)))
    (C.id_comp (adj.unit.app X))

/-- **The counit of the adjunction of a unit and a counit** (blueprint
`lem:adjunction-of-unit-counit`): the counit of `Adjunction.ofUnitCounit` is the given `ε`, since
its component at `Y` is `ε_Y ∘ F(id_{G Y}) = ε_Y`. -/
theorem ofUnitCounit_counit (adj : UnitCounitAdjunction F G) :
    (ofUnitCounit adj).counit = adj.counit := by
  refine NatTrans.ext _ _ ?_
  funext Y
  show D.comp (adj.counit.app Y) (F.map (C.id (G.obj Y))) = adj.counit.app Y
  exact Eq.trans (congrArg (D.comp (adj.counit.app Y)) (F.map_id (G.obj Y)))
    (D.comp_id (adj.counit.app Y))

end Adjunction

end HomotopyHypothesis.CategoryTheory
