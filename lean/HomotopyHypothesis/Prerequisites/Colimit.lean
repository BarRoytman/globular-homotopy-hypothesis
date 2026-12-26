import HomotopyHypothesis.Prerequisites.Iso

/-!
# Cocones and colimits

This file formalizes the section "Colimits" (`sec:colimits`) of the Prerequisites chapter, up to
colimits along a natural isomorphism of diagrams, which are in `Prerequisites/ColimitNatIso.lean`:
cocones and their images under a functor (blueprint `def:cocone`), the push of a cocone along a
morphism (`def:cocone-push`), colimits and their mediating morphisms (`def:colimit`,
`lem:colimit-desc`), uniqueness of morphisms out of a colimit (`lem:colimit-hom-ext`), uniqueness
of colimits (`lem:colimit-unique`), the push of a colimit along an isomorphism
(`lem:colimit-push`), and functors that carry one colimit of a diagram to a colimit
(`lem:colimit-map-of-map`).

Being a colimit is a property of a cocone (`IsColimit`, an exists-unique statement;
`rem:colimit-choice`). The mediating morphism `IsColimit.desc` is extracted from the existence
part by choice; by the uniqueness part every morphism with the defining equations equals it, so
nothing depends on the choice. The indexing category may be at any level, independently of the
level of the target category.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v w

/-- **Cocone** under a functor `F : J → C` (blueprint `def:cocone`): a vertex `pt` and a leg
`c_j : F(j) → pt` for every object `j` of `J`, with `c_j ∘ F(f) = c_i` for every morphism
`f : i → j` of `J`. -/
structure Cocone {J : Category.{v}} {C : Category.{u}} (F : Functor J C) where
  pt : C.Obj
  leg : (X : J.Obj) → C.Hom (F.obj X) pt
  leg_comp : ∀ {X Y : J.Obj} (f : J.Hom X Y), C.comp (leg Y) (F.map f) = leg X

/-- **The image of a cocone under a functor** (blueprint `def:cocone`): for `G : C → D` and a
cocone `c` under `F` with vertex `P`, the cocone `G(c)` under `G ∘ F` with vertex `G(P)` and legs
`G(c_j)`. -/
def Cocone.map {J : Category.{v}} {C : Category.{u}} {D : Category.{w}} {F : Functor J C}
    (G : Functor C D) (c : Cocone F) : Cocone (Functor.comp G F) where
  pt := G.obj c.pt
  leg X := G.map (c.leg X)
  leg_comp f := Eq.trans (G.map_comp (c.leg _) (F.map f)).symm (congrArg G.map (c.leg_comp f))

/-- The image `G(c)` of a cocone `c` under a functor `G` has as vertex the image under `G` of the
vertex of `c`, by definition (`def:cocone`; no blueprint node of its own). -/
theorem Cocone.map_pt {J : Category.{v}} {C : Category.{u}} {D : Category.{w}} {F : Functor J C}
    (G : Functor C D) (c : Cocone F) : (Cocone.map G c).pt = G.obj c.pt := rfl

/-- The leg at `X` of the image `G(c)` of a cocone `c` under a functor `G` is `G(c_X)`, by
definition (`def:cocone`; no blueprint node of its own). -/
theorem Cocone.map_leg {J : Category.{v}} {C : Category.{u}} {D : Category.{w}}
    {F : Functor J C} (G : Functor C D) (c : Cocone F) (X : J.Obj) :
    (Cocone.map G c).leg X = G.map (c.leg X) := rfl

/-- Two cocones `a`, `b` under `F` are equal if their vertices are equal, `h : a.pt = b.pt`, and
`t ∘ a_X = b_X` for every object `X`, where `t` is the transport morphism of `h`
(`def:transport`). No blueprint node of its own. -/
theorem Cocone.ext {J : Category.{v}} {C : Category.{u}} {F : Functor J C} :
    ∀ (a b : Cocone F) (h : a.pt = b.pt),
      (∀ X : J.Obj, C.comp (eqToHom h) (a.leg X) = b.leg X) → a = b := by
  intro a b h hleg
  cases a with
  | mk pa la ha =>
    cases b with
    | mk pb lb hb =>
      have hp : pa = pb := h
      subst hp
      have hl : la = lb := funext fun X => Eq.trans (C.id_comp (la X)).symm (hleg X)
      subst hl
      rfl

/-- **Colimit** (blueprint `def:colimit`): the cocone `c` under `F` is a colimit if for every
cocone `d` under `F` there is exactly one morphism `m` from the vertex of `c` to that of `d` with
`m ∘ c_X = d_X` for every object `X`. -/
def IsColimit {J : Category.{v}} {C : Category.{u}} {F : Functor J C} (c : Cocone F) : Prop :=
  ∀ d : Cocone F, ∃ m : C.Hom c.pt d.pt,
    (∀ X : J.Obj, C.comp m (c.leg X) = d.leg X) ∧
      ∀ m' : C.Hom c.pt d.pt, (∀ X : J.Obj, C.comp m' (c.leg X) = d.leg X) → m' = m

/-- The definition of a colimit, unfolded (`def:colimit`; no blueprint node of its own). -/
theorem isColimit_def {J : Category.{v}} {C : Category.{u}} {F : Functor J C} (c : Cocone F) :
    IsColimit c ↔ ∀ d : Cocone F, ∃ m : C.Hom c.pt d.pt,
      (∀ X : J.Obj, C.comp m (c.leg X) = d.leg X) ∧
        ∀ m' : C.Hom c.pt d.pt, (∀ X : J.Obj, C.comp m' (c.leg X) = d.leg X) → m' = m :=
  Iff.rfl

/-- **The mediating morphism** `desc(c, d)` from a colimit `c` to a cocone `d` (blueprint
`def:colimit`), chosen from the existence part of the universal property. -/
noncomputable def IsColimit.desc {J : Category.{v}} {C : Category.{u}} {F : Functor J C}
    {c : Cocone F} (hc : IsColimit c) (d : Cocone F) : C.Hom c.pt d.pt :=
  (hc d).choose

/-- **The mediating morphism is compatible with the legs** (blueprint `lem:colimit-desc`, first
part): `desc(c, d) ∘ c_X = d_X` for every object `X`. -/
theorem IsColimit.desc_leg {J : Category.{v}} {C : Category.{u}} {F : Functor J C}
    {c : Cocone F} (hc : IsColimit c) (d : Cocone F) (X : J.Obj) :
    C.comp (hc.desc d) (c.leg X) = d.leg X :=
  (hc d).choose_spec.left X

/-- **The mediating morphism is unique** (blueprint `lem:colimit-desc`, second part): every
morphism `m` out of the vertex of the colimit `c` with `m ∘ c_X = d_X` for every object `X` is
`desc(c, d)`. -/
theorem IsColimit.desc_unique {J : Category.{v}} {C : Category.{u}} {F : Functor J C}
    {c : Cocone F} (hc : IsColimit c) (d : Cocone F) (m : C.Hom c.pt d.pt)
    (hm : ∀ X : J.Obj, C.comp m (c.leg X) = d.leg X) : m = hc.desc d :=
  (hc d).choose_spec.right m hm

/-- **Morphisms out of a colimit are determined by the legs** (blueprint `lem:colimit-hom-ext`):
if `m ∘ c_X = m' ∘ c_X` for every object `X`, then `m = m'`. Proof: both are the mediating
morphism to the cocone with legs `m ∘ c_X`. -/
theorem IsColimit.hom_ext {J : Category.{v}} {C : Category.{u}} {F : Functor J C} {c : Cocone F}
    (hc : IsColimit c) {Z : C.Obj} (m m' : C.Hom c.pt Z)
    (h : ∀ X : J.Obj, C.comp m (c.leg X) = C.comp m' (c.leg X)) : m = m' :=
  Exists.elim
    (hc { pt := Z
          leg := fun X => C.comp m (c.leg X)
          leg_comp := fun f => Eq.trans (C.assoc m (c.leg _) (F.map f))
            (congrArg (fun t => C.comp m t) (c.leg_comp f)) })
    fun _ hu => Eq.trans (hu.right m (fun _ => rfl)) (hu.right m' (fun X => (h X).symm)).symm

/-- **Colimits are unique up to isomorphism** (blueprint `lem:colimit-unique`): for two colimits
`c`, `c'` of one diagram there is an isomorphism `e` between their vertices with
`e ∘ c_X = c'_X` for every object `X`. Proof: the mediating morphisms in the two directions
compose to identities by `hom_ext`. -/
theorem IsColimit.exists_iso_leg {J : Category.{v}} {C : Category.{u}} {F : Functor J C}
    {c c' : Cocone F} (hc : IsColimit c) (hc' : IsColimit c') :
    ∃ e : Iso c.pt c'.pt, ∀ X : J.Obj, C.comp e.hom (c.leg X) = c'.leg X :=
  Exists.elim (hc c') fun u hu => Exists.elim (hc' c) fun v hv =>
    ⟨{ hom := u
       inv := v
       inv_hom := hc.hom_ext _ _ (fun X =>
         Eq.trans (C.assoc v u (c.leg X))
           (Eq.trans (congrArg (fun t => C.comp v t) (hu.left X))
             (Eq.trans (hv.left X) (C.id_comp (c.leg X)).symm)))
       hom_inv := hc'.hom_ext _ _ (fun X =>
         Eq.trans (C.assoc u v (c'.leg X))
           (Eq.trans (congrArg (fun t => C.comp u t) (hv.left X))
             (Eq.trans (hu.left X) (C.id_comp (c'.leg X)).symm))) },
     hu.left⟩

/-- **Pushing a cocone along a morphism** (blueprint `def:cocone-push`): for a cocone `c` with
vertex `P` and `f : P → Y`, the cocone with vertex `Y` and legs `f ∘ c_X`. -/
def Cocone.push {J : Category.{v}} {C : Category.{u}} {F : Functor J C} (c : Cocone F)
    {Y : C.Obj} (f : C.Hom c.pt Y) : Cocone F where
  pt := Y
  leg X := C.comp f (c.leg X)
  leg_comp p := Eq.trans (C.assoc f (c.leg _) (F.map p))
    (congrArg (fun t => C.comp f t) (c.leg_comp p))

/-- **A colimit pushed along an isomorphism is a colimit** (blueprint `lem:colimit-push`): for a
colimit `c` and an isomorphism `e` from its vertex to `Y`, the push of `c` along `e` is a colimit.
The mediating morphism of the pushed cocone is the old one followed by the inverse of `e`. -/
theorem IsColimit.push {J : Category.{v}} {C : Category.{u}} {F : Functor J C} {c : Cocone F}
    (hc : IsColimit c) {Y : C.Obj} (e : Iso c.pt Y) : IsColimit (c.push e.hom) := by
  intro d
  refine Exists.elim (hc d) fun m hm => ⟨C.comp m e.inv, ?_, ?_⟩
  · intro X
    exact Eq.trans (C.assoc m e.inv (C.comp e.hom (c.leg X)))
      (Eq.trans (congrArg (fun t => C.comp m t) (C.assoc e.inv e.hom (c.leg X)).symm)
        (Eq.trans (congrArg (fun t => C.comp m (C.comp t (c.leg X))) e.inv_hom)
          (Eq.trans (congrArg (fun t => C.comp m t) (C.id_comp (c.leg X))) (hm.left X))))
  · intro m' hm'
    have h1 : C.comp m' e.hom = m :=
      hm.right _ (fun X => Eq.trans (C.assoc m' e.hom (c.leg X)) (hm' X))
    exact Eq.trans (C.comp_id m').symm
      (Eq.trans (congrArg (fun t => C.comp m' t) e.hom_inv.symm)
        (Eq.trans (C.assoc m' e.hom e.inv).symm (congrArg (fun t => C.comp t e.inv) h1)))

/-- **A functor that preserves one colimit of a diagram preserves all** (blueprint
`lem:colimit-map-of-map`): for colimits `c` and `c'` of `F : J → A` and a functor `G : A → B`, if
`G(c)` is a colimit then so is `G(c')` (`rem:colimit-map-of-map`). -/
theorem IsColimit.map_of_map {J : Category.{v}} {A : Category.{u}} {B : Category.{w}}
    {F : Functor J A} (G : Functor A B) (c c' : Cocone F)
    (hc : IsColimit c) (hc' : IsColimit c') (h : IsColimit (Cocone.map G c)) :
    IsColimit (Cocone.map G c') := by
  intro d
  refine Exists.elim (h d) fun m hm => Exists.elim (hc' c) fun v hv =>
    Exists.elim (hc c') fun u hu => ⟨B.comp m (G.map v), ?_, ?_⟩
  · intro X
    exact Eq.trans (B.assoc m (G.map v) (G.map (c'.leg X)))
      (Eq.trans (congrArg (fun t => B.comp m t) (G.map_comp v (c'.leg X)).symm)
        (Eq.trans (congrArg (fun t => B.comp m (G.map t)) (hv.left X)) (hm.left X)))
  · intro m' hm'
    have huv : A.comp u v = A.id c'.pt :=
      hc'.hom_ext _ _ (fun X =>
        Eq.trans (A.assoc u v (c'.leg X))
          (Eq.trans (congrArg (fun t => A.comp u t) (hv.left X))
            (Eq.trans (hu.left X) (A.id_comp (c'.leg X)).symm)))
    have hmu : B.comp m' (G.map u) = m :=
      hm.right _ (fun X =>
        Eq.trans (B.assoc m' (G.map u) (G.map (c.leg X)))
          (Eq.trans (congrArg (fun t => B.comp m' t) (G.map_comp u (c.leg X)).symm)
            (Eq.trans (congrArg (fun t => B.comp m' (G.map t)) (hu.left X)) (hm' X))))
    exact Eq.trans (B.comp_id m').symm
      (Eq.trans (congrArg (fun t => B.comp m' t) (G.map_id c'.pt).symm)
        (Eq.trans (congrArg (fun t => B.comp m' (G.map t)) huv.symm)
          (Eq.trans (congrArg (fun t => B.comp m' t) (G.map_comp u v))
            (Eq.trans (B.assoc m' (G.map u) (G.map v)).symm
              (congrArg (fun t => B.comp t (G.map v)) hmu)))))

end HomotopyHypothesis.CategoryTheory
