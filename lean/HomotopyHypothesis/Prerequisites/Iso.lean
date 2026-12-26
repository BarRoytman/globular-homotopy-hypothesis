import HomotopyHypothesis.Prerequisites.Category

/-!
# Isomorphisms and transport along equations of objects

This file formalizes the isomorphisms of the section "Isomorphisms" (`sec:isomorphisms`) of the
Prerequisites chapter: isomorphisms (blueprint `def:iso`), the identity, inverse and composite
isomorphisms (`def:iso-ops`), the fact that an isomorphism is determined by its forward morphism
(`lem:iso-ext`), uniqueness of the inverse (`lem:iso-inv-unique`), cancellation on the left
(`lem:iso-cancel`), and the image of an isomorphism under a functor (`def:map-iso`). It also
formalizes the transport morphisms of the section "Categories, functors and natural
transformations" (`def:transport`) with their calculus (`rem:transport`), and the second version
of equality of functors (`lem:functor-ext`, `Functor.ext_eqToHom`). Natural isomorphisms are in
`Prerequisites/NatIso.lean`.

The transport calculus: `eqToHom h` is the identity read across an equation `h : X = Y` of
objects, and `conj ha hb u` transports `u : a → b` along `ha : a = a'` and `hb : b = b'`. Every
law is proved by case analysis on the equations. On paper none of this is visible
(`rem:transport`); here it carries the bookkeeping wherever a morphism of globular extensions
identifies the globes of its source with those of its target only through a recorded equation.

The field names of `Iso` follow the order of composition: `inv_hom` is `inv ∘ hom = id`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u v w

/-- **Isomorphism** (blueprint `def:iso`): a forward morphism `hom : X → Y` and an inverse
morphism `inv : Y → X` with `inv ∘ hom = id_X` (`inv_hom`) and `hom ∘ inv = id_Y` (`hom_inv`). -/
structure Iso {C : Category.{u}} (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- **Transport morphism** `X → Y` of an equation `X = Y` between objects (blueprint
`def:transport`, part 1): defined by case analysis on the equation, as the identity of `X` when
the equation is the proof by reflexivity (`rem:transport`). -/
def eqToHom {C : Category.{u}} : {X Y : C.Obj} → X = Y → C.Hom X Y
  | _, _, rfl => C.id _

/-- The transport morphism of the proof by reflexivity of `X = X` is the identity of `X`, by
definition (`rem:transport`; no blueprint node of its own). -/
theorem eqToHom_rfl {C : Category.{u}} (X : C.Obj) : eqToHom (rfl : X = X) = C.id X := rfl

/-- The transport morphism of any proof of `X = X` is the identity of `X`, since any two proofs of
one equation are equal (`rem:transport`; no blueprint node of its own). -/
theorem eqToHom_of_refl {C : Category.{u}} {X : C.Obj} (h : X = X) : eqToHom h = C.id X :=
  congrArg (fun z : X = X => eqToHom (C := C) (X := X) (Y := X) z) (rfl : h = rfl)

/-- Transport morphisms compose to transport morphisms: for equations `h1 : X = Y` and
`h2 : Y = Z`, the transport morphism of `h2` after that of `h1` is the transport morphism of the
composite equation `X = Z` (`rem:transport`; no blueprint node of its own). -/
theorem eqToHom_trans {C : Category.{u}} {X Y Z : C.Obj} (h1 : X = Y) (h2 : Y = Z) :
    C.comp (eqToHom h2) (eqToHom h1) = eqToHom (h1.trans h2) := by
  cases h1
  cases h2
  exact C.id_comp _

/-- For an equation `h : X = Y`, the transport morphism of `h` after that of the reversed equation
`Y = X` is the identity of `Y` (`rem:transport`; no blueprint node of its own). -/
theorem eqToHom_comp_symm {C : Category.{u}} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h) (eqToHom h.symm) = C.id Y := by
  cases h
  exact C.id_comp _

/-- For an equation `h : X = Y`, the transport morphism of the reversed equation `Y = X` after
that of `h` is the identity of `X` (`rem:transport`; no blueprint node of its own). -/
theorem eqToHom_symm_comp {C : Category.{u}} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id X := by
  cases h
  exact C.id_comp _

/-- Precomposition with a transport morphism is injective: if `f ∘ t = g ∘ t`, with `t` the
transport morphism of `h : X = Y`, then `f = g` (`rem:transport`; no blueprint node of its
own). -/
theorem comp_eqToHom_inj {C : Category.{u}} {X Y Z : C.Obj} (h : X = Y) (f g : C.Hom Y Z)
    (hfg : C.comp f (eqToHom h) = C.comp g (eqToHom h)) : f = g := by
  cases h
  exact Eq.trans (C.comp_id f).symm (Eq.trans hfg (C.comp_id g))

/-- Postcomposition with a transport morphism is injective: if `t ∘ u = t ∘ u'`, with `t` the
transport morphism of `h : a = b`, then `u = u'`; the counterpart of `comp_eqToHom_inj`
(`rem:transport`; no blueprint node of its own). -/
theorem eqToHom_comp_inj {C : Category.{u}} {a b c : C.Obj} (h : a = b) (u u' : C.Hom c a)
    (huu : C.comp (eqToHom h) u = C.comp (eqToHom h) u') : u = u' := by
  cases h
  exact Eq.trans (C.id_comp u).symm (Eq.trans huu (C.id_comp u'))

/-- **Transport of a morphism** `u : a → b` along equations `a = a'` and `b = b'` (blueprint
`def:transport`, part 2): the morphism `t_b ∘ u ∘ t'_a : a' → b'`, where `t'_a` and `t_b` are the
transport morphisms of `a' = a` and `b = b'`. -/
def conj {C : Category.{u}} {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') (u : C.Hom a b) :
    C.Hom a' b' :=
  C.comp (eqToHom hb) (C.comp u (eqToHom ha.symm))

/-- The transport of a morphism `u : a → b` along the proofs by reflexivity of `a = a` and `b = b`
is `u` (`rem:transport`; no blueprint node of its own). -/
theorem conj_rfl {C : Category.{u}} {a b : C.Obj} (u : C.Hom a b) :
    conj (rfl : a = a) (rfl : b = b) u = u :=
  Eq.trans (C.id_comp _) (C.comp_id u)

/-- Transporting twice is transporting along the composite equations: for a morphism `u : a → b`
and equations `a = a'`, `a' = a''`, `b = b'` and `b' = b''`, the transport along `a' = a''` and
`b' = b''` of the transport of `u` along `a = a'` and `b = b'` is the transport of `u` along
`a = a''` and `b = b''` (`rem:transport`; no blueprint node of its own). -/
theorem conj_conj {C : Category.{u}} {a a' a'' b b' b'' : C.Obj} (ha : a = a') (ha' : a' = a'')
    (hb : b = b') (hb' : b' = b'') (u : C.Hom a b) :
    conj ha' hb' (conj ha hb u) = conj (ha.trans ha') (hb.trans hb') u := by
  cases ha
  cases ha'
  cases hb
  cases hb'
  exact conj_rfl (conj rfl rfl u)

/-- A transport is determined by the square it fits in: if `t_b ∘ u = u' ∘ t_a`, with `t_a`, `t_b`
the transport morphisms of `a = a'` and `b = b'`, then `u'` is the transport of `u` along these
equations (`rem:transport`; no blueprint node of its own). -/
theorem conj_of_comp {C : Category.{u}} {a a' b b' : C.Obj} (ha : a = a') (hb : b = b')
    (u : C.Hom a b) (u' : C.Hom a' b')
    (h : C.comp (eqToHom hb) u = C.comp u' (eqToHom ha)) : conj ha hb u = u' := by
  cases ha
  cases hb
  exact Eq.trans (conj_rfl u) (Eq.trans (C.id_comp u).symm (Eq.trans h (C.comp_id u')))

/-- Conversely, a transport gives that square: if `u'` is the transport of `u` along `a = a'` and
`b = b'`, then `t_b ∘ u = u' ∘ t_a` (`rem:transport`; no blueprint node of its own). -/
theorem comp_of_conj {C : Category.{u}} {a a' b b' : C.Obj} (ha : a = a') (hb : b = b')
    (u : C.Hom a b) (u' : C.Hom a' b') (h : conj ha hb u = u') :
    C.comp (eqToHom hb) u = C.comp u' (eqToHom ha) := by
  cases ha
  cases hb
  exact Eq.trans (C.id_comp u) (Eq.trans (Eq.trans (conj_rfl u).symm h) (C.comp_id u').symm)

/-- Transport commutes with composition: the composite of the transports of `u : b → c` and
`v : a → b` is the transport of `u ∘ v` (`rem:transport`; no blueprint node of its own). -/
theorem conj_comp {C : Category.{u}} {a a' b b' c c' : C.Obj} (ha : a = a') (hb : b = b')
    (hc : c = c') (u : C.Hom b c) (v : C.Hom a b) :
    C.comp (conj hb hc u) (conj ha hb v) = conj ha hc (C.comp u v) := by
  cases ha
  cases hb
  cases hc
  rw [conj_rfl u, conj_rfl v, conj_rfl (C.comp u v)]

/-- The law `conj_comp`, with the transports written out through transport morphisms
(`rem:transport`; no blueprint node of its own). -/
theorem comp_conj {C : Category.{u}} {a a' b b' c c' : C.Obj} (ha : a = a') (hb : b = b')
    (hc : c = c') (g : C.Hom b c) (f : C.Hom a b) :
    C.comp (eqToHom hc) (C.comp (C.comp g f) (eqToHom ha.symm))
      = C.comp (C.comp (eqToHom hc) (C.comp g (eqToHom hb.symm)))
        (C.comp (eqToHom hb) (C.comp f (eqToHom ha.symm))) :=
  (conj_comp ha hb hc g f).symm

/-- A square of transport morphisms read backwards: if `t_b ∘ u = v ∘ t_a`, with `t_a`, `t_b` the
transport morphisms of `a = a'` and `b = b'`, then `u ∘ t_a' = t_b' ∘ v`, with `t_a'`, `t_b'` those
of the reversed equations (`rem:transport`; no blueprint node of its own). -/
theorem comp_eqToHom_symm_of_square {C : Category.{u}} {a a' b b' : C.Obj} (ha : a = a')
    (hb : b = b') (u : C.Hom a b) (v : C.Hom a' b')
    (h : C.comp (eqToHom hb) u = C.comp v (eqToHom ha)) :
    C.comp u (eqToHom ha.symm) = C.comp (eqToHom hb.symm) v := by
  cases ha
  cases hb
  exact Eq.trans (C.comp_id u)
    (Eq.trans (C.id_comp u).symm (Eq.trans h (Eq.trans (C.comp_id v) (C.id_comp v).symm)))

/-- Transporting a morphism `u : a → b` along equations `a = a'` and `b = b'`, and then back along
the reversed equations, gives `u` (`rem:transport`; no blueprint node of its own). -/
theorem conj_symm_conj {C : Category.{u}} {a a' b b' : C.Obj} (ha : a = a') (hb : b = b')
    (u : C.Hom a b) : conj ha.symm hb.symm (conj ha hb u) = u := by
  cases ha
  cases hb
  rw [conj_rfl u, conj_rfl u]

/-- The transport of the identity of `a` along an equation `a = a'`, at its source and at its
target, is the identity of `a'` (`rem:transport`; no blueprint node of its own). -/
theorem conj_id {C : Category.{u}} {a a' : C.Obj} (ha : a = a') :
    conj ha ha (C.id a) = C.id a' := by
  cases ha
  exact conj_rfl (C.id a)

/-- Transport is injective: two morphisms `u, v : a → b` whose transports along equations
`a = a'` and `b = b'` are equal are equal (`rem:transport`; no blueprint node of its own). -/
theorem conj_inj {C : Category.{u}} : ∀ {a a' b b' : C.Obj} (ha : a = a') (hb : b = b')
    (u v : C.Hom a b), conj ha hb u = conj ha hb v → u = v
  | _, _, _, _, rfl, rfl, u, v, h => Eq.trans (conj_rfl u).symm (Eq.trans h (conj_rfl v))

/-- A transport morphism, transported to a common object, is the identity: for equations
`p : a = b`, `a = c` and `b = c`, the transport of the transport morphism of `p` along `a = c` and
`b = c` is the identity of `c` (`rem:transport`; no blueprint node of its own). -/
theorem conj_eqToHom {C : Category.{u}} {a b c : C.Obj} (ha : a = c) (hb : b = c) (p : a = b) :
    conj ha hb (eqToHom p) = C.id c := by
  cases p
  exact conj_id ha

/-- A functor carries transport morphisms to transport morphisms: for an equation `h : a = b`, a
functor `F` sends the transport morphism of `h` to the transport morphism of `F(a) = F(b)`
(`rem:transport`; no blueprint node of its own). -/
theorem Functor.map_eqToHom {C : Category.{u}} {D : Category.{v}} (F : Functor C D)
    {a b : C.Obj} (h : a = b) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h
  exact F.map_id a

/-- Transport commutes with functors: a functor `F` sends the transport of a morphism `u : a → b`
along equations `a = a'` and `b = b'` to the transport of `F(u)` along `F(a) = F(a')` and
`F(b) = F(b')` (`rem:transport`; no blueprint node of its own). -/
theorem Functor.map_conj {C : Category.{u}} {D : Category.{v}} (F : Functor C D)
    {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') (u : C.Hom a b) :
    F.map (conj ha hb u) = conj (congrArg F.obj ha) (congrArg F.obj hb) (F.map u) := by
  cases ha
  cases hb
  exact Eq.trans (congrArg F.map (conj_rfl u)) (conj_rfl (F.map u)).symm

/-- The images of a morphism `φ` under equal functors `G = G'`, each transported to the same pair
of objects `p, q`, are equal (`rem:transport`; no blueprint node of its own). -/
theorem conj_map_congr {C : Category.{u}} {D : Category.{v}} {G G' : Functor C D} (h : G = G')
    {a a' : C.Obj} (φ : C.Hom a a') {p q : D.Obj} (α : p = G.obj a) (β : q = G.obj a')
    (α' : p = G'.obj a) (β' : q = G'.obj a') :
    conj α.symm β.symm (G.map φ) = conj α'.symm β'.symm (G'.map φ) := by
  subst h
  rfl

/-- Equal functors agree on morphisms up to transport: for functors `G = H` and a morphism
`f : X → Y`, `t_Y ∘ G(f) = H(f) ∘ t_X`, where `t_X : G(X) → H(X)` is the transport morphism of the
equation `G(X) = H(X)`. It is the second fact about equal functors recorded in `rem:transport`; no
blueprint node of its own. -/
theorem Functor.map_eq_of_eq {C : Category.{u}} {D : Category.{v}} {G H : Functor C D}
    (h : G = H) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (eqToHom (Functor.obj_eq_of_eq h Y)) (G.map f)
      = D.comp (H.map f) (eqToHom (Functor.obj_eq_of_eq h X)) := by
  cases h
  exact Eq.trans (D.id_comp (G.map f)) (D.comp_id (G.map f)).symm

/-- **Equality of functors**, second version (blueprint `lem:functor-ext`, `rem:functor-ext`): two
functors `F, F' : C → D` with `F(X) = F'(X)` for every object `X`, and with
`t_Y ∘ F(f) = F'(f) ∘ t_X` for every morphism `f : X → Y`, where `t_X` is the transport morphism
of `F(X) = F'(X)`, are equal. Proof: the hypothesis on objects identifies the maps on objects,
after which the transport morphisms are identities and the first version, `Functor.ext`,
applies. -/
theorem Functor.ext_eqToHom {C : Category.{u}} {D : Category.{v}} :
    ∀ (F F' : Functor C D) (hobj : ∀ X : C.Obj, F.obj X = F'.obj X),
      (∀ {X Y : C.Obj} (f : C.Hom X Y),
        D.comp (eqToHom (hobj Y)) (F.map f) = D.comp (F'.map f) (eqToHom (hobj X))) →
      F = F' := by
  intro F F' hobj hmap
  cases F with
  | mk o m hi hc =>
    cases F' with
    | mk o2 m2 hi2 hc2 =>
      have ho : o = o2 := funext hobj
      subst ho
      refine Functor.ext _ _ rfl (fun f => heq_of_eq ?_)
      exact Eq.trans (D.id_comp (m f)).symm (Eq.trans (hmap f) (D.comp_id (m2 f)))

/-- **The identity isomorphism** `id_X : X ≅ X` (blueprint `def:iso-ops`). -/
def Iso.refl {C : Category.{u}} (X : C.Obj) : Iso (C := C) X X where
  hom := C.id X
  inv := C.id X
  inv_hom := C.id_comp (C.id X)
  hom_inv := C.id_comp (C.id X)

/-- **The inverse isomorphism** `e⁻¹ : Y ≅ X` of `e : X ≅ Y`, with the forward and inverse
morphisms exchanged (blueprint `def:iso-ops`). -/
def Iso.symm {C : Category.{u}} {X Y : C.Obj} (e : Iso X Y) : Iso Y X where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

/-- **The composite isomorphism** `e' ∘ e : X ≅ Z`, `e'` after `e`, with forward morphism
`e' ∘ e` and inverse morphism `e⁻¹ ∘ e'⁻¹` (blueprint `def:iso-ops`). -/
def Iso.trans {C : Category.{u}} {X Y Z : C.Obj} (e : Iso X Y) (e' : Iso Y Z) : Iso X Z where
  hom := C.comp e'.hom e.hom
  inv := C.comp e.inv e'.inv
  inv_hom :=
    Eq.trans (C.assoc e.inv e'.inv (C.comp e'.hom e.hom))
      (Eq.trans (congrArg (fun t => C.comp e.inv t) (C.assoc e'.inv e'.hom e.hom).symm)
        (Eq.trans (congrArg (fun t => C.comp e.inv (C.comp t e.hom)) e'.inv_hom)
          (Eq.trans (congrArg (fun t => C.comp e.inv t) (C.id_comp e.hom)) e.inv_hom)))
  hom_inv :=
    Eq.trans (C.assoc e'.hom e.hom (C.comp e.inv e'.inv))
      (Eq.trans (congrArg (fun t => C.comp e'.hom t) (C.assoc e.hom e.inv e'.inv).symm)
        (Eq.trans (congrArg (fun t => C.comp e'.hom (C.comp t e'.inv)) e.hom_inv)
          (Eq.trans (congrArg (fun t => C.comp e'.hom t) (C.id_comp e'.inv)) e'.hom_inv)))

/-- **An isomorphism is determined by its forward morphism** (blueprint `lem:iso-ext`): if
`e.hom = e'.hom`, then `e = e'`, since the inverse morphisms then agree. -/
theorem Iso.ext {C : Category.{u}} {X Y : C.Obj} {e e' : Iso (C := C) X Y}
    (h : e.hom = e'.hom) : e = e' := by
  cases e with
  | mk hom inv inv_hom hom_inv =>
    cases e' with
    | mk hom' inv' inv_hom' hom_inv' =>
      cases h
      have hinv : inv = inv' :=
        Eq.trans (C.comp_id inv).symm
          (Eq.trans (congrArg (fun z => C.comp inv z) hom_inv'.symm)
            (Eq.trans (C.assoc inv hom inv').symm
              (Eq.trans (congrArg (fun z => C.comp z inv') inv_hom) (C.id_comp inv'))))
      cases hinv
      rfl

/-- The isomorphism `X ≅ Y` of an equation `X = Y` between objects: its forward and inverse
morphisms are the transport morphisms of `X = Y` and `Y = X` (`rem:transport`; no blueprint node
of its own). -/
def isoOfEq {C : Category.{u}} {X Y : C.Obj} (h : X = Y) : Iso X Y where
  hom := eqToHom h
  inv := eqToHom h.symm
  inv_hom := by cases h; exact C.id_comp (C.id X)
  hom_inv := by cases h; exact C.id_comp (C.id X)

/-- **The image of an isomorphism under a functor** (blueprint `def:map-iso`): for a functor `F`
and `e : X ≅ Y`, the isomorphism `F(X) ≅ F(Y)` with forward morphism `F(e)` and inverse morphism
`F(e⁻¹)`. -/
def Functor.mapIso {C : Category.{u}} {D : Category.{v}} (F : Functor C D) {X Y : C.Obj}
    (e : Iso (C := C) X Y) : Iso (C := D) (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_hom := Eq.trans (F.map_comp e.inv e.hom).symm
    (Eq.trans (congrArg F.map e.inv_hom) (F.map_id X))
  hom_inv := Eq.trans (F.map_comp e.hom e.inv).symm
    (Eq.trans (congrArg F.map e.hom_inv) (F.map_id Y))

/-- **The inverse of an isomorphism is unique** (blueprint `lem:iso-inv-unique`): if
`m : Y → X` satisfies `m ∘ e = id_X`, then `e⁻¹ = m`. -/
theorem Iso.inv_eq_of_comp {C : Category.{u}} {x y : C.Obj} (e : Iso (C := C) x y)
    (m : C.Hom y x) (h : C.comp m e.hom = C.id x) : e.inv = m := by
  refine Eq.trans (C.id_comp e.inv).symm ?_
  refine Eq.trans (congrArg (fun z => C.comp z e.inv) h.symm) ?_
  refine Eq.trans (C.assoc m e.hom e.inv) ?_
  exact Eq.trans (congrArg (fun z => C.comp m z) e.hom_inv) (C.comp_id m)

/-- **Cancelling an isomorphism on the left** (blueprint `lem:iso-cancel`): if `e ∘ u = v` for an
isomorphism `e : X ≅ Y` and morphisms `u : Z → X`, `v : Z → Y`, then `u = e⁻¹ ∘ v`. -/
theorem Iso.eq_inv_comp {C : Category.{u}} {X Y Z : C.Obj}
    (e : Iso (C := C) X Y) (u : C.Hom Z X) (v : C.Hom Z Y)
    (h : C.comp e.hom u = v) : u = C.comp e.inv v := by
  refine Eq.trans (C.id_comp u).symm ?_
  refine Eq.trans (congrArg (fun z => C.comp z u) e.inv_hom.symm) ?_
  refine Eq.trans (C.assoc e.inv e.hom u) ?_
  exact congrArg (fun z => C.comp e.inv z) h

/-- If an isomorphism `e : a ≅ b` between objects equal to a common object `c` transports to the
identity of `c`, so does its inverse (`rem:transport`; no blueprint node of its own). -/
theorem conj_inv_id {C : Category.{u}} {a b c : C.Obj} (ha : a = c) (hb : b = c)
    (e : Iso (C := C) a b) (h : conj ha hb e.hom = C.id c) :
    conj hb ha e.inv = C.id c := by
  cases ha
  cases hb
  have hhom : e.hom = C.id a := Eq.trans (conj_rfl e.hom).symm h
  have hinv : e.inv = C.id a :=
    Eq.trans (C.comp_id e.inv).symm
      (Eq.trans (congrArg (fun z => C.comp e.inv z) hhom.symm) e.inv_hom)
  exact Eq.trans (conj_rfl e.inv) hinv

end HomotopyHypothesis.CategoryTheory
