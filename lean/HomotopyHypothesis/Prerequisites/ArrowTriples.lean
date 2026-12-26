import HomotopyHypothesis.Prerequisites.Category
import HomotopyHypothesis.Prerequisites.Iso

/-!
# Arrow triples

This file formalizes the section "Arrow triples" (`sec:arrow-triples`) of the Prerequisites
chapter. An arrow triple of a small category `C` is a triple `(a, b, f)` of objects `a`, `b` of `C`
and a morphism `f : a → b`; `Ar(C)` is the set of arrow triples (`ArrowT C`, `def:arrow-triple`).
A functor `G : C → D` acts on arrow triples by `G_*(a, b, f) = (G(a), G(b), G(f))`
(`Functor.arrowT`).

An equation of arrow triples `(a, b, f) = (a', b', f')` compares a morphism `f : a → b` with a
morphism `f' : a' → b'` whose endpoints are equal to those of `f` through equations, but are not
the same objects by definition: it contains the equations `a = a'` and `b = b'`, and `f'` is `f`
read through them. The other ways in which the library compares such morphisms (heterogeneous
equality, transport morphisms, packaged cells) are listed in `rem:arrow-triples`.

The results are `lem:arrow-triple`: composition respects equations of arrow triples
(`ArrowT.comp_congr`), an equation of arrow triples with the same endpoints is an equation of
morphisms (`ArrowT.hom_eq`), and an equation of arrow triples gives the commuting square of the
transport morphisms of its endpoints (`ArrowT.transport_square`); and
`lem:arrow-triple-functor-ext`: two functors between small categories that agree on all arrow
triples are equal (`Functor.ext_arrowT`). They are used in the section "Colimits of diagrams of
globular extensions" (`sec:ext-colimits`) of the Globular chapter, where the morphisms of the
colimit of the underlying categories are classes of pairs of an index and an arrow triple.

## Background

Recall from `Prerequisites/Iso.lean` that `eqToHom h` is the transport morphism `X → Y` of an
equation `h : X = Y` of objects (`def:transport`), defined to be the identity of `X` when `h` is
the proof by reflexivity (`rem:transport`), and that `Functor.ext_eqToHom` (`lem:functor-ext`)
proves two functors `F, F'` equal from equations `F(x) = F'(x)` of their values on objects and,
for every morphism `f : x → y`, the commuting square `t_y ∘ F(f) = F'(f) ∘ t_x` of the transport
morphisms of these equations. An arrow triple `(a, b, f)` is written `⟨a, b, f⟩`, an element of
the dependent sum `Σ a, Σ b, Hom(a, b)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- **Arrow triples** (blueprint `def:arrow-triple`): for a small category `C`, the set `Ar(C)` of
triples `(a, b, f)` of objects `a`, `b` of `C` and a morphism `f : a → b` of `C`, as the dependent
sum `Σ a, Σ b, Hom(a, b)`. -/
abbrev ArrowT (C : SmallCategory) : Type := Σ a : C.Obj, Σ b : C.Obj, C.Hom a b

/-- **The action of a functor on arrow triples** (blueprint `def:arrow-triple`): for small
categories `C`, `D` and a functor `G : C → D`, the map `G_* : Ar(C) → Ar(D)` sending the arrow
triple `(a, b, f)` to `(G(a), G(b), G(f))`. -/
def Functor.arrowT {C D : SmallCategory} (G : Functor C D) (t : ArrowT C) : ArrowT D :=
  ⟨G.obj t.1, G.obj t.2.1, G.map t.2.2⟩

/-- The value of a functor on an arrow triple: for small categories `C`, `D`, a functor
`G : C → D` and a morphism `f : a → b` of `C`, `G_*(a, b, f) = (G(a), G(b), G(f))`, by definition
(`def:arrow-triple`; no blueprint node of its own). -/
theorem Functor.arrowT_def {C D : SmallCategory} (G : Functor C D) {a b : C.Obj}
    (f : C.Hom a b) : G.arrowT ⟨a, b, f⟩ = ⟨G.obj a, G.obj b, G.map f⟩ := rfl

/-- **Composition respects equations of arrow triples** (blueprint `lem:arrow-triple`, part 1):
for a small category `C` and morphisms `f : a → b`, `g : b → c`, `f' : a' → b'` and
`g' : b' → c'` of `C` with `(a, b, f) = (a', b', f')` and `(b, c, g) = (b', c', g')` as arrow
triples, `(a, c, g ∘ f) = (a', c', g' ∘ f')`. Proof: by case analysis on the two equations, whose
right-hand sides consist of variables; the first identifies `a'`, `b'`, `f'` with `a`, `b`, `f`,
and the second then `c'`, `g'` with `c`, `g`. -/
theorem ArrowT.comp_congr {C : SmallCategory} {a b c a' b' c' : C.Obj} {f : C.Hom a b}
    {g : C.Hom b c} {f' : C.Hom a' b'} {g' : C.Hom b' c'}
    (hf : (⟨a, b, f⟩ : ArrowT C) = ⟨a', b', f'⟩) (hg : (⟨b, c, g⟩ : ArrowT C) = ⟨b', c', g'⟩) :
    (⟨a, c, C.comp g f⟩ : ArrowT C) = ⟨a', c', C.comp g' f'⟩ := by
  cases hf
  cases hg
  rfl

/-- **Equal arrow triples with the same endpoints have equal morphisms** (blueprint
`lem:arrow-triple`, part 2): for a small category `C` and morphisms `f, f' : a → b` of `C`, if
`(a, b, f) = (a, b, f')` as arrow triples then `f = f'`. Proof: the formation of a pair is
injective, so the pairs `(b, f)` and `(b, f')` of second and third entries are equal, and then so
are `f` and `f'`. -/
theorem ArrowT.hom_eq {C : SmallCategory} {a b : C.Obj} {f f' : C.Hom a b}
    (h : (⟨a, b, f⟩ : ArrowT C) = ⟨a, b, f'⟩) : f = f' := by
  have h₂ : HEq (⟨b, f⟩ : Σ b' : C.Obj, C.Hom a b') (⟨b, f'⟩ : Σ b' : C.Obj, C.Hom a b') :=
    (Sigma.mk.inj h).2
  have h₃ : HEq f f' := (Sigma.mk.inj (eq_of_heq h₂)).2
  exact eq_of_heq h₃

/-- **An equation of arrow triples gives a commuting square of transport morphisms** (blueprint
`lem:arrow-triple`, part 3): for a small category `C` and morphisms `f : a → b` and
`f' : a' → b'` of `C` with `(a, b, f) = (a', b', f')` as arrow triples, `t_b ∘ f = f' ∘ t_a`,
where `t_a : a → a'` and `t_b : b → b'` are the transport morphisms (`def:transport`) of the
equations `a = a'` and `b = b'` given by the first and second entries of the equation of triples.
Since these equations are taken from the equation of triples, the statement has no further
hypothesis. Proof: after case analysis on the equation of triples, both transport morphisms are
identities, by the definition of the transport morphism. -/
theorem ArrowT.transport_square {C : SmallCategory} {a b a' b' : C.Obj} {f : C.Hom a b}
    {f' : C.Hom a' b'} (h : (⟨a, b, f⟩ : ArrowT C) = ⟨a', b', f'⟩) :
    C.comp (eqToHom (congrArg (fun t : ArrowT C => t.2.1) h)) f
      = C.comp f' (eqToHom (congrArg (fun t : ArrowT C => t.1) h)) := by
  cases h
  show C.comp (C.id b) f = C.comp f (C.id a)
  exact Eq.trans (C.id_comp f) (C.comp_id f).symm

/-- **Functors that agree on arrow triples are equal** (blueprint `lem:arrow-triple-functor-ext`):
for small categories `C`, `D` and functors `G, G' : C → D` with `G_*(x, y, f) = G'_*(x, y, f)`
for every morphism `f : x → y` of `C`, `G = G'`. Proof: on objects, from the triples of the
identities `(x, x, id_x)`; on morphisms, from the square of transport morphisms that each equation
of triples gives (`ArrowT.transport_square`), by functor extensionality in the form
`Functor.ext_eqToHom` (`lem:functor-ext`). -/
theorem Functor.ext_arrowT {C D : SmallCategory} (G G' : Functor C D)
    (h : ∀ {x y : C.Obj} (f : C.Hom x y), G.arrowT ⟨x, y, f⟩ = G'.arrowT ⟨x, y, f⟩) : G = G' := by
  have hobj : ∀ x : C.Obj, G.obj x = G'.obj x := fun x => congrArg Sigma.fst (h (C.id x))
  refine Functor.ext_eqToHom G G' hobj ?_
  intro x y f
  exact ArrowT.transport_square (h f)

end HomotopyHypothesis.CategoryTheory
