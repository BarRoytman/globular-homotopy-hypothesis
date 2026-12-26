import HomotopyHypothesis.Globular.ExtColimCommonStage

/-!
# The colimit of a diagram of globular extensions: the colimit category and its legs

This file formalizes the colimit category `L_∞` of a diagram of globular extensions (blueprint
`def:ext-colim-category`), its legs (blueprint `def:ext-colim-leg`) and the cocone they form
(blueprint `lem:ext-colim-leg-cocone`), in the section "Colimits of diagrams of globular extensions"
(`sec:ext-colimits`). In the setting of the section (`Globular/ExtColimObjects.lean`), `I` is a
directed set and `E` a diagram of globular extensions over `I`, with stages `E_i` and morphisms
`F_{ij} : E_i → E_j`.

The objects of `L_∞` (`cat S`) are the object classes. A morphism `q → q'` (`Hom S q q'`) is an
arrow class with source `q` and target `q'`. The composite of `α : q → q'` and `β : q' → q''` is the
arrow class that composes `α` then `β` (`IsComp`, blueprint `def:ext-colim-composes`): `[k, g ∘ f]`
for any morphisms `f : a → b` and `g : b → c` of one stage `E_k` with `α = [k, f]` and `β = [k, g]`.
As the blueprint proof says, the formalization chooses it once by the axiom of choice (`compHom`),
and every such presentation computes it (`compHom_val`). The identity of `q` is the class
`[i, id_x]` of the identity of a representative `(i, x)` of `q` chosen once (`idHom`); it is
`[k, id_b]` for every representative `(k, b)` (`idHom_val`). The laws of a category
(`idHom_compHom`, `compHom_idHom`, `compHom_assoc`) hold at a stage presenting all the morphisms
involved, where they are those of `E_k`.

The leg `λ_i : E_i → L_∞` (`leg S i`) sends `x` to `[i, x]` and `f` to `[i, f]`. The legs form a
cocone: `λ_j ∘ F_{ij} = λ_i` for `i ≤ j` (`leg_comp_transition`). The two morphisms `λ_j(F_{ij}(f))`
and `λ_i(f)` lie in hom-sets that are equal only through the equations of their endpoints, and they
are compared by their arrow classes (`hom_heq`). The lemmas `tgt_eq_src`, `compHom_val`,
`arrOf_id_eq`, `idHom_val`, `hom_heq`, the laws of the category and the unfolding equations have no
blueprint node of their own.

## Background

Recall from `Globular/ExtColimObjects.lean`, where the functor `S` is the diagram `E`, that `Obj S`
and `Arr S` are the sets of object classes and of arrow classes; `objOf S i x` is the class `[i, x]`
of an object `x` of `E_i`, and `arrOf S i f` the class `[i, f]` of a morphism `f : a → b` of `E_i`;
`src` and `tgt` send `[i, f]` to `[i, a]` and `[i, b]`; and `transition S h` is the underlying
functor of `F_{ij}`, for `h` the proof of `i ≤ j`. Recall from `Globular/ExtColimCommonStage.lean`
that `IsComp S α β γ` says that `γ = [k, g ∘ f]` for morphisms `f : a → b` and `g : b → c` of one
stage `E_k` with `α = [k, f]` and `β = [k, g]`. A `SmallCategory` is a category whose objects form a
set (blueprint `def:small-category`), and `Functor.comp G F` is `G ∘ F`. A morphism `q → q'` of
`L_∞` is an element of a subtype: an arrow class `α.val` together with a proof `α.property` that its
source is `q` and its target `q'`. `HEq α β` is the equality of two elements of possibly different
types, here of morphisms `q₁ → q₁'` and `q₂ → q₂'`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.ExtColim

open HomotopyHypothesis.CategoryTheory

variable {I : Type} {O : DirectedOrder I} (S : Functor O.cat extCat)

/-! ### The colimit category -/

/-- The morphisms of the colimit category (blueprint `def:ext-colim-category`): for a diagram `E` of
globular extensions over a directed set `I` and objects `q`, `q'` of the colimit category, the set
of the arrow classes category with source `q` and target `q'`. -/
def Hom (q q' : Obj S) : Type := {α : Arr S // src S α = q ∧ tgt S α = q'}

/-- The target of a morphism is the source of the next (part of the proof of blueprint
`def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions over a
directed set `I` and morphisms `α : q → q'` and `β : q' → q''` of the colimit category, the target
of the arrow class of `α` is the source of the arrow class of `β`, both being `q'`. -/
theorem tgt_eq_src {q q' q'' : Obj S} (β : Hom S q' q'') (α : Hom S q q') :
    tgt S α.val = src S β.val :=
  α.property.2.trans β.property.1.symm

/-- Composition in the colimit category (blueprint `def:ext-colim-category`): for a diagram `E` of
globular extensions over a directed set `I` and morphisms `α : q → q'` and `β : q' → q''` of the
colimit category, the morphism `β ∘ α : q → q''` whose arrow class composes the classes of `α` then
`β` (blueprint `def:ext-colim-composes`), chosen once by the axiom of choice among those that do
(`exists_isComp`); it is the only one (`isComp_unique`). Its source is that of `α` and its target
that of `β`. -/
noncomputable def compHom {q q' q'' : Obj S} (β : Hom S q' q'') (α : Hom S q q') : Hom S q q'' :=
  ⟨Classical.choose (exists_isComp S α.val β.val (tgt_eq_src S β α)),
    (src_of_isComp S (Classical.choose_spec (exists_isComp S α.val β.val (tgt_eq_src S β α)))).trans
      α.property.1,
    (tgt_of_isComp S (Classical.choose_spec (exists_isComp S α.val β.val (tgt_eq_src S β α)))).trans
      β.property.2⟩

/-- Any presentation at a common stage computes the composite (part of the proof of blueprint
`def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions over a
directed set `I`, morphisms `α : q → q'` and `β : q' → q''` of the colimit category, and an arrow
class `γ` that composes the classes of `α` then `β`, the class of `β ∘ α` is `γ`. By uniqueness of
composites (blueprint `lem:ext-colim-common-stage` (3)). -/
theorem compHom_val {q q' q'' : Obj S} {β : Hom S q' q''} {α : Hom S q q'} {γ : Arr S}
    (h : IsComp S α.val β.val γ) : (compHom S β α).val = γ :=
  isComp_unique S (Classical.choose_spec (exists_isComp S α.val β.val (tgt_eq_src S β α))) h

/-- The identity morphisms of the colimit category (blueprint `def:ext-colim-category`): for a
diagram `E` of globular extensions over a directed set `I` and an object `q` of the colimit
category, the morphism `q → q` whose arrow class is `[i, id_x]`, for a representative `(i, x)` of
`q` chosen once by the axiom of choice. It is `[k, id_b]` for every representative `(k, b)` of `q`
(`idHom_val`). -/
noncomputable def idHom (q : Obj S) : Hom S q q :=
  ⟨arrOf S (Classical.choose (Quotient.exists_rep q)).1
      ((S.obj (Classical.choose (Quotient.exists_rep q)).1).cat.id
        (Classical.choose (Quotient.exists_rep q)).2),
    Classical.choose_spec (Quotient.exists_rep q), Classical.choose_spec (Quotient.exists_rep q)⟩

/-- Representatives of one object class have identities of one arrow class (part of the proof of
blueprint `def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions
over a directed set `I`, indices `i`, `j`, and objects `x` of `E_i` and `y` of `E_j` with
`[i, x] = [j, y]`, `[i, id_x] = [j, id_y]`. The two pairs agree at some `m`, and `F_{im}` and
`F_{jm}` carry the identities to the identity of `F_{im}(x) = F_{jm}(y)`. -/
theorem arrOf_id_eq {i j : I} {x : (S.obj i).cat.Obj} {y : (S.obj j).cat.Obj}
    (h : objOf S i x = objOf S j y) :
    arrOf S i ((S.obj i).cat.id x) = arrOf S j ((S.obj j).cat.id y) := by
  obtain ⟨m, h₁, h₂, e⟩ := objOf_agree S h
  have p₁ : (transition S h₁).arrowT ⟨x, x, (S.obj i).cat.id x⟩
      = ⟨(transition S h₁).obj x, (transition S h₁).obj x,
          (S.obj m).cat.id ((transition S h₁).obj x)⟩ :=
    congrArg (fun z => (⟨(transition S h₁).obj x, (transition S h₁).obj x, z⟩ :
      ArrowT (S.obj m).cat)) ((transition S h₁).map_id x)
  have p₂ : (transition S h₂).arrowT ⟨y, y, (S.obj j).cat.id y⟩
      = ⟨(transition S h₂).obj y, (transition S h₂).obj y,
          (S.obj m).cat.id ((transition S h₂).obj y)⟩ :=
    congrArg (fun z => (⟨(transition S h₂).obj y, (transition S h₂).obj y, z⟩ :
      ArrowT (S.obj m).cat)) ((transition S h₂).map_id y)
  have p₃ : (⟨(transition S h₁).obj x, (transition S h₁).obj x,
        (S.obj m).cat.id ((transition S h₁).obj x)⟩ : ArrowT (S.obj m).cat)
      = ⟨(transition S h₂).obj y, (transition S h₂).obj y,
          (S.obj m).cat.id ((transition S h₂).obj y)⟩ :=
    congrArg (fun z => (⟨z, z, (S.obj m).cat.id z⟩ : ArrowT (S.obj m).cat)) e
  have p : (transition S h₁).arrowT ⟨x, x, (S.obj i).cat.id x⟩
      = (transition S h₂).arrowT ⟨y, y, (S.obj j).cat.id y⟩ :=
    p₁.trans (p₃.trans p₂.symm)
  refine (arrOfT_push S h₁ _).symm.trans ?_
  refine (congrArg (arrOfT S m) p).trans ?_
  exact arrOfT_push S h₂ _

/-- The identity is the class of the identity of any representative (part of the proof of blueprint
`def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions over a
directed set `I`, an object `q` of the colimit category, an index `k` and an object `b` of `E_k`
with `[k, b] = q`, the arrow class of the identity of `q` is `[k, id_b]`. By `arrOf_id_eq`, for the
chosen representative of `q` and `(k, b)`. -/
theorem idHom_val {q : Obj S} {k : I} {b : (S.obj k).cat.Obj} (hq : objOf S k b = q) :
    (idHom S q).val = arrOf S k ((S.obj k).cat.id b) := by
  have h : objOf S (Classical.choose (Quotient.exists_rep q)).1
      (Classical.choose (Quotient.exists_rep q)).2 = objOf S k b :=
    (Classical.choose_spec (Quotient.exists_rep q)).trans hq.symm
  exact arrOf_id_eq S h

/-- The left unit law of the colimit category (part of the proof of blueprint
`def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions over a
directed set `I` and a morphism `α : q → q'` of the colimit category, `id_{q'} ∘ α = α`. Write the
class of `α` as `[k, f]` with `f : a → b`; then the identity of `q'` is `[k, id_b]`, and the
composite is `[k, id_b ∘ f] = [k, f]`. -/
theorem idHom_compHom {q q' : Obj S} (α : Hom S q q') : compHom S (idHom S q') α = α := by
  apply Subtype.ext
  obtain ⟨k, a, b, f, hf⟩ := exists_arrOf S α.val
  have hb : objOf S k b = q' := (congrArg (tgt S) hf).symm.trans α.property.2
  have hc : IsComp S α.val (idHom S q').val
      (arrOf S k ((S.obj k).cat.comp ((S.obj k).cat.id b) f)) :=
    ⟨k, a, b, b, f, (S.obj k).cat.id b, hf, idHom_val S hb, rfl⟩
  have hid : arrOf S k ((S.obj k).cat.comp ((S.obj k).cat.id b) f) = arrOf S k f :=
    congrArg (fun z => arrOf S k z) ((S.obj k).cat.id_comp f)
  exact (compHom_val S hc).trans (hid.trans hf.symm)

/-- The right unit law of the colimit category (part of the proof of blueprint
`def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions over a
directed set `I` and a morphism `α : q → q'` of the colimit category, `α ∘ id_q = α`. Write the
class of `α` as `[k, f]` with `f : a → b`; then the identity of `q` is `[k, id_a]`, and the
composite is `[k, f ∘ id_a] = [k, f]`. -/
theorem compHom_idHom {q q' : Obj S} (α : Hom S q q') : compHom S α (idHom S q) = α := by
  apply Subtype.ext
  obtain ⟨k, a, b, f, hf⟩ := exists_arrOf S α.val
  have ha : objOf S k a = q := (congrArg (src S) hf).symm.trans α.property.1
  have hc : IsComp S (idHom S q).val α.val
      (arrOf S k ((S.obj k).cat.comp f ((S.obj k).cat.id a))) :=
    ⟨k, a, a, b, (S.obj k).cat.id a, f, idHom_val S ha, hf, rfl⟩
  have hid : arrOf S k ((S.obj k).cat.comp f ((S.obj k).cat.id a)) = arrOf S k f :=
    congrArg (fun z => arrOf S k z) ((S.obj k).cat.comp_id f)
  exact (compHom_val S hc).trans (hid.trans hf.symm)

/-- Associativity in the colimit category (part of the proof of blueprint
`def:ext-colim-category`; no node of its own): for a diagram `E` of globular extensions over a
directed set `I` and morphisms `α : q₀ → q₁`, `β : q₁ → q₂` and `γ : q₂ → q₃` of the colimit
category, `(γ ∘ β) ∘ α = γ ∘ (β ∘ α)`. Present the three classes by composable morphisms `f`,
`g`, `h` of one stage `k` (blueprint `lem:ext-colim-common-stage` (2)); both sides are then
`[k, h ∘ g ∘ f]`, by associativity in `E_k`. -/
theorem compHom_assoc {q₀ q₁ q₂ q₃ : Obj S} (γ : Hom S q₂ q₃) (β : Hom S q₁ q₂)
    (α : Hom S q₀ q₁) : compHom S (compHom S γ β) α = compHom S γ (compHom S β α) := by
  apply Subtype.ext
  obtain ⟨k, a, b, c, d, f, g, h, hf, hg, hh⟩ :=
    exists_common₃ S α.val β.val γ.val (tgt_eq_src S β α) (tgt_eq_src S γ β)
  have hgf : (compHom S β α).val = arrOf S k ((S.obj k).cat.comp g f) :=
    compHom_val S ⟨k, a, b, c, f, g, hf, hg, rfl⟩
  have hhg : (compHom S γ β).val = arrOf S k ((S.obj k).cat.comp h g) :=
    compHom_val S ⟨k, b, c, d, g, h, hg, hh, rfl⟩
  have e₁ : (compHom S (compHom S γ β) α).val
      = arrOf S k ((S.obj k).cat.comp ((S.obj k).cat.comp h g) f) :=
    compHom_val S ⟨k, a, b, d, f, (S.obj k).cat.comp h g, hf, hhg, rfl⟩
  have e₂ : (compHom S γ (compHom S β α)).val
      = arrOf S k ((S.obj k).cat.comp h ((S.obj k).cat.comp g f)) :=
    compHom_val S ⟨k, a, c, d, (S.obj k).cat.comp g f, h, hgf, hh, rfl⟩
  have e₃ : arrOf S k ((S.obj k).cat.comp ((S.obj k).cat.comp h g) f)
      = arrOf S k ((S.obj k).cat.comp h ((S.obj k).cat.comp g f)) :=
    congrArg (fun z => arrOf S k z) ((S.obj k).cat.assoc h g f)
  exact e₁.trans (e₃.trans e₂.symm)

/-- The colimit category `L_∞` (blueprint `def:ext-colim-category`): for a diagram `E` of globular
extensions over a directed set `I`, the small category whose objects are the object classes
`[i, x]`, whose morphisms `q → q'` are the arrow classes with source `q` and target `q'`, whose
composite of `[k, f]` and `[k, g]`, for composable morphisms `f`, `g` of one stage `E_k`, is
`[k, g ∘ f]`, and whose identity of `[i, x]` is `[i, id_x]`. It is small: its objects are classes of
pairs of an element of the set `I` and an object of a small category (blueprint `rem:universes`). -/
noncomputable def cat : SmallCategory where
  Obj := Obj S
  Hom := Hom S
  id := idHom S
  comp := compHom S
  id_comp := idHom_compHom S
  comp_id := compHom_idHom S
  assoc := compHom_assoc S

/-- The identities of the colimit category are `idHom` (blueprint `def:ext-colim-category`): for a
diagram `E` of globular extensions over a directed set `I` and an object `q` of the colimit
category, the identity of `q` in `L_∞` is `idHom S q` (unfolding equation, by `rfl`; no blueprint
node of its own). -/
theorem cat_id (q : Obj S) : (cat S).id q = idHom S q := rfl

/-- Composition in the colimit category is `compHom` (blueprint `def:ext-colim-category`): for a
diagram `E` of globular extensions over a directed set `I` and morphisms `α : q → q'` and
`β : q' → q''` of the colimit category, their composite in `L_∞` is `compHom S β α` (unfolding
equation, by `rfl`; no blueprint node of its own). -/
theorem cat_comp {q q' q'' : Obj S} (β : Hom S q' q'') (α : Hom S q q') :
    (cat S).comp β α = compHom S β α := rfl

/-! ### The legs -/

/-- The leg at a stage (blueprint `def:ext-colim-leg`): for a diagram `E` of globular extensions
over a directed set `I` and an index `i`, the functor `λ_i : E_i → L_∞` sending an object `x` to
`[i, x]` and a morphism `f` to `[i, f]`. It is a functor by blueprint `def:ext-colim-category` at
the stage `i` itself: the identity of `[i, x]` is `[i, id_x]` (`idHom_val`), and
`[i, g] ∘ [i, f] = [i, g ∘ f]` (`compHom_val`). -/
noncomputable def leg (i : I) : Functor (S.obj i).cat (cat S) where
  obj x := objOf S i x
  map f := ⟨arrOf S i f, src_arrOf S i f, tgt_arrOf S i f⟩
  map_id x := by
    have h : (idHom S (objOf S i x)).val = arrOf S i ((S.obj i).cat.id x) := idHom_val S rfl
    exact Subtype.ext h.symm
  map_comp g f := Subtype.ext (compHom_val S ⟨i, _, _, _, f, g, rfl, rfl, rfl⟩).symm

/-- The leg on objects (blueprint `def:ext-colim-leg`): for a diagram `E` of globular extensions
over a directed set `I`, an index `i` and an object `x` of `E_i`, `λ_i(x) = [i, x]` (unfolding
equation, by `rfl`; no blueprint node of its own). -/
theorem leg_obj (i : I) (x : (S.obj i).cat.Obj) : (leg S i).obj x = objOf S i x := rfl

/-- The leg on morphisms (blueprint `def:ext-colim-leg`): for a diagram `E` of globular extensions
over a directed set `I`, an index `i` and a morphism `f : a → b` of `E_i`, the arrow class of
`λ_i(f)` is `[i, f]` (unfolding equation, by `rfl`; no blueprint node of its own). -/
theorem leg_map (i : I) {a b : (S.obj i).cat.Obj} (f : (S.obj i).cat.Hom a b) :
    ((leg S i).map f).val = arrOf S i f := rfl

/-- Morphisms of the colimit category with equal arrow classes are equal (part of the proof of
blueprint `lem:ext-colim-leg-cocone`; no node of its own): for a diagram `E` of globular extensions
over a directed set `I` and morphisms `α : q₁ → q₁'` and `β : q₂ → q₂'` of the colimit category with
equal arrow classes, `α` and `β` are equal. Their endpoints are then the source and the target of
that class, so `q₁ = q₂` and `q₁' = q₂'`. The equality is heterogeneous, as `α` and `β` lie in sets
that are equal but not the same. -/
theorem hom_heq {q₁ q₁' q₂ q₂' : Obj S} (α : Hom S q₁ q₁') (β : Hom S q₂ q₂')
    (hv : α.val = β.val) : HEq α β := by
  have h : q₁ = q₂ := α.property.1.symm.trans ((congrArg (src S) hv).trans β.property.1)
  have h' : q₁' = q₂' := α.property.2.symm.trans ((congrArg (tgt S) hv).trans β.property.2)
  subst h
  subst h'
  exact heq_of_eq (Subtype.ext hv)

/-- The legs form a cocone (blueprint `lem:ext-colim-leg-cocone`): for a diagram `E` of globular
extensions over a directed set `I` and indices `i ≤ j`, `λ_j ∘ F_{ij} = λ_i`. On objects,
`[j, F_{ij}(x)] = [i, x]` (`objOf_push`); on a morphism `f : x → y`, the two morphisms have equal
arrow classes, `[j, F_{ij}(f)] = [i, f]` (`arrOfT_push`), so they are equal (`hom_heq`). Both
equations are blueprint `lem:ext-colim-push`. -/
theorem leg_comp_transition {i j : I} (h : O.le i j) :
    Functor.comp (leg S j) (S.map (X := i) (Y := j) ⟨h⟩).functor = leg S i := by
  have hobj : (Functor.comp (leg S j) (transition S h)).obj = (leg S i).obj :=
    funext fun x => objOf_push S h x
  refine Functor.ext _ _ hobj ?_
  intro x y f
  have hv : ((leg S j).map ((transition S h).map f)).val = ((leg S i).map f).val :=
    arrOfT_push S h ⟨x, y, f⟩
  exact hom_heq S _ _ hv

end HomotopyHypothesis.Globular.ExtColim
