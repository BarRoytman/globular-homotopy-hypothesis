import HomotopyHypothesis.Prerequisites.Colimit
import HomotopyHypothesis.Globular.Table

/-!
# Globular extensions and their morphisms

This file formalizes the blueprint section "Globular extensions" (`sec:extensions`) up to the
category of globular extensions: globular extensions (blueprint `def:globular-extension`), their
morphisms (blueprint `def:globular-functor`) and the category `GExt` they form (`extCat`, blueprint
`def:ext-cat`). It also contains the width-zero cocone of the section "Tables" (`zeroCocone`,
blueprint `def:zero-cocone`) and its colimit property (`zeroCocone_isColimit`, blueprint
`lem:point-colimit`), stated for any functor from the globes to a category. Globular sums and
tabular extensions are formalized in `Globular/TableCocone.lean`.

A globular extension asks only that the diagram of every table have some colimit; none is chosen
(blueprint `rem:extension-existence`). A morphism commutes with the two functors from the globes as
an equation of functors, and carries every colimit cocone under a table diagram to a colimit cocone
(blueprint `rem:strict-morphisms`). Both conditions are properties of the underlying functor, so a
morphism is determined by it (`GlobularFunctor.ext`). The unit and associativity laws of `extCat`
hold by definition (blueprint `rem:ext-cat`); they are stated separately as
`GlobularFunctor.id_comp`, `GlobularFunctor.comp_id` and `GlobularFunctor.comp_assoc`, which have no
blueprint node of their own.

## Background

A table `T` (blueprint `def:table`) has a width `T.width`, a zigzag graph with long vertices `L_i`
(`Sum.inl i`) and short vertices (`Sum.inr j`), and a label `T.label X` at each vertex `X`; its
diagram `T.functor` (blueprint `def:table-diagram`) is a functor from the zigzag category to the
globes. A cocone `c` (blueprint `def:cocone`) has vertex `c.pt` and legs `c.leg X`; `IsColimit c` is
the colimit property (blueprint `def:colimit`), and `Cocone.map G c` is the image of `c` under a
functor `G`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

universe u v

/-- The leg of the width-zero cocone (blueprint `def:zero-cocone`): for a functor `ι` from the
globes to a category `D` and a table `T` with `T.width = 0`, the leg `ι(id)` at the only vertex
`L_0`. The hypothesis `T.width = 0` excludes the other vertices. -/
def zeroLeg {D : Category.{u}} (incl : Functor Globe.category D) (T : Table) (h0 : T.width = 0) :
    (X : Zigzag.Vert T.width) →
      D.Hom (incl.obj (T.label X)) (incl.obj (T.label (Sum.inl ⟨0, Nat.zero_lt_succ _⟩)))
  | Sum.inl ⟨0, _⟩ => incl.map (Globe.id _)
  | Sum.inl ⟨k + 1, hk⟩ =>
      absurd (Nat.lt_of_succ_lt_succ (Eq.subst (motive := fun t => k + 1 < t + 1) h0 hk))
        (Nat.not_lt_zero k)
  | Sum.inr j => absurd (Eq.subst (motive := fun t => j.val < t) h0 j.isLt) (Nat.not_lt_zero _)

/-- The width-zero cocone (blueprint `def:zero-cocone`): for a functor `ι` from the globes to a
category `D` and a table `T` of width zero, the cocone under `ι ∘ T` with vertex `ι(D_{T(L_0)})` and
leg `ι(id)` at `L_0`. -/
def zeroCocone {D : Category.{u}} (incl : Functor Globe.category D) (T : Table)
    (h0 : T.width = 0) : Cocone (Functor.comp incl (Table.functor T)) where
  pt := incl.obj (T.label (Sum.inl ⟨0, Nat.zero_lt_succ _⟩))
  leg := zeroLeg incl T h0
  leg_comp := by
    intro X Y p
    cases p with
    | nil X =>
      exact Eq.trans (congrArg (fun t => D.comp (zeroLeg incl T h0 X) t) (incl.map_id _))
        (D.comp_id (zeroLeg incl T h0 X))
    | cons e _ =>
      cases e with
      | left i =>
        exact absurd (Eq.subst (motive := fun t => i.val < t) h0 i.isLt) (Nat.not_lt_zero _)
      | right i =>
        exact absurd (Eq.subst (motive := fun t => i.val < t) h0 i.isLt) (Nat.not_lt_zero _)

/-- The vertex of the width-zero cocone is `ι(D_{T(L_0)})` (unfolding equation of blueprint
`def:zero-cocone`; no node of its own). -/
theorem zeroCocone_pt {D : Category.{u}} (incl : Functor Globe.category D) (T : Table)
    (h0 : T.width = 0) :
    (zeroCocone incl T h0).pt = incl.obj (T.label (Sum.inl ⟨0, Nat.zero_lt_succ _⟩)) := rfl

/-- Colimit of a diagram of width zero (blueprint `lem:point-colimit`): for a functor `ι` from the
globes to a category `D` and a table `T` of width zero, the width-zero cocone under `ι ∘ T` is a
colimit. The mediating morphism into a cocone `d` is its leg `d_{L_0}`. -/
theorem zeroCocone_isColimit {D : Category.{u}} (incl : Functor Globe.category D) (T : Table)
    (h0 : T.width = 0) : IsColimit (zeroCocone incl T h0) := by
  intro d
  refine ⟨d.leg (Sum.inl ⟨0, Nat.zero_lt_succ _⟩), ?_, ?_⟩
  · intro X
    match X with
    | Sum.inl ⟨0, _⟩ =>
      exact Eq.trans (congrArg (fun t => D.comp (d.leg (Sum.inl ⟨0, Nat.zero_lt_succ _⟩)) t)
        (incl.map_id _)) (D.comp_id _)
    | Sum.inl ⟨k + 1, hk⟩ =>
      exact absurd (Nat.lt_of_succ_lt_succ (Eq.subst (motive := fun t => k + 1 < t + 1) h0 hk))
        (Nat.not_lt_zero k)
    | Sum.inr j =>
      exact absurd (Eq.subst (motive := fun t => j.val < t) h0 j.isLt) (Nat.not_lt_zero _)
  · intro m' hm'
    exact Eq.trans (Eq.trans (D.comp_id m').symm
        (congrArg (fun t => D.comp m' t) (incl.map_id _).symm))
      (hm' (Sum.inl ⟨0, Nat.zero_lt_succ _⟩))

/-- A globular extension (blueprint `def:globular-extension`): a small category `cat` with a functor
`incl`, written `ι`, from the globes to it such that for every table `T` there is a colimit cocone
under `ι ∘ T`. -/
structure GlobularExtension : Type 1 where
  cat : SmallCategory
  incl : Functor Globe.category cat
  table_colimit : ∀ T : Table, ∃ c : Cocone (Functor.comp incl T.functor), IsColimit c

/-- A morphism of globular extensions `F : E → E'` (blueprint `def:globular-functor`): a functor
`functor` between the underlying categories such that (1) `F ∘ ι = ι'` as an equation of functors
(`globes`), and (2) for every table `T` and every colimit cocone `c` under `ι ∘ T`, the image of `c`
under `F`, a cocone under `F ∘ ι ∘ T`, is a colimit (`preserves`). -/
structure GlobularFunctor (E E' : GlobularExtension) : Type where
  functor : Functor E.cat E'.cat
  globes : Functor.comp functor E.incl = E'.incl
  preserves : ∀ (T : Table) (c : Cocone (Functor.comp E.incl T.functor)),
    IsColimit c → IsColimit (Cocone.map functor c)

/-- The image `F(X)` of an object `X` under a morphism of globular extensions `F` (blueprint
`def:globular-functor`): its image under the underlying functor. -/
abbrev GlobularFunctor.obj {E E' : GlobularExtension} (F : GlobularFunctor E E')
    (X : E.cat.Obj) : E'.cat.Obj := F.functor.obj X

/-- For a morphism `F : E → E'` of globular extensions, `F(ι(D_n)) = ι'(D_n)`: condition (1) of
blueprint `def:globular-functor` at the object `D_n` (no node of its own; blueprint
`rem:strict-morphisms`). -/
theorem GlobularFunctor.obj_incl {E E' : GlobularExtension} (F : GlobularFunctor E E')
    (n : Nat) : F.obj (E.incl.obj n) = E'.incl.obj n :=
  Functor.obj_eq_of_eq F.globes n

/-- Morphisms of globular extensions with the same underlying functor are equal (blueprint
`rem:strict-morphisms`; no node of its own), since the two conditions of a morphism are properties
of the functor. -/
theorem GlobularFunctor.ext {E E' : GlobularExtension} {F G : GlobularFunctor E E'}
    (h : F.functor = G.functor) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- The identity morphism of a globular extension (blueprint `def:ext-cat`): the identity
functor. -/
def GlobularFunctor.id (E : GlobularExtension) : GlobularFunctor E E where
  functor := Functor.id E.cat
  globes := rfl
  preserves _ _ hc := hc

/-- The composite `F' ∘ F` of morphisms of globular extensions `F : E → E'` and `F' : E' → E''`
(blueprint `def:ext-cat`): the composite functor. As in the blueprint proof, condition (2) for `F'`
is rewritten along the equation `F ∘ ι = ι'` before it is applied to the image of a colimit cocone
under `F` (blueprint `rem:ext-cat`). -/
def GlobularFunctor.comp {E E' E'' : GlobularExtension} (F' : GlobularFunctor E' E'')
    (F : GlobularFunctor E E') : GlobularFunctor E E'' where
  functor := Functor.comp F'.functor F.functor
  globes := Eq.trans (congrArg (fun t => Functor.comp F'.functor t) F.globes) F'.globes
  preserves T c hc := by
    have h' := F'.preserves T
    rw [← F.globes] at h'
    exact h' (Cocone.map F.functor c) (F.preserves T c hc)

/-- The underlying functor of the composite `F' ∘ F` is the composite of the underlying functors
(unfolding equation of blueprint `def:ext-cat`; no node of its own). -/
theorem GlobularFunctor.comp_functor {E E' E'' : GlobularExtension}
    (F' : GlobularFunctor E' E'') (F : GlobularFunctor E E') :
    (GlobularFunctor.comp F' F).functor = Functor.comp F'.functor F.functor := rfl

/-- The left unit law `id_{E'} ∘ F = F` for a morphism `F : E → E'` of globular extensions, by
definition (part of the proof of blueprint `def:ext-cat`; no node of its own). -/
theorem GlobularFunctor.id_comp {E E' : GlobularExtension} (F : GlobularFunctor E E') :
    GlobularFunctor.comp (GlobularFunctor.id E') F = F := rfl

/-- The right unit law `F ∘ id_E = F` for a morphism `F : E → E'` of globular extensions, by
definition (part of the proof of blueprint `def:ext-cat`; no node of its own). -/
theorem GlobularFunctor.comp_id {E E' : GlobularExtension} (F : GlobularFunctor E E') :
    GlobularFunctor.comp F (GlobularFunctor.id E) = F := rfl

/-- Associativity `(H ∘ G) ∘ F = H ∘ (G ∘ F)` of the composition of morphisms of globular extensions
`F : A → B`, `G : B → C` and `H : C → D`, by definition (part of the proof of blueprint
`def:ext-cat`; no node of its own). -/
theorem GlobularFunctor.comp_assoc {A B C D : GlobularExtension} (H : GlobularFunctor C D)
    (G : GlobularFunctor B C) (F : GlobularFunctor A B) :
    GlobularFunctor.comp (GlobularFunctor.comp H G) F
      = GlobularFunctor.comp H (GlobularFunctor.comp G F) := rfl

/-- The category `GExt` of globular extensions and their morphisms (blueprint `def:ext-cat`). It is
a large category: each globular extension is built from a small category, so the globular extensions
form a type of the universe `Type 1` (blueprint `rem:ext-cat`). Its laws hold by definition. -/
def extCat : LargeCategory where
  Obj := GlobularExtension
  Hom := GlobularFunctor
  id := GlobularFunctor.id
  comp := GlobularFunctor.comp
  id_comp F := GlobularFunctor.id_comp F
  comp_id F := GlobularFunctor.comp_id F
  assoc H G F := GlobularFunctor.comp_assoc H G F

/-- The objects of `GExt` are the globular extensions (unfolding equation of blueprint
`def:ext-cat`; no node of its own). -/
theorem extCat_Obj : extCat.Obj = GlobularExtension := rfl

/-- The morphisms `E → E'` of `GExt` are the morphisms of globular extensions from `E` to `E'`
(unfolding equation of blueprint `def:ext-cat`; no node of its own). -/
theorem extCat_Hom (E E' : GlobularExtension) : extCat.Hom E E' = GlobularFunctor E E' := rfl

/-- Composition in `GExt` is the composite `F' ∘ F` of morphisms of globular extensions (unfolding
equation of blueprint `def:ext-cat`; no node of its own). -/
theorem extCat_comp {E E' E'' : GlobularExtension} (F' : GlobularFunctor E' E'')
    (F : GlobularFunctor E E') : extCat.comp F' F = GlobularFunctor.comp F' F := rfl

end HomotopyHypothesis.Globular
