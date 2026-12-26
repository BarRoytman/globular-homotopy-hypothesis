import HomotopyHypothesis.Prerequisites.ColimitNatIso
import HomotopyHypothesis.Globular.Extension

/-!
# Re-indexing a globular extension along a function on objects

This file formalizes the first half of the section "Re-indexing" (`sec:reindexing`) of the blueprint
chapter on globular extensions: the re-indexed category (`def:reindex-cat`), re-indexed cocones
(`def:reindex-cocone`), colimits in a re-indexed category (`lem:reindex-ext`) and the re-indexing
(`def:reindex`). The rest of the section is in `Globular/ReindexReflect.lean`.

Let `D` be a globular extension, `X` a type, `o` a function from `X` to the objects of `D`, and
`ι_X : ℕ → X` a function with `o(ι_X(n)) = ι(D_n)` for every `n`, such that for every table `T`
some colimit cocone under the diagram of `T` in `D` has a vertex isomorphic to `o(x)` for some
`x`. The re-indexing `o^*D` (`reindexExt`) is the globular extension whose objects are the elements
of `X`, whose morphisms `x → y` are the morphisms `o(x) → o(y)` of `D`, composed as in `D`
(`reindexCat`), and whose globes are the `ι_X(n)`, the morphisms between globes being those of `D`
read through `o(ι_X(n)) = ι(D_n)` (`reindexIncl`). Its comparison `P : o^*D → D` is `o` on objects
and the identity on morphisms (`reindexFunctor`; as a morphism of globular extensions,
`reindexGlobular`).

A cocone in `o^*D` whose image under the comparison is a colimit cocone in `D` is a colimit cocone
(`reindex_isColimit_of_map`), because cocones under a diagram in `o^*D` and under its image in `D`
are the same data. The colimit cocone of the diagram of a table `T` at an object `x` is a colimit
cocone `c` of `D` moved along an isomorphism `c.pt ≅ o(x)` and along the equations of the globes
(`reindexCocone`, `reindexCocone_isColimit`, by `lem:colimit-of-nat-iso`). So `o^*D` is a globular
extension, and `P` carries colimit cocones of table diagrams to colimit cocones
(`lem:colimit-map-of-map`).

The re-indexing is a construction, developed in this file and in `Globular/ReindexReflect.lean`.
There its comparison is shown to reflect two-cells and fillers and to be invertible up to two-cells
when it has a right inverse up to two-cells, and the image of a morphism is defined as a
re-indexing. Outside these two files it is used in one proof only: the proof of `thm:weak-strict`
(`WeakStrict/Strictify.lean`) uses the image of a morphism, through `def:image-factorization` and
the statements about the image in `Globular/ReindexReflect.lean`. No statement outside these two
files mentions it.

## Background

Recall from `Globular/Extension.lean` that a globular extension `D` (`GlobularExtension`,
`def:globular-extension`) is a small category `D.cat` with a functor `D.incl` from the category of
globes, written `ι`, such that the diagram `ι ∘ Δ_T` of every table `T`
(`Functor.comp D.incl T.functor`) has a colimit cocone; and that a morphism of globular extensions
(`GlobularFunctor`, `def:globular-functor`) is a functor commuting with the functors from the globes
and carrying colimit cocones of table diagrams to colimit cocones. Recall from `Globular/Table.lean`
that a vertex `Y` of the zigzag of a table `T` carries the dimension `T.label Y`, written `T(Y)`;
and from `Prerequisites/Iso.lean` that `conj ha hb u` is a morphism `u : a → b` read through
equations `ha : a = a'` and `hb : b = b'`, that is, `eqToHom hb ∘ u ∘ eqToHom ha⁻¹`. A cocone `c`
(`Cocone`, `def:cocone`) has a vertex `c.pt` and legs `c.leg Y`; `Cocone.map M c` is its image under
a functor `M`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Reindex

variable (D : GlobularExtension) {X : Type} (o : X → D.cat.Obj)

/-- **The re-indexed category** (blueprint `def:reindex-cat`): for a globular extension `D`, a type
`X` and a function `o` from `X` to the objects of `D`, the small category `o^*D` whose objects are
the elements of `X`, whose morphisms `x → y` are the morphisms `o(x) → o(y)` of `D`, and whose
identities and composition are those of `D`. -/
def reindexCat : SmallCategory where
  Obj := X
  Hom x y := D.cat.Hom (o x) (o y)
  id x := D.cat.id (o x)
  comp g f := D.cat.comp g f
  id_comp f := D.cat.id_comp f
  comp_id f := D.cat.comp_id f
  assoc h g f := D.cat.assoc h g f

/-- The comparison `P` of the re-indexed category (blueprint `def:reindex-cat`): the functor
`o^*D → D` that is `o` on objects and the identity on morphisms. -/
def reindexFunctor : Functor (reindexCat D o) D.cat where
  obj := o
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {D o}

/-- **The comparison reflects colimits** (blueprint `lem:reindex-ext` (1)): for a small category
`J`, a functor `K : J → o^*D` and a cocone `c` under `K`, if the image `P(c)` of `c` under the
comparison is a colimit cocone in `D`, then `c` is a colimit cocone. The comparison is the identity
on morphisms, so cocones under `K` and under its image are the same data. -/
theorem reindex_isColimit_of_map {J : SmallCategory} {K : Functor J (reindexCat D o)}
    (c : Cocone K) (hc : IsColimit (Cocone.map (reindexFunctor D o) c)) : IsColimit c := by
  intro d
  exact hc (Cocone.map (reindexFunctor D o) d)

variable (ι : Nat → X) (hι : ∀ n : Nat, o (ι n) = D.incl.obj n)

/-- The functor from the globes of the re-indexed category (blueprint `def:reindex-cat`): for a
function `ι_X : ℕ → X` with `o(ι_X(n)) = ι(D_n)` for every `n` (the hypothesis `hι`), the functor
`𝔾 → o^*D` that sends `D_n` to `ι_X(n)` and a morphism of globes `g : D_n → D_m` to `ι(g)`, read
through the equations `o(ι_X(n)) = ι(D_n)` and `o(ι_X(m)) = ι(D_m)`. -/
def reindexIncl : Functor Globe.category (reindexCat D o) where
  obj := ι
  map {n m} g := conj (C := D.cat) (hι n).symm (hι m).symm (D.incl.map g)
  map_id n := Eq.trans (congrArg (conj (C := D.cat) (hι n).symm (hι n).symm) (D.incl.map_id n))
    (conj_id (C := D.cat) (hι n).symm)
  map_comp {n m k} g f := Eq.trans
    (congrArg (conj (C := D.cat) (hι n).symm (hι k).symm) (D.incl.map_comp g f))
    (conj_comp (C := D.cat) (hι n).symm (hι m).symm (hι k).symm _ _).symm

/-- The comparison commutes with the functors from the globes (proof of blueprint `def:reindex`):
`P ∘ ι_X = ι` as functors `𝔾 → D`, by the equations `o(ι_X(n)) = ι(D_n)`. -/
theorem reindex_globes :
    Functor.comp (reindexFunctor D o) (reindexIncl ι hι) = D.incl :=
  Functor.ext_eqToHom _ _ hι (fun {n m} g => by
    show D.cat.comp (eqToHom (hι m)) (D.cat.comp (eqToHom (hι m).symm)
        (D.cat.comp (D.incl.map g) (eqToHom (hι n).symm.symm)))
      = D.cat.comp (D.incl.map g) (eqToHom (hι n))
    refine Eq.trans (D.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => D.cat.comp t _) (eqToHom_comp_symm (hι m))) ?_
    exact D.cat.id_comp _)

/-- **Re-indexed cocone** (blueprint `def:reindex-cocone`): for a table `T`, a cocone `c` under the
diagram of `T` in `D`, an element `x` of `X` and an isomorphism `e : c.pt ≅ o(x)` of `D`, the cocone
under the diagram `ι_X ∘ Δ_T` of `T` in `o^*D` with vertex `x` and legs `e ∘ c_Y`, read through the
equations `o(ι_X(T(Y))) = ι(D_{T(Y)})`. -/
def reindexCocone {T : Table} (c : Cocone (Functor.comp D.incl T.functor)) (x : X)
    (e : Iso (C := D.cat) c.pt (o x)) :
    Cocone (Functor.comp (reindexIncl ι hι) T.functor) where
  pt := x
  leg Y := D.cat.comp e.hom (D.cat.comp (c.leg Y) (eqToHom (hι (T.label Y))))
  leg_comp {Y Y'} p := by
    show D.cat.comp (D.cat.comp e.hom (D.cat.comp (c.leg Y') (eqToHom (hι (T.label Y')))))
        (conj (C := D.cat) (hι (T.label Y)).symm (hι (T.label Y')).symm (D.incl.map (T.mapPath p)))
      = D.cat.comp e.hom (D.cat.comp (c.leg Y) (eqToHom (hι (T.label Y))))
    refine Eq.trans (D.cat.assoc _ _ _) ?_
    refine congrArg (fun t => D.cat.comp e.hom t) ?_
    refine Eq.trans (D.cat.assoc _ _ _) ?_
    show D.cat.comp (c.leg Y') (D.cat.comp (eqToHom (hι (T.label Y')))
        (D.cat.comp (eqToHom (hι (T.label Y')).symm) (D.cat.comp (D.incl.map (T.mapPath p))
          (eqToHom (hι (T.label Y)).symm.symm)))) = _
    refine Eq.trans (congrArg (fun t => D.cat.comp (c.leg Y') t)
      (Eq.trans (D.cat.assoc _ _ _).symm (Eq.trans (congrArg (fun t => D.cat.comp t _)
        (eqToHom_comp_symm (hι (T.label Y')))) (D.cat.id_comp _)))) ?_
    refine Eq.trans (D.cat.assoc _ _ _).symm ?_
    exact congrArg (fun t => D.cat.comp t (eqToHom (hι (T.label Y)))) (c.leg_comp p)

/-- The image under the comparison of a re-indexed cocone of a colimit cocone is a colimit cocone
in `D` (proof of blueprint `lem:reindex-ext` (2)): for a table `T`, a colimit cocone `c` under the
diagram of `T` in `D`, an element `x` of `X` and an isomorphism `e : c.pt ≅ o(x)`, the image under
`P` of the re-indexed cocone of `c` along `e` is `c` moved along `e` and along the natural
isomorphism whose components are the transport morphisms of the equations
`ι(D_{T(Y)}) = o(ι_X(T(Y)))`, so it is a colimit by `lem:colimit-of-nat-iso`. The proof of
`def:reindex` uses it again, to show that the comparison is a morphism of globular extensions. -/
theorem reindexCocone_map_isColimit {T : Table} {c : Cocone (Functor.comp D.incl T.functor)}
    (hc : IsColimit c) (x : X) (e : Iso (C := D.cat) c.pt (o x)) :
    IsColimit (Cocone.map (reindexFunctor D o) (reindexCocone ι hι c x e)) := by
  refine IsColimit.of_natIso
    { app := fun Y => isoOfEq (hι (T.label Y)).symm
      naturality := fun {Y Y'} p => by
        show D.cat.comp (eqToHom (hι (T.label Y')).symm) (D.incl.map (T.mapPath p))
          = D.cat.comp (conj (C := D.cat) (hι (T.label Y)).symm (hι (T.label Y')).symm
              (D.incl.map (T.mapPath p))) (eqToHom (hι (T.label Y)).symm)
        exact comp_of_conj _ _ _ _ rfl } hc _ e (fun Y => ?_)
  show D.cat.comp e.hom (c.leg Y) = D.cat.comp (D.cat.comp e.hom (D.cat.comp (c.leg Y)
    (eqToHom (hι (T.label Y))))) (eqToHom (hι (T.label Y)).symm)
  refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
  refine congrArg (fun t => D.cat.comp e.hom t) ?_
  refine Eq.trans (D.cat.comp_id _).symm ?_
  refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
  exact congrArg (fun t => D.cat.comp (c.leg Y) t) (eqToHom_comp_symm _).symm

/-- **Re-indexed cocones of colimits are colimits** (blueprint `lem:reindex-ext` (2)): for a table
`T`, a colimit cocone `c` under the diagram of `T` in `D`, an element `x` of `X` and an isomorphism
`e : c.pt ≅ o(x)` of `D`, the re-indexed cocone of `c` along `e` is a colimit cocone in `o^*D`,
since its image under the comparison is one (part (1)). -/
theorem reindexCocone_isColimit {T : Table} {c : Cocone (Functor.comp D.incl T.functor)}
    (hc : IsColimit c) (x : X) (e : Iso (C := D.cat) c.pt (o x)) :
    IsColimit (reindexCocone ι hι c x e) :=
  reindex_isColimit_of_map _ (reindexCocone_map_isColimit ι hι hc x e)

variable (hT : ∀ T : Table, ∃ (x : X) (c : Cocone (Functor.comp D.incl T.functor)),
  IsColimit c ∧ Nonempty (Iso (C := D.cat) c.pt (o x)))

/-- **Re-indexing** (blueprint `def:reindex`): for a globular extension `D`, a type `X`, a function
`o` from `X` to the objects of `D` and a function `ι_X : ℕ → X` with `o(ι_X(n)) = ι(D_n)` for every
`n` (`hι`), such that for every table `T` there are an element `x` of `X` and a colimit cocone under
the diagram of `T` in `D` whose vertex is isomorphic to `o(x)` (`hT`), the globular extension `o^*D`
formed by the re-indexed category and its functor `ι_X` from the globes. The colimit cocone of the
diagram of a table `T` is the re-indexed cocone at such an `x` (`lem:reindex-ext` (2)). -/
def reindexExt : GlobularExtension where
  cat := reindexCat D o
  incl := reindexIncl ι hι
  table_colimit T := Exists.elim (hT T) (fun x hx => Exists.elim hx (fun c hc =>
    Nonempty.elim hc.right (fun e => ⟨reindexCocone ι hι c x e,
      reindexCocone_isColimit ι hι hc.left x e⟩)))

/-- **The comparison of a re-indexing** (blueprint `def:reindex`): under the hypotheses of
`reindexExt`, the morphism of globular extensions `P : o^*D → D` that is `o` on objects and the
identity on morphisms. It carries every colimit cocone of a table diagram to a colimit cocone,
because it carries the re-indexed cocone at such an `x` to one (`lem:colimit-map-of-map`). -/
def reindexGlobular : GlobularFunctor (reindexExt ι hι hT) D where
  functor := reindexFunctor D o
  globes := reindex_globes ι hι
  preserves T c' hc' := Exists.elim (hT T) (fun x hx => Exists.elim hx (fun c hc =>
    Nonempty.elim hc.right (fun e => IsColimit.map_of_map (reindexFunctor D o)
      (reindexCocone ι hι c x e) c' (reindexCocone_isColimit ι hι hc.left x e) hc'
      (reindexCocone_map_isColimit ι hι hc.left x e))))

end Reindex

end HomotopyHypothesis.Globular
