import HomotopyHypothesis.Prerequisites.Presheaf
import HomotopyHypothesis.Globular.Cell

/-!
# Cells, parallel pairs and boundary data in a presheaf

This file formalizes most of the section "Cells and boundaries in a presheaf"
(`sec:presheaf-cells`) of the blueprint chapter on globular extensions: the cells of a presheaf and
their faces (`def:presheaf-cell`, `def:presheaf-cell-face`, `lem:ext-face-face`,
`lem:presheaf-face-face`), parallel cells and parallel pairs (`def:presheaf-parallel`,
`def:presheaf-pair-face`), boundary data and the boundary of a cell (`def:presheaf-bdry`,
`lem:presheaf-src-tgt-parallel`, `def:presheaf-bdry-of`, `lem:presheaf-parallel-bdry`), and their
behaviour under morphisms of presheaves (`lem:presheaf-map-src-tgt`, `lem:presheaf-map-parallel`,
`def:presheaf-bdry-map`, `lem:presheaf-bdry-face`, `lem:presheaf-bdry-of-map`,
`lem:presheaf-bdry-map-comp`). The rest of the section is in `PairBoundary.lean`,
`PresheafCellSub.lean` and `GlobeFace.lean`.

An `n`-cell of a presheaf `X` on `E` is an element of `X` at the `n`-globe `ι(D_n)`; the source and
the target of an `(m + 1)`-cell are its restrictions along the two faces `ι(σ_{m,m+1})` and
`ι(τ_{m,m+1})`. The boundary datum of dimension `n` is what an `n`-cell has as its boundary: the
point for `n = 0`, and a parallel pair of `(n - 1)`-cells otherwise. `bdryOf x` is the boundary of a
cell `x`, and a filler of a boundary datum `β` is a cell `x` with `bdryOf x = β`
(`rem:presheaf-bdry`). Boundary data are elements, not boundary models, so cells can be attached to
a presheaf before any boundary model is constructed.

The members of a parallel pair are also named by the face labels (`PairOf.face`), so that a
boundary datum can be read face by face: the members of the boundary of a cell are the cell's faces
(`bdryOf_face`), and images of pairs are taken member by member (`PairOf.map_face`). Two cells are
parallel exactly when they have the same boundary (`parallel_of_bdryOf_eq`,
`bdryOf_eq_of_parallel`).

Three declarations have no blueprint node. The image of a boundary datum under the identity is the
datum itself (`Presheaf.Bdry.map_id`). A cell whose boundary is the image of a boundary datum under
a morphism has its source and its target in the image of that morphism
(`Presheaf.exists_src_tgt_of_bdryOf_eq`); it is used for the stage ranks of the chapter on normal
forms. The third reads an equation between cells of `E` packaged as triples of a dimension, an
object and a cell there (`cell_triple_congr`, `cell_triple_eqToHom`, in `Globular/Cell.lean`) as an
equation between the cells `φ^* w` of a presheaf that the two cells generate from an element `w`
(`gen_elt_of_triple`).

Everything here is stated for presheaves on `E` and their morphisms, since nothing uses the
condition that defines a model. A model `X` of `E` (`Models/Model.lean`) is read through its
underlying presheaf: its `n`-cells are the `n`-cells of that presheaf (`X.val.Cell n`), and a
morphism of models is a morphism of the underlying presheaves (`modelCat_Hom`), so every statement
here applies to models (`rem:presheaf-cells-on-models`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **A face of a face, in the extension** (blueprint `lem:ext-face-face`): for `k` and labels
`ε, ε'`, `ι(ε_{k+1,k+2}) ∘ ι(ε'_{k,k+1}) = ι(ε'_{k,k+2})` in `E`. The composite of the images of two
faces is the image of the face with the label of the one applied first. -/
theorem GlobularExtension.globeFace_comp_globeFace (E : GlobularExtension) (k : Nat)
    (e e' : Globe.Face) :
    E.cat.comp (E.globeFace (k + 1) e) (E.globeFace k e')
      = E.incl.map (Globe.face k (k + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) e') :=
  Eq.trans (E.incl.map_comp _ _).symm (congrArg (fun g => E.incl.map g)
    (Globe.comp_face k (k + 1) (k + 2) _ (Nat.lt_succ_self k)
      (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) e'))

end HomotopyHypothesis.Globular

-- The declarations below are named `Presheaf.…`, so that `X.Cell n` and the like apply to a
-- presheaf `X : Presheaf E.cat`, with `E` read off the type of `X`.
namespace HomotopyHypothesis.CategoryTheory

open Globular

variable {E : GlobularExtension}

/-- **Cells of a presheaf** (blueprint `def:presheaf-cell`): the `n`-cells of a presheaf `X` on `E`
are its elements at the `n`-globe, `X(ι(D_n))`. The cells of all dimensions of `X`, the set
`Cell(X)` of the blueprint, are the pairs in `Σ n, X.Cell n`. -/
abbrev Presheaf.Cell (X : Presheaf E.cat) (n : Nat) : Type := X.obj (E.incl.obj n)

/-- **The `ε`-face of a cell** (blueprint `def:presheaf-cell-face`): for an `(m + 1)`-cell `x` of a
presheaf `X` on `E` and a label `ε`, the `m`-cell `ε_{m,m+1}^* x`, the restriction of `x` along
`ι(ε_{m,m+1})`. -/
def Presheaf.restrictCell (X : Presheaf E.cat) {m : Nat} (e : Globe.Face) (x : X.Cell (m + 1)) :
    X.Cell m :=
  X.restrict (E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) e)) x

/-- The source of an `(m + 1)`-cell `x` of a presheaf (blueprint `def:presheaf-cell`): the
restriction of `x` along `ι(σ_{m,m+1})`. It is the `σ`-face `X.restrictCell σ x` by definition. -/
def Presheaf.src (X : Presheaf E.cat) {m : Nat} (x : X.Cell (m + 1)) : X.Cell m :=
  X.restrict (E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma)) x

/-- The target of an `(m + 1)`-cell `x` of a presheaf (blueprint `def:presheaf-cell`): the
restriction of `x` along `ι(τ_{m,m+1})`. It is the `τ`-face `X.restrictCell τ x` by definition. -/
def Presheaf.tgt (X : Presheaf E.cat) {m : Nat} (x : X.Cell (m + 1)) : X.Cell m :=
  X.restrict (E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau)) x

/-- **A face of a face, in a presheaf** (blueprint `lem:presheaf-face-face`): for a `(k + 2)`-cell
`x` of a presheaf `X` on `E` and labels `ε, ε'`, the `ε'`-face of the `ε`-face of `x` is the
restriction of `x` along `ι(ε'_{k,k+2})`. It does not depend on `ε`. -/
theorem Presheaf.restrictCell_restrictCell (X : Presheaf E.cat) (k : Nat) (e e' : Globe.Face)
    (x : X.Cell (k + 2)) :
    X.restrictCell e' (X.restrictCell e x)
      = X.restrict (E.incl.map (Globe.face k (k + 2)
          (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) e')) x :=
  Eq.trans (X.restrict_comp (E.globeFace (k + 1) e) (E.globeFace k e') x).symm
    (congrArg (fun f => X.restrict f x) (E.globeFace_comp_globeFace k e e'))

/-- **Parallel cells** (blueprint `def:presheaf-parallel`): two `n`-cells of a presheaf are parallel
if `n = 0`, or if `n = m + 1` and they have the same source and the same target. -/
def Presheaf.Parallel (X : Presheaf E.cat) : (n : Nat) → X.Cell n → X.Cell n → Prop
  | 0, _, _ => True
  | _ + 1, a, b => X.src a = X.src b ∧ X.tgt a = X.tgt b

/-- **Parallel pairs** (blueprint `def:presheaf-parallel`): a parallel pair of `m`-cells of a
presheaf `X` is a pair `(a, b)` of `m`-cells with `a` and `b` parallel; `a` is its source and `b`
its target. -/
structure Presheaf.PairOf (X : Presheaf E.cat) (m : Nat) : Type where
  src : X.Cell m
  tgt : X.Cell m
  parallel : X.Parallel m src tgt

/-- Parallel pairs with the same source and the same target are equal, since being parallel is a
property of a pair of cells. This fact is used in several blueprint proofs and has no node of its
own. -/
theorem Presheaf.PairOf.ext {X : Presheaf E.cat} {m : Nat} {p q : X.PairOf m}
    (hs : p.src = q.src) (ht : p.tgt = q.tgt) : p = q := by
  cases p with
  | mk ps pt pp =>
    cases q with
    | mk qs qt qp =>
      have hs' : ps = qs := hs
      have ht' : pt = qt := ht
      subst hs'
      subst ht'
      rfl

/-- **The members of a parallel pair, by face label** (blueprint `def:presheaf-pair-face`): the
`σ`-member `p_σ` of a parallel pair `p = (a, b)` is its source `a`, and the `τ`-member `p_τ` is its
target `b`. -/
def Presheaf.PairOf.face {X : Presheaf E.cat} {m : Nat} (p : X.PairOf m) : Globe.Face → X.Cell m
  | Globe.Face.sigma => p.src
  | Globe.Face.tau => p.tgt

/-- **Boundary data** (blueprint `def:presheaf-bdry`): the boundary data of dimension `n` in a
presheaf `X` form the one-point set if `n = 0`, and the set of parallel pairs of `m`-cells of `X` if
`n = m + 1`. -/
def Presheaf.Bdry (X : Presheaf E.cat) : Nat → Type
  | 0 => Unit
  | m + 1 => X.PairOf m

/-- **Source and target are parallel** (blueprint `lem:presheaf-src-tgt-parallel`): for every
`(m + 1)`-cell `x` of a presheaf, the source and the target of `x` are parallel. For `m = k + 1`
this is `lem:presheaf-face-face` applied four times: both `src(src x)` and `src(tgt x)` are the
restriction along `ι(σ_{k,k+2})`, and both `tgt(src x)` and `tgt(tgt x)` that along
`ι(τ_{k,k+2})`. -/
theorem Presheaf.parallel_src_tgt (X : Presheaf E.cat) :
    ∀ (m : Nat) (x : X.Cell (m + 1)), X.Parallel m (X.src x) (X.tgt x)
  | 0, _ => trivial
  | k + 1, x =>
    ⟨Eq.trans (X.restrictCell_restrictCell k Globe.Face.sigma Globe.Face.sigma x)
        (X.restrictCell_restrictCell k Globe.Face.tau Globe.Face.sigma x).symm,
      Eq.trans (X.restrictCell_restrictCell k Globe.Face.sigma Globe.Face.tau x)
        (X.restrictCell_restrictCell k Globe.Face.tau Globe.Face.tau x).symm⟩

/-- **The boundary of a cell** (blueprint `def:presheaf-bdry-of`): the boundary of an `n`-cell `x`
of a presheaf is the point if `n = 0`, and the parallel pair `(src x, tgt x)` if `n = m + 1`; the
pair is parallel by `lem:presheaf-src-tgt-parallel`. -/
def Presheaf.bdryOf (X : Presheaf E.cat) : (n : Nat) → X.Cell n → X.Bdry n
  | 0, _ => ()
  | m + 1, x => ⟨X.src x, X.tgt x, X.parallel_src_tgt m x⟩

/-- **The members of the boundary of a cell are its faces** (blueprint `lem:presheaf-bdry-face`
(1)): for an `(m + 1)`-cell `x` and a label `ε`, the `ε`-member of the boundary of `x` is the
`ε`-face of `x`. Both sides agree by definition for each label. -/
theorem Presheaf.bdryOf_face (X : Presheaf E.cat) {m : Nat} (x : X.Cell (m + 1))
    (e : Globe.Face) : (X.bdryOf (m + 1) x).face e = X.restrictCell e x := by
  cases e with
  | sigma => rfl
  | tau => rfl

/-- **Cells with the same boundary are parallel** (blueprint `lem:presheaf-parallel-bdry`, the "if"
direction): for `n`-cells `x, y` of a presheaf with equal boundaries, `x` and `y` are parallel. -/
theorem Presheaf.parallel_of_bdryOf_eq {X : Presheaf E.cat} :
    ∀ (n : Nat) (x y : X.Cell n), X.bdryOf n x = X.bdryOf n y → X.Parallel n x y
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨congrArg Presheaf.PairOf.src h, congrArg Presheaf.PairOf.tgt h⟩

/-- **Parallel cells have the same boundary** (blueprint `lem:presheaf-parallel-bdry`, the "only if"
direction): for parallel `n`-cells `x, y` of a presheaf, the boundaries of `x` and `y` are equal. -/
theorem Presheaf.bdryOf_eq_of_parallel {X : Presheaf E.cat} :
    ∀ (n : Nat) (x y : X.Cell n), X.Parallel n x y → X.bdryOf n x = X.bdryOf n y
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => Presheaf.PairOf.ext h.left h.right

/-- **Morphisms of presheaves commute with source** (blueprint `lem:presheaf-map-src-tgt`): for a
morphism of presheaves `g : X → Y` on `E` and an `(m + 1)`-cell `x` of `X`,
`g(src x) = src(g(x))`. This is the naturality of `g` at `ι(σ_{m,m+1})`. -/
theorem Presheaf.map_src {X Y : Presheaf E.cat} (g : PresheafHom X Y) {m : Nat}
    (x : X.Cell (m + 1)) : g.app _ (X.src x) = Y.src (g.app _ x) :=
  g.naturality _ x

/-- **Morphisms of presheaves commute with target** (blueprint `lem:presheaf-map-src-tgt`): for a
morphism of presheaves `g : X → Y` on `E` and an `(m + 1)`-cell `x` of `X`,
`g(tgt x) = tgt(g(x))`. This is the naturality of `g` at `ι(τ_{m,m+1})`. -/
theorem Presheaf.map_tgt {X Y : Presheaf E.cat} (g : PresheafHom X Y) {m : Nat}
    (x : X.Cell (m + 1)) : g.app _ (X.tgt x) = Y.tgt (g.app _ x) :=
  g.naturality _ x

/-- **Morphisms of presheaves preserve parallelism** (blueprint `lem:presheaf-map-parallel`): for a
morphism of presheaves `g : X → Y` on `E` and parallel `n`-cells `a, b` of `X`, the cells `g(a)` and
`g(b)` are parallel. -/
theorem Presheaf.map_parallel {X Y : Presheaf E.cat} (g : PresheafHom X Y) :
    ∀ (n : Nat) (a b : X.Cell n), X.Parallel n a b → Y.Parallel n (g.app _ a) (g.app _ b)
  | 0, _, _, _ => trivial
  | _ + 1, a, b, h =>
    ⟨Eq.trans (Presheaf.map_src g a).symm
        (Eq.trans (congrArg (g.app _) h.left) (Presheaf.map_src g b)),
      Eq.trans (Presheaf.map_tgt g a).symm
        (Eq.trans (congrArg (g.app _) h.right) (Presheaf.map_tgt g b))⟩

/-- **The image of a parallel pair** (blueprint `def:presheaf-bdry-map`): for a morphism of
presheaves `g : X → Y`, the image of a parallel pair `(a, b)` of `m`-cells of `X` is the parallel
pair `(g(a), g(b))` of `Y`, parallel by `lem:presheaf-map-parallel`. -/
def Presheaf.PairOf.map {X Y : Presheaf E.cat} (g : PresheafHom X Y) {m : Nat}
    (p : X.PairOf m) : Y.PairOf m :=
  ⟨g.app _ p.src, g.app _ p.tgt, Presheaf.map_parallel g m p.src p.tgt p.parallel⟩

/-- **Images of parallel pairs, member by member** (blueprint `lem:presheaf-bdry-face` (2)): for a
morphism of presheaves `g`, a parallel pair `p` and a label `ε`, `g(p)_ε = g(p_ε)`. Both sides agree
by definition for each label. -/
theorem Presheaf.PairOf.map_face {X Y : Presheaf E.cat} (g : PresheafHom X Y) {m : Nat}
    (p : X.PairOf m) (e : Globe.Face) : (Presheaf.PairOf.map g p).face e = g.app _ (p.face e) := by
  cases e with
  | sigma => rfl
  | tau => rfl

/-- **The image of a boundary datum** (blueprint `def:presheaf-bdry-map`): for a morphism of
presheaves `g : X → Y`, the image of the point is the point, and the image of a boundary datum of
dimension `m + 1` is the image of the parallel pair. -/
def Presheaf.Bdry.map {X Y : Presheaf E.cat} (g : PresheafHom X Y) :
    (n : Nat) → X.Bdry n → Y.Bdry n
  | 0, _ => ()
  | _ + 1, p => Presheaf.PairOf.map g p

/-- **Morphisms of presheaves carry boundaries to boundaries** (blueprint
`lem:presheaf-bdry-of-map`): for a morphism of presheaves `g : X → Y` on `E` and an `n`-cell `x` of
`X`, the image under `g` of the boundary of `x` is the boundary of `g(x)`. -/
theorem Presheaf.bdryOf_map {X Y : Presheaf E.cat} (g : PresheafHom X Y) :
    ∀ (n : Nat) (x : X.Cell n), Presheaf.Bdry.map g n (X.bdryOf n x) = Y.bdryOf n (g.app _ x)
  | 0, _ => rfl
  | _ + 1, x => Presheaf.PairOf.ext (Presheaf.map_src g x) (Presheaf.map_tgt g x)

/-- The identity of a presheaf carries every boundary datum to itself. The equation holds by
definition in each dimension and has no blueprint node of its own. -/
theorem Presheaf.Bdry.map_id (X : Presheaf E.cat) :
    ∀ (n : Nat) (β : X.Bdry n), Presheaf.Bdry.map (PresheafHom.id X) n β = β
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **Images of boundary data along a composite** (blueprint `lem:presheaf-bdry-map-comp`): for
morphisms of presheaves `f : X → Y` and `g : Y → Z` on `E` and a boundary datum `β` of `X`,
`(g ∘ f)(β) = g(f(β))`. The composite is `PresheafHom.comp`; a composite of morphisms of models is
the same morphism (`modelCat_comp`). Both cases hold by definition. -/
theorem Presheaf.Bdry.map_comp {X Y Z : Presheaf E.cat} (g : PresheafHom Y Z)
    (f : PresheafHom X Y) :
    ∀ (n : Nat) (β : X.Bdry n),
      Presheaf.Bdry.map (PresheafHom.comp g f) n β
        = Presheaf.Bdry.map g n (Presheaf.Bdry.map f n β)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- A cell whose boundary is the image of a boundary datum under a morphism of presheaves
`g : A → B` has its source and its target in the image of `g`. It has no blueprint node of its
own: the boundary of an `(m + 1)`-cell is the pair of its source and its target
(`def:presheaf-bdry-of`), and the image of a pair under `g` is the pair of the images
(`def:presheaf-bdry-map`). The cell is given with its dimension, through an equation
`(d, c) = (m + 1, c')` of pairs of a dimension and a cell, so that the lemma applies to the
attached cells of cell data of any dimension `d`. -/
theorem Presheaf.exists_src_tgt_of_bdryOf_eq {A B : Presheaf E.cat} (g : PresheafHom A B) :
    ∀ (d : Nat) (c : B.Cell d) (β : A.Bdry d), B.bdryOf d c = Presheaf.Bdry.map g d β →
      ∀ (m : Nat) (c' : B.Cell (m + 1)), (⟨d, c⟩ : Σ k : Nat, B.Cell k) = ⟨m + 1, c'⟩ →
        (∃ s : A.Cell m, g.app _ s = B.src c') ∧ (∃ t : A.Cell m, g.app _ t = B.tgt c') := by
  intro d c β h m c' hcc
  cases hcc
  exact ⟨⟨(show A.PairOf m from β).src, (congrArg Presheaf.PairOf.src h).symm⟩,
    ⟨(show A.PairOf m from β).tgt, (congrArg Presheaf.PairOf.tgt h).symm⟩⟩

end HomotopyHypothesis.CategoryTheory

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Equal packaged cells generate equal cells of a presheaf. This lemma decodes an encoding and has
no blueprint node of its own. For a presheaf `Y` on `D`, if the triples `(n, x, φ)` and `(n', x',
φ')` of a dimension, an object and a cell there are equal, then for every `w ∈ Y(x)` the cells `φ^*
w` and `φ'^* w'` of `Y` are equal together with their dimensions, where `w' ∈ Y(x')` is `w` moved
along the equation `x = x'` read off the triples. -/
theorem gen_elt_of_triple {D : GlobularExtension} {Y : Presheaf D.cat} {n n' : Nat}
    {x x' : D.cat.Obj} {φ : D.Cell n x} {φ' : D.Cell n' x'}
    (h : (⟨n, x, φ⟩ : Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y) = ⟨n', x', φ'⟩) (w : Y.obj x) :
    (⟨n, Y.restrict φ w⟩ : Σ k : Nat, Y.Cell k)
      = ⟨n', Y.restrict φ' (Y.restrict (eqToHom (congrArg (fun s => s.2.1) h).symm) w)⟩ := by
  cases h
  exact congrArg (fun t => (⟨n, Y.restrict φ t⟩ : Σ k : Nat, Y.Cell k))
    (Eq.trans (congrArg (fun f => Y.restrict f w) (eqToHom_of_refl _)) (Y.restrict_id _ w)).symm

end HomotopyHypothesis.Globular
