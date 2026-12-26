import HomotopyHypothesis.Globular.Extension

/-!
# Cells, parallel pairs and fillers

This file formalizes most of the blueprint section "Cells, parallel pairs and fillers"
(`sec:cells`): the `n`-cells of a globular extension at an object and their faces (`def:cell`,
`def:cell-face`), parallel pairs and fillers (`def:parallel-pair`, `def:filler`), extensions with
fillers and objects receiving a globe (`def:has-fillers`, `def:receives-globe`), and the images of
cells, parallel pairs, fillers and cocones under a morphism of globular extensions (`def:image-cell`
to `lem:image-cocone`). Globular sum structures, images of composite cells and tabularity along
morphisms are formalized in other files of this folder.

An `n`-cell at `Z` is a morphism `ι(D_n) → Z`. A morphism `F : E → E'` sends it to a morphism
`F(ι(D_n)) → F(Z)`, and the image cell `F(y)` (`GlobularFunctor.cell`) is this morphism composed
with the transport morphism `ι'(D_n) → F(ι(D_n))` of the equation `ι'(D_n) = F(ι(D_n))`, as in
blueprint `rem:image-cell-encoding`. The fields of a parallel pair are named `src` and `tgt`, and a
filler of a pair `p` has source `p.src` and target `p.tgt` (blueprint `rem:pair-orientation`).

The proofs are those of the blueprint. The image of a cell commutes with precomposition by every
morphism of the globes (`GlobularFunctor.cell_comp_incl`, blueprint `lem:image-cell-globe` (1)), and
restriction to a face is the special case `GlobularFunctor.cell_restrict`. The preservation of
colimits of table diagrams is restated for the target's own diagrams in
`GlobularFunctor.mapCocone_isColimit` (blueprint `lem:image-cocone`, `rem:image-cocone`), so that
later proofs never rewrite along the equation `F ∘ ι = ι'`.

Some lemmas have no blueprint node. `GlobularExtension.map_comp_face` is the relation
`ι(a) ∘ ι(ε_{n,m}) = ι(ε_{n,k})` of blueprint `lem:globe-comp-face` read through `ι`.
`GlobularFunctor.map_incl` is the equation `F(ι(g)) ∘ t_n = t_m ∘ ι'(g)` used in the proof of
`lem:image-cell-globe`. The lemmas `cell_triple_congr` and `cell_triple_eqToHom` compare cells
packaged as triples `(n, y, c)` of a dimension, an object and a cell there (blueprint
`def:packaged-cell`, `rem:packaged-cells`). The remaining ones are unfolding equations.

## Background

Recall from `Globular/Extension.lean` that a globular extension `E` (blueprint
`def:globular-extension`) has a small category `E.cat` and a functor `E.incl`, written `ι`, from the
globes to it, and that a morphism of globular extensions `F : E → E'` (`GlobularFunctor`, blueprint
`def:globular-functor`) has an underlying functor `F.functor` with `F ∘ ι = ι'` (`F.globes`);
`F.obj_incl n` is the equation `F(ι(D_n)) = ι'(D_n)`. For an equation `e` of objects, `eqToHom e` is
its transport morphism (blueprint `rem:transport`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The `n`-cells of a globular extension `E` at an object `Z` (blueprint `def:cell`): the morphisms
`ι(D_n) → Z` of `E`. The cells of all dimensions at `Z`, written `Cell_E(Z)` in the blueprint, are
the pairs in `Σ n, E.Cell n Z`. -/
abbrev GlobularExtension.Cell (E : GlobularExtension) (n : Nat) (Z : E.cat.Obj) : Type :=
  E.cat.Hom (E.incl.obj n) Z

/-- The image `ι(ε_{m,m+1}) : ι(D_m) → ι(D_{m+1})` of the face of the globes labelled `ε ∈ {σ, τ}`
(blueprint `def:cell-face`). -/
def GlobularExtension.globeFace (E : GlobularExtension) (m : Nat) (e : Globe.Face) :
    E.cat.Hom (E.incl.obj m) (E.incl.obj (m + 1)) :=
  E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) e)

/-- The relations of the globes read through `ι`: for natural numbers `n < m` and `n < k`, a label
`ε ∈ {σ, τ}` and a morphism `a : D_m → D_k` of the globes, `ι(a) ∘ ι(ε_{n,m}) = ι(ε_{n,k})`. This is
blueprint `lem:globe-comp-face` composed with `ι`; it has no node of its own. Its case of faces one
dimension apart is blueprint `lem:ext-face-face` (`GlobularExtension.globeFace_comp_globeFace`, in
`Globular/PresheafCell.lean`). -/
theorem GlobularExtension.map_comp_face (E : GlobularExtension) (n m k : Nat)
    (a : Globe.Hom m k) (h : n < m) (h' : n < k) (e : Globe.Face) :
    E.cat.comp (E.incl.map a) (E.incl.map (Globe.face n m h e))
      = E.incl.map (Globe.face n k h' e) :=
  Eq.trans (E.incl.map_comp a (Globe.face n m h e)).symm
    (congrArg (fun g => E.incl.map g) (Globe.comp_face n m k a h h' e))

/-- The `ε`-face `f ∘ ι(ε_{m,m+1})` of an `(m+1)`-cell `f` (blueprint `def:cell-face`). -/
def GlobularExtension.restrict (E : GlobularExtension) {m : Nat} {Z : E.cat.Obj}
    (f : E.Cell (m + 1) Z) (e : Globe.Face) : E.Cell m Z :=
  E.cat.comp f (E.globeFace m e)

/-- The source `src(f) = f ∘ ι(σ_{m,m+1})` of an `(m+1)`-cell `f` (blueprint `def:cell`). It is the
`σ`-face `E.restrict f σ` of blueprint `def:cell-face` by definition. -/
def GlobularExtension.src (E : GlobularExtension) {m : Nat} {Z : E.cat.Obj}
    (f : E.Cell (m + 1) Z) : E.Cell m Z :=
  E.cat.comp f (E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma))

/-- The target `tgt(f) = f ∘ ι(τ_{m,m+1})` of an `(m+1)`-cell `f` (blueprint `def:cell`). It is the
`τ`-face `E.restrict f τ` of blueprint `def:cell-face` by definition. -/
def GlobularExtension.tgt (E : GlobularExtension) {m : Nat} {Z : E.cat.Obj}
    (f : E.Cell (m + 1) Z) : E.Cell m Z :=
  E.cat.comp f (E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau))

/-- Parallel cells (blueprint `def:parallel-pair`): any two `0`-cells at `Z` are parallel, and two
`(m+1)`-cells at `Z` are parallel when they have the same source and the same target. -/
def Parallel (E : GlobularExtension) : (n : Nat) → {Z : E.cat.Obj} →
    E.Cell n Z → E.Cell n Z → Prop
  | 0, _, _, _ => True
  | _ + 1, _, f, g => E.src f = E.src g ∧ E.tgt f = E.tgt g

/-- Two `(m+1)`-cells are parallel exactly when they have the same source and the same target
(unfolding equation of `Parallel`; no blueprint node). -/
theorem parallel_succ (E : GlobularExtension) {m : Nat} {Z : E.cat.Obj}
    (f g : E.Cell (m + 1) Z) :
    Parallel E (m + 1) f g = (E.src f = E.src g ∧ E.tgt f = E.tgt g) := rfl

/-- A parallel pair of `E` (blueprint `def:parallel-pair`): a dimension `n`, an object `Z`, and two
parallel `n`-cells at `Z`, the source `src` and the target `tgt` of the pair. -/
structure ParallelPair (E : GlobularExtension) where
  dim : Nat
  obj : E.cat.Obj
  src : E.Cell dim obj
  tgt : E.Cell dim obj
  parallel : Parallel E dim src tgt

/-- The `(n+1)`-cell `h` fills the parallel pair `p = (u, v)` of dimension `n` (blueprint
`def:filler`): `src(h) = u` and `tgt(h) = v`. -/
def IsFiller (E : GlobularExtension) (p : ParallelPair E)
    (h : E.Cell (p.dim + 1) p.obj) : Prop :=
  E.src h = p.src ∧ E.tgt h = p.tgt

/-- A filler of a parallel pair `p` (blueprint `def:filler`): an `(n+1)`-cell at the object of `p`
together with the proof that it fills `p` (blueprint `rem:pair-orientation`). -/
structure Filler (E : GlobularExtension) (p : ParallelPair E) where
  cell : E.Cell (p.dim + 1) p.obj
  is_filler : IsFiller E p cell

/-- The globular extension `W` has fillers (blueprint `def:has-fillers`): every parallel pair of `W`
has a filler. Only the existence of fillers is asserted, not a choice of them. -/
def HasFillers (W : GlobularExtension) : Prop := ∀ p : ParallelPair W, Nonempty (Filler W p)

/-- Unfolding equation of `HasFillers` (no blueprint node). -/
theorem hasFillers_def (W : GlobularExtension) :
    HasFillers W ↔ ∀ p : ParallelPair W, Nonempty (Filler W p) := Iff.rfl

/-- The image `F(y)` of an `n`-cell `y` at `Z` under a morphism `F : E → E'` of globular extensions
(blueprint `def:image-cell`): the morphism `F(y) : F(ι(D_n)) → F(Z)` composed with the transport
morphism `ι'(D_n) → F(ι(D_n))` of the equation `ι'(D_n) = F(ι(D_n))` (blueprint
`rem:image-cell-encoding`). -/
def GlobularFunctor.cell {E E' : GlobularExtension} (F : GlobularFunctor E E') {n : Nat}
    {Z : E.cat.Obj} (f : E.Cell n Z) : E'.Cell n (F.obj Z) :=
  E'.cat.comp (F.functor.map f) (eqToHom (F.obj_incl n).symm)

/-- For a morphism `F : E → E'` of globular extensions and a morphism `g : D_n → D_m` of the globes,
`F(ι(g)) ∘ t_n = t_m ∘ ι'(g)`, where `t_k : ι'(D_k) → F(ι(D_k))` is the transport morphism of the
equation `ι'(D_k) = F(ι(D_k))`. This is the equation of functors `F ∘ ι = ι'` read at `g`, the
second step of the proof of blueprint `lem:image-cell-globe`; it has no node of its own. -/
theorem GlobularFunctor.map_incl {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {n m : Nat} (g : Globe.Hom n m) :
    E'.cat.comp (F.functor.map (E.incl.map g)) (eqToHom (F.obj_incl n).symm)
      = E'.cat.comp (eqToHom (F.obj_incl m).symm) (E'.incl.map g) :=
  comp_eqToHom_symm_of_square (F.obj_incl n) (F.obj_incl m) _ _
    (Functor.map_eq_of_eq F.globes g)

/-- Images of cells commute with globe maps (blueprint `lem:image-cell-globe` (1)): for a morphism
`F : E → E'` of globular extensions, an `m`-cell `y` of `E` at `Z` and a morphism `g : D_n → D_m` of
the globes, `F(y ∘ ι(g)) = F(y) ∘ ι'(g)`. -/
theorem GlobularFunctor.cell_comp_incl {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {n m : Nat} {Z : E.cat.Obj} (y : E.Cell m Z) (g : Globe.Hom n m) :
    F.cell (E.cat.comp y (E.incl.map g)) = E'.cat.comp (F.cell y) (E'.incl.map g) := by
  show E'.cat.comp (F.functor.map (E.cat.comp y (E.incl.map g))) (eqToHom (F.obj_incl n).symm)
    = E'.cat.comp (E'.cat.comp (F.functor.map y) (eqToHom (F.obj_incl m).symm)) (E'.incl.map g)
  rw [F.functor.map_comp y (E.incl.map g)]
  rw [E'.cat.assoc (F.functor.map y) (F.functor.map (E.incl.map g))]
  rw [F.map_incl g]
  exact (E'.cat.assoc _ _ _).symm

/-- Images of faces (blueprint `lem:image-cell-globe` (2)): for a morphism `F : E → E'` of globular
extensions, an `(m+1)`-cell `f` of `E` at `Z` and a label `ε ∈ {σ, τ}`, the image of the `ε`-face of
`f` is the `ε`-face of `F(f)`. It is part (1) for `g = ε_{m,m+1}`. -/
theorem GlobularFunctor.cell_restrict {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {m : Nat} {Z : E.cat.Obj} (f : E.Cell (m + 1) Z) (e : Globe.Face) :
    F.cell (E.restrict f e) = E'.restrict (F.cell f) e :=
  F.cell_comp_incl f (Globe.face m (m + 1) (Nat.lt_succ_self m) e)

/-- Images of sources (blueprint `cor:image-src-tgt`): for a morphism `F : E → E'` of globular
extensions and an `(m+1)`-cell `f` of `E` at `Z`, `F(src(f)) = src(F(f))`. It is blueprint
`lem:image-cell-globe` (2) with `ε = σ`. -/
theorem GlobularFunctor.cell_src {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {m : Nat} {Z : E.cat.Obj} (f : E.Cell (m + 1) Z) :
    F.cell (E.src f) = E'.src (F.cell f) := F.cell_restrict f Globe.Face.sigma

/-- Images of targets (blueprint `cor:image-src-tgt`): for a morphism `F : E → E'` of globular
extensions and an `(m+1)`-cell `f` of `E` at `Z`, `F(tgt(f)) = tgt(F(f))`. It is blueprint
`lem:image-cell-globe` (2) with `ε = τ`. -/
theorem GlobularFunctor.cell_tgt {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {m : Nat} {Z : E.cat.Obj} (f : E.Cell (m + 1) Z) :
    F.cell (E.tgt f) = E'.tgt (F.cell f) := F.cell_restrict f Globe.Face.tau

/-- Images of parallel cells are parallel (blueprint `lem:image-pair`): for a morphism `F : E → E'`
of globular extensions and parallel `n`-cells `u` and `v` of `E` at `Z`, the image cells `F(u)` and
`F(v)` are parallel. -/
theorem GlobularFunctor.parallel {E E' : GlobularExtension} (F : GlobularFunctor E E') :
    ∀ (n : Nat) {Z : E.cat.Obj} (f g : E.Cell n Z),
    Parallel E n f g → Parallel E' n (F.cell f) (F.cell g)
  | 0, _, _, _, _ => trivial
  | m + 1, Z, f, g, h =>
    ⟨Eq.trans (F.cell_src f).symm
        (Eq.trans (congrArg (fun t => F.cell (n := m) (Z := Z) t) h.left) (F.cell_src g)),
      Eq.trans (F.cell_tgt f).symm
        (Eq.trans (congrArg (fun t => F.cell (n := m) (Z := Z) t) h.right) (F.cell_tgt g))⟩

/-- The image `F(p) = (F(u), F(v))` of a parallel pair `p = (u, v)` of dimension `n` at `Z` under a
morphism `F : E → E'` of globular extensions (blueprint `def:image-pair`), a parallel pair of `E'`
of dimension `n` at `F(Z)`. -/
def ParallelPair.map {E E' : GlobularExtension} (F : GlobularFunctor E E')
    (p : ParallelPair E) : ParallelPair E' where
  dim := p.dim
  obj := F.obj p.obj
  src := F.cell p.src
  tgt := F.cell p.tgt
  parallel := F.parallel p.dim p.src p.tgt p.parallel

/-- Images of fillers are fillers (blueprint `lem:image-filler`): for a morphism `F : E → E'` of
globular extensions, a parallel pair `p` of `E` and an `(n+1)`-cell `h` that fills `p`, the image
cell `F(h)` fills the image pair `F(p)`. -/
theorem IsFiller.map {E E' : GlobularExtension} (F : GlobularFunctor E E') {p : ParallelPair E}
    {h : E.Cell (p.dim + 1) p.obj} (hh : IsFiller E p h) :
    IsFiller E' (ParallelPair.map F p) (F.cell h) :=
  ⟨Eq.trans (F.cell_src h).symm (congrArg F.cell hh.left),
    Eq.trans (F.cell_tgt h).symm (congrArg F.cell hh.right)⟩

/-- The image of a filler (blueprint `def:image-filler`): for a morphism `F : E → E'` of globular
extensions, a parallel pair `p` of `E` and a filler `h` of `p`, the filler of the image pair `F(p)`
whose cell is the image cell `F(h)`. -/
def Filler.map {E E' : GlobularExtension} (F : GlobularFunctor E E') {p : ParallelPair E}
    (h : Filler E p) : Filler E' (ParallelPair.map F p) where
  cell := F.cell h.cell
  is_filler := IsFiller.map F h.is_filler

/-- Images of cells under the identity (blueprint `lem:image-cell-composite` (1)): for a globular
extension `E` and an `n`-cell `y` of `E` at `Z`, the image of `y` under the identity morphism of `E`
is `y`. The transport morphism of the equation `ι(D_n) = ι(D_n)` is the identity, so the image cell
is `y ∘ id = y`. -/
theorem GlobularFunctor.id_cell (E : GlobularExtension) {n : Nat} {Z : E.cat.Obj}
    (f : E.Cell n Z) : (GlobularFunctor.id E).cell f = f := E.cat.comp_id f

/-- Images of cells under a composite (blueprint `lem:image-cell-composite` (2)): for morphisms of
globular extensions `G : A → B` and `G' : B → C` and an `n`-cell `y` of `A` at `Z`, the image of `y`
under `G' ∘ G` is `G'(G(y))`. As in the blueprint proof, `G'` carries the transport morphism of `G`
to a transport morphism, and transport morphisms compose to transport morphisms. -/
theorem GlobularFunctor.comp_cell {A B C : GlobularExtension} (G' : GlobularFunctor B C)
    (G : GlobularFunctor A B) {n : Nat} {Z : A.cat.Obj} (f : A.Cell n Z) :
    (GlobularFunctor.comp G' G).cell f = G'.cell (G.cell f) := by
  refine Eq.trans ?_ (congrArg (fun t => C.cat.comp t (eqToHom (G'.obj_incl n).symm))
    (G'.functor.map_comp (G.functor.map f) (eqToHom (G.obj_incl n).symm))).symm
  refine Eq.trans ?_ (C.cat.assoc (G'.functor.map (G.functor.map f))
    (G'.functor.map (eqToHom (G.obj_incl n).symm)) (eqToHom (G'.obj_incl n).symm)).symm
  refine congrArg (fun t => C.cat.comp (G'.functor.map (G.functor.map f)) t) ?_
  refine Eq.trans ?_ (congrArg (fun t => C.cat.comp t (eqToHom (G'.obj_incl n).symm))
    (G'.functor.map_eqToHom (G.obj_incl n).symm)).symm
  exact (eqToHom_trans (G'.obj_incl n).symm
    (congrArg G'.functor.obj (G.obj_incl n).symm)).symm

/-- Images of a cell under equal morphisms, packaged as triples (blueprint `rem:packaged-cells`; no
node of its own): for morphisms `G = G'` from `E` to `E'` and an `n`-cell `c` of `E` at `x`, the
triples `(n, G(x), G(c))` and `(n, G'(x), G'(c))` are equal. -/
theorem cell_triple_congr {E E' : GlobularExtension} {G G' : GlobularFunctor E E'} (h : G = G')
    {n : Nat} {x : E.cat.Obj} (c : E.Cell n x) :
    (⟨n, G.obj x, G.cell c⟩ : Σ n : Nat, Σ y : E'.cat.Obj, E'.Cell n y)
      = ⟨n, G'.obj x, G'.cell c⟩ := by
  cases h
  rfl

/-- A cell moved along two equations of its object, packaged as triples (blueprint
`rem:packaged-cells`; no node of its own): for an `n`-cell `c` at `y` and equations `e₁ : y = x₁`
and `e₂ : y = x₂`, the triples `(n, x₁, t₁ ∘ c)` and `(n, x₂, t₂ ∘ c)` are equal, where `tᵢ` is the
transport morphism of `eᵢ`. -/
theorem cell_triple_eqToHom {E : GlobularExtension} {n : Nat} {y x₁ x₂ : E.cat.Obj}
    (e₁ : y = x₁) (e₂ : y = x₂) (c : E.Cell n y) :
    (⟨n, x₁, E.cat.comp (eqToHom e₁) c⟩ : Σ n : Nat, Σ x : E.cat.Obj, E.Cell n x)
      = ⟨n, x₂, E.cat.comp (eqToHom e₂) c⟩ := by
  cases e₁
  cases e₂
  rfl

/-- The object `e` of `E` receives a globe (blueprint `def:receives-globe`): there are a natural
number `n` and an `n`-cell at `e`, that is, a morphism `ι(D_n) → e`. -/
def ReceivesGlobe (E : GlobularExtension) (e : E.cat.Obj) : Prop :=
  ∃ n : Nat, Nonempty (E.Cell n e)

/-- Unfolding equation of `ReceivesGlobe` (no blueprint node). -/
theorem receivesGlobe_def (E : GlobularExtension) (e : E.cat.Obj) :
    ReceivesGlobe E e ↔ ∃ n : Nat, Nonempty (E.cat.Hom (E.incl.obj n) e) := Iff.rfl

/-- The object of a parallel pair receives a globe (blueprint `lem:receives-globe-image` (1)): the
source of the pair is a cell there. -/
theorem ParallelPair.receivesGlobe_obj {E : GlobularExtension} (p : ParallelPair E) :
    ReceivesGlobe E p.obj := ⟨p.dim, ⟨p.src⟩⟩

/-- Images of objects receiving a globe (blueprint `lem:receives-globe-image` (2)): for a morphism
`F : E → E'` of globular extensions and an object `e` of `E` that receives a globe, `F(e)` receives
a globe, since the image of an `n`-cell at `e` is an `n`-cell at `F(e)`. The converse holds when `F`
adjoins fillers or is relative cellular (blueprint `thm:receives-globe`). -/
theorem GlobularFunctor.receivesGlobe_obj {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {e : E.cat.Obj} (h : ReceivesGlobe E e) : ReceivesGlobe E' (F.obj e) :=
  Exists.elim h (fun n hn => Nonempty.elim hn (fun f => ⟨n, ⟨F.cell f⟩⟩))

/-- The image `F_* c` of a cocone `c` under `ι ∘ T` with vertex `Z` (blueprint `def:image-cocone`):
the cocone under the target's own diagram `ι' ∘ T`, with vertex `F(Z)`, whose leg at a vertex `X` is
the image cell `F(c_X)`. -/
def GlobularFunctor.mapCocone {E E' : GlobularExtension} (F : GlobularFunctor E E') {T : Table}
    (c : Cocone (Functor.comp E.incl T.functor)) : Cocone (Functor.comp E'.incl T.functor) where
  pt := F.obj c.pt
  leg X := F.cell (c.leg X)
  leg_comp {_ Y} p :=
    Eq.trans (F.cell_comp_incl (c.leg Y) (T.mapPath p)).symm (congrArg F.cell (c.leg_comp p))

/-- The leg of the image cocone `F_* c` (blueprint `def:image-cocone`) at a vertex `X` is the image
cell `F(c_X)` (unfolding equation; no blueprint node). -/
theorem GlobularFunctor.mapCocone_leg {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {T : Table} (c : Cocone (Functor.comp E.incl T.functor)) (X : Zigzag.Vert T.width) :
    (F.mapCocone c).leg X = F.cell (c.leg X) := rfl

/-- Morphisms preserve colimits of table diagrams (blueprint `lem:image-cocone`): for a morphism
`F : E → E'` of globular extensions, a table `T` and a colimit cocone `c` under `ι ∘ T`, the image
cocone `F_* c` is a colimit cocone under `ι' ∘ T`. This is condition (2) of blueprint
`def:globular-functor` restated for the target's own diagram (blueprint `rem:image-cocone`). -/
theorem GlobularFunctor.mapCocone_isColimit {E E' : GlobularExtension}
    (F : GlobularFunctor E E') {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) : IsColimit (F.mapCocone c) := by
  intro d
  -- Step 1 of the blueprint proof: the legs `d_X ∘ t_X⁻¹` form a cocone `d'` under `F ∘ ι ∘ T`,
  -- by the equation `F ∘ ι = ι'` read at the morphisms `T(p)` (`hsq`).
  have hsq : ∀ {X Y : Zigzag.Vert T.width} (p : (Zigzag.category T.width).Hom X Y),
      E'.cat.comp (eqToHom (F.obj_incl (T.label Y))) (F.functor.map (E.incl.map (T.mapPath p)))
        = E'.cat.comp (E'.incl.map (T.mapPath p)) (eqToHom (F.obj_incl (T.label X))) :=
    fun p => Functor.map_eq_of_eq F.globes (T.mapPath p)
  let d' : Cocone (Functor.comp F.functor (Functor.comp E.incl T.functor)) :=
    { pt := d.pt
      leg := fun X => E'.cat.comp (d.leg X) (eqToHom (F.obj_incl (T.label X)))
      leg_comp := fun {X Y} p => by
        refine Eq.trans (E'.cat.assoc _ _ _) ?_
        refine Eq.trans (congrArg (fun t => E'.cat.comp (d.leg Y) t) (hsq p)) ?_
        refine Eq.trans (E'.cat.assoc _ _ _).symm ?_
        exact congrArg (fun t => E'.cat.comp t (eqToHom (F.obj_incl (T.label X))))
          (d.leg_comp p) }
  -- Step 2: the image of `c` under the functor `F` is a colimit, which gives `m : F(Z) → W`.
  -- Step 3: `m` is compatible with the legs `F(c_X) ∘ t_X`, and it is the only such morphism.
  refine Exists.elim (F.preserves T c hc d') (fun m hm => ⟨m, ?_, ?_⟩)
  · intro X
    show E'.cat.comp m (E'.cat.comp (F.functor.map (c.leg X))
      (eqToHom (F.obj_incl (T.label X)).symm)) = d.leg X
    refine Eq.trans (E'.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => E'.cat.comp t (eqToHom (F.obj_incl (T.label X)).symm))
      (hm.left X)) ?_
    refine Eq.trans (E'.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => E'.cat.comp (d.leg X) t)
      (eqToHom_comp_symm (F.obj_incl (T.label X)))) ?_
    exact E'.cat.comp_id (d.leg X)
  · intro m' hm'
    refine hm.right m' (fun X => ?_)
    show E'.cat.comp m' (F.functor.map (c.leg X))
      = E'.cat.comp (d.leg X) (eqToHom (F.obj_incl (T.label X)))
    refine Eq.trans (E'.cat.comp_id _).symm ?_
    refine Eq.trans (congrArg (fun t => E'.cat.comp (E'.cat.comp m' (F.functor.map (c.leg X))) t)
      (eqToHom_symm_comp (F.obj_incl (T.label X)))).symm ?_
    refine Eq.trans (E'.cat.assoc _ _ _).symm ?_
    refine congrArg (fun t => E'.cat.comp t (eqToHom (F.obj_incl (T.label X)))) ?_
    refine Eq.trans (E'.cat.assoc _ _ _) ?_
    exact hm' X

end HomotopyHypothesis.Globular
