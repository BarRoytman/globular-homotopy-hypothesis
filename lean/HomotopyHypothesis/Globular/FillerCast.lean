import HomotopyHypothesis.Globular.CellTriple
import HomotopyHypothesis.Globular.Whisker

/-!
# Moving fillers along two-cells, composites and equations

This file formalizes the fillers moved back along a two-cell (blueprint `def:filler-back-along`),
the fillers of images under a composite (blueprint `def:filler-composite-image`) and the fillers
carried along equations (blueprint `def:filler-along-equations`), of the blueprint section
"Two-cells" (`sec:twocells`). As blueprint `rem:filler-moves` says, on paper the last two give back
the filler they are applied to; in the formalization the pairs involved are equal only through
equations, and the cells of the fillers are compared as packaged cells (`Filler.cast_cellT`,
`Filler.castPair_cellT`). A filler is determined by its cell (`Filler.ext`). The lemmas
`Filler.ext`, `Filler.cast_cellT` and `Filler.castPair_cellT` have no blueprint node of their own.

For morphisms `P, Q : A → D`, a two-cell `β : P ⇒ Q` and a parallel pair `p` of `A` at the object
`S`, a filler `φ` of the image pair `Q(p)` moves back to the filler `β_S⁻¹ ∘ φ` of `P(p)`
(`Filler.backAlong`): the source and the target of `φ` are the `Q`-images of the cells of `p`, which
`β_S⁻¹` carries to their `P`-images. A filler of the image of `p` under a composite `A ∘ B` is, with
the same cell, a filler of the iterated image `A(B(p))`, and conversely (`Filler.ofComp`,
`Filler.toComp`), since the image cell under a composite is the image of the image cell (blueprint
`lem:image-cell-composite`).

## Background

Recall from `Globular/Cell.lean` that a filler `φ` of a parallel pair `p` (`Filler E p`, blueprint
`def:filler`) is a `(p.dim + 1)`-cell `φ.cell` at the object `p.obj` of `p` whose source is `p.src`
and whose target is `p.tgt` (`φ.is_filler`), and that `ParallelPair.map F p` is the image pair
`F(p)` of `p` under a morphism `F`, with object `F(p.obj)` and the image cells of `p.src` and
`p.tgt` (blueprint `def:image-pair`). A two-cell `β : P ⇒ Q` (`TwoCell`, blueprint `def:two-cell`,
in `Globular/TwoCell.lean`) has components `β_S`, with inverses `(β.iso.app S).inv`, such that
`β_S ∘ P(y) = Q(y)` for every cell `y` at `S`. The packaged cell `D.cellT c` of a cell `c`
(blueprint `def:packaged-cell`) is that of `Globular/CellTriple.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Fillers with the same cell are equal: for a parallel pair `p` of a globular extension `E` and
fillers `φ, ψ` of `p` with the same cell, `φ = ψ`, since the filler condition is a proposition (no
blueprint node). -/
theorem Filler.ext {E : GlobularExtension} {p : ParallelPair E} {φ ψ : Filler E p}
    (h : φ.cell = ψ.cell) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- A filler moved back along a two-cell (blueprint `def:filler-back-along`): for morphisms
`P, Q : A → D` of globular extensions, a two-cell `β : P ⇒ Q`, a parallel pair `p = (u, v)` of `A`
at the object `S` and a filler `φ` of the image pair `Q(p)`, the filler `β_S⁻¹ ∘ φ` of the image
pair `P(p)`. Its source and target are `β_S⁻¹ ∘ Q(u) = P(u)` and `β_S⁻¹ ∘ Q(v) = P(v)`, by the
condition of `β` at the cells of `p` (blueprint `lem:iso-cancel`). -/
def Filler.backAlong {A D : GlobularExtension} {P Q : GlobularFunctor A D} (β : TwoCell P Q)
    {p : ParallelPair A} (φ : Filler D (ParallelPair.map Q p)) :
    Filler D (ParallelPair.map P p) where
  cell := D.cat.comp (β.iso.app p.obj).inv φ.cell
  is_filler := by
    have hsrc : D.cat.comp (β.iso.app p.obj).inv (Q.cell p.src) = P.cell p.src :=
      ((β.iso.app p.obj).eq_inv_comp (P.cell p.src) (Q.cell p.src) (β.cell p.src)).symm
    have htgt : D.cat.comp (β.iso.app p.obj).inv (Q.cell p.tgt) = P.cell p.tgt :=
      ((β.iso.app p.obj).eq_inv_comp (P.cell p.tgt) (Q.cell p.tgt) (β.cell p.tgt)).symm
    refine ⟨Eq.trans (D.cat.assoc _ _ _) (Eq.trans (congrArg (fun t => D.cat.comp _ t)
      φ.is_filler.left) hsrc), Eq.trans (D.cat.assoc _ _ _) (Eq.trans (congrArg
      (fun t => D.cat.comp _ t) φ.is_filler.right) htgt)⟩

/-- A filler of the image under a composite is a filler of the iterated image (blueprint
`def:filler-composite-image`): for morphisms `B : X → Y` and `A : Y → Z` of globular extensions, a
parallel pair `p` of `X` and a filler `φ` of the image pair of `p` under `A ∘ B`, the filler of the
image pair `A(B(p))` with the same cell; the two image pairs have the same cells (blueprint
`lem:image-cell-composite`). -/
def Filler.ofComp {X Y Z : GlobularExtension} {A : GlobularFunctor Y Z} {B : GlobularFunctor X Y}
    {p : ParallelPair X} (φ : Filler Z (ParallelPair.map (GlobularFunctor.comp A B) p)) :
    Filler Z (ParallelPair.map A (ParallelPair.map B p)) where
  cell := φ.cell
  is_filler := ⟨Eq.trans φ.is_filler.left (GlobularFunctor.comp_cell A B p.src),
    Eq.trans φ.is_filler.right (GlobularFunctor.comp_cell A B p.tgt)⟩

/-- A filler of the iterated image is a filler of the image under the composite (blueprint
`def:filler-composite-image`): for morphisms `B : X → Y` and `A : Y → Z` of globular extensions, a
parallel pair `p` of `X` and a filler `φ` of the image pair `A(B(p))`, the filler of the image pair
of `p` under `A ∘ B` with the same cell (blueprint `lem:image-cell-composite`). -/
def Filler.toComp {X Y Z : GlobularExtension} {A : GlobularFunctor Y Z} {B : GlobularFunctor X Y}
    {p : ParallelPair X} (φ : Filler Z (ParallelPair.map A (ParallelPair.map B p))) :
    Filler Z (ParallelPair.map (GlobularFunctor.comp A B) p) where
  cell := φ.cell
  is_filler := ⟨Eq.trans φ.is_filler.left (GlobularFunctor.comp_cell A B p.src).symm,
    Eq.trans φ.is_filler.right (GlobularFunctor.comp_cell A B p.tgt).symm⟩

/-- A filler carried along an equation of morphisms (blueprint `def:filler-along-equations`): for
morphisms `G, G' : A → D` of globular extensions with `G = G'`, a parallel pair `p` of `A` and a
filler `φ` of the image pair `G(p)`, the filler `φ` of the image pair `G'(p)`. -/
def Filler.cast {A D : GlobularExtension} {G G' : GlobularFunctor A D} (h : G = G')
    {p : ParallelPair A} (φ : Filler D (ParallelPair.map G p)) : Filler D (ParallelPair.map G' p) :=
  h ▸ φ

/-- A filler carried along an equation of morphisms keeps its packaged cell (blueprint
`rem:filler-moves`; no node of its own): for morphisms `G, G' : A → D` of globular extensions with
`G = G'`, a parallel pair `p` of `A` and a filler `φ` of the image pair `G(p)`, the packaged cell of
the carried filler is that of `φ`. -/
theorem Filler.cast_cellT {A D : GlobularExtension} {G G' : GlobularFunctor A D} (h : G = G')
    {p : ParallelPair A} (φ : Filler D (ParallelPair.map G p)) :
    D.cellT (Filler.cast h φ).cell = D.cellT φ.cell := by
  subst h
  rfl

/-- A filler carried along an equation of parallel pairs (blueprint `def:filler-along-equations`):
for a morphism `G : A → D` of globular extensions, parallel pairs `p, p'` of `A` with `p = p'` and a
filler `φ` of the image pair `G(p)`, the filler `φ` of the image pair `G(p')`. -/
def Filler.castPair {A D : GlobularExtension} {G : GlobularFunctor A D} {p p' : ParallelPair A}
    (hp : p = p') (φ : Filler D (ParallelPair.map G p)) : Filler D (ParallelPair.map G p') :=
  hp ▸ φ

/-- A filler carried along an equation of parallel pairs keeps its packaged cell (blueprint
`rem:filler-moves`; no node of its own): for a morphism `G : A → D` of globular extensions, parallel
pairs `p, p'` of `A` with `p = p'` and a filler `φ` of the image pair `G(p)`, the packaged cell of
the carried filler is that of `φ`. -/
theorem Filler.castPair_cellT {A D : GlobularExtension} {G : GlobularFunctor A D}
    {p p' : ParallelPair A} (hp : p = p') (φ : Filler D (ParallelPair.map G p)) :
    D.cellT (Filler.castPair hp φ).cell = D.cellT φ.cell := by
  subst hp
  rfl

end HomotopyHypothesis.Globular
