import HomotopyHypothesis.Prerequisites.Yoneda
import HomotopyHypothesis.Globular.PresheafCell

/-!
# The boundary datum of an element at a parallel pair

This file formalizes four items of the section "Cells and boundaries in a presheaf"
(`sec:presheaf-cells`) of the blueprint chapter on globular extensions: parallel cells of the
extension are parallel in the representable (`lem:parallel-yoneda`), the boundary datum of an
element at a parallel pair (`def:pair-boundary`) and its naturality (`lem:pair-boundary-natural`),
and the injectivity on boundary data of a morphism injective on cells
(`lem:presheaf-bdry-map-injective`).

Let `X` be a presheaf on a globular extension `E` and `p = (s, t)` a parallel pair of `n`-cells of
`E` at an object `S`. An element `w ∈ X(S)` gives the parallel pair `(s^* w, t^* w)` of `n`-cells of
`X`, a boundary datum of dimension `n + 1`: the boundary datum of `w` at `p`, written `∂_p w`
(`Presheaf.pairBdry`). It is defined as the image of `p`, read as a parallel pair of cells of the
representable presheaf `y(S)` (`ParallelPair.toPairOf`, through `parallel_yoneda`), under the
morphism `y(S) → X` named by `w` (`yonedaElt`). An operation for the pair `p` on `X`
(`Restriction/Operations.lean`) assigns to each `w ∈ X(S)` an `(n + 1)`-cell with boundary
`∂_p w`.

## Background

Recall from `Globular/PresheafCell.lean` that the `m`-cells of a presheaf `X` are the elements of
`X(ι(D_m))` (`X.Cell m`); that a boundary datum of dimension `m + 1` is a parallel pair of `m`-cells
(`X.Bdry (m + 1)`, a `Presheaf.PairOf`), and that there is exactly one boundary datum of dimension
`0`; and that `Presheaf.Bdry.map g` is the image of a boundary datum under a morphism of presheaves
`g`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

open Globular

variable {E : GlobularExtension}

/-- **Parallel cells of the extension are parallel in the representable** (blueprint
`lem:parallel-yoneda`): for an object `a` of `E` and `n`, two parallel `n`-cells of `E` at `a` are
parallel as `n`-cells of the representable presheaf `y(a)`. The cells of `y(a)` are the cells of
`E` at `a`, and their sources and targets are the same composites with the images of the globe
faces, so the two notions of parallelism unfold to the same equations. -/
theorem parallel_yoneda {a : E.cat.Obj} :
    ∀ (n : Nat) (f g : E.Cell n a), Parallel E n f g → (yoneda a : Presheaf E.cat).Parallel n f g
  | 0, _, _, h => h
  | _ + 1, _, _, h => h

/-- A parallel pair `p` of `E` at an object `S`, read as a parallel pair of cells of the
representable presheaf `y(S)` (blueprint `def:pair-boundary`). -/
def _root_.HomotopyHypothesis.Globular.ParallelPair.toPairOf (p : ParallelPair E) :
    (yoneda p.obj : Presheaf E.cat).PairOf p.dim :=
  ⟨p.src, p.tgt, parallel_yoneda p.dim p.src p.tgt p.parallel⟩

/-- **The boundary datum of an element at a parallel pair** (blueprint `def:pair-boundary`): for a
presheaf `X` on `E`, a parallel pair `p = (s, t)` of `n`-cells of `E` at `S` and `w ∈ X(S)`, the
boundary datum `∂_p w = (s^* w, t^* w)` of dimension `n + 1` in `X`. It is defined as the image of
`p`, read in `y(S)`, under the morphism `y(S) → X` named by `w`. -/
def Presheaf.pairBdry (X : Presheaf E.cat) (p : ParallelPair E) (w : X.obj p.obj) :
    X.Bdry (p.dim + 1) :=
  Presheaf.PairOf.map (yonedaElt w) p.toPairOf

/-- The source of `∂_p w` is `s^* w`. The equation holds by definition and has no blueprint node of
its own. -/
theorem Presheaf.pairBdry_src (X : Presheaf E.cat) (p : ParallelPair E) (w : X.obj p.obj) :
    (X.pairBdry p w).src = X.restrict p.src w := rfl

/-- The target of `∂_p w` is `t^* w`. The equation holds by definition and has no blueprint node of
its own. -/
theorem Presheaf.pairBdry_tgt (X : Presheaf E.cat) (p : ParallelPair E) (w : X.obj p.obj) :
    (X.pairBdry p w).tgt = X.restrict p.tgt w := rfl

/-- **The boundary datum at a pair is natural** (blueprint `lem:pair-boundary-natural`): for a
morphism of presheaves `g : X → Y` on `E`, a parallel pair `p` of `E` at `S` and `w ∈ X(S)`,
`g(∂_p w) = ∂_p (g(w))`. The sources agree by the naturality of `g` at `s`, and the targets by its
naturality at `t`. -/
theorem Presheaf.pairBdry_map {X Y : Presheaf E.cat} (g : PresheafHom X Y) (p : ParallelPair E)
    (w : X.obj p.obj) :
    Presheaf.Bdry.map g (p.dim + 1) (X.pairBdry p w) = Y.pairBdry p (g.app _ w) :=
  Presheaf.PairOf.ext (g.naturality p.src w) (g.naturality p.tgt w)

/-- **Morphisms injective on cells are injective on boundary data** (blueprint
`lem:presheaf-bdry-map-injective`): if a morphism of presheaves `g : X → Y` on `E` is injective on
`m`-cells for every `m` (the hypothesis `hg`), then `β ↦ g(β)` is injective on boundary data of
every dimension `n`. In dimension `0` there is one boundary datum; in dimension `k + 1`, two
parallel pairs with equal images have equal sources and equal targets. -/
theorem Presheaf.Bdry.map_injective {X Y : Presheaf E.cat}
    (g : PresheafHom X Y) (hg : ∀ m : Nat, Function.Injective (fun x : X.Cell m => g.app _ x)) :
    ∀ n : Nat, Function.Injective (Presheaf.Bdry.map g n)
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => Presheaf.PairOf.ext (hg k (congrArg Presheaf.PairOf.src h))
      (hg k (congrArg Presheaf.PairOf.tgt h))

end HomotopyHypothesis.CategoryTheory
