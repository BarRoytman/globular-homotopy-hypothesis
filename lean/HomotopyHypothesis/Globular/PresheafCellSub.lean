import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Prerequisites.SubPresheafMaps

/-!
# Boundary data lying in a sub-presheaf

This file formalizes the end of the section "Cells and boundaries in a presheaf"
(`sec:presheaf-cells`) of the blueprint chapter on globular extensions: `lem:sub-presheaf-parallel`,
`def:bdry-in-sub-presheaf` and `lem:bdry-corestrict`.

Let `Y` be a presheaf on a globular extension `E` and `T` a sub-presheaf of `Y`. The cells of `T`,
regarded as a presheaf (`def:sub-presheaf-presheaf`), are the cells of `Y` lying in `T`, and two of
them that are parallel in `Y` are parallel in `T` (`SubPresheaf.parallel_of_val`). A boundary datum
`β ∈ ∂_n Y` lies in `T` (`Presheaf.Bdry.MemIn T n β`) when `n = 0`, or when `n = m + 1` and both
members of the parallel pair `β` lie in `T`. It is then read as a boundary datum `β|^T ∈ ∂_n T`
(`Presheaf.Bdry.corestrict`), which the inclusion `T → Y` carries back to `β`
(`Presheaf.Bdry.map_incl_corestrict`). The boundary of a cell lies in `T` when the source and the
target of the cell do (`Presheaf.memIn_bdryOf`).

As in `Globular/PresheafCell.lean`, the declarations are named `Presheaf.…` and `SubPresheaf.…`, so
that they apply with dot notation to a presheaf `Y` and to a sub-presheaf `T`.

## Background

Recall from `Globular/PresheafCell.lean` that an `n`-cell of `Y` (`Y.Cell n`, `def:presheaf-cell`)
is an element of `Y` at the `n`-globe `ι(D_n)`, and that an `(m + 1)`-cell `y` has a source
`Y.src y` and a target `Y.tgt y`, two `m`-cells. Two `n`-cells are parallel (`Y.Parallel n`,
`def:presheaf-parallel`) when `n = 0`, or when they have the same source and the same target. A
boundary datum of dimension `n` (`Y.Bdry n`, `def:presheaf-bdry`) is the point for `n = 0`, and a
parallel pair of `m`-cells (`Y.PairOf m`, with members `src` and `tgt`) for `n = m + 1`.
`Y.bdryOf n y` is the boundary `∂y` of an `n`-cell `y` (`def:presheaf-bdry-of`), the pair of its
source and its target for `n = m + 1`; and `Presheaf.Bdry.map g n β` is the image of `β` under a
morphism of presheaves `g`, taken member by member (`def:presheaf-bdry-map`). The inclusion
`T.incl : T → Y` is that of `Prerequisites/SubPresheafMaps.lean` (`def:sub-presheaf-corestrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

open Globular

variable {E : GlobularExtension}

/-- **Boundary data lying in a sub-presheaf** (blueprint `def:bdry-in-sub-presheaf`): for a presheaf
`Y` on `E`, a sub-presheaf `T` of `Y`, `n ≥ 0` and `β ∈ ∂_n Y`, the datum `β` lies in `T` if
`n = 0`, or if `n = m + 1` and both members of the parallel pair `β` lie in `T`. -/
def Presheaf.Bdry.MemIn {Y : Presheaf E.cat} (T : SubPresheaf Y) : (n : Nat) → Y.Bdry n → Prop
  | 0, _ => True
  | m + 1, p => T.mem _ (show Y.PairOf m from p).src ∧ T.mem _ (show Y.PairOf m from p).tgt

/-- **Parallel cells of a sub-presheaf** (blueprint `lem:sub-presheaf-parallel`): for a presheaf `Y`
on `E`, a sub-presheaf `T` of `Y` and `m ≥ 0`, two `m`-cells `x`, `y` of `T`, regarded as a
presheaf, whose underlying cells `x.val`, `y.val` are parallel in `Y` are parallel in `T`. The
source and the target of a cell of `T` are those of its underlying cell, read in `T`. -/
theorem SubPresheaf.parallel_of_val {Y : Presheaf E.cat} (T : SubPresheaf Y) :
    ∀ (m : Nat) (x y : T.toPresheaf.Cell m),
      Y.Parallel m x.val y.val → T.toPresheaf.Parallel m x y
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨Subtype.ext h.left, Subtype.ext h.right⟩

/-- **A boundary datum read in a sub-presheaf** (blueprint `def:bdry-in-sub-presheaf`): for a
presheaf `Y` on `E`, a sub-presheaf `T` of `Y`, `n ≥ 0` and `β ∈ ∂_n Y` lying in `T` (the hypothesis
`h`), the boundary datum `β|^T ∈ ∂_n T`. It is the point if `n = 0`, and if `n = m + 1` the pair of
the two members of `β` read in `T`, which are parallel in `T` by `lem:sub-presheaf-parallel`
(`SubPresheaf.parallel_of_val`). -/
def Presheaf.Bdry.corestrict {Y : Presheaf E.cat} (T : SubPresheaf Y) :
    (n : Nat) → (β : Y.Bdry n) → Presheaf.Bdry.MemIn T n β → T.toPresheaf.Bdry n
  | 0, _, _ => ()
  | m + 1, p, h => (⟨⟨(show Y.PairOf m from p).src, h.left⟩,
      ⟨(show Y.PairOf m from p).tgt, h.right⟩,
      T.parallel_of_val m _ _ (show Y.PairOf m from p).parallel⟩ : T.toPresheaf.PairOf m)

/-- **The inclusion carries a boundary datum read in a sub-presheaf back** (blueprint
`lem:bdry-corestrict` (1)): for a presheaf `Y` on `E`, a sub-presheaf `T` of `Y`, every `n ≥ 0` and
every `β ∈ ∂_n Y` lying in `T`, the image of `β|^T` under the inclusion `T → Y`
(`def:sub-presheaf-corestrict`, `def:presheaf-bdry-map`) is `β`. -/
theorem Presheaf.Bdry.map_incl_corestrict {Y : Presheaf E.cat} (T : SubPresheaf Y) :
    ∀ (n : Nat) (β : Y.Bdry n) (h : Presheaf.Bdry.MemIn T n β),
      Presheaf.Bdry.map T.incl n (Presheaf.Bdry.corestrict T n β h) = β
  | 0, _, _ => rfl
  | _ + 1, _, _ => Presheaf.PairOf.ext rfl rfl

/-- **The boundary of a cell lies in a sub-presheaf when its source and target do** (blueprint
`lem:bdry-corestrict` (2)): for a presheaf `Y` on `E`, a sub-presheaf `T` of `Y`, `d ≥ 0` and a
`d`-cell `y` of `Y` such that, if `d = k + 1`, the source and the target of `y` lie in `T`, the
boundary `∂y` (`def:presheaf-bdry-of`) lies in `T`.

The hypothesis is stated for the cell together with its dimension: for every `k` and every
`(k + 1)`-cell `y'` of `Y` with `(d, y) = (k + 1, y')`, the source and the target of `y'` lie in
`T`. In this form the lemma applies to a cell of any dimension `d`, such as the cell of an index of
cell data, with no case distinction on `d`. -/
theorem Presheaf.memIn_bdryOf {Y : Presheaf E.cat} {T : SubPresheaf Y} :
    ∀ (d : Nat) (y : Y.Cell d), (∀ (k : Nat) (y' : Y.Cell (k + 1)),
      (⟨d, y⟩ : Σ k : Nat, Y.Cell k) = ⟨k + 1, y'⟩ → T.mem _ (Y.src y') ∧ T.mem _ (Y.tgt y')) →
      Presheaf.Bdry.MemIn T d (Y.bdryOf d y)
  | 0, _, _ => trivial
  | k + 1, y, h => h k y rfl

end HomotopyHypothesis.CategoryTheory
