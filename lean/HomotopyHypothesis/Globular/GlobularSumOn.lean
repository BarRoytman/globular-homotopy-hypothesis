import HomotopyHypothesis.Globular.Cell

/-!
# Globular sum structures

This file defines globular sum structures on an object of a globular extension
(`def:globular-sum-structure`, in the section "Cells, parallel pairs and fillers" of the blueprint
chapter on globular sets).

Let `E` be a globular extension and `Z` an object of `E`. A globular sum structure on `Z`
(`GlobularSumOn E Z`) is a table `T` together with cells `c_v ∈ Cell^{T(v)}_E(Z)`, one for each
vertex `v` of the zigzag of `T`, that are the legs of a colimit cocone under `ι ∘ Δ_T` with vertex
`Z` (`GlobularSumOn.cocone`). The cocone is written with vertex `Z`, so its vertex is `Z` by
definition (`GlobularSumOn.cocone_pt`) and no transport along an equation of objects arises; its
legs are the cells `c_v` by definition (`GlobularSumOn.cocone_leg`).

By `rem:globular-sum-structure`, `Z` is a globular sum of `T` (`def:globular-sum`) exactly when it
has a globular sum structure with table `T`, so that every object of a globular completion has
one. These comparisons are not formalized. The terms of the chapter on normal forms
(`def:cell-term`, `def:morphism-term`) take a family of globular sum structures on the arities of
the generators of a presentation as a parameter.

## Background

Recall from `Globular/Table.lean` that a table `T` (`def:table`) has a width `k` (`T.width`) and a
label `T(v)` (`T.label v`) for each vertex `v` of the `k`-th zigzag. The vertices are the long
vertices `L_0, …, L_k` (`Sum.inl j`) and the short vertices `S_0, …, S_{k-1}` (`Sum.inr j`)
(`Zigzag.Vert`, `def:zigzag`, in `Prerequisites/Zigzag.lean`). The diagram of `T` in `E` is
`ι ∘ Δ_T` (`Functor.comp E.incl T.functor`, `def:table-diagram`); it sends a path `p` of the zigzag
to the morphism `ι(Δ_T(p))` (`E.incl.map (T.mapPath p)`, `def:table-path-map`). An `n`-cell of `E`
at `Z` (`E.Cell n Z`, `def:cell`, in `Globular/Cell.lean`) is a morphism `ι(D_n) → Z`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Globular sum structure** (blueprint `def:globular-sum-structure`): for a globular extension
`E` and an object `Z` of `E`, a table `T` (`table`) together with cells `c_v ∈ Cell^{T(v)}_E(Z)`
(`leg v`), one for each vertex `v` of the zigzag of `T`, such that

* `c_{v'} ∘ ι(Δ_T(p)) = c_v` for every path `p : v → v'` of the zigzag (`leg_comp`), so that the
  `c_v` are the legs of a cocone under `ι ∘ Δ_T` with vertex `Z`, and
* this cocone is a colimit (`isColimit`, `def:colimit`). -/
structure GlobularSumOn (E : GlobularExtension) (Z : E.cat.Obj) : Type where
  table : Table
  leg : (v : Zigzag.Vert table.width) → E.Cell (table.label v) Z
  leg_comp : ∀ {v v' : Zigzag.Vert table.width} (p : (Zigzag.category table.width).Hom v v'),
    E.cat.comp (leg v') (E.incl.map (table.mapPath p)) = leg v
  isColimit : IsColimit (⟨Z, leg, leg_comp⟩ : Cocone (Functor.comp E.incl table.functor))

/-- The cocone of a globular sum structure `(T, c)` on `Z` (blueprint `def:globular-sum-structure`
(1)): the cocone under `ι ∘ Δ_T` with vertex `Z` and legs the cells `c_v`. It is a colimit by the
field `isColimit`, which is stated for this cocone. -/
def GlobularSumOn.cocone {E : GlobularExtension} {Z : E.cat.Obj} (σ : GlobularSumOn E Z) :
    Cocone (Functor.comp E.incl σ.table.functor) :=
  ⟨Z, σ.leg, σ.leg_comp⟩

/-- The vertex of the cocone of a globular sum structure on `Z` is `Z`. The equation holds by
definition and has no blueprint node of its own. -/
theorem GlobularSumOn.cocone_pt {E : GlobularExtension} {Z : E.cat.Obj} (σ : GlobularSumOn E Z) :
    σ.cocone.pt = Z := rfl

/-- The leg of the cocone of a globular sum structure `(T, c)` at a vertex `v` of the zigzag of `T`
is the cell `c_v`. The equation holds by definition and has no blueprint node of its own. -/
theorem GlobularSumOn.cocone_leg {E : GlobularExtension} {Z : E.cat.Obj} (σ : GlobularSumOn E Z)
    (v : Zigzag.Vert σ.table.width) : σ.cocone.leg v = σ.leg v := rfl

end HomotopyHypothesis.Globular
