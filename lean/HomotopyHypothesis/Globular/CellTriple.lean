import HomotopyHypothesis.Globular.Cell

/-!
# Packaged cells

This file formalizes the packaged cells of blueprint `def:packaged-cell` and the comparisons of
blueprint `rem:packaged-cells` (section `sec:cells`). Cells at different objects, or of dimensions
that are equal only through an equation, lie in different types and cannot be compared by an
equation. They are compared as triples `(n, y, c)` of a dimension `n`, an object `y` and an `n`-cell
`c` at `y` (`CellT E`; the triple of `c` is `E.cellT c`). Two triples with the same dimension are
equal exactly when there is an equation `e : y = y'` along which the cells correspond under the
transport morphism (`cellT_eq_of_eqToHom`, `eqToHom_of_cellT_eq`). Images of equal triples under a
morphism are equal (`GlobularFunctor.cellT_congr`), images under equal morphisms are equal triples
(`GlobularFunctor.cellT_eq_of_eq`), and the image under a composite is the image of the image
(`GlobularFunctor.cellT_comp`). A computation with fillers at objects that are equal only through
equations becomes a chain of equations between triples, with no transport morphism written. The
lemmas `cell_triple_congr` and `cell_triple_eqToHom` of `Globular/Cell.lean` are stated for the same
triples.

Three lemmas keep the transport morphisms explicit; they have no blueprint node. The image under `G`
of the cell `f ∘ t`, built from a morphism `f : H(ι(D_n)) → H(b)` and the transport morphism
`t : ι(D_n) → H(ι(D_n))`, is `G(f)` composed with the transport morphism of the composite `G ∘ H`
(`GlobularFunctor.cell_of_comp`). The images of a cell under equal morphisms correspond under the
transport morphism of their objects (`GlobularFunctor.cell_eq_of_eq`). Two parallel pairs of the
same dimension are equal when their objects are equal and their cells correspond under the transport
morphism (`ParallelPair.ext_eqToHom`).

## Background

Recall from `Globular/Cell.lean` that the `n`-cells at an object `y` of a globular extension `E`
(`E.Cell n y`, blueprint `def:cell`) are the morphisms `ι(D_n) → y`; that the image cell `G(c)` of a
cell `c` under a morphism `G` (`G.cell c`, blueprint `def:image-cell`) is the morphism `G(c)`
composed with the transport morphism `ι'(D_n) → G(ι(D_n))` of the equation `ι'(D_n) = G(ι(D_n))`
(the reverse of `G.obj_incl n`); and that a parallel pair (`ParallelPair`, blueprint
`def:parallel-pair`) is a structure `⟨n, y, s, t, hp⟩` of a dimension `n`, an object `y`, two
`n`-cells `s` and `t` at `y` and a proof `hp` that they are parallel. A triple `(n, y, c)` is an
element `⟨n, y, c⟩` of the dependent sum `Σ n, Σ y, E.Cell n y`. For an equation `e` of objects,
`eqToHom e` is its transport morphism (blueprint `rem:transport`), and `E.cat.comp (eqToHom e) c`
is `c` followed by it.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The packaged cells of a globular extension `E` (blueprint `def:packaged-cell`): the triples
`(n, y, c)` of a natural number `n`, an object `y` of `E` and an `n`-cell `c` of `E` at `y`. -/
abbrev CellT (E : GlobularExtension) : Type := Σ n : Nat, Σ y : E.cat.Obj, E.Cell n y

/-- The packaged cell of an `n`-cell `c` of `E` at an object `y` (blueprint `def:packaged-cell`):
the triple `(n, y, c)`. -/
def GlobularExtension.cellT (E : GlobularExtension) {n : Nat} {y : E.cat.Obj} (c : E.Cell n y) :
    CellT E :=
  ⟨n, y, c⟩

/-- Cells corresponding under a transport morphism have equal triples (blueprint
`rem:packaged-cells`): for a globular extension `E`, an equation `e : y = y'` of objects of `E`, an
`n`-cell `c` at `y` and an `n`-cell `c'` at `y'` such that `c` followed by the transport morphism of
`e` is `c'`, the triples `(n, y, c)` and `(n, y', c')` are equal. -/
theorem cellT_eq_of_eqToHom {E : GlobularExtension} {n : Nat} {y y' : E.cat.Obj} (e : y = y')
    (c : E.Cell n y) (c' : E.Cell n y') (h : E.cat.comp (eqToHom e) c = c') :
    E.cellT c = E.cellT c' := by
  subst e
  subst h
  exact congrArg (fun t => E.cellT t) (E.cat.id_comp c).symm

/-- Cells with equal triples correspond under every transport morphism (blueprint
`rem:packaged-cells`): for a globular extension `E`, an `n`-cell `c` at `y` and an `n`-cell `c'` at
`y'` with `(n, y, c) = (n, y', c')`, and an equation `e : y = y'`, the cell `c` followed by the
transport morphism of `e` is `c'`. -/
theorem eqToHom_of_cellT_eq {E : GlobularExtension} {n : Nat} {y y' : E.cat.Obj}
    {c : E.Cell n y} {c' : E.Cell n y'} (h : E.cellT c = E.cellT c') (e : y = y') :
    E.cat.comp (eqToHom e) c = c' := by
  subst e
  have h3 := eq_of_heq (Sigma.mk.inj h).2
  have h4 : c = c' := eq_of_heq (Sigma.mk.inj h3).2
  subst h4
  exact E.cat.id_comp c

/-- Images of equal packaged cells are equal (blueprint `rem:packaged-cells`): for a morphism
`U : E → E'` of globular extensions, an `n`-cell `c` of `E` at `y` and an `n'`-cell `c'` of `E` at
`y'` with `(n, y, c) = (n', y', c')`, the triples `(n, U(y), U(c))` and `(n', U(y'), U(c'))` of the
image cells are equal. -/
theorem GlobularFunctor.cellT_congr {E E' : GlobularExtension} (U : GlobularFunctor E E')
    {n n' : Nat} {y y' : E.cat.Obj} {c : E.Cell n y} {c' : E.Cell n' y'}
    (h : E.cellT c = E.cellT c') :
    E'.cellT (U.cell c) = E'.cellT (U.cell c') :=
  congrArg (fun t : CellT E => E'.cellT (U.cell t.2.2)) h

/-- Images under equal morphisms, packaged (blueprint `rem:packaged-cells`): for morphisms `G = G'`
from `E` to `E'` and an `n`-cell `c` of `E` at `y`, the triples `(n, G(y), G(c))` and
`(n, G'(y), G'(c))` of the image cells are equal. -/
theorem GlobularFunctor.cellT_eq_of_eq {E E' : GlobularExtension} {G G' : GlobularFunctor E E'}
    (h : G = G') {n : Nat} {y : E.cat.Obj} (c : E.Cell n y) :
    E'.cellT (G.cell c) = E'.cellT (G'.cell c) := by
  subst h
  rfl

/-- Images under a composite, packaged (blueprint `rem:packaged-cells`): for morphisms `G : A → B`
and `G' : B → C` of globular extensions and an `n`-cell `c` of `A` at `y`, the triple of the image
of `c` under `G' ∘ G` is the triple of `G'(G(c))`. It is blueprint `lem:image-cell-composite` (2)
read on triples. -/
theorem GlobularFunctor.cellT_comp {A B C : GlobularExtension} (G' : GlobularFunctor B C)
    (G : GlobularFunctor A B) {n : Nat} {y : A.cat.Obj} (c : A.Cell n y) :
    C.cellT ((GlobularFunctor.comp G' G).cell c) = C.cellT (G'.cell (G.cell c)) :=
  congrArg (fun t => C.cellT t) (GlobularFunctor.comp_cell G' G c)

/-- The image of a cell built from a morphism out of the image of a globe (no blueprint node): for
morphisms `H : A → T` and `G : T → B` of globular extensions, an object `b` of `A` and a morphism
`f : H(ι(D_n)) → H(b)` of `T`, the image under `G` of the `n`-cell `f ∘ t` of `T`, where
`t : ι_T(D_n) → H(ι(D_n))` is the transport morphism, is `G(f)` composed with the transport morphism
`ι_B(D_n) → G(H(ι(D_n)))` of the composite `G ∘ H`. -/
theorem GlobularFunctor.cell_of_comp {A T B : GlobularExtension} (G : GlobularFunctor T B)
    (H : GlobularFunctor A T) {n : Nat} {b : A.cat.Obj}
    (f : T.cat.Hom (H.obj (A.incl.obj n)) (H.obj b)) :
    G.cell (T.cat.comp f (eqToHom (H.obj_incl n).symm))
      = B.cat.comp (G.functor.map f) (eqToHom ((GlobularFunctor.comp G H).obj_incl n).symm) := by
  show B.cat.comp (G.functor.map (T.cat.comp f (eqToHom (H.obj_incl n).symm)))
      (eqToHom (G.obj_incl n).symm) = _
  refine Eq.trans (congrArg (fun z => B.cat.comp z (eqToHom (G.obj_incl n).symm))
    (G.functor.map_comp f (eqToHom (H.obj_incl n).symm))) ?_
  refine Eq.trans (B.cat.assoc _ _ _) ?_
  refine congrArg (fun z => B.cat.comp (G.functor.map f) z) ?_
  refine Eq.trans (congrArg (fun z => B.cat.comp z (eqToHom (G.obj_incl n).symm))
    (G.functor.map_eqToHom (H.obj_incl n).symm)) ?_
  exact eqToHom_trans _ _

/-- Images of a cell under equal morphisms, related by the transport morphism of their objects (no
blueprint node): for morphisms `G = G'` from `E` to `E'`, an `n`-cell `c` of `E` at `y` and an
equation `e : G(y) = G'(y)`, the image cell `G(c)` followed by the transport morphism of `e` is
`G'(c)`. -/
theorem GlobularFunctor.cell_eq_of_eq {E E' : GlobularExtension} {G G' : GlobularFunctor E E'}
    (h : G = G') {n : Nat} {y : E.cat.Obj} (c : E.Cell n y) (e : G.obj y = G'.obj y) :
    E'.cat.comp (eqToHom e) (G.cell c) = G'.cell c := by
  subst h
  exact Eq.trans (congrArg (fun t => E'.cat.comp t (G.cell c)) (eqToHom_of_refl e))
    (E'.cat.id_comp _)

/-- Equality of parallel pairs across a transport morphism (blueprint `rem:packaged-cells`): for a
globular extension `E`, an equation `e : y = y'` of objects of `E`, parallel `n`-cells `s, t` at `y`
and parallel `n`-cells `s', t'` at `y'` such that `s` and `t` followed by the transport morphism of
`e` are `s'` and `t'`, the parallel pairs `(s, t)` at `y` and `(s', t')` at `y'` are equal. -/
theorem ParallelPair.ext_eqToHom {E : GlobularExtension} {n : Nat} {y y' : E.cat.Obj}
    (e : y = y') {s t : E.Cell n y} {s' t' : E.Cell n y'} (hp : Parallel E n s t)
    (hp' : Parallel E n s' t') (hs : E.cat.comp (eqToHom e) s = s')
    (ht : E.cat.comp (eqToHom e) t = t') :
    (⟨n, y, s, t, hp⟩ : ParallelPair E) = ⟨n, y', s', t', hp'⟩ := by
  subst e
  have hs' : s = s' := Eq.trans (E.cat.id_comp s).symm hs
  have ht' : t = t' := Eq.trans (E.cat.id_comp t).symm ht
  subst hs'
  subst ht'
  rfl

end HomotopyHypothesis.Globular
