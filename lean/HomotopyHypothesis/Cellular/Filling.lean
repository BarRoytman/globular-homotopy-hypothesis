import HomotopyHypothesis.Globular.Cell

/-!
# Adjoining fillers to a globular extension

This file formalizes the section "Adjoining fillers" (`sec:adjoining-fillers`,
chapter/cellular/filling.tex) of the blueprint chapter "Cellular globular
extensions": def:filler-data, def:filler-family, def:extends, def:is-filling-by
and def:is-filling.

`FillerData F` names a family of parallel pairs of the source and a filler in
the target of the image of each. `F` *adjoins exactly these fillers*
(`IsFillingBy K`) when every morphism `G` out of the source together with
fillers in its target for the `G`-images of the pairs extends over `F`, on the
nose, in exactly one way carrying the chosen fillers to the given ones.

This is the strict (1-categorical) universal property (rem:filling-strict). Its
weak form, up to two-cells, and the comparison of the two are the subject of the
blueprint chapter "Weak and strict" (the folder WeakStrict/).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Filler data over a morphism (blueprint def:filler-data). For a morphism `F : E → E'` of
globular extensions, filler data `K = (I, p, h)` over `F` consist of an index set `I` (`Index`),
a parallel pair `p_i` of `E` for each `i ∈ I` (`pair`), and a filler `h_i` in `E'` of the image
pair `F(p_i)` (`filler`). -/
structure FillerData {E E' : GlobularExtension} (F : GlobularFunctor E E') : Type 1 where
  Index : Type
  pair : Index → ParallelPair E
  filler : (i : Index) → Filler E' (ParallelPair.map F (pair i))

/-- A family of fillers for `K` along `G` (blueprint def:filler-family). For filler data
`K = (I, p, h)` over `F : E → E'` and a morphism `G : E → D` of globular extensions, a family
`k = (k_i)_{i ∈ I}` in which each `k_i` is a filler in `D` of the image pair `G(p_i)`. -/
abbrev FillerFamily {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (K : FillerData F) {D : GlobularExtension} (G : GlobularFunctor E D) : Type :=
  (i : K.Index) → Filler D (ParallelPair.map G (K.pair i))

/-- Extending along a morphism, carrying fillers (blueprint def:extends). For filler data
`K = (I, p, h)` over `F : E → E'`, a morphism `G : E → D` and a family `k` of fillers for `K`
along `G`, the morphism `U : E' → D` extends `G` along `F`, carrying `h` to `k`, when (i) the
composite `U ∘ F` (def:ext-cat) has the same underlying functor as `G`, and (ii) `U(h_i) = k_i`
for every `i ∈ I`. In (ii), `U(h_i)` lies at the object `U(F(X_i))`, which equals `G(X_i)` by
(i) but not by definition; the left side is the composite of `U(h_i)` with the transport morphism
of this equation (rem:extends-transport). -/
def Extends {E E' D : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F)
    {G : GlobularFunctor E D} (k : FillerFamily K G) (U : GlobularFunctor E' D) : Prop :=
  ∃ h : (GlobularFunctor.comp U F).functor = G.functor,
    ∀ i : K.Index,
      D.cat.comp (eqToHom (Functor.obj_eq_of_eq h (K.pair i).obj)) (U.cell (K.filler i).cell)
        = (k i).cell

/-- The equation of objects given by condition (i) of blueprint def:extends: if `U` extends `G`
along `F`, carrying the fillers of `K` to `k`, then `U(F(X)) = G(X)` for every object `X` of `E`.
This is the equation through which condition (ii) is read (rem:extends-transport); it has no
blueprint node of its own. -/
theorem Extends.obj_eq {E E' D : GlobularExtension} {F : GlobularFunctor E E'} {K : FillerData F}
    {G : GlobularFunctor E D} {k : FillerFamily K G} {U : GlobularFunctor E' D}
    (hU : Extends K k U) (X : E.cat.Obj) : U.obj (F.obj X) = G.obj X :=
  Exists.elim hU (fun h _ => Functor.obj_eq_of_eq h X)

/-- Adjoining exactly a family of fillers (blueprint def:is-filling-by). For filler data
`K = (I, p, h)` over `F : E → E'`, the morphism `F` adjoins exactly the fillers of `K` when, for
every globular extension `D`, every morphism `G : E → D` and every family `k` of fillers for `K`
along `G`, (i) some morphism `U : E' → D` extends `G` along `F`, carrying `h` to `k`, and (ii)
any two such morphisms are equal. -/
def IsFillingBy {E E' : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F) :
    Prop :=
  ∀ (D : GlobularExtension) (G : GlobularFunctor E D) (k : FillerFamily K G),
    (∃ U : GlobularFunctor E' D, Extends K k U) ∧
      ∀ U U' : GlobularFunctor E' D, Extends K k U → Extends K k U' → U = U'

/-- The definition of blueprint def:is-filling-by, unfolded. For filler data `K` over
`F : E → E'`, the morphism `F` adjoins exactly the fillers of `K` if and only if, for every
globular extension `D`, every morphism `G : E → D` and every family `k` of fillers for `K` along
`G` (def:filler-family), some morphism `U : E' → D` extends `G` along `F` carrying the fillers of
`K` to `k` (def:extends), and any two such morphisms are equal. The equivalence holds by
definition; it has no blueprint node of its own. -/
theorem isFillingBy_def {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (K : FillerData F) :
    IsFillingBy K ↔ ∀ (D : GlobularExtension) (G : GlobularFunctor E D) (k : FillerFamily K G),
      (∃ U : GlobularFunctor E' D, Extends K k U) ∧
        ∀ U U' : GlobularFunctor E' D, Extends K k U → Extends K k U' → U = U' :=
  Iff.rfl

/-- A morphism adjoining fillers (blueprint def:is-filling). A morphism `F : E → E'` of globular
extensions adjoins fillers when there are filler data `K` over `F` such that `F` adjoins exactly
the fillers of `K`. -/
def IsFilling {E E' : GlobularExtension} (F : GlobularFunctor E E') : Prop :=
  ∃ K : FillerData F, IsFillingBy K

end HomotopyHypothesis.Globular
