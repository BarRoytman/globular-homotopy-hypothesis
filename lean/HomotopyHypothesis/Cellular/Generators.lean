import HomotopyHypothesis.Cellular.CompositeObjects

/-!
# Generator systems, and the generators of a presentation with arities in the source

This file formalizes the section "Generators with arities in the source"
(`sec:generator-systems`, chapter/cellular/generators.tex) of the blueprint chapter "Cellular
globular extensions": def:generator-system, def:presentation-generators and
lem:presentation-generator-arity.

A *generator system* for a morphism `G : C → D` of globular extensions (`GenSystem G`,
def:generator-system (1)) is a set `Gen(Γ)` of generators `g`, each with an *arity* `a_g`, an
object of the source `C`, a number `d_g`, and a `(d_g + 1)`-cell `φ_g` of `D` at the object
`G(a_g)`. Filler data `K` over a morphism `F : C → C'` give one, `Γ_K` (`GenSystem.ofFiller`,
def:generator-system (2)): one generator for each index `j`, with arity the object `S_j` of the
parallel pair `p_j`, `d_j` the dimension of `p_j`, and `φ_j` the filler of `F(p_j)` named by
`K`.

Let `P = (T, λ)` be a presentation of a relative cellular morphism `F : C → D`, with stages `C_k`,
steps `F_k : C_k → C_{k+1}` and legs `λ_k : C_k → D`. A generator `g` of level `k` of its tower
names a filler, adjoined by `F_k`, of the image under `F_k` of a parallel pair `p_g` of `C_k` at an
object `S_g`; carried into `D` by `λ_{k+1}` (def:gen-filler), that filler lies at
`λ_{k+1}(F_k(S_g))`. The *arity in the source* of `g` (`RelCellular.genArity`,
def:presentation-generators) is the object `a_g` of `C` that the composite `F_{<k} : C → C_k` of the
first `k` steps carries to `S_g`; it exists and is unique because that composite is bijective on
objects (lem:tower-composite-bijective). Then `λ_{k+1}(F_k(S_g)) = F(a_g)`
(`RelCellular.genArity_spec`, lem:presentation-generator-arity (1)), and the *generator system `Γ_P`
of `P`* (`RelCellular.genSystem`) consists of the generators of the tower with the arities `a_g`,
the dimensions of their pairs, and their fillers in `D` moved to `F(a_g)` along that equation of
objects.

The arities are objects of the source because of the restriction theorems of the blueprint
chapter "Restriction of cell complexes", which are stated for generator systems. These theorems
give relative cell complexes of models of `C`
in which the cells attached for the generators are indexed by pairs `(g, w)` of a generator
`g` and an element `w ∈ Y(F(a_g))` of a model `Y` of `D`, and the cell of index `(g, w)` is
attached at a step whose source stage, a model of `C`, contains `w`. That clause makes sense
because `w` is an element of the restriction `F^*Y` at the object `a_g` of `C`.

The arity is written `F_{<k+1}^{-1}(F_k(S_g))`, with the inverses `F_{<ℓ}^{-1}` on objects of
the composites of the first steps chosen once (`CellularTower.objSect`, def:object-sections),
so that `genArity_spec` needs only `λ_{k+1} ∘ F_{<k+1} = F`. That it is also `F_{<k}^{-1}(S_g)`,
the object that `F_{<k}` carries to `S_g`, is `RelCellular.genArity_eq`
(lem:presentation-generator-arity (2)).

## Background

* An `n`-cell of a globular extension `D` at an object `x` (`D.Cell n x`, def:cell,
  Globular/Cell.lean) is a morphism `ι(Dₙ) → x` from the `n`-globe; it is moved to an object
  `y` along an equation `h : x = y` by composing with `eqToHom h`.
* Filler data `K` over `F : C → C'` (`FillerData`, def:filler-data, Cellular/Filling.lean):
  an index set `K.Index`, for each `j` a parallel pair `K.pair j` of `C` at the object
  `(K.pair j).obj`, of cells of dimension `(K.pair j).dim`, and a filler `K.filler j` in `C'`
  of its image under `F`, whose cell `(K.filler j).cell` is a cell at `F((K.pair j).obj)`.
* The generators of a cellular tower `t` (`CellularTower.Gen`, def:tower-generator,
  Cellular/Tower.lean) are the pairs `g = (k, j)` of a level `k` and an index `j` of the filler
  data of step `k`; `g.pair` is the pair `p_{k,j}`, of the stage `C_k`. A presentation `P` of
  `F` (`RelCellular`, def:rel-cellular) has the tower `P.tower` and the legs
  `λ_k = P.cocone.leg k`; the filler of `g` read in `D` is `P.genFiller g` (def:gen-filler).
* The composite `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps of a chain of globular extensions
  (`chainUpTo`, def:tower-composite) and the equation `λ_ℓ ∘ F_{<ℓ} = F`
  (`RelCellular.legUpTo`, lem:tower-composite-leg) are in Cellular/Composite.lean.
* Inverses on objects of these composites (`ObjSect`, def:object-sections,
  Cellular/CompositeObjects.lean) are functions `r_ℓ` from the objects of `C_ℓ` to those of
  `C` with `r_ℓ(F_{<ℓ}(a)) = a` for every object `a` of `C` (`r_upTo`) and `F_{<ℓ}(r_ℓ(b)) = b`
  for every object `b` of `C_ℓ` (`upTo_r`). For a cellular tower `t`, `CellularTower.objSect t`
  chooses them once; they are the inverses `F_{<ℓ}^{-1}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- A generator system (blueprint def:generator-system (1)). For a morphism `G : C → D` of
globular extensions, a set `Gen(Γ)` of generators (`Gen`) and, for each generator `g`, its arity
`a_g` (`arity`), an object of the source `C`; a natural number `d_g` (`pairDim`); and a
`(d_g + 1)`-cell `φ_g` (`fill`) of `D` at the object `G(a_g)`. For the generator systems of
filler data and of a presentation, `d_g` is the dimension of the parallel pair filled by `g` and
`φ_g` is its filler. -/
structure GenSystem {C D : GlobularExtension} (G : GlobularFunctor C D) : Type 1 where
  Gen : Type
  arity : Gen → C.cat.Obj
  pairDim : Gen → Nat
  fill : (g : Gen) → D.Cell (pairDim g + 1) (G.obj (arity g))

/-- The generator system of filler data (blueprint def:generator-system (2)). For filler data
`K = (I, p, h)` over a morphism `F : C → C'`, the generator system `Γ_K` for `F` with one
generator for each index `j ∈ I`, with arity the object `S_j` at which the pair `p_j` lies, the
number `d_j` the dimension of `p_j`, and the cell `h_j`, the filler of `F(p_j)` named by `K`, a
`(d_j + 1)`-cell of `C'` at `F(S_j)`. -/
def GenSystem.ofFiller {C C' : GlobularExtension} {F : GlobularFunctor C C'}
    (K : FillerData F) : GenSystem F where
  Gen := K.Index
  arity j := (K.pair j).obj
  pairDim j := (K.pair j).dim
  fill j := (K.filler j).cell

section Presentation

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- The arity of a generator of a presentation (blueprint def:presentation-generators (1)). For
a presentation `P` of a relative cellular morphism `F : C → D` and a generator `g` of level `k`,
whose pair lies at the object `S_g` of the stage `C_k`, the object `a_g = F_{<k+1}^{-1}(F_k(S_g))`
of `C`: the object that the composite `F_{<k+1}` of the first `k + 1` steps carries to
`F_k(S_g)`, read through the inverses on objects of the tower (def:object-sections). It is also
the object that `F_{<k}` carries to `S_g` (`RelCellular.genArity_eq`). -/
noncomputable def RelCellular.genArity (P : RelCellular F) (g : P.tower.Gen) : C.cat.Obj :=
  P.tower.objSect.r (g.1 + 1) ((P.tower.chain.step g.1).obj g.pair.obj)

/-- The arity of a generator, first part (blueprint lem:presentation-generator-arity (1)). For
a presentation `P` of a relative cellular morphism `F : C → D`, with steps `F_k` and legs
`λ_k : C_k → D`, and a generator `g` of level `k` whose pair lies at the object `S_g` of `C_k`,
`λ_{k+1}(F_k(S_g)) = F(a_g)`; the left side is the object at which the filler of `g` in `D` lies
(def:gen-filler). Proof: `F_k(S_g)` is the image of `a_g` under `F_{<k+1}` (`ObjSect.upTo_r`),
and `λ_{k+1} ∘ F_{<k+1} = F` (`RelCellular.legUpTo`, lem:tower-composite-leg). -/
theorem RelCellular.genArity_spec (P : RelCellular F) (g : P.tower.Gen) :
    (P.cocone.leg (g.1 + 1)).obj ((P.tower.chain.step g.1).obj g.pair.obj)
      = F.obj (P.genArity g) :=
  Eq.trans (congrArg (P.cocone.leg (g.1 + 1)).functor.obj
      (P.tower.objSect.upTo_r (g.1 + 1) ((P.tower.chain.step g.1).obj g.pair.obj)).symm)
    (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (P.legUpTo (g.1 + 1)))
      (P.genArity g))

/-- The arity of a generator, second part (blueprint lem:presentation-generator-arity (2)). For a
presentation `P` of a relative cellular morphism `F : C → D` and the generator `(k, j)` of its
tower, whose pair `p_{k,j}` lies at the object `S_j` of `C_k`, `a_{(k,j)} = F_{<k}^{-1}(S_j)`:
the arity is the object of `C` that `F_{<k}` carries to `S_j`. Proof: `F_{<k+1} = F_k ∘ F_{<k}`
carries `F_{<k}^{-1}(S_j)` to `F_k(S_j)` (`ObjSect.upTo_r` at `k`), and `F_{<k+1}^{-1}` is
inverse to `F_{<k+1}` on objects (`ObjSect.r_upTo`). -/
theorem RelCellular.genArity_eq (P : RelCellular F) (k : Nat)
    (j : (P.tower.fillers k).Index) :
    P.genArity ⟨k, j⟩ = P.tower.objSect.r k ((P.tower.fillers k).pair j).obj :=
  Eq.trans (congrArg (P.tower.objSect.r (k + 1))
      (congrArg (P.tower.chain.step k).functor.obj
        (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)).symm)
    (P.tower.objSect.r_upTo (k + 1) (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj))

/-- The generator system of a presentation (blueprint def:presentation-generators (2)). For a
presentation `P` of a relative cellular morphism `F : C → D`, with steps `F_k` and legs `λ_k`,
the generator system `Γ_P` for `F` whose generators are those of the tower of `P`. A generator
`g` of level `k`, whose pair lies at the object `S_g` of `C_k`, has the arity `a_g`
(`RelCellular.genArity`), the number `d_g` equal to the dimension of its pair, and the cell
`φ_g = e_g ∘ λ_{k+1}(h_g)`: its filler `λ_{k+1}(h_g)` in `D` (def:gen-filler), at the object
`λ_{k+1}(F_k(S_g))`, composed with the transport morphism `e_g` of the equation
`λ_{k+1}(F_k(S_g)) = F(a_g)` (`RelCellular.genArity_spec`). -/
noncomputable def RelCellular.genSystem (P : RelCellular F) : GenSystem F where
  Gen := P.tower.Gen
  arity := P.genArity
  pairDim g := g.pair.dim
  fill g := D.cat.comp (eqToHom (P.genArity_spec g)) (P.genFiller g).cell

end Presentation

end HomotopyHypothesis.Globular
