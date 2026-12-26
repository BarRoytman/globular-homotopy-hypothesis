import HomotopyHypothesis.Prerequisites.Chain
import HomotopyHypothesis.Cellular.Filling
import HomotopyHypothesis.Globular.Completion

/-!
# Cellular towers, relative cellular morphisms, cellular extensions

This file formalizes the definitions of the section "Towers and cellular extensions"
(`sec:towers`, chapter/cellular/towers.tex) of the blueprint chapter "Cellular globular
extensions": def:cellular-tower, def:tower-generator, def:rel-cellular, def:is-rel-cellular,
def:gen-filler, def:cellular-over and def:cellular.

Three choices of the definitions are explained by remarks of the blueprint.

* Towers are chains indexed by the natural numbers and starting at the source itself
  (`ChainFrom extCat E`), as Grothendieck's coherators are (rem:tower-omega). Two towers
  cannot be concatenated into a tower, so composites are not obtained that way: that the
  composite of two relative cellular morphisms is relative cellular, and that the leg out of
  the first object of a colimit cocone of a chain of relative cellular morphisms is relative
  cellular, are proved in the blueprint chapter "Composites of relative cellular morphisms"
  (thm:rel-cellular-comp, thm:rel-cellular-chain) by inserting the steps of one presentation
  into another. Towers of every well-ordered length are defined in the blueprint chapter
  "Towers and complexes of ordinal length" (`TCellularTower`, Transfinite/Towers.lean), which
  proves that the natural numbers suffice (thm:omega-suffices-ext, Transfinite/ExtOmega.lean;
  cor:transfinite-iff, Transfinite/Main.lean).
* The colimit of a presentation is taken in the category of globular extensions
  (`ChainFrom.CoconeAt.IsColimit` in `extCat`), not in the category of small categories
  (rem:rel-cellular-top). Every chain of globular extensions has a colimit there, and a cocone
  is a colimit exactly when its underlying functors form a colimit of the underlying small
  categories (`exists_chain_colimit_extCat`, thm:chain-ext-colimit, Globular/ExtColimChain.lean).
  Three consequences for the finite stages of a presentation, lem:union-stage-hom,
  lem:union-stage-eq and lem:union-stage-pair, are proved in the chapter "Composites of
  relative cellular morphisms" from the gluing of models along the tower rather than from that
  theorem (rem:union-lemma).
* A presentation is data (`RelCellular F`), with the leg at `0` equal to `F` by a field;
  relative cellularity is the existence of a presentation (rem:presentation-data).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- A cellular tower (blueprint def:cellular-tower). For a globular extension `E`, a cellular
tower from `E` consists of a chain `E = E_0 → E_1 → ⋯` of globular extensions starting at `E`,
with steps `F_n` (`chain`), and filler data `K_n = (I_n, p_n, h_n)` over each step `F_n`
(`fillers`), such that every `F_n` adjoins exactly the fillers of `K_n` (`free`). -/
structure CellularTower (E : GlobularExtension) : Type 1 where
  chain : ChainFrom extCat E
  fillers : (n : Nat) → FillerData (chain.step n)
  free : ∀ n : Nat, IsFillingBy (fillers n)

/-- The generators of a cellular tower (blueprint def:tower-generator). For a cellular tower with
filler data `K_n = (I_n, p_n, h_n)`, the set `Gen(T)` of pairs `(n, i)` with `n ≥ 0` and
`i ∈ I_n`: the fillers adjoined at the steps. -/
def CellularTower.Gen {E : GlobularExtension} (t : CellularTower E) : Type :=
  Σ n : Nat, (t.fillers n).Index

/-- The level of a generator (blueprint def:tower-generator): the level of `g = (n, i)` is `n`,
the step at which its filler is adjoined. -/
def CellularTower.Gen.level {E : GlobularExtension} {t : CellularTower E} (g : t.Gen) : Nat :=
  g.1

/-- The pair of a generator (blueprint def:tower-generator): the pair of `g = (n, i)` is the
parallel pair `p_g = p_{n,i}` of the stage `E_n` whose image under `F_n` the generator fills. -/
def CellularTower.Gen.pair {E : GlobularExtension} {t : CellularTower E} (g : t.Gen) :
    ParallelPair (t.chain.obj g.1) :=
  (t.fillers g.1).pair g.2

/-- A presentation of a relative cellular morphism (blueprint def:rel-cellular). For a morphism
`F : E → E'` of globular extensions, a pair `P = (T, λ)` of a cellular tower `T` from `E`
(`tower`) and a cocone `λ = (λ_n : E_n → E')_n` under its chain in the category of globular
extensions (`cocone`), such that `λ_0 = F` (`leg_zero`) and `λ` is a colimit of the chain in
the category of globular extensions (`isColimit`). -/
structure RelCellular {E E' : GlobularExtension} (F : GlobularFunctor E E') : Type 1 where
  tower : CellularTower E
  cocone : tower.chain.CoconeAt E'
  leg_zero : cocone.leg 0 = F
  isColimit : cocone.IsColimit

/-- Relative cellular morphisms (blueprint def:is-rel-cellular). A morphism `F : E → E'` of
globular extensions is relative cellular if it has a presentation as a relative cellular
morphism. -/
def IsRelativeCellular {E E' : GlobularExtension} (F : GlobularFunctor E E') : Prop :=
  Nonempty (RelCellular F)

/-- The filler of a generator (blueprint def:gen-filler). For a presentation `P = (T, λ)` of
`F : E → E'` and a generator `g = (n, i)` of `T`, the filler `λ_{n+1}(h_{n,i})` of the parallel
pair `λ_{n+1}(F_n(p_g))` of `E'`: the image under `λ_{n+1}` of the filler `h_{n,i}` of
`F_n(p_g)` (def:image-filler). -/
def RelCellular.genFiller {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (P : RelCellular F) (g : P.tower.Gen) :
    Filler E' (ParallelPair.map (P.cocone.leg (g.1 + 1))
      (ParallelPair.map (P.tower.chain.step g.1) g.pair)) :=
  Filler.map (P.cocone.leg (g.1 + 1)) ((P.tower.fillers g.1).filler g.2)

/-- Cellular over a completion (blueprint def:cellular-over). A globular extension `C` is
cellular over `Θ` if `Θ` is a globular completion and there is a relative cellular morphism
`Θ → C`. -/
def IsCellularOver (Θ C : GlobularExtension) : Prop :=
  IsCompletion Θ ∧ ∃ F : GlobularFunctor Θ C, IsRelativeCellular F

/-- Cellular globular extensions (blueprint def:cellular). A globular extension `C` is cellular
if it is cellular over some globular extension `Θ` (which is then a globular completion). -/
def IsCellular (C : GlobularExtension) : Prop :=
  ∃ Θ : GlobularExtension, IsCellularOver Θ C

end HomotopyHypothesis.Globular
