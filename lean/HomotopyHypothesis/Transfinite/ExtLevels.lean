import HomotopyHypothesis.Transfinite.Towers
import HomotopyHypothesis.Transfinite.Levels

/-!
# The levels of a presentation of a morphism of globular extensions

Let `I` be a well-ordered set, `F : C → D` a morphism of globular extensions and `P` a
presentation of length `I` of `F` as a relative cellular morphism (`def:transfinite-rel-cellular`),
with chain `(E_s, F_{s,s'})`, where `E_* = C`, and legs `λ_s : E_s → D`. This file assigns to `P`
a globular extension `E_u` at every level `u` of length `I` and a morphism `F_{u,u'} : E_u → E_{u'}`
for all levels `u ≤ u'`, and proves that these form a chain indexed by the levels. It formalizes
the definition `def:levels-chain-ext` (`levObj`, `levMap`) and the two parts of
`lem:levels-chain-ext` (`levMap_refl`, `levMap_comp`), at the start of the blueprint section "The
rounds" (`sec:transfinite-rounds`). The rounds of `P`, built on these levels, are the construction
inside the proof that `ω` suffices for globular extensions (`thm:omega-suffices-ext`,
`Transfinite/ExtOmega.lean`).

The globular extension at a stage `s` is `E_s` and the one at the top is `D`. The morphism from
`u` to `u'` is `F_{s,s'}` between two stages, the leg `λ_s` from a stage `s` to the top, and the
identity of `D` from the top to itself. So the target is treated as one more stage, and the
colimit property of the cocone of `P` takes at the top the place that the freeness of a stage
takes at the stages.

The file also proves three facts with no blueprint node of their own, used by the rounds:
* the image of a parallel pair under a composite is the iterated image,
  `(G' ∘ G)(p) = G'(G(p))` (`ParallelPair.map_comp'`): the objects of the two pairs agree by
  definition, and their cells by `lem:image-cell-composite`;
* a filler of a parallel pair `p`, carried along an equation `p = p'` of parallel pairs of the
  same globular extension (`def:filler-along-pair-equation`, `Filler.ofPairEq`), has the same
  cell, as a packaged cell (`Filler.ofPairEq_cellT`, `rem:packaged-cells`). The rounds need this
  form because their equations are between image pairs under different morphisms;
  `Filler.castPair` (`Globular/FillerCast.lean`) instead carries a filler of `G(p)` along an
  equation `p = p'` of parallel pairs of the source of `G`;
* the source stage of a generator adjoined at `a` lies at or below every level `u` with `a ≤ u`
  (`srcLe`).

The same levels for a presentation of a morphism of models are in `Transfinite/ModelLevels.lean`.

## Background

Recall from `Transfinite/Towers.lean` that a presentation `P : TRelCellular W F` of length `I` of
`F : C → D` (`def:transfinite-rel-cellular`), for a well-ordered set `I` with well-order `W`, has
a cellular tower `P.tower` of length `I` from `C` (`def:transfinite-tower`) and a colimit cocone
`P.cocone` with vertex `D` whose leg at the base is `F`. The chain `P.tower.chain` of the tower has
the globular extension `E_s = P.tower.chain.obj s` at a stage `s : Option I` (the base `none`, with
`E_none = C`, or an element `some a` with `a ∈ I`) and the morphism
`F_{s,s'} = P.tower.chain.map h` for a proof `h` of `s ≤ s'`; `map_refl` and `map_comp` are the
laws of a chain (`def:transfinite-chain`). The cocone has legs `λ_s = P.cocone.leg s`, with the
cocone equations `P.cocone.leg_map` (`def:transfinite-chain-cocone`). A generator `g = (a, j)` of
the tower (`P.tower.Gen`, `def:transfinite-tower-generator`) is an element `a ∈ I` and an index `j`
in `P.tower.Index a`; it has a source stage `src(g) = P.tower.src a j` with
`src(g) < a` (`P.tower.src_lt a j`), a parallel pair `p_g = P.tower.pair a j` of `E_{src(g)}`,
and a filler `h_g = P.tower.filler a j` in `E_a` of the image pair `F_{src(g),a}(p_g)`.

Recall from `Transfinite/Levels.lean` the levels `Level I` of length `I` (`def:levels`): the
stages `Level.stage s` and the top `Level.top`, ordered by `Level.le W`, with the properties
`Level.le_refl`, `Level.le_trans` and `Level.base_le` (`lem:levels-order`). Recall from
`Globular/Cell.lean` that `ParallelPair.map G p` is the image pair `G(p)` of a parallel pair `p`
under a morphism `G` (`def:image-pair`), and from `Globular/CellTriple.lean` that the packaged
cell `E.cellT c` of an `n`-cell `c` of `E` at an object `y` is the triple `(n, y, c)`
(`rem:packaged-cells`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The image pair under a composite is the iterated image pair. For morphisms `G : A → B` and
`G' : B → C` of globular extensions and a parallel pair `p` of `A`, the image pair of `p` under
`G' ∘ G` is `G'(G(p))` (`def:image-pair`). It has no blueprint node of its own: it is
`lem:image-cell-composite` applied to the two cells of the pair, and it is used in
`def:rounds-ext-next-maps` and `lem:rounds-ext-colimit-succ`. -/
theorem ParallelPair.map_comp' {A B C : GlobularExtension} (G' : GlobularFunctor B C)
    (G : GlobularFunctor A B) (p : ParallelPair A) :
    ParallelPair.map (GlobularFunctor.comp G' G) p
      = ParallelPair.map G' (ParallelPair.map G p) := by
  cases p with
  | mk n y s t hp =>
    have hs : C.cat.comp (eqToHom rfl) ((GlobularFunctor.comp G' G).cell s)
        = G'.cell (G.cell s) :=
      Eq.trans (C.cat.id_comp _) (GlobularFunctor.comp_cell G' G s)
    have ht : C.cat.comp (eqToHom rfl) ((GlobularFunctor.comp G' G).cell t)
        = G'.cell (G.cell t) :=
      Eq.trans (C.cat.id_comp _) (GlobularFunctor.comp_cell G' G t)
    exact ParallelPair.ext_eqToHom rfl _ _ hs ht

/-- A filler carried along an equation of parallel pairs (`def:filler-along-pair-equation`).
For a globular extension `E`, parallel pairs `p` and `p'` of `E` with `p = p'`, and a filler `φ`
of `p` (`def:filler`), this is `φ`, read as a filler of `p'`. -/
def Filler.ofPairEq {E : GlobularExtension} {p p' : ParallelPair E} (h : p = p')
    (φ : Filler E p) : Filler E p' := by
  subst h
  exact φ

/-- A filler carried along an equation of parallel pairs keeps its cell, as a packaged cell. For a
globular extension `E`, parallel pairs `p` and `p'` of `E` with `p = p'`, and a filler `φ` of `p`,
the packaged cell of the carried filler `Filler.ofPairEq h φ` is the packaged cell of `φ`
(`rem:packaged-cells`; compare `rem:filler-moves`). It has no blueprint node of its own. -/
theorem Filler.ofPairEq_cellT {E : GlobularExtension} {p p' : ParallelPair E} (h : p = p')
    (φ : Filler E p) : E.cellT (Filler.ofPairEq h φ).cell = E.cellT φ.cell := by
  subst h
  rfl

section Levels

variable {C D : GlobularExtension} {F : GlobularFunctor C D} {I : Type} {W : WellOrder I}

/-- The globular extension of a presentation at a level (`def:levels-chain-ext`, part (1)). For a
presentation `P` of length `I` of `F : C → D`, it is the stage `E_s` of the chain of `P` at the
level of a stage `s`, and `E_⊤ = D` at the top. -/
def levObj (P : TRelCellular W F) : Level I → GlobularExtension
  | .stage s => P.tower.chain.obj s
  | .top => D

/-- The morphism of a presentation from one level to another (`def:levels-chain-ext`, part (2)).
For a presentation `P` of length `I` of `F : C → D`, with chain `(E_s, F_{s,s'})` and legs `λ_s`,
and levels `u ≤ u'`, it is the morphism `F_{u,u'} : E_u → E_{u'}`: the morphism `F_{s,s'}` of the
chain for two stages `s ≤ s'`, the leg `λ_s : E_s → D` from a stage `s` to the top, and the
identity of `D` from the top to itself. These are all the cases, since the top lies at or below no
stage. -/
def levMap (P : TRelCellular W F) :
    {u u' : Level I} → Level.le W u u' → GlobularFunctor (levObj P u) (levObj P u')
  | .stage _, .stage _, h => P.tower.chain.map h
  | .stage s, .top, _ => P.cocone.leg s
  | .top, .top, _ => GlobularFunctor.id D
  | .top, .stage _, h => False.elim h

/-- The morphism of a presentation from a level to itself is the identity (`lem:levels-chain-ext`,
part (1)): for a presentation `P` of length `I` of `F : C → D` and a level `u`,
`F_{u,u} = id_{E_u}`. -/
theorem levMap_refl (P : TRelCellular W F) :
    ∀ (u : Level I) (h : Level.le W u u), levMap P h = GlobularFunctor.id (levObj P u)
  | .stage s, h => P.tower.chain.map_refl s h
  | .top, _ => rfl

/-- The morphisms of a presentation between its levels compose (`lem:levels-chain-ext`, part (2)):
for a presentation `P` of length `I` of `F : C → D` and levels `u ≤ u' ≤ u''`,
`F_{u',u''} ∘ F_{u,u'} = F_{u,u''}`. For three stages this is the composition law of the chain of
`P`; for two stages `s ≤ s'` and the top it is the cocone equation `λ_{s'} ∘ F_{s,s'} = λ_s`; when
`u'` is the top, both sides are `F_{u,⊤}`; the cases in which a hypothesis reads `⊤ ≤ s` for a
stage `s` are impossible. -/
theorem levMap_comp (P : TRelCellular W F) :
    ∀ {u u' u'' : Level I} (h₁ : Level.le W u u') (h₂ : Level.le W u' u'')
      (h₃ : Level.le W u u''), GlobularFunctor.comp (levMap P h₂) (levMap P h₁) = levMap P h₃
  | .stage _, .stage _, .stage _, h₁, h₂, h₃ => P.tower.chain.map_comp h₁ h₂ h₃
  | .stage _, .stage _, .top, h₁, _, _ => P.cocone.leg_map h₁
  | .stage _, .top, .top, _, _, _ => rfl
  | .top, .top, .top, _, _, _ => rfl
  | .stage _, .top, .stage _, _, h₂, _ => False.elim h₂
  | .top, .stage _, _, h₁, _, _ => False.elim h₁
  | .top, .top, .stage _, _, h₂, _ => False.elim h₂

/-- The source stage of a generator lies at or below every level at or above its stage. For a
presentation `P` of length `I` of `F : C → D`, a generator `g` of its tower adjoined at `a ∈ I`,
and a level `u` with `a ≤ u`, the source stage satisfies `src(g) ≤ u`, since `src(g) < a`. It has
no blueprint node of its own: it is the first sentence of the proof of `def:rounds-ext-step`. -/
theorem srcLe (P : TRelCellular W F) (g : P.tower.Gen) {u : Level I}
    (h : Level.le W (.stage (some g.1)) u) :
    Level.le W (.stage (P.tower.src g.1 g.2)) u := by
  have hsa : Level.le W (.stage (P.tower.src g.1 g.2)) (.stage (some g.1)) :=
    W.stages.le_of_lt (P.tower.src_lt g.1 g.2)
  exact Level.le_trans W hsa h

end Levels

end HomotopyHypothesis.Globular
