import HomotopyHypothesis.Transfinite.ExtLevels
import HomotopyHypothesis.Composites.Insert
import HomotopyHypothesis.Cellular.FillingIso
import HomotopyHypothesis.Globular.FillerCast

/-!
# The rounds of a presentation of a morphism of globular extensions: one round to the next

Let `I` be a well-ordered set, `F : C → D` a morphism of globular extensions and `P` a
presentation of length `I` of `F` as a relative cellular morphism, with the globular extensions
`E_u` and the morphisms `F_{u,u'}` at its levels (`def:levels-chain-ext`,
`Transfinite/ExtLevels.lean`). A generator `g` of `P` is adjoined at `st(g) ∈ I`; it has a
source stage `src(g) < st(g)`, a parallel pair `p_g` of `E_{src(g)}` and a filler `h_g` in
`E_{st(g)}` of `F_{src(g),st(g)}(p_g)`.

This file defines the rounds of `P`, round `0`, the generators new at a round, and the step, the
transitions and the morphisms to the levels of the next round. It formalizes, in the blueprint
section "The rounds" (`sec:transfinite-rounds`), the definitions `def:rounds-ext` (`Round`,
`Round.zero`), `def:rounds-ext-new` (`Round.New`, `Round.q`, `Round.Index`),
`def:rounds-ext-step` (`Round.pairs`, `Round.nextB`, `Round.ι`, `Round.φ`, `Round.K`) and
`def:rounds-ext-next-maps` (`Round.raise`, `Round.kT`, `Round.nextT`, `Round.kPi`,
`Round.nextPi`). The laws of the next round, the next round itself and the rounds `S_n` are in
`Transfinite/ExtRoundsLaws.lean`.

A round `S` (`Round P`) consists of a globular extension `B^u` at every level `u`, transitions
`t^{u,u'} : B^u → B^{u'}` for levels `u ≤ u'` that form a chain indexed by the levels, morphisms
`π^u : B^u → E_u` with `π^{u'} ∘ t^{u,u'} = F_{u,u'} ∘ π^u`, and the set `Adj(S)` of the
generators adjoined before `S` (the predicate `Done`). Round `0` is `C` at every level, with
identity transitions, `π^u = F_{*,u}` and no generator adjoined.

A generator `g` is new at `S` if `g ∉ Adj(S)` and `p_g = π^{src(g)}(q)` for a parallel pair `q`
of `B^{src(g)}`; such a pair `q_g` is chosen. The pair is lifted at the source stage, not only
after the leg into the target (`rem:rounds-source`). At a level `u`, the step `b^u : B^u → B^u_+`
of `S` is the chosen filling extension of the pairs `t^{src(g),u}(q_g)`, for the generators `g`
new at `S` with `st(g) ≤ u` (the set `N_u(S)`); it adjoins exactly fillers `φ^u_g` of the image
pairs (`thm:filling-exists`, as chosen in `Cellular/ChosenFilling.lean`). The transitions
`t^{u,u'}_+` and the morphisms `π^u_+` of the next round are then given by the filling property
of `b^u` (`def:is-filling-by`):
* `t^{u,u'}_+ : B^u_+ → B^{u'}_+` extends `b^{u'} ∘ t^{u,u'}` along `b^u`, carrying `φ^u_g` to
  `φ^{u'}_g`; this uses the equation `t^{src(g),u'}(q_g) = t^{u,u'}(t^{src(g),u}(q_g))`
  (`Round.pairs_raise`);
* `π^u_+ : B^u_+ → E_u` extends `π^u` along `b^u`, carrying `φ^u_g` to `F_{st(g),u}(h_g)`; this
  uses the equation `F_{st(g),u}(F_{src(g),st(g)}(p_g)) = π^u(t^{src(g),u}(q_g))`
  (`Round.pairs_pi`).

Fillers are carried along these equations of parallel pairs by `Filler.ofPairEq` and
`Filler.toComp`, with their cells unchanged (`rem:filler-moves`), and every condition on fillers
is stated as an equation of packaged cells, through the packaged form of the extension condition
(`extends_iff_cellT`, `rem:extends-packaged`). The same construction for a presentation of a
morphism of models, with chosen attachments of cells in place of chosen filling extensions, is in
`Transfinite/ModelRounds.lean`.

## Background

Recall from `Cellular/ChosenFilling.lean` that, for a globular extension `E` and a family of
parallel pairs `p_j` of `E`, `chosenFillExt pair` is a globular extension with a morphism
`chosenFillGlobular pair` from `E` and fillers `chosenFillFiller pair j` of the image pairs of the
`p_j`, such that the morphism adjoins exactly these fillers (`isFillingBy_chosenFillGlobular`);
all three are chosen from the existence of filling extensions (`exists_filling`,
`thm:filling-exists`; `def:chosen-filling`).

Recall from `Cellular/Filling.lean` that filler data `K` over a morphism `G : A → B`
(`FillerData G`, `def:filler-data`) consist of an index set `K.Index`, parallel pairs `K.pair j`
of `A` and fillers `K.filler j` in `B` of their images; that a family of fillers for `K` along a
morphism `G' : A → Y` (`FillerFamily K G'`, `def:filler-family`) is a filler in `Y` of
`G'(K.pair j)` for every `j`; that `Extends K k U` says that `U : B → Y` extends `G'` along `G`,
carrying the fillers of `K` to the family `k` (`def:extends`); and that `G` adjoins exactly the
fillers of `K` (`IsFillingBy K`, `def:is-filling-by`) when for every such `G'` and `k` a morphism
`U` with `Extends K k U` exists and is unique. Recall from `Cellular/FillingIso.lean` that
`Extends K k U` holds if and only if `U ∘ G = G'` and, for every `j`, the packaged cells of
`U(K.filler j)` and of `k j` are equal (`extends_iff_cellT`, `rem:extends-packaged`).

Recall from `Globular/Cell.lean` that `Filler.map U φ` is the image filler `U(φ)` of the image pair
`U(p)` (`def:image-filler`); from `Globular/FillerCast.lean` that `Filler.toComp` reads a filler of
an iterated image pair `A(B(p))` as a filler of the image of `p` under `A ∘ B`, with the same cell
(`def:filler-composite-image`); and from `Globular/CellTriple.lean` that the packaged cell
`E.cellT c` of an `n`-cell `c` of `E` at an object `y` is the triple `(n, y, c)`
(`rem:packaged-cells`). The globular extensions and morphisms at the levels (`levObj`, `levMap`),
the image pair under a composite (`ParallelPair.map_comp'`), fillers carried along an equation of
parallel pairs (`Filler.ofPairEq`) and the bound `src(g) ≤ u` (`srcLe`) are those of
`Transfinite/ExtLevels.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Rounds

variable {C D : GlobularExtension} {F : GlobularFunctor C D} {I : Type} {W : WellOrder I}

/-- A round of a presentation (`def:rounds-ext`, part (1)). For a presentation `P` of length `I`
of `F : C → D`, with the globular extensions `E_u` and morphisms `F_{u,u'}` at its levels, a round
consists of a globular extension `B^u` at every level `u` (`B`); transitions
`t^{u,u'} : B^u → B^{u'}` for levels `u ≤ u'` (`t`) with `t^{u,u} = id` (`t_refl`) and
`t^{u',u''} ∘ t^{u,u'} = t^{u,u''}` (`t_comp`); morphisms `π^u : B^u → E_u` (`π`) with
`π^{u'} ∘ t^{u,u'} = F_{u,u'} ∘ π^u` (`π_nat`); and the set `Adj(S)` of the generators of `P`
adjoined before the round (`Done`). -/
structure Round (P : TRelCellular W F) : Type 1 where
  B : Level I → GlobularExtension
  t : {u u' : Level I} → Level.le W u u' → GlobularFunctor (B u) (B u')
  t_refl : ∀ (u : Level I) (h : Level.le W u u), t h = GlobularFunctor.id (B u)
  t_comp : ∀ {u u' u'' : Level I} (h₁ : Level.le W u u') (h₂ : Level.le W u' u'')
    (h₃ : Level.le W u u''), GlobularFunctor.comp (t h₂) (t h₁) = t h₃
  π : (u : Level I) → GlobularFunctor (B u) (levObj P u)
  π_nat : ∀ {u u' : Level I} (h : Level.le W u u'),
    GlobularFunctor.comp (π u') (t h) = GlobularFunctor.comp (levMap P h) (π u)
  Done : P.tower.Gen → Prop

variable {P : TRelCellular W F}

/-- Round `0` (`def:rounds-ext`, part (2)). For a presentation `P` of length `I` of `F : C → D`, the
round with `B^u = C` and `π^u = F_{*,u} : C → E_u` at every level `u`, identity transitions, and
no generator adjoined before it. The condition on the `π^u` is the composition law
`F_{u,u'} ∘ F_{*,u} = F_{*,u'}` of `lem:levels-chain-ext`. -/
def Round.zero (P : TRelCellular W F) : Round P where
  B _ := C
  t _ := GlobularFunctor.id C
  t_refl _ _ := rfl
  t_comp _ _ _ := rfl
  π u := levMap P (Level.base_le W u)
  π_nat {u u'} h := (levMap_comp P (Level.base_le W u) h (Level.base_le W u')).symm
  Done _ := False

/-- The generators new at a round (`def:rounds-ext-new`, part (1)). For a round `S` and a generator
`g` of `P`, with source stage `src(g)` and pair `p_g`: `g ∉ Adj(S)` and `p_g = π^{src(g)}(q)` for
some parallel pair `q` of `B^{src(g)}`. -/
def Round.New (S : Round P) (g : P.tower.Gen) : Prop :=
  ¬ S.Done g ∧ ∃ q : ParallelPair (S.B (.stage (P.tower.src g.1 g.2))),
    ParallelPair.map (S.π (.stage (P.tower.src g.1 g.2))) q = P.tower.pair g.1 g.2

/-- The chosen pair of a new generator (`def:rounds-ext-new`, part (2)). For a round `S` and a
generator `g` new at `S`, a parallel pair `q_g` of `B^{src(g)}` with `π^{src(g)}(q_g) = p_g`,
chosen. -/
noncomputable def Round.q (S : Round P) (g : P.tower.Gen) (h : S.New g) :
    ParallelPair (S.B (.stage (P.tower.src g.1 g.2))) :=
  Classical.choose h.2

/-- The chosen pair of a new generator lies over its pair: for a round `S` and a generator `g` new
at `S`, `π^{src(g)}(q_g) = p_g`. This is the property of the choice in `def:rounds-ext-new`, part
(2); it has no blueprint node of its own. -/
theorem Round.q_spec (S : Round P) (g : P.tower.Gen) (h : S.New g) :
    ParallelPair.map (S.π (.stage (P.tower.src g.1 g.2))) (S.q g h) = P.tower.pair g.1 g.2 :=
  Classical.choose_spec h.2

/-- The set `N_u(S)` of the generators new at a round at or below a level (`def:rounds-ext-new`,
part (3)): for a round `S` and a level `u`, the generators `g` new at `S` with `st(g) ≤ u`. -/
def Round.Index (S : Round P) (u : Level I) : Type :=
  {g : P.tower.Gen // S.New g ∧ Level.le W (.stage (some g.1)) u}

/-- The pair of a new generator at a level (`def:rounds-ext-step`). For a round `S`, a level `u`
and `g ∈ N_u(S)`, the parallel pair `t^{src(g),u}(q_g)` of `B^u`. -/
noncomputable def Round.pairs (S : Round P) (u : Level I) (g : S.Index u) :
    ParallelPair (S.B u) :=
  ParallelPair.map (S.t (srcLe P g.val g.property.2)) (S.q g.val g.property.1)

/-- The target `B^u_+` of the step of a round at a level (`def:rounds-ext-step`). For a round `S`
and a level `u`, the chosen filling extension (`def:chosen-filling`) of `B^u` by the pairs
`t^{src(g),u}(q_g)`, `g ∈ N_u(S)`. -/
noncomputable abbrev Round.nextB (S : Round P) (u : Level I) : GlobularExtension :=
  chosenFillExt (S.pairs u)

/-- The step of a round at a level (`def:rounds-ext-step`). For a round `S` and a level `u`, the
chosen filling morphism `b^u : B^u → B^u_+` for the pairs `t^{src(g),u}(q_g)`, `g ∈ N_u(S)`. -/
noncomputable abbrev Round.ι (S : Round P) (u : Level I) : GlobularFunctor (S.B u) (S.nextB u) :=
  chosenFillGlobular (S.pairs u)

/-- The fillers adjoined by the step of a round at a level (`def:rounds-ext-step`). For a round `S`,
a level `u` and `g ∈ N_u(S)`, the chosen filler `φ^u_g` in `B^u_+` of the image pair
`b^u(t^{src(g),u}(q_g))`. -/
noncomputable abbrev Round.φ (S : Round P) (u : Level I) (g : S.Index u) :
    Filler (S.nextB u) (ParallelPair.map (S.ι u) (S.pairs u g)) :=
  chosenFillFiller (S.pairs u) g

/-- The filler data `K_u(S)` of the step of a round at a level (`def:rounds-ext-step`). For a
round `S` and a level `u`, the filler data over `b^u` (`def:filler-data`) with index set `N_u(S)`,
pairs `t^{src(g),u}(q_g)` and fillers `φ^u_g`. -/
noncomputable abbrev Round.K (S : Round P) (u : Level I) : FillerData (S.ι u) :=
  ⟨S.Index u, S.pairs u, S.φ u⟩

/-- The step of a round at a level adjoins exactly the fillers of `K_u(S)`: for a round `S` and a
level `u`, `b^u` adjoins exactly the fillers `φ^u_g`, `g ∈ N_u(S)` (`def:is-filling-by`). This is
stated in `def:rounds-ext-step`; it has no blueprint node of its own. -/
theorem Round.isFill (S : Round P) (u : Level I) : IsFillingBy (S.K u) :=
  isFillingBy_chosenFillGlobular (S.pairs u)

/-- A generator new at a round at or below a level is so at every higher level
(`def:rounds-ext-next-maps`, first sentence). For a round `S` and levels `u ≤ u'`, every
`g ∈ N_u(S)` lies in `N_{u'}(S)`, since `st(g) ≤ u ≤ u'`. -/
def Round.raise (S : Round P) {u u' : Level I} (h : Level.le W u u') (g : S.Index u) :
    S.Index u' :=
  ⟨g.val, g.property.1, Level.le_trans W g.property.2 h⟩

/-- The pair of a new generator at a higher level is the image of its pair at a lower level. For a
round `S`, levels `u ≤ u'` and `g ∈ N_u(S)`,
`t^{src(g),u'}(q_g) = t^{u,u'}(t^{src(g),u}(q_g))`, by the composition law of the transitions
and `ParallelPair.map_comp'`. It is the first equation of the proof of `def:rounds-ext-next-maps`
and has no blueprint node of its own. -/
theorem Round.pairs_raise (S : Round P) {u u' : Level I} (h : Level.le W u u') (g : S.Index u) :
    S.pairs u' (S.raise h g) = ParallelPair.map (S.t h) (S.pairs u g) := by
  have hs : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) u := srcLe P g.val g.property.2
  have hs' : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) u' :=
    srcLe P g.val (S.raise h g).property.2
  have hc : GlobularFunctor.comp (S.t h) (S.t hs) = S.t hs' := S.t_comp hs h hs'
  have h₁ : ParallelPair.map (S.t hs') (S.q g.val g.property.1)
      = ParallelPair.map (GlobularFunctor.comp (S.t h) (S.t hs)) (S.q g.val g.property.1) :=
    congrArg (fun T => ParallelPair.map T (S.q g.val g.property.1)) hc.symm
  have h₂ : ParallelPair.map (GlobularFunctor.comp (S.t h) (S.t hs)) (S.q g.val g.property.1)
      = ParallelPair.map (S.t h) (ParallelPair.map (S.t hs) (S.q g.val g.property.1)) :=
    ParallelPair.map_comp' (S.t h) (S.t hs) (S.q g.val g.property.1)
  exact Eq.trans h₁ h₂

/-- The family `κ^{u,u'}` (`def:rounds-ext-next-maps`, part (1)). For a round `S` and levels
`u ≤ u'`, the family of fillers for `K_u(S)` along `b^{u'} ∘ t^{u,u'}` (`def:filler-family`)
whose filler at `g ∈ N_u(S)` is `φ^{u'}_g`, carried along the equation of `Round.pairs_raise`
(`def:filler-along-pair-equation`) and read as a filler of the image of `t^{src(g),u}(q_g)` under
`b^{u'} ∘ t^{u,u'}` (`def:filler-composite-image`). -/
noncomputable def Round.kT (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    FillerFamily (S.K u) (GlobularFunctor.comp (S.ι u') (S.t h)) :=
  fun g => Filler.toComp (Filler.ofPairEq (congrArg (ParallelPair.map (S.ι u'))
    (S.pairs_raise h g)) (S.φ u' (S.raise h g)))

/-- The fillers of `κ^{u,u'}` have the cells of the `φ^{u'}_g`: for a round `S`, levels `u ≤ u'`
and `g ∈ N_u(S)`, the filler of `κ^{u,u'}` at `g` and `φ^{u'}_g` have the same packaged cell
(`rem:packaged-cells`). It serves the proof of `def:rounds-ext-next-maps` and has no blueprint
node of its own. -/
theorem Round.kT_cellT (S : Round P) {u u' : Level I} (h : Level.le W u u') (g : S.Index u) :
    (S.nextB u').cellT (S.kT h g).cell = (S.nextB u').cellT (S.φ u' (S.raise h g)).cell :=
  Filler.ofPairEq_cellT (congrArg (ParallelPair.map (S.ι u')) (S.pairs_raise h g))
    (S.φ u' (S.raise h g))

/-- The transition `t^{u,u'}_+ : B^u_+ → B^{u'}_+` of the next round (`def:rounds-ext-next-maps`,
part (1)). For a round `S` and levels `u ≤ u'`, a morphism that extends `b^{u'} ∘ t^{u,u'}` along
`b^u`, carrying the fillers of `K_u(S)` to `κ^{u,u'}` (`def:extends`); it exists by the filling
property of `b^u` (`def:is-filling-by`) and is chosen. -/
noncomputable def Round.nextT (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    GlobularFunctor (S.nextB u) (S.nextB u') :=
  Classical.choose ((S.isFill u) (S.nextB u') _ (S.kT h)).left

/-- The defining property of the transition of the next round (`def:rounds-ext-next-maps`, part
(1)): for a round `S` and levels `u ≤ u'`, `t^{u,u'}_+` extends `b^{u'} ∘ t^{u,u'}` along `b^u`,
carrying the fillers of `K_u(S)` to `κ^{u,u'}` (`def:extends`). -/
theorem Round.nextT_extends (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    Extends (S.K u) (S.kT h) (S.nextT h) :=
  Classical.choose_spec ((S.isFill u) (S.nextB u') _ (S.kT h)).left

/-- The transition of the next round after the step: for a round `S` and levels `u ≤ u'`,
`t^{u,u'}_+ ∘ b^u = b^{u'} ∘ t^{u,u'}`. This is the first condition of
`def:rounds-ext-next-maps`, part (1), read off through `extends_iff_cellT`
(`rem:extends-packaged`). -/
theorem Round.nextT_ι (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    GlobularFunctor.comp (S.nextT h) (S.ι u) = GlobularFunctor.comp (S.ι u') (S.t h) :=
  ((extends_iff_cellT _ _ _).mp (S.nextT_extends h)).left

/-- The transition of the next round on an adjoined filler: for a round `S`, levels `u ≤ u'` and
`g ∈ N_u(S)`, `t^{u,u'}_+(φ^u_g) = φ^{u'}_g` as packaged cells (`rem:packaged-cells`). This is
the second condition of `def:rounds-ext-next-maps`, part (1), read off through
`extends_iff_cellT` (`rem:extends-packaged`). -/
theorem Round.nextT_φ (S : Round P) {u u' : Level I} (h : Level.le W u u') (g : S.Index u) :
    (S.nextB u').cellT ((S.nextT h).cell (S.φ u g).cell)
      = (S.nextB u').cellT (S.φ u' (S.raise h g)).cell := by
  have h₁ : (S.nextB u').cellT ((S.nextT h).cell (S.φ u g).cell)
      = (S.nextB u').cellT (S.kT h g).cell :=
    ((extends_iff_cellT _ _ _).mp (S.nextT_extends h)).right g
  exact Eq.trans h₁ (S.kT_cellT h g)

/-- The image of the pair of a generator at a level is the image of its pair in the round. For a
round `S`, a level `u` and `g ∈ N_u(S)`,
`F_{st(g),u}(F_{src(g),st(g)}(p_g)) = π^u(t^{src(g),u}(q_g))`: both sides equal
`F_{src(g),u}(p_g)`, the left one by `lem:levels-chain-ext`, the right one by
`π^{src(g)}(q_g) = p_g` and the equation `π^u ∘ t^{src(g),u} = F_{src(g),u} ∘ π^{src(g)}` of the
round. It is the displayed equation of the proof of `def:rounds-ext-next-maps` and has no
blueprint node of its own. -/
theorem Round.pairs_pi (S : Round P) (u : Level I) (g : S.Index u) :
    ParallelPair.map (levMap P g.property.2)
        (ParallelPair.map (P.tower.chain.map (W.stages.le_of_lt (P.tower.src_lt g.val.1 g.val.2)))
          (P.tower.pair g.val.1 g.val.2))
      = ParallelPair.map (S.π u) (S.pairs u g) := by
  have hs : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) u := srcLe P g.val g.property.2
  have hsa : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) (.stage (some g.val.1)) :=
    W.stages.le_of_lt (P.tower.src_lt g.val.1 g.val.2)
  refine Eq.trans (ParallelPair.map_comp' (levMap P g.property.2) (levMap P hsa) _).symm ?_
  refine Eq.trans (congrArg (fun T => ParallelPair.map T (P.tower.pair g.val.1 g.val.2))
    (levMap_comp P hsa g.property.2 hs)) ?_
  refine Eq.trans (congrArg (ParallelPair.map (levMap P hs))
    (S.q_spec g.val g.property.1).symm) ?_
  refine Eq.trans (ParallelPair.map_comp' (levMap P hs) (S.π _) _).symm ?_
  refine Eq.trans (congrArg (fun T => ParallelPair.map T (S.q g.val g.property.1))
    (S.π_nat hs).symm) ?_
  exact ParallelPair.map_comp' (S.π u) (S.t hs) _

/-- The family `κ^u` (`def:rounds-ext-next-maps`, part (2)). For a round `S` and a level `u`, the
family of fillers for `K_u(S)` along `π^u` (`def:filler-family`) whose filler at `g ∈ N_u(S)` is
the image filler `F_{st(g),u}(h_g)` (`def:image-filler`), carried along the equation of
`Round.pairs_pi` (`def:filler-along-pair-equation`). -/
noncomputable def Round.kPi (S : Round P) (u : Level I) : FillerFamily (S.K u) (S.π u) :=
  fun g => Filler.ofPairEq (S.pairs_pi u g)
    (Filler.map (levMap P g.property.2) (P.tower.filler g.val.1 g.val.2))

/-- The morphism `π^u_+ : B^u_+ → E_u` of the next round to a level (`def:rounds-ext-next-maps`,
part (2)). For a round `S` and a level `u`, a morphism that extends `π^u` along `b^u`, carrying
the fillers of `K_u(S)` to `κ^u` (`def:extends`); it exists by the filling property of `b^u`
(`def:is-filling-by`) and is chosen. -/
noncomputable def Round.nextPi (S : Round P) (u : Level I) :
    GlobularFunctor (S.nextB u) (levObj P u) :=
  Classical.choose ((S.isFill u) (levObj P u) (S.π u) (S.kPi u)).left

/-- The defining property of the morphism of the next round to a level (`def:rounds-ext-next-maps`,
part (2)): for a round `S` and a level `u`, `π^u_+` extends `π^u` along `b^u`, carrying the
fillers of `K_u(S)` to `κ^u` (`def:extends`). -/
theorem Round.nextPi_extends (S : Round P) (u : Level I) :
    Extends (S.K u) (S.kPi u) (S.nextPi u) :=
  Classical.choose_spec ((S.isFill u) (levObj P u) (S.π u) (S.kPi u)).left

/-- The morphism of the next round to a level after the step: for a round `S` and a level `u`,
`π^u_+ ∘ b^u = π^u`. This is the first condition of `def:rounds-ext-next-maps`, part (2), read off
through `extends_iff_cellT` (`rem:extends-packaged`). -/
theorem Round.nextPi_ι (S : Round P) (u : Level I) :
    GlobularFunctor.comp (S.nextPi u) (S.ι u) = S.π u :=
  ((extends_iff_cellT _ _ _).mp (S.nextPi_extends u)).left

/-- The morphism of the next round to a level on an adjoined filler: for a round `S`, a level `u`
and `g ∈ N_u(S)`, `π^u_+(φ^u_g) = F_{st(g),u}(h_g)` as packaged cells (`rem:packaged-cells`). This
is the second condition of `def:rounds-ext-next-maps`, part (2), read off through
`extends_iff_cellT` (`rem:extends-packaged`). -/
theorem Round.nextPi_φ (S : Round P) (u : Level I) (g : S.Index u) :
    (levObj P u).cellT ((S.nextPi u).cell (S.φ u g).cell)
      = (levObj P u).cellT
          ((levMap P g.property.2).cell (P.tower.filler g.val.1 g.val.2).cell) := by
  have h₁ : (levObj P u).cellT ((S.nextPi u).cell (S.φ u g).cell)
      = (levObj P u).cellT (S.kPi u g).cell :=
    ((extends_iff_cellT _ _ _).mp (S.nextPi_extends u)).right g
  have h₂ : (levObj P u).cellT (S.kPi u g).cell
      = (levObj P u).cellT ((levMap P g.property.2).cell (P.tower.filler g.val.1 g.val.2).cell) :=
    Filler.ofPairEq_cellT (S.pairs_pi u g)
      (Filler.map (levMap P g.property.2) (P.tower.filler g.val.1 g.val.2))
  exact Eq.trans h₁ h₂

end Rounds

end HomotopyHypothesis.Globular
