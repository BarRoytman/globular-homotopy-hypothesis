import HomotopyHypothesis.Transfinite.ModelLevels

/-!
# The rounds of a presentation of a morphism of models: one round to the next

Let `E` be a globular extension, `I` a well-ordered set, `i : X → X'` a morphism of models of `E`
and `P` a presentation of length `I` of `i` as a relative cell complex
(`def:transfinite-rel-cell-complex`), with the models `X^{(u)}` and the morphisms `i_{u,u'}` at its
levels (`def:levels-chain-model`, `Transfinite/ModelLevels.lean`). A cell `g` of `P` is attached
at `st(g) ∈ I`; it has a source stage `src(g) < st(g)`, a dimension `dim g`, a boundary datum
`β_g` of dimension `dim g` of `X^{(src(g))}`, and a cell `c_g` of `X^{(st(g))}` with
`∂c_g = i_{src(g),st(g)}(β_g)`.

This file defines the rounds of `P`, round `0`, the cells new at a round, and the step, the
transitions and the morphisms to the levels of the next round. It formalizes, in the blueprint
section "The rounds" (`sec:transfinite-rounds`), the definitions `def:rounds-model` (`Round`,
`Round.zero`), `def:rounds-model-new` (`Round.New`, `Round.q`, `Round.Index`),
`def:rounds-model-step` (`Round.cells`, `Round.nextB`, `Round.ι`, `Round.c`) and
`def:rounds-model-next-maps` (`Round.nextT`, `Round.nextPi`, `Round.raise`). The laws of the next
round, the next round itself and the rounds `S_n` are in `Transfinite/ModelRoundsLaws.lean`.

A round `S` consists of a model `B^{(u)}` at every level `u`, transitions
`t^{u,u'} : B^{(u)} → B^{(u')}` that form a chain indexed by the levels, morphisms
`π^u : B^{(u)} → X^{(u)}` with `π^{u'} ∘ t^{u,u'} = i_{u,u'} ∘ π^u`, and the set `Adj(S)` of the
cells of `P` attached before `S` (the predicate `Done`). Round `0` is `X` at every level, with
identity transitions, `π^u = i_{*,u}` and no cell attached.

A cell `g` is new at `S` if `g ∉ Adj(S)` and `β_g = π^{src(g)}(β)` for a boundary datum `β` of
`B^{(src(g))}`; such a boundary datum `q_g` is chosen. It lies over `β_g` at the level of the
source stage, not only after the leg into the target (`rem:rounds-source`): the boundary
computation for `π^u_+` below uses the equation `π^{src(g)}(q_g) = β_g` in `X^{(src(g))}`. At a
level `u`, the cell data `K_u(S)` on `B^{(u)}` have the set `N_u(S)` of the cells `g` new at `S`
with `st(g) ≤ u`, the dimensions `dim g` and the boundary data `t^{src(g),u}(q_g)`; the step
`b^u : B^{(u)} → B^{(u,+)}` is the chosen attachment of `K_u(S)`, with attached cells `ζ^u_g`. The
transitions and the morphisms to the levels of the next round are the morphisms out of the
attachment `b^u` (`def:attachment-lift`):
* `t^{u,u'}_+ : B^{(u,+)} → B^{(u',+)}` with `t^{u,u'}_+ ∘ b^u = b^{u'} ∘ t^{u,u'}` and
  `t^{u,u'}_+(ζ^u_g) = ζ^{u'}_g`;
* `π^u_+ : B^{(u,+)} → X^{(u)}` with `π^u_+ ∘ b^u = π^u` and `π^u_+(ζ^u_g) = i_{st(g),u}(c_g)`.
The prescribed cells have the boundary data that `def:attachment-lift` asks for
(`Round.nextT_bdry`, `Round.nextPi_bdry`). For models no packaged cells are needed
(`rem:rounds-encoding`).

## Background

Recall from `Globular/PresheafCell.lean` that the `n`-cells of a presheaf `X` are `X.Cell n`
(`def:presheaf-cell`), its boundary data of dimension `n` are `X.Bdry n` (`def:presheaf-bdry`),
the boundary datum `∂z` of an `n`-cell `z` is `X.bdryOf n z` (`def:presheaf-bdry-of`), and the
image of a boundary datum `β` under a morphism `g` is `Presheaf.Bdry.map g n β`
(`def:presheaf-bdry-map`). Recall from `Models/Attach.lean` that, for a morphism `j : Y → Y'` that
attaches cells `z_a` along cell data `L` (`h : IsAttachment j L z`, `def:is-attachment`), a
morphism of models `g : Y → Z` and cells `w_a` of `Z` with boundary datum `g(L.bdry a)`, the
morphism `h.lift Z g w _ : Y' → Z` is the one with `lift ∘ j = g` (`IsAttachment.lift_comp`) and
`lift(z_a) = w_a` (`IsAttachment.lift_cell`) (`def:attachment-lift`, `lem:attachment-lift`). The
levels, `levObj`, `levMap`, `srcLe` and the chosen attachments are those of
`Transfinite/ModelLevels.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'} {I : Type}
  {W : WellOrder I}

/-- A round of a presentation of a morphism of models (`def:rounds-model`, part (1)). For a
presentation `P` of length `I` of `i : X → X'`, with the models `X^{(u)}` and morphisms `i_{u,u'}`
at its levels, a round consists of a model `B^{(u)}` at every level `u` (`B`); transitions
`t^{u,u'} : B^{(u)} → B^{(u')}` for levels `u ≤ u'` (`t`) with `t^{u,u} = id` (`t_refl`) and
`t^{u',u''} ∘ t^{u,u'} = t^{u,u''}` (`t_comp`); morphisms of models `π^u : B^{(u)} → X^{(u)}` (`π`)
with `π^{u'} ∘ t^{u,u'} = i_{u,u'} ∘ π^u` (`π_nat`); and the set `Adj(S)` of the cells of `P`
attached before the round (`Done`). -/
structure Round (P : TRelCellComplex W i) : Type 1 where
  B : Level I → Mod E
  t : {u u' : Level I} → Level.le W u u' → (modelCat E).Hom (B u) (B u')
  t_refl : ∀ (u : Level I) (h : Level.le W u u), t h = (modelCat E).id (B u)
  t_comp : ∀ {u u' u'' : Level I} (h₁ : Level.le W u u') (h₂ : Level.le W u' u'')
    (h₃ : Level.le W u u''), (modelCat E).comp (t h₂) (t h₁) = t h₃
  π : (u : Level I) → (modelCat E).Hom (B u) (levObj P u)
  π_nat : ∀ {u u' : Level I} (h : Level.le W u u'),
    (modelCat E).comp (π u') (t h) = (modelCat E).comp (levMap P h) (π u)
  Done : P.Idx → Prop

variable {P : TRelCellComplex W i}

/-- Round `0` (`def:rounds-model`, part (2)). For a presentation `P` of length `I` of `i : X → X'`,
the round with `B^{(u)} = X` and `π^u = i_{*,u} : X → X^{(u)}` at every level `u`, identity
transitions, and no cell attached before it. The condition on the `π^u` is the composition law
`i_{u,u'} ∘ i_{*,u} = i_{*,u'}` of `lem:levels-chain-model`. -/
def Round.zero (P : TRelCellComplex W i) : Round P where
  B _ := X
  t _ := (modelCat E).id X
  t_refl _ _ := rfl
  t_comp _ _ _ := rfl
  π u := levMap P (Level.base_le W u)
  π_nat {u u'} h := (levMap_comp P (Level.base_le W u) h (Level.base_le W u')).symm
  Done _ := False

/-- The cells new at a round (`def:rounds-model-new`, part (1)). For a round `S` and a cell `g` of
`P`, with source stage `src(g)`, dimension `dim g` and boundary datum `β_g`: `g ∉ Adj(S)` and
`β_g = π^{src(g)}(β)` for some boundary datum `β` of dimension `dim g` of `B^{(src(g))}`. -/
def Round.New (S : Round P) (g : P.Idx) : Prop :=
  ¬ S.Done g ∧ ∃ β : (S.B (.stage (P.tower.src g.1 g.2))).val.Bdry (P.tower.dim g.1 g.2),
    Presheaf.Bdry.map (S.π (.stage (P.tower.src g.1 g.2))) (P.tower.dim g.1 g.2) β
      = P.tower.bdry g.1 g.2

/-- The chosen boundary datum of a new cell (`def:rounds-model-new`, part (2)). For a round `S` and
a cell `g` new at `S`, a boundary datum `q_g` of dimension `dim g` of `B^{(src(g))}` with
`π^{src(g)}(q_g) = β_g`, chosen. -/
noncomputable def Round.q (S : Round P) (g : P.Idx) (h : S.New g) :
    (S.B (.stage (P.tower.src g.1 g.2))).val.Bdry (P.tower.dim g.1 g.2) :=
  Classical.choose h.2

/-- The chosen boundary datum of a new cell lies over its boundary datum: for a round `S` and a cell
`g` new at `S`, `π^{src(g)}(q_g) = β_g`. This is the property of the choice in
`def:rounds-model-new`, part (2); it has no blueprint node of its own. -/
theorem Round.q_spec (S : Round P) (g : P.Idx) (h : S.New g) :
    Presheaf.Bdry.map (S.π (.stage (P.tower.src g.1 g.2))) (P.tower.dim g.1 g.2) (S.q g h)
      = P.tower.bdry g.1 g.2 :=
  Classical.choose_spec h.2

/-- The set `N_u(S)` of the cells new at a round at or below a level (`def:rounds-model-new`, part
(3)): for a round `S` and a level `u`, the cells `g` new at `S` with `st(g) ≤ u`. -/
def Round.Index (S : Round P) (u : Level I) : Type :=
  {g : P.Idx // S.New g ∧ Level.le W (.stage (some g.1)) u}

/-- The cell data `K_u(S)` of the step of a round at a level (`def:rounds-model-step`). For a round
`S` and a level `u`, the cell data on `B^{(u)}` with the set `N_u(S)`, and at `g ∈ N_u(S)` the
dimension `dim g` and the boundary datum `t^{src(g),u}(q_g)`; the transition is defined since
`src(g) ≤ u` (`srcLe`). -/
noncomputable def Round.cells (S : Round P) (u : Level I) : CellData (S.B u).val where
  Index := S.Index u
  dim g := P.tower.dim g.val.1 g.val.2
  bdry g := Presheaf.Bdry.map (S.t (srcLe P g.val g.property.2)) (P.tower.dim g.val.1 g.val.2)
    (S.q g.val g.property.1)

/-- The target `B^{(u,+)}` of the step of a round at a level (`def:rounds-model-step`): for a round
`S` and a level `u`, the model of the chosen attachment of `K_u(S)` to `B^{(u)}`. -/
noncomputable abbrev Round.nextB (S : Round P) (u : Level I) : Mod E :=
  chosenAttachModel (S.B u) (S.cells u)

/-- The step `b^u : B^{(u)} → B^{(u,+)}` of a round at a level (`def:rounds-model-step`): the
morphism of the chosen attachment of `K_u(S)` to `B^{(u)}`. -/
noncomputable abbrev Round.ι (S : Round P) (u : Level I) :
    (modelCat E).Hom (S.B u) (S.nextB u) :=
  chosenAttachIncl (S.B u) (S.cells u)

/-- The cells `ζ^u_g` attached by the step of a round at a level (`def:rounds-model-step`). For a
round `S`, a level `u` and `g ∈ N_u(S)`, the chosen attached cell of `B^{(u,+)}`, of dimension
`dim g`. -/
noncomputable abbrev Round.c (S : Round P) (u : Level I) (g : (S.cells u).Index) :
    (S.nextB u).val.Cell ((S.cells u).dim g) :=
  chosenAttachCell (S.B u) (S.cells u) g

/-- The step of a round at a level attaches the cells `ζ^u_g`: for a round `S` and a level `u`,
`b^u` attaches the cells `ζ^u_g`, `g ∈ N_u(S)`, to `B^{(u)}` along `K_u(S)`
(`def:is-attachment`). This is stated in `def:rounds-model-step`; it has no blueprint node of its
own. -/
theorem Round.isAtt (S : Round P) (u : Level I) : IsAttachment (S.ι u) (S.cells u) (S.c u) :=
  isAttachment_chosen (S.B u) (S.cells u)

/-- A cell new at a round at or below a level is so at every higher level
(`def:rounds-model-next-maps`, first sentence). For a round `S` and levels `u ≤ u'`, every
`g ∈ N_u(S)` lies in `N_{u'}(S)`, since `st(g) ≤ u ≤ u'`. -/
def Round.raise (S : Round P) {u u' : Level I} (h : Level.le W u u') (g : (S.cells u).Index) :
    (S.cells u').Index :=
  ⟨g.val, g.property.1, Level.le_trans W g.property.2 h⟩

/-- The cells prescribed for the transition of the next round have the required boundaries. For a
round `S`, levels `u ≤ u'` and `g ∈ N_u(S)`, `∂ζ^{u'}_g = (b^{u'} ∘ t^{u,u'})(t^{src(g),u}(q_g))`:
both sides equal `b^{u'}(t^{src(g),u'}(q_g))`, the left one because `b^{u'}` attaches `ζ^{u'}_g`
along that boundary datum, the right one by `t^{u,u'} ∘ t^{src(g),u} = t^{src(g),u'}`. It is the
displayed equation for part (1) of the proof of `def:rounds-model-next-maps` and has no blueprint
node of its own. -/
theorem Round.nextT_bdry (S : Round P) {u u' : Level I} (h : Level.le W u u')
    (g : (S.cells u).Index) :
    (S.nextB u').val.bdryOf ((S.cells u).dim g) (S.c u' (S.raise h g))
      = Presheaf.Bdry.map ((modelCat E).comp (S.ι u') (S.t h)) ((S.cells u).dim g)
          ((S.cells u).bdry g) := by
  have hs : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) u := srcLe P g.val g.property.2
  have hs' : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) u' :=
    srcLe P g.val (S.raise h g).property.2
  have ht : (modelCat E).comp (S.t h) (S.t hs) = S.t hs' := S.t_comp hs h hs'
  refine Eq.trans ((S.isAtt u').bdry_cell (S.raise h g)) ?_
  refine Eq.trans ?_ (Presheaf.Bdry.map_comp (S.ι u') (S.t h) _ _).symm
  refine congrArg (Presheaf.Bdry.map (S.ι u') _) ?_
  refine Eq.trans ?_ (Presheaf.Bdry.map_comp (S.t h) (S.t hs) _ _)
  exact congrArg (fun t => Presheaf.Bdry.map t _ (S.q g.val g.property.1)) ht.symm

/-- The transition `t^{u,u'}_+ : B^{(u,+)} → B^{(u',+)}` of the next round
(`def:rounds-model-next-maps`, part (1)). For a round `S` and levels `u ≤ u'`, the morphism out of
the attachment `b^u` given by `b^{u'} ∘ t^{u,u'}` and the cells `ζ^{u'}_g`
(`IsAttachment.lift`, `def:attachment-lift`): the only morphism of models with
`t^{u,u'}_+ ∘ b^u = b^{u'} ∘ t^{u,u'}` and `t^{u,u'}_+(ζ^u_g) = ζ^{u'}_g` for every
`g ∈ N_u(S)`. -/
noncomputable def Round.nextT (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    (modelCat E).Hom (S.nextB u) (S.nextB u') :=
  (S.isAtt u).lift (S.nextB u') ((modelCat E).comp (S.ι u') (S.t h))
    (fun g => S.c u' (S.raise h g)) (S.nextT_bdry h)

/-- The transition of the next round after the step: for a round `S` and levels `u ≤ u'`,
`t^{u,u'}_+ ∘ b^u = b^{u'} ∘ t^{u,u'}`, by `lem:attachment-lift` for the morphism of
`def:rounds-model-next-maps`, part (1). -/
theorem Round.nextT_ι (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    (modelCat E).comp (S.nextT h) (S.ι u) = (modelCat E).comp (S.ι u') (S.t h) :=
  (S.isAtt u).lift_comp _ _ _ _

/-- The transition of the next round on the attached cells: for a round `S`, levels `u ≤ u'` and
`g ∈ N_u(S)`, `t^{u,u'}_+(ζ^u_g) = ζ^{u'}_g`, by `lem:attachment-lift` for the morphism of
`def:rounds-model-next-maps`, part (1). -/
theorem Round.nextT_c (S : Round P) {u u' : Level I} (h : Level.le W u u')
    (g : (S.cells u).Index) : (S.nextT h).app _ (S.c u g) = S.c u' (S.raise h g) :=
  (S.isAtt u).lift_cell _ _ _ _ g

/-- The cells prescribed for the morphism of the next round to a level have the required
boundaries. For a round `S`, a level `u` and `g ∈ N_u(S)`,
`∂(i_{st(g),u}(c_g)) = π^u(t^{src(g),u}(q_g))`: both sides equal `i_{src(g),u}(β_g)`, the left one
by the boundary equation `∂c_g = i_{src(g),st(g)}(β_g)` (`def:free-stage-model`, part (1)) and
`i_{st(g),u} ∘ i_{src(g),st(g)} = i_{src(g),u}`, the right one by `π^{src(g)}(q_g) = β_g` and
`π^u ∘ t^{src(g),u} = i_{src(g),u} ∘ π^{src(g)}`. It is the displayed equation for part (2) of the
proof of `def:rounds-model-next-maps` and has no blueprint node of its own. -/
theorem Round.nextPi_bdry (S : Round P) (u : Level I) (g : (S.cells u).Index) :
    (levObj P u).val.bdryOf ((S.cells u).dim g)
        ((levMap P g.property.2).app _ (P.tower.newCell g.val.1 g.val.2))
      = Presheaf.Bdry.map (S.π u) ((S.cells u).dim g) ((S.cells u).bdry g) := by
  have hs : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) u := srcLe P g.val g.property.2
  have hsa : Level.le W (.stage (P.tower.src g.val.1 g.val.2)) (.stage (some g.val.1)) :=
    W.stages.le_of_lt (P.tower.src_lt g.val.1 g.val.2)
  -- First, `∂(i_{st(g),u}(c_g)) = i_{src(g),u}(β_g)`.
  refine Eq.trans (Presheaf.bdryOf_map (levMap P g.property.2) _ _).symm ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (levMap P g.property.2) _)
    ((P.tower.free g.val.1).left g.val.2)) ?_
  refine Eq.trans (Presheaf.Bdry.map_comp (levMap P g.property.2) (levMap P hsa) _ _).symm ?_
  refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _ (P.tower.bdry g.val.1 g.val.2))
    (levMap_comp P hsa g.property.2 hs)) ?_
  -- Then `i_{src(g),u}(β_g) = i_{src(g),u}(π^{src(g)}(q_g)) = π^u(t^{src(g),u}(q_g))`.
  refine Eq.trans (congrArg (Presheaf.Bdry.map (levMap P hs) _)
    (S.q_spec g.val g.property.1).symm) ?_
  refine Eq.trans (Presheaf.Bdry.map_comp (levMap P hs) (S.π _) _ _).symm ?_
  refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _ (S.q g.val g.property.1))
    (S.π_nat hs).symm) ?_
  exact Presheaf.Bdry.map_comp (S.π u) (S.t hs) _ _

/-- The morphism `π^u_+ : B^{(u,+)} → X^{(u)}` of the next round to a level
(`def:rounds-model-next-maps`, part (2)). For a round `S` and a level `u`, the morphism out of the
attachment `b^u` given by `π^u` and the cells `i_{st(g),u}(c_g)` (`IsAttachment.lift`,
`def:attachment-lift`): the only morphism of models with `π^u_+ ∘ b^u = π^u` and
`π^u_+(ζ^u_g) = i_{st(g),u}(c_g)` for every `g ∈ N_u(S)`. -/
noncomputable def Round.nextPi (S : Round P) (u : Level I) :
    (modelCat E).Hom (S.nextB u) (levObj P u) :=
  (S.isAtt u).lift (levObj P u) (S.π u)
    (fun g => (levMap P g.property.2).app _ (P.tower.newCell g.val.1 g.val.2)) (S.nextPi_bdry u)

/-- The morphism of the next round to a level after the step: for a round `S` and a level `u`,
`π^u_+ ∘ b^u = π^u`, by `lem:attachment-lift` for the morphism of `def:rounds-model-next-maps`,
part (2). -/
theorem Round.nextPi_ι (S : Round P) (u : Level I) :
    (modelCat E).comp (S.nextPi u) (S.ι u) = S.π u :=
  (S.isAtt u).lift_comp _ _ _ _

/-- The morphism of the next round to a level on the attached cells: for a round `S`, a level `u`
and `g ∈ N_u(S)`, `π^u_+(ζ^u_g) = i_{st(g),u}(c_g)`, by `lem:attachment-lift` for the morphism of
`def:rounds-model-next-maps`, part (2). -/
theorem Round.nextPi_c (S : Round P) (u : Level I) (g : (S.cells u).Index) :
    (S.nextPi u).app _ (S.c u g)
      = (levMap P g.property.2).app _ (P.tower.newCell g.val.1 g.val.2) :=
  (S.isAtt u).lift_cell _ _ _ _ g

end HomotopyHypothesis.Model
