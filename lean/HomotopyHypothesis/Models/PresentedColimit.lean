import HomotopyHypothesis.Models.PresentedStages
import HomotopyHypothesis.Models.Colimits

/-!
# Models are colimits of presented models over a directed set

This file formalizes the end of the section "Finitely presentable models"
(`sec:models-presentable`) of the chapter on models: for a family `Q` of models presented by the
finite systems of generators and relations over `E`, every model `X` is the vertex of a colimit
cocone in models of a diagram over a directed set whose objects are among the `Q_D` (blueprint
`lem:model-directed-presented`, `exists_directed_presented`); and the category of models is locally
finitely presentable (`thm:models-lfp`, `isLocallyFinitelyPresentable_modelCat`).

The diagram is indexed by the stages of `X` (`Models/PresentedStages.lean`): it sends a stage `s`
to `Q_{D(s)}` and `s ≤ s'` to the morphism carrying the generators of `s` to the generators of
`s'` standing for the same elements (`stageDiagram`). The cocone has vertex `X` and sends the
generators of `s` to the elements they stand for (`stageCocone`). It is a colimit
(`stageCocone_isColimit`): for a cocone `δ` with vertex `Y`, the mediating morphism sends
`x ∈ X(b)` to the image under `δ` of the generator of the stage `([(b, x)], [])`; it is natural
because the stage `([(b, x), (a, X(f)(x))], [(a, b, f, x)])` contains the relation between the
two generators.

## Background

Recall from `Models/Presentable.lean` that `IsPresentedBy Q D g` says that every solution `y` of `D`
in a model `Y` is `φ(g)` for exactly one morphism of models `φ : Q → Y`, the morphism
`IsPresentedBy.desc`, and that morphisms out of `Q` are determined by the images of the generators
(`IsPresentedBy.hom_ext`). Recall from `Prerequisites/Presentable.lean` that a category is locally
finitely presentable (`IsLocallyFinitelyPresentable`) when it is cocomplete and every object is a
colimit over a directed set of objects from a set-indexed family of finitely presentable objects.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular GenRelSystem

variable {E : GlobularExtension} {Q : GenRelSystem E.cat → Mod E}
  {g : (D : GenRelSystem E.cat) → D.Solution (Q D).val}

section Diagram

variable (hQ : ∀ D : GenRelSystem E.cat, IsPresentedBy (Q D) D (g D)) (X : Mod E)

/-- The morphism `Q_{D(s)} → Q_{D(s')}` of `s ≤ s'`, carrying the generators of `s` along
`stageTransfer`. -/
noncomputable def stageMap {s s' : Stage X} (h : (stageOrder X).le s s') :
    (modelCat E).Hom (Q (stageSystem s)) (Q (stageSystem s')) :=
  (hQ (stageSystem s)).desc (Q (stageSystem s')) (stageTransfer (Q := Q) (g := g) h)

variable {hQ X}

/-- The morphism of `s ≤ s'` carries the generators of `s` along `stageTransfer`. -/
theorem stageMap_map {s s' : Stage X} (h : (stageOrder X).le s s') :
    (g (stageSystem s)).map (stageMap hQ X h) = stageTransfer (Q := Q) (g := g) h :=
  (hQ (stageSystem s)).map_desc _ _

/-- The morphism of `s ≤ s'` sends the generator standing for a member `(b, x)` of `s` to the
generator of `s'` standing for `(b, x)`. -/
theorem stageMap_genAt {s s' : Stage X} (h : (stageOrder X).le s s') {b : E.cat.Obj}
    {x : X.val.obj b} (hx : (⟨b, x⟩ : Elt X) ∈ s.1) :
    (stageMap hQ X h).app b (genAt Q g s b x hx) = genAt Q g s' b x (h.1 _ hx) :=
  Eq.trans (congrArg (fun t => t.elt b (stageLabel s.1 ⟨b, x⟩) ⟨x, hx, rfl⟩)
    (stageMap_map (hQ := hQ) h)) (stageTransfer_elt h hx)

variable (hQ X)

/-- **The diagram of the stages of `X`**: the functor from the category of the directed set of
stages to the category of models sending `s` to `Q_{D(s)}` and `s ≤ s'` to `stageMap`. Identities
and composites are preserved because morphisms out of a presented model are determined by the
images of the generators. -/
noncomputable def stageDiagram : Functor (stageOrder X).cat (modelCat E) where
  obj s := Q (stageSystem s)
  map h := stageMap hQ X h.down
  map_id s := by
    refine (hQ (stageSystem s)).hom_ext _ _ ?_
    refine Eq.trans (stageMap_map _) ?_
    refine stage_solution_ext s (fun b x hx => ?_)
    exact stageTransfer_elt _ hx
  map_comp {s s' s''} h' h := by
    refine (hQ (stageSystem s)).hom_ext _ _ ?_
    refine Eq.trans (stageMap_map _) ?_
    refine stage_solution_ext s (fun b x hx => ?_)
    refine Eq.trans (stageTransfer_elt _ hx) ?_
    show genAt Q g s'' b x _
      = (stageMap hQ X h'.down).app b ((stageMap hQ X h.down).app b (genAt Q g s b x hx))
    rw [stageMap_genAt h.down hx, stageMap_genAt h'.down (h.down.1 _ hx)]

/-- The leg at a stage `s` of the cocone of the stages: the morphism `Q_{D(s)} → X` sending each
generator to the element it labels. -/
noncomputable def stageLeg (s : Stage X) : (modelCat E).Hom (Q (stageSystem s)) X :=
  (hQ (stageSystem s)).desc X (stageSolution s)

variable {hQ X}

/-- The leg of a stage carries the generators to the solution of the stage in `X`. -/
theorem stageLeg_map (s : Stage X) : (g (stageSystem s)).map (stageLeg hQ X s) = stageSolution s :=
  (hQ (stageSystem s)).map_desc X (stageSolution s)

/-- The leg of a stage sends the generator standing for a member `(b, x)` to `x`. -/
theorem stageLeg_genAt {s : Stage X} {b : E.cat.Obj} {x : X.val.obj b}
    (hx : (⟨b, x⟩ : Elt X) ∈ s.1) : (stageLeg hQ X s).app b (genAt Q g s b x hx) = x :=
  Eq.trans (congrArg (fun t => t.elt b (stageLabel s.1 ⟨b, x⟩) ⟨x, hx, rfl⟩)
    (stageLeg_map s)) (stageElt_eq s hx rfl _)

variable (hQ X)

/-- **The cocone of the stages of `X`**, with vertex `X` and legs `stageLeg`. -/
noncomputable def stageCocone : Cocone (stageDiagram hQ X) where
  pt := X
  leg s := stageLeg hQ X s
  leg_comp {s s'} h := by
    refine (hQ (stageSystem s)).hom_ext _ _ ?_
    refine Eq.trans ?_ (stageLeg_map s).symm
    refine stage_solution_ext s (fun b x hx => ?_)
    show (stageLeg hQ X s').app b ((stageMap hQ X h.down).app b (genAt Q g s b x hx)) = _
    rw [stageMap_genAt h.down hx, stageLeg_genAt]
    exact (stageElt_eq s hx rfl _).symm

end Diagram

section Colimit

variable {hQ : ∀ D : GenRelSystem E.cat, IsPresentedBy (Q D) D (g D)} {X : Mod E}

/-- The one-element stage `([(b, x)], [])` of an element `x ∈ X(b)`. -/
abbrev singleStage (b : E.cat.Obj) (x : X.val.obj b) : Stage X := ([⟨b, x⟩], [])

/-- The one-element stage of `(b, x)` is below every stage whose list contains `(b, x)`. -/
theorem singleStage_le {s : Stage X} {b : E.cat.Obj} {x : X.val.obj b}
    (hx : (⟨b, x⟩ : Elt X) ∈ s.1) : (stageOrder X).le (singleStage b x) s :=
  ⟨fun _ hv => Eq.subst (motive := fun v => v ∈ s.1) (List.mem_singleton.mp hv).symm hx,
    fun _ hq => absurd hq List.not_mem_nil⟩

/-- In a cocone `δ` under the diagram of the stages, the image of the generator standing for an
element does not depend on the stage: it is its image through the one-element stage. -/
theorem cocone_genAt (δ : Cocone (stageDiagram hQ X)) {s : Stage X} {b : E.cat.Obj}
    {x : X.val.obj b} (hx : (⟨b, x⟩ : Elt X) ∈ s.1) :
    (δ.leg s).app b (genAt Q g s b x hx)
      = (δ.leg (singleStage b x)).app b (genAt Q g (singleStage b x) b x List.mem_cons_self) := by
  have hle := singleStage_le hx
  refine Eq.trans ?_ (congrArg (fun t : PresheafHom _ _ => t.app b _)
    (δ.leg_comp (X := singleStage b x) (Y := s) (PLift.up hle)))
  show _ = (δ.leg s).app b ((stageMap hQ X hle).app b _)
  rw [stageMap_genAt hle]

/-- The mediating morphism out of the vertex `X` to the vertex of a cocone `δ`: `x ∈ X(b)` goes to
the image under `δ` of the generator of the one-element stage of `(b, x)`. It is natural: for
`f : a → b`, the stage `([(b, x), (a, X(f)(x))], [(a, b, f, x)])` relates the two generators. -/
noncomputable def stageDesc (δ : Cocone (stageDiagram hQ X)) : PresheafHom X.val δ.pt.val where
  app b x := (δ.leg (singleStage b x)).app b (genAt Q g (singleStage b x) b x List.mem_cons_self)
  naturality {a b} f x := by
    let q : EltMor X := ⟨a, b, f, x⟩
    let s : Stage X := ([⟨b, x⟩, ⟨a, X.val.restrict f x⟩], [q])
    have hb : (⟨b, x⟩ : Elt X) ∈ s.1 := List.mem_cons_self
    have ha : (⟨a, X.val.restrict f x⟩ : Elt X) ∈ s.1 := List.mem_cons_of_mem _ List.mem_cons_self
    refine Eq.trans (cocone_genAt δ ha).symm ?_
    refine Eq.trans ?_ (congrArg (δ.pt.val.restrict f) (cocone_genAt δ hb))
    refine Eq.trans (congrArg ((δ.leg s).app a) (genAt_rel s q List.mem_cons_self hb ha).symm) ?_
    exact (δ.leg s).naturality f _

/-- **The cocone of the stages is a colimit** in the category of models. -/
theorem stageCocone_isColimit : IsColimit (stageCocone hQ X) := by
  intro δ
  refine ⟨stageDesc δ, fun s => ?_, fun m hm => ?_⟩
  · -- The legs: both sides agree at the generators.
    refine (hQ (stageSystem s)).hom_ext _ _ (stage_solution_ext s (fun b x hx => ?_))
    show (stageDesc δ).app b ((stageLeg hQ X s).app b (genAt Q g s b x hx))
      = (δ.leg s).app b (genAt Q g s b x hx)
    rw [stageLeg_genAt hx]
    exact (cocone_genAt δ hx).symm
  · -- Uniqueness: an element is the image of the generator of its one-element stage.
    refine PresheafHom.ext (fun b x => ?_)
    have hx : (⟨b, x⟩ : Elt X) ∈ (singleStage (X := X) b x).1 := List.mem_cons_self
    refine Eq.trans (congrArg (m.app b) (stageLeg_genAt (hQ := hQ) hx).symm) ?_
    exact congrArg (fun t : PresheafHom _ _ => t.app b (genAt Q g _ b x hx)) (hm (singleStage b x))

end Colimit

/-- **Models are colimits of presented models over a directed set** (blueprint
`lem:model-directed-presented`): let `Q` assign to every finite system of generators and relations
`D` over `E` a model `Q_D` with a solution `g_D` of `D` such that `(Q_D, g_D)` presents `D`. Then
every model `X` of `E` is the vertex of a colimit cocone, in the category of models, under a
functor from the category of a directed set whose objects are all among the `Q_D`. The directed set
is that of the stages of `X`. -/
theorem exists_directed_presented (hQ : ∀ D : GenRelSystem E.cat, IsPresentedBy (Q D) D (g D))
    (X : Mod E) :
    ∃ (I : Type) (O : DirectedOrder I) (F : Functor O.cat (modelCat E)) (c : Cocone F),
      IsColimit c ∧ c.pt = X ∧ ∀ i : I, ∃ D : GenRelSystem E.cat, F.obj i = Q D :=
  ⟨Stage X, stageOrder X, stageDiagram hQ X, stageCocone hQ X, stageCocone_isColimit, rfl,
    fun s => ⟨stageSystem s, rfl⟩⟩

/-- **The category of models is locally finitely presentable** (blueprint `thm:models-lfp`): for
every globular extension `E`, the category of models of `E` is locally finitely presentable. The
set is that of the finite systems of generators and relations over `E`, and the family a choice of
presented models (`exists_isPresentedBy`); presented models are finitely presentable
(`isFinitelyPresentable_of_isPresentedBy`), the category of models is cocomplete
(`isCocomplete_modelCat`), and every model is a colimit of presented models over a directed set
(`exists_directed_presented`). -/
theorem isLocallyFinitelyPresentable_modelCat (E : GlobularExtension) :
    IsLocallyFinitelyPresentable (modelCat E) := by
  have hex : ∀ D : GenRelSystem E.cat, ∃ (Q : Mod E) (g : D.Solution Q.val), IsPresentedBy Q D g :=
    fun D => exists_isPresentedBy D
  have hQ : ∀ D : GenRelSystem E.cat, IsPresentedBy (Classical.choose (hex D)) D
      (Classical.choose (Classical.choose_spec (hex D))) :=
    fun D => Classical.choose_spec (Classical.choose_spec (hex D))
  exact ⟨isCocomplete_modelCat E, GenRelSystem E.cat, fun D => Classical.choose (hex D),
    fun D => isFinitelyPresentable_of_isPresentedBy (hQ D), exists_directed_presented hQ⟩

end HomotopyHypothesis.Model
