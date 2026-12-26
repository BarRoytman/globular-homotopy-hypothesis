import HomotopyHypothesis.Models.DirectedCells
import HomotopyHypothesis.Models.Boundary
import HomotopyHypothesis.Models.Reflect
import HomotopyHypothesis.Prerequisites.Presentable
import HomotopyHypothesis.Prerequisites.GenRel
import HomotopyHypothesis.Prerequisites.Yoneda

/-!
# Finitely presentable models

This file formalizes the first part of the section "Finitely presentable models"
(`sec:models-presentable`) of the chapter on models: the globe models and the boundary models are
finitely presentable (blueprint `lem:globe-boundary-finitely-presentable`); models presented by a
finite system of generators and relations (`def:genrel-presented`, `IsPresentedBy`) exist
(`lem:genrel-presented-exists`, `exists_isPresentedBy`) and are finitely presentable
(`lem:genrel-presented-fp`, `isFinitelyPresentable_of_isPresentedBy`). The rest of the section,
every model as a colimit over a directed set of presented models and the theorem that the
category of models is locally finitely presentable, is in `Models/PresentedStages.lean` and
`Models/PresentedColimit.lean`.

All three finiteness results are instances of `isFinitelyPresentable_of_represents`
(`lem:represented-finitely-presentable`): `D^n` represents the `n`-cells, a boundary model of
dimension `n` the boundary data of dimension `n`, and a presented model the solutions of its
system; and cells, boundary data and solutions in the vertex of a colimit of models over a directed
set come from a stage and are identified at a later stage when their images agree. For the cells
and the solutions this is read in presheaves, through `isColimit_presheaf_of_isColimit_directed`
(`thm:model-directed-colimit`, part (2)).

A presented model exists: the colimit presheaf of the family of representables `y(b)`, one for every
generator `(b, n)`, and of the morphisms `y(f) : y(a) → y(b)`, one for every relation
`(a, b, f, n, n')` (`genRelPresheaf`), carries the solution of the generators `[(b, n), id_b]`
(`genRelGen`), through which every solution in a presheaf is the image of exactly one morphism
(`genRelDesc`); its reflection into models is a presented model.

## Background

Recall from `Prerequisites/GenRel.lean` that a finite system of generators and relations `D` over
`E` (`GenRelSystem`) has generators `(b, n)` (`D.gen b n`) and relations `(a, b, f, n, n')`
(`D.rel`), that a solution `y` of `D` in a presheaf `Y` (`D.Solution Y`) is a family of elements
`y_{(b,n)} ∈ Y(b)` with `Y(f)(y_{(b,n)}) = y_{(a,n')}` for every relation, and that `y.map φ` is its
image under a morphism of presheaves `φ`. Recall from `Models/Boundary.lean` that `homOfCell x` is
the morphism `D^n → X` naming an `n`-cell `x`, with `cellOfHom` its inverse, and that
`IsBoundaryModel S n u` says that every boundary datum of dimension `n` of a model `Y` is the image
of `u` under exactly one morphism of models `S → Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular GenRelSystem

variable {E : GlobularExtension}

/-- **Globe models are finitely presentable** (blueprint `lem:globe-boundary-finitely-presentable`,
part (1)): for every globular extension `E` and every `n`, the globe model `D^n` is a finitely
presentable object of the category of models. It represents the `n`-cells
(`lem:globe-model-represents`), and in a colimit of models over a directed set the cells of the
vertex come from a stage and two cells of a stage with the same image agree at a later stage
(`thm:model-directed-colimit` (2), `thm:presheaf-colimits` (3), `lem:presheaf-directed-colimit`). -/
theorem isFinitelyPresentable_globeModel (E : GlobularExtension) (n : Nat) :
    IsFinitelyPresentable (modelCat E) (globeModel E n) := by
  refine isFinitelyPresentable_of_represents (fun Y : Mod E => Y.val.Cell n)
    (fun φ x => φ.app (E.incl.obj n) x) (fun _ _ _ => rfl) (globeCell E n) ?_ ?_
  · intro Y x
    exact ⟨homOfCell x, homOfCell_globeCell x,
      fun φ' h => Eq.trans (homOfCell_cellOfHom φ').symm (congrArg homOfCell h)⟩
  · intro I O F c hc
    have hp := isColimit_presheaf_of_isColimit_directed hc
    refine ⟨fun x => hp.exists_presheaf_leg _ x, fun i x x' hxx => ?_⟩
    obtain ⟨k, h₁, _, e⟩ := (hp.presheaf_leg_eq_iff _ i i x x').mp hxx
    exact ⟨k, h₁, e⟩

/-- **Boundary models are finitely presentable** (blueprint
`lem:globe-boundary-finitely-presentable`, part (2)): for a model `S` of `E` and a boundary datum
`u` of `S` of dimension `n` such that `(S, u)` is a boundary model, `S` is a finitely presentable
object of the category of models. It represents the boundary data of dimension `n`
(`def:boundary-model`), which in a colimit of models over a directed set come from a stage and are
identified at a later stage when their images agree (`lem:model-directed-cells`). -/
theorem isFinitelyPresentable_of_isBoundaryModel {S : Mod E} {n : Nat} {u : S.val.Bdry n}
    (h : IsBoundaryModel S n u) : IsFinitelyPresentable (modelCat E) S :=
  isFinitelyPresentable_of_represents (fun Y : Mod E => Y.val.Bdry n)
    (fun φ β => Presheaf.Bdry.map φ n β) (fun g f β => Presheaf.Bdry.map_comp g f n β) u
    h.universal
    (fun _ _ _ _ hc => ⟨exists_directed_stage_bdry hc n,
      fun _ β β' hββ => directed_bdry_eq_eventually hc n β β' hββ⟩)

/-- **A model presented by a system of generators and relations** (blueprint
`def:genrel-presented`): for a finite system of generators and relations `D` over `E`, a model `Q`
of `E` and a solution `g` of `D` in `Q`, the pair `(Q, g)` presents `D` if for every model `Y` and
every solution `y` of `D` in `Y` there is exactly one morphism of models `φ : Q → Y` with
`φ(g) = y`. -/
def IsPresentedBy (Q : Mod E) (D : GenRelSystem E.cat) (g : D.Solution Q.val) : Prop :=
  ∀ (Y : Mod E) (s : D.Solution Y.val), ∃ φ : (modelCat E).Hom Q Y,
    g.map φ = s ∧ ∀ φ' : (modelCat E).Hom Q Y, g.map φ' = s → φ' = φ

/-- The morphism `Q → Y` carrying the generators `g` of a presented model to a solution `y`,
chosen from the definition (`def:genrel-presented`; no blueprint node of its own). -/
noncomputable def IsPresentedBy.desc {Q : Mod E} {D : GenRelSystem E.cat} {g : D.Solution Q.val}
    (h : IsPresentedBy Q D g) (Y : Mod E) (s : D.Solution Y.val) : (modelCat E).Hom Q Y :=
  (h Y s).choose

/-- The chosen morphism carries the generators to the solution, `desc(y)(g) = y`
(`def:genrel-presented`; no blueprint node of its own). -/
theorem IsPresentedBy.map_desc {Q : Mod E} {D : GenRelSystem E.cat} {g : D.Solution Q.val}
    (h : IsPresentedBy Q D g) (Y : Mod E) (s : D.Solution Y.val) : g.map (h.desc Y s) = s :=
  (h Y s).choose_spec.left

/-- Morphisms of models out of a presented model are determined by the images of the generators:
`φ(g) = φ'(g)` implies `φ = φ'` (`def:genrel-presented`; no blueprint node of its own). -/
theorem IsPresentedBy.hom_ext {Q : Mod E} {D : GenRelSystem E.cat} {g : D.Solution Q.val}
    (h : IsPresentedBy Q D g) {Y : Mod E} (φ φ' : (modelCat E).Hom Q Y)
    (hφ : g.map φ = g.map φ') : φ = φ' := by
  obtain ⟨ψ, _, hψ⟩ := h Y (g.map φ')
  exact Eq.trans (hψ φ hφ) (hψ φ' rfl).symm

/-- **Presented models are finitely presentable** (blueprint `lem:genrel-presented-fp`): if a model
`Q` with a solution `g` of a finite system of generators and relations `D` presents `D`, then `Q` is
a finitely presentable object of the category of models. It represents the solutions of `D`, which
in a colimit of models over a directed set, read in presheaves (`thm:model-directed-colimit` (2)),
come from a stage and are identified at a later stage when their images agree
(`lem:genrel-solutions-directed`). -/
theorem isFinitelyPresentable_of_isPresentedBy {Q : Mod E} {D : GenRelSystem E.cat}
    {g : D.Solution Q.val} (h : IsPresentedBy Q D g) : IsFinitelyPresentable (modelCat E) Q := by
  refine isFinitelyPresentable_of_represents (fun Y : Mod E => D.Solution Y.val)
    (fun φ s => s.map φ) (fun _ _ _ => rfl) g h ?_
  intro I O F c hc
  have hp := isColimit_presheaf_of_isColimit_directed hc
  exact ⟨fun s => hp.exists_genRel_solution D s,
    fun _ t t' htt => hp.genRel_solution_eq_eventually D t t' htt⟩

/-! ### Existence of presented models -/

section Exists

variable (E) (D : GenRelSystem E.cat)

/-- The generators of `D`, the pairs `(b, n)` with `D.gen b n`, as the vertex set of the family of
`genRelPresheaf` (no blueprint node of its own). -/
abbrev GenRelVert : Type := {w : E.cat.Obj × Nat // D.gen w.1 w.2}

/-- The relations of `D`, as the edge set of the family of `genRelPresheaf` (no blueprint node of
its own). -/
abbrev GenRelEdge : Type := {r : GenRelCode E.cat // D.rel r}

/-- The source of the edge of a relation `(a, b, f, n, n')`: the generator `(a, n')` (no blueprint
node of its own). -/
abbrev genRelSrc (r : GenRelEdge E D) : GenRelVert E D := ⟨(r.1.src, r.1.srcLabel), D.rel_src r.1 r.2⟩

/-- The target of the edge of a relation `(a, b, f, n, n')`: the generator `(b, n)` (no blueprint
node of its own). -/
abbrev genRelTgt (r : GenRelEdge E D) : GenRelVert E D := ⟨(r.1.tgt, r.1.tgtLabel), D.rel_tgt r.1 r.2⟩

/-- The morphism `y(f) : y(a) → y(b)` of the edge of a relation `(a, b, f, n, n')` (no blueprint
node of its own). -/
abbrev genRelMap (r : GenRelEdge E D) :
    PresheafHom (yoneda (genRelSrc E D r).1.1) (yoneda (genRelTgt E D r).1.1) :=
  yonedaMap r.1.mor

/-- The presheaf presented by a finite system of generators and relations `D` (in the proof of
blueprint `lem:genrel-presented-exists`; no node of its own): the colimit presheaf
(`def:presheaf-family-colimit`) of the family with one representable `y(b)` for every generator
`(b, n)` and one morphism `y(f) : y(a) → y(b)`, from the generator `(a, n')` to the generator
`(b, n)`, for every relation `(a, b, f, n, n')`. -/
def genRelPresheaf : Presheaf E.cat :=
  familyColim (genRelSrc E D) (genRelTgt E D) (fun w => yoneda w.1.1) (genRelMap E D)

/-- The leg of `genRelPresheaf` at a generator (no blueprint node of its own). -/
def genRelLeg (w : GenRelVert E D) : PresheafHom (yoneda w.1.1) (genRelPresheaf E D) :=
  familyColimLeg (genRelSrc E D) (genRelTgt E D) (fun w => yoneda w.1.1) (genRelMap E D) w

/-- The generators of `genRelPresheaf`, the classes `[(b, n), id_b]`, form a solution of `D`
(no blueprint node of its own): for a relation `(a, b, f, n, n')`, the restriction of
`[(b, n), id_b]` along `f` is `[(b, n), f] = [(b, n), y(f)(id_a)] = [(a, n'), id_a]`. -/
def genRelGen : D.Solution (genRelPresheaf E D) where
  elt b n hg := (genRelLeg E D ⟨(b, n), hg⟩).app b (E.cat.id b)
  relation r h := by
    refine Eq.trans ((genRelLeg E D (genRelTgt E D ⟨r, h⟩)).naturality r.mor
      (E.cat.id r.tgt)).symm ?_
    refine Eq.trans (congrArg ((genRelLeg E D (genRelTgt E D ⟨r, h⟩)).app r.src)
      (Eq.trans (E.cat.id_comp r.mor) (E.cat.comp_id r.mor).symm)) ?_
    exact familyColimLeg_map_app (genRelSrc E D) (genRelTgt E D) (fun w => yoneda w.1.1)
      (genRelMap E D) ⟨r, h⟩ r.src (E.cat.id r.src)

variable {E D}

/-- The morphism out of `genRelPresheaf` carrying the generators to a solution `y` in a presheaf
`Y` (no blueprint node of its own): on the leg of the generator `(b, n)` it is the morphism
`y(b) → Y` named by `y_{(b,n)}` (`def:yoneda-maps`), and these legs are compatible with the
relations because `y` satisfies them. -/
def genRelDesc {Y : Presheaf E.cat} (s : D.Solution Y) : PresheafHom (genRelPresheaf E D) Y :=
  familyColimDesc (genRelSrc E D) (genRelTgt E D) (fun w => yoneda w.1.1) (genRelMap E D)
    (fun w => yonedaElt (s.elt w.1.1 w.1.2 w.2))
    (fun r => PresheafHom.ext (fun _ (f : E.cat.Hom _ r.1.src) =>
      Eq.trans (Y.restrict_comp r.1.mor f _) (congrArg (Y.restrict f) (s.relation r.1 r.2))))

/-- `genRelDesc` carries the generators to the solution (no blueprint node of its own). -/
theorem genRelGen_map_genRelDesc {Y : Presheaf E.cat} (s : D.Solution Y) :
    (genRelGen E D).map (genRelDesc s) = s := by
  refine Solution.ext (fun b n hg => ?_)
  show Y.restrict (E.cat.id b) (s.elt b n hg) = s.elt b n hg
  exact Y.restrict_id b (s.elt b n hg)

/-- A morphism out of `genRelPresheaf` carrying the generators to `y` is `genRelDesc y` (no
blueprint node of its own): both agree on every leg, by the Yoneda lemma (`cor:yoneda-ext`). -/
theorem eq_genRelDesc {Y : Presheaf E.cat} (s : D.Solution Y)
    (φ : PresheafHom (genRelPresheaf E D) Y) (hφ : (genRelGen E D).map φ = s) :
    φ = genRelDesc s := by
  refine familyColim_hom_ext _ _ _ _ φ (genRelDesc s) (fun w => yoneda_ext ?_)
  show ((genRelGen E D).map φ).elt w.1.1 w.1.2 w.2
    = Y.restrict (E.cat.id w.1.1) (s.elt w.1.1 w.1.2 w.2)
  refine Eq.trans (congrArg (fun t : D.Solution Y => t.elt w.1.1 w.1.2 w.2) hφ) ?_
  exact (Y.restrict_id w.1.1 (s.elt w.1.1 w.1.2 w.2)).symm

/-- **Presented models exist** (blueprint `lem:genrel-presented-exists`): for every finite system of
generators and relations `D` over `E` there are a model `Q` and a solution `g` of `D` in `Q` such
that `(Q, g)` presents `D`. Proof: the reflection `L` (`thm:reflection`) of the presheaf
`genRelPresheaf E D` with the image `η(g₀)` of its generators. A solution `y` in a model `Y` is
`φ(g₀)` for exactly one morphism of presheaves `φ` (`genRelDesc`), and `φ = φ' ∘ η` for exactly one
morphism of models `φ'`. -/
theorem exists_isPresentedBy (D : GenRelSystem E.cat) :
    ∃ (Q : Mod E) (g : D.Solution Q.val), IsPresentedBy Q D g := by
  have hη := isReflection_reflectUnit E (genRelPresheaf E D)
  refine ⟨reflectModel E (genRelPresheaf E D),
    (genRelGen E D).map (reflectUnit E (genRelPresheaf E D)), fun Y s => ?_⟩
  refine ⟨hη.lift Y (genRelDesc s), ?_, fun φ' hφ' => ?_⟩
  · show (genRelGen E D).map
      (PresheafHom.comp (hη.lift Y (genRelDesc s)) (reflectUnit E (genRelPresheaf E D))) = s
    rw [hη.lift_unit Y (genRelDesc s)]
    exact genRelGen_map_genRelDesc s
  · exact hη.lift_unique Y _ φ' (eq_genRelDesc s _ hφ')

end Exists

end HomotopyHypothesis.Model
