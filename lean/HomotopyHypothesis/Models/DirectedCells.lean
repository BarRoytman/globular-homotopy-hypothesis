import HomotopyHypothesis.Models.DirectedColimit
import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Prerequisites.FiniteSets

/-!
# Boundary data in colimits of models over a directed set

This file formalizes the lemma `lem:model-directed-cells` of the section "Limits and directed
colimits of models" (`sec:models-limits`) of the chapter on models: for a colimit cocone `d` in the
category of models of a diagram `F` of models over a directed set, every boundary datum of the
vertex comes from a stage (`exists_directed_stage_bdry`), and two boundary data of one stage with
the same image in the vertex have the same image at some later stage
(`directed_bdry_eq_eventually`). The colimits of chains of models are the case of the directed set
ℕ (`lem:model-chain-bdry`).

The cocone `d` is a colimit cocone in presheaves (`isColimit_presheaf_of_isColimit_directed`,
`thm:model-directed-colimit`), so the facts about colimits of presheaves over a directed set apply.
A boundary datum of dimension `m + 1` is a family of two `m`-cells, indexed by the two labels `σ`
and `τ` (`Presheaf.PairOf.face`), which for `m ≥ 1` satisfies two equations between restrictions:
its two members have the same `σ`-face and the same `τ`-face. So part (1) is
`lem:presheaf-directed-system` for this finite system, and part (2) is part (2) of
`lem:presheaf-directed-finite` for the two members.

## Background

Recall from `Globular/PresheafCell.lean` that the boundary data of dimension `n` of a presheaf `X`
on `E` (`X.Bdry n`, `def:presheaf-bdry`) form a one-point set for `n = 0` and the parallel pairs of
`m`-cells (`Presheaf.PairOf`) for `n = m + 1`, that a morphism of presheaves carries boundary data
to boundary data (`Presheaf.Bdry.map`, `def:presheaf-bdry-map`), and that two `(m + 1)`-cells are
parallel when their sources and their targets, the restrictions along the two faces
`ι(σ_{m,m+1})` and `ι(τ_{m,m+1})`, agree. Recall from `Prerequisites/PresheafDirected.lean` that a
finite family of elements of the vertex of a colimit cocone of presheaves over a directed set
satisfying finitely many equations between restrictions comes from such a family at one stage
(`IsColimit.exists_presheaf_stage_system`), and that finitely many equations between images of
elements of one stage hold at a later stage (`IsColimit.exists_presheaf_stage_eq`). The set
`{σ, τ}` of the two labels is finite, by `lem:finite-set-subsets` and `lem:finite-set-small`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {I : Type} {O : DirectedOrder I} {F : Functor O.cat (modelCat E)}
  {d : Cocone F}

/-- The set `{σ, τ}` of the two labels is finite: it injects into the union of the two one-point
subsets `{σ}` and `{τ}` (`lem:finite-set-subsets`, `lem:finite-set-small`, `lem:finite-set-unions`;
no blueprint node of its own). -/
theorem isFinite_globeFace : IsFinite Globe.Face :=
  IsFinite.of_injective
    (isFinite_subtype_or (isFinite_subtype_eq Globe.Face.sigma) (isFinite_subtype_eq Globe.Face.tau))
    (fun e => ⟨e, match e with
      | Globe.Face.sigma => Or.inl rfl
      | Globe.Face.tau => Or.inr rfl⟩)
    (fun _ _ h => congrArg Subtype.val h)

/-- **Boundary data of a colimit of models over a directed set come from a stage** (blueprint
`lem:model-directed-cells`, part (1)): for a colimit cocone `d` of models of a diagram `F` of models
over a directed set, with vertex `Z`, every boundary datum `β` of `Z` of dimension `k` is `d_i(β')`
for some `i` and some boundary datum `β'` of `F(i)`. In dimension `m + 1` the two members of `β`,
with the equations that make them parallel when `m ≥ 1`, come from one stage
(`lem:presheaf-directed-system`; for `m = 0` there is no equation). -/
theorem exists_directed_stage_bdry (hd : IsColimit d) :
    ∀ (k : Nat) (β : d.pt.val.Bdry k), ∃ (i : I) (β' : (F.obj i).val.Bdry k),
      Presheaf.Bdry.map (d.leg i) k β' = β
  | 0, _ => ⟨O.base, (), rfl⟩
  | 0 + 1, β => by
    let G := Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F
    let dP : Cocone G := { pt := d.pt.val, leg := d.leg, leg_comp := d.leg_comp }
    have hp : IsColimit dP := isColimit_presheaf_of_isColimit_directed hd
    -- The two members at one stage; pairs of `0`-cells are always parallel.
    obtain ⟨i, x, hx⟩ := hp.exists_presheaf_common_stage isFinite_globeFace
      (fun _ => E.incl.obj (0 : Nat)) (fun e => β.face e)
    exact ⟨i, ⟨x Globe.Face.sigma, x Globe.Face.tau, trivial⟩,
      Presheaf.PairOf.ext (hx Globe.Face.sigma) (hx Globe.Face.tau)⟩
  | m + 1 + 1, β => by
    let G := Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F
    let dP : Cocone G := { pt := d.pt.val, leg := d.leg, leg_comp := d.leg_comp }
    have hp : IsColimit dP := isColimit_presheaf_of_isColimit_directed hd
    -- The two members at one stage, with the equations of their `σ`- and `τ`-faces.
    obtain ⟨i, x, hx, hpar⟩ := hp.exists_presheaf_stage_system isFinite_globeFace
      isFinite_globeFace (fun _ => E.incl.obj (m + 1)) (fun _ => Globe.Face.sigma)
      (fun _ => Globe.Face.tau) (fun _ => E.incl.obj m)
      (fun e => E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) e))
      (fun e => E.incl.map (Globe.face m (m + 1) (Nat.lt_succ_self m) e)) (fun e => β.face e)
      (fun e => match e with
        | Globe.Face.sigma => β.parallel.left
        | Globe.Face.tau => β.parallel.right)
    exact ⟨i, ⟨x Globe.Face.sigma, x Globe.Face.tau, ⟨hpar Globe.Face.sigma, hpar Globe.Face.tau⟩⟩,
      Presheaf.PairOf.ext (hx Globe.Face.sigma) (hx Globe.Face.tau)⟩

/-- **Boundary data identified in a colimit of models over a directed set** (blueprint
`lem:model-directed-cells`, part (2)): for a colimit cocone `d` of models of a diagram `F` of models
over a directed set, two boundary data `β₁, β₂` of `F(i)` of dimension `k` with
`d_i(β₁) = d_i(β₂)` have the same image under `F(i ≤ j)` for some `j ≥ i`. In dimension `m + 1`
the two equations between the members hold at one later stage (`lem:presheaf-directed-finite`
(2)). -/
theorem directed_bdry_eq_eventually (hd : IsColimit d) {i : I} :
    ∀ (k : Nat) (β₁ β₂ : (F.obj i).val.Bdry k),
      Presheaf.Bdry.map (d.leg i) k β₁ = Presheaf.Bdry.map (d.leg i) k β₂ →
        ∃ (j : I) (h : O.le i j),
          Presheaf.Bdry.map (F.map (PLift.up h)) k β₁ = Presheaf.Bdry.map (F.map (PLift.up h)) k β₂
  | 0, _, _, _ => ⟨i, O.le_refl i, rfl⟩
  | m + 1, β₁, β₂, h => by
    let G := Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E)) F
    let dP : Cocone G := { pt := d.pt.val, leg := d.leg, leg_comp := d.leg_comp }
    have hp : IsColimit dP := isColimit_presheaf_of_isColimit_directed hd
    obtain ⟨j, hij, he⟩ := hp.exists_presheaf_stage_eq isFinite_globeFace (fun _ => E.incl.obj m)
      (fun e => β₁.face e) (fun e => β₂.face e)
      (fun e => Eq.trans (Presheaf.PairOf.map_face (d.leg i) β₁ e).symm
        (Eq.trans (congrArg (fun p : d.pt.val.PairOf m => p.face e) h)
          (Presheaf.PairOf.map_face (d.leg i) β₂ e)))
    exact ⟨j, hij, Presheaf.PairOf.ext (he Globe.Face.sigma) (he Globe.Face.tau)⟩

end HomotopyHypothesis.Model
