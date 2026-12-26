import HomotopyHypothesis.Prerequisites.ChainAmalgam
import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Models.Model
import HomotopyHypothesis.Prerequisites.Chain
import HomotopyHypothesis.Prerequisites.FullSub
import HomotopyHypothesis.Models.DirectedColimit
import HomotopyHypothesis.Models.DirectedCells
import HomotopyHypothesis.Prerequisites.ChainColimitUnique

/-!
# Colimits of chains of models

The objectwise colimit of a chain of models is a model and a colimit in the category of models,
and the elements and boundary data of every colimit of the chain come from finite stages. This
file formalizes thm:model-chain-colimit-model, def:model-chain-colimit, thm:model-chain-colimit,
lem:model-chain-elt, lem:model-chain-eventually, lem:model-chain-injective and lem:model-chain-bdry
of the section "Chains of models" (`sec:models-chains`, chapter/models/chains.tex) of the
blueprint chapter on models.

A chain is a diagram over the directed set ℕ, and most statements here are cases of those about
diagrams over a directed set. A chain of models `c : ChainFrom (modelCat E) X` is read in presheaves
through `c.obj` and `c.step`. Its objectwise colimit is a model (`isModel_chainColim`) by part (1)
of thm:model-directed-colimit (`isModel_of_isColimit_directed`), since its legs form a colimit
cocone under the diagram of the chain of presheaves (`chainColim_isColimit_diagram`). With these
legs it is a colimit of the chain in models (`modelChainCocone_isColimit`), since models form a full
subcategory of presheaves (`fullSub_isChainColimit`, lem:fullsub-chain-colimit). So chains of
models have colimits, computed objectwise; `exists_chain_colimit` (`Models/Main.lean`,
thm:model-chain-objectwise) states this together with the first two facts below.
`isModel_chainColim` takes the stages and the steps as two functions, so that it also serves the
chains given by their stages and steps of `Models/ChainColimitOfSteps.lean` (colimits in the sense
of `IsChainColimit`, `Prerequisites/ChainSteps.lean`).

The other statements are about an arbitrary colimit cocone `d` of the chain in models. Its legs are
a colimit cocone in presheaves of the diagram of the chain followed by the inclusion of models
(`IsChainColimit.isColimit_presheaf`, from lem:chain-steps-diagram-colimit and part (2) of
thm:model-directed-colimit), so that every element at the vertex comes from a stage
(`exists_stage_elt`, by thm:presheaf-colimits), two elements of a stage identified at the vertex
are identified at a later stage (`stage_elt_eq_eventually`, by lem:presheaf-directed-colimit), and
every boundary datum at the vertex comes from a stage (`exists_stage_bdry`, by
lem:model-directed-cells). Steps injective from `n` on give an injective leg at `n`
(`leg_injective_of_step_injective`), through the isomorphism with the objectwise colimit
(`ChainFrom.CoconeAt.IsColimit.exists_iso_leg`) and `chainColimLeg_injective`. The boundary datum
lemma gives, in the composition of an `ω`-chain of relative cell complexes (thm:flatten,
`Models/EnlargementSchedule.lean`), a stage containing a preimage of the boundary datum of each cell
to be attached; it is also used in `Transfinite/ModelColimit.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The objectwise colimit of a chain of models is a model (blueprint
thm:model-chain-colimit-model). For models `X_n` of `E` and morphisms of models
`i_n : X_n → X_{n+1}`, the objectwise colimit `X_∞` of the chain of presheaves is a model. The
chain is given by its stages `obj` and steps `step`, so that the statement applies to chains
defined by recursion as well as to a `ChainFrom` (through `c.obj` and `c.step`; see
sec:chain-steps). It is part (1) of thm:model-directed-colimit (`isModel_of_isColimit_directed`)
for the diagram of the chain over the directed set ℕ, whose objects are models and of which the
legs of `X_∞` are a colimit cocone (`chainColim_isColimit_diagram`). -/
theorem isModel_chainColim (obj : Nat → Mod E)
    (step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))) :
    IsModel E (chainColim (fun i => (obj i).val) step) :=
  isModel_of_isColimit_directed (F := chainDiagram (C := presheafCat E.cat) (fun i => (obj i).val) step)
    (fun i => (obj i).property) (chainColim_isColimit_diagram (fun i => (obj i).val) step)

/-- The objectwise colimit `X_∞` of a chain of models, as a model (blueprint
def:model-chain-colimit). -/
def modelChainColim {X : Mod E} (c : ChainFrom (modelCat E) X) : Mod E :=
  ⟨chainColim (fun n => (c.obj n).val) c.step, isModel_chainColim c.obj c.step⟩

/-- The cocone under a chain of models, in the category of models, whose vertex is the
objectwise colimit `X_∞` and whose legs are the legs of the objectwise colimit (blueprint
def:model-chain-colimit). Its equations are those of the objectwise colimit
(`chainColimLeg_step`). -/
def modelChainCocone {X : Mod E} (c : ChainFrom (modelCat E) X) :
    c.CoconeAt (modelChainColim c) where
  leg n := chainColimLeg (fun n => (c.obj n).val) c.step n
  leg_step n := chainColimLeg_step (fun n => (c.obj n).val) c.step n

/-- The legs of `modelChainCocone c` are the legs of the objectwise colimit; an unfolding
equation, by `rfl`. No blueprint node. -/
theorem modelChainCocone_leg {X : Mod E} (c : ChainFrom (modelCat E) X) (n : Nat) :
    (modelChainCocone c).leg n = chainColimLeg (fun n => (c.obj n).val) c.step n := rfl

/-- The objectwise colimit is a colimit in the category of models (blueprint
thm:model-chain-colimit). The legs of the objectwise colimit are a colimit cocone of the chain in
presheaves (`isChainColimit_chainColim`, lem:presheaf-chain-colimit-diagram), hence in the full
subcategory of models, since the vertex is a model (`fullSub_isChainColimit`,
lem:fullsub-chain-colimit); and a cocone under a chain is a colimit exactly when its legs are a
colimit cocone of the stages and steps (`isChainColimit_iff`, lem:chain-colimit-unbundled). -/
theorem modelChainCocone_isColimit {X : Mod E} (c : ChainFrom (modelCat E) X) :
    (modelChainCocone c).IsColimit :=
  (isChainColimit_iff (modelChainCocone c)).mpr
    (fullSub_isChainColimit (isChainColimit_chainColim (fun n => (c.obj n).val) c.step)
      (isModel_chainColim c.obj c.step))

/-- A colimit cocone in models of a chain of models given by its stages and steps is a colimit
cocone in presheaves of the diagram of the chain over the directed set ℕ followed by the inclusion
of models into presheaves. No blueprint node of its own: it combines
`lem:chain-steps-diagram-colimit` (`isChainColimit_iff_isColimit_chainDiagram`) with part (2) of
`thm:model-directed-colimit` (`isColimit_presheaf_of_isColimit_directed`). The facts about
colimits of presheaves over a directed set then apply to the chain, with the composites of the
steps taken in models. -/
theorem _root_.HomotopyHypothesis.CategoryTheory.IsChainColimit.isColimit_presheaf
    {obj : Nat → Mod E} {step : (i : Nat) → (modelCat E).Hom (obj i) (obj (i + 1))} {B : Mod E}
    {ℓ : (i : Nat) → (modelCat E).Hom (obj i) B} (h : IsChainColimit obj step ℓ) :
    IsColimit (F := Functor.comp (fullSubIncl (presheafCat E.cat) (IsModel E))
        (chainDiagram (C := modelCat E) obj step))
      { pt := B.val, leg := ℓ, leg_comp := fun f => leg_comp_chainUp h.leg_step f.down } :=
  isColimit_presheaf_of_isColimit_directed ((isChainColimit_iff_isColimit_chainDiagram h.leg_step).mp h)

/-- Elements of a colimit of a chain of models come from a stage (blueprint
lem:model-chain-elt). For a colimit cocone `γ` under a chain of models, with vertex `Z`, an object
`a` and `y ∈ Z(a)`, there are `n` and `x ∈ X_n(a)` with `γ_n(x) = y`. The legs of `γ` are a colimit
cocone of the stages and steps (`isChainColimit_iff`, lem:chain-colimit-unbundled), hence a colimit
cocone in presheaves of the diagram of the chain (`IsChainColimit.isColimit_presheaf`), and every
element of its vertex comes from a stage (`IsColimit.exists_presheaf_leg`,
thm:presheaf-colimits). -/
theorem exists_stage_elt {X : Mod E} {c : ChainFrom (modelCat E) X} {Z : Mod E}
    {d : c.CoconeAt Z} (hd : d.IsColimit) (a : E.cat.Obj) (y : Z.val.obj a) :
    ∃ (n : Nat) (x : (c.obj n).val.obj a), (d.leg n).app a x = y :=
  ((isChainColimit_iff d).mp hd).isColimit_presheaf.exists_presheaf_leg a y

/-- Elements of a stage identified in a colimit are identified at a later stage (blueprint
lem:model-chain-eventually). For a colimit cocone `γ` under a chain of models and
`x, x' ∈ X_n(a)` with `γ_n(x) = γ_n(x')`, there is `m ≥ n` with `i_{n,m}(x) = i_{n,m}(x')`, where
`i_{n,m}` is the composite of the steps from `n` to `m` in the category of models
(`chainUp`). Through `IsChainColimit.isColimit_presheaf`, the pairs `(n, x)` and `(n, x')` agree at
a later stage (`IsColimit.presheaf_leg_eq_iff`, lem:presheaf-directed-colimit); the diagram of the
chain sends `n ≤ m` to the composite taken in models. -/
theorem stage_elt_eq_eventually {X : Mod E} {c : ChainFrom (modelCat E) X} {Z : Mod E}
    {d : c.CoconeAt Z} (hd : d.IsColimit) (a : E.cat.Obj) {n : Nat}
    (x x' : (c.obj n).val.obj a) (h : (d.leg n).app a x = (d.leg n).app a x') :
    ∃ (m : Nat) (hm : n ≤ m),
      (chainUp (C := modelCat E) c.obj c.step hm).app a x
        = (chainUp (C := modelCat E) c.obj c.step hm).app a x' := by
  obtain ⟨m, hm, _, he⟩ :=
    (((isChainColimit_iff d).mp hd).isColimit_presheaf.presheaf_leg_eq_iff a n n x x').mp h
  exact ⟨m, hm, he⟩

/-- Injective steps give injective legs (blueprint lem:model-chain-injective). For a colimit
cocone `γ` under a chain of models, an object `a` and `n ≥ 0` such that the step
`i_k : X_k(a) → X_{k+1}(a)` is injective for every `k ≥ n`, the leg `γ_n : X_n(a) → Z(a)` is
injective. Through the isomorphism with the objectwise colimit, this is
`chainColimLeg_injective`. Every step from `n` on is assumed injective, since the proof may climb
arbitrarily far up the chain. -/
theorem leg_injective_of_step_injective {X : Mod E} {c : ChainFrom (modelCat E) X}
    {Z : Mod E} {d : c.CoconeAt Z} (hd : d.IsColimit) (a : E.cat.Obj) (n : Nat)
    (hinj : ∀ k : Nat, n ≤ k → Function.Injective ((c.step k).app a)) :
    Function.Injective ((d.leg n).app a) := by
  refine Exists.elim
    (ChainFrom.CoconeAt.IsColimit.exists_iso_leg (modelChainCocone_isColimit c) hd)
    (fun e he => ?_)
  intro x x' hxx
  refine chainColimLeg_injective (fun n => (c.obj n).val) c.step a n hinj ?_
  have hc : ∀ q : (modelChainColim c).val.obj a, e.inv.app a (e.hom.app a q) = q :=
    fun q => congrArg
      (fun t : (modelCat E).Hom (modelChainColim c) (modelChainColim c) => t.app a q) e.inv_hom
  refine Eq.trans (hc _).symm (Eq.trans ?_ (hc _))
  refine congrArg (e.inv.app a) ?_
  refine Eq.trans (congrArg (fun t : (modelCat E).Hom (c.obj n) Z => t.app a x) (he n)) ?_
  exact Eq.trans hxx (congrArg (fun t : (modelCat E).Hom (c.obj n) Z => t.app a x') (he n)).symm

/-- Boundary data of a colimit of a chain of models come from a stage (blueprint
lem:model-chain-bdry). For a colimit cocone `γ` under a chain of models, with vertex `Z`, every
`k ≥ 0` and every boundary datum `β` of `Z` of dimension `k`, there are `n` and a boundary datum
`β'` of `X_n` of dimension `k` with `γ_n(β') = β`. It is part (1) of lem:model-directed-cells
(`exists_directed_stage_bdry`) for the cocone under the diagram of the chain over the directed set
ℕ with the legs of `γ`, a colimit by lem:chain-diagram-colimit. The boundary datum gives, in the
composition of an `ω`-chain of relative cell complexes (thm:flatten,
`Models/EnlargementSchedule.lean`), a stage containing a preimage of the boundary datum of each cell
to be attached. -/
theorem exists_stage_bdry {X : Mod E} {c : ChainFrom (modelCat E) X} {Z : Mod E}
    {d : c.CoconeAt Z} (hd : d.IsColimit) :
    ∀ (k : Nat) (β : Z.val.Bdry k), ∃ (n : Nat) (β' : (c.obj n).val.Bdry k),
      Presheaf.Bdry.map (d.leg n) k β' = β :=
  exists_directed_stage_bdry ((ChainFrom.CoconeAt.isColimit_iff_toCocone d).mp hd)

end HomotopyHypothesis.Model
