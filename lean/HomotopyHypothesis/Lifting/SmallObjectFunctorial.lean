import HomotopyHypothesis.Lifting.SmallObjectMaps

/-!
# The small object factorization and the small object argument

This file formalizes the last part of the section "The small object argument"
(`sec:lifting-small-object`) of the blueprint chapter "Lifting properties and the small object
argument" (`ch:lifting`): the functorial factorization the small object chains define, through
chosen colimit cocones (`MorphismFamily.smallObjectMid`, `MorphismFamily.smallObjectCocone`,
`MorphismFamily.smallObjectFactorization`, `def:small-object-factorization`); the small object
argument in its functorial form (`MorphismFamily.hasFunctorialCellFactorizations`,
`thm:functorial-small-object-argument`) and in its existence form, derived from it
(`MorphismFamily.hasCellFactorizations`, `thm:small-object-argument`); and the consequence that the
cofibrations are the morphisms with the left lifting property against the injectives
(`MorphismFamily.isCofibration_iff_llp`, `cor:cofibration-eq-llp`).

The formalization follows the blueprint. The colimit cocone of the small object chain of every
morphism `f` is chosen from the hypothesis that `A`-cell chains have colimits by the axiom of choice,
the same for every use, and so are the attachments of the chain (`def:small-object-chain`); the
factorization is therefore a function of `f`. The legs of the cocone are read on the stages of the
chain through `ChainFrom.ofStepsLeg` (`def:chain-of-steps` (3)).

## Background

Recall from `SmallObject.lean` the functorial factorizations `FunctorialFactorization C`
(`def:functorial-factorization`: objects `mid f`, morphisms `left f`, `right f` with
`right f ∘ left f = f`, and a morphism `map u v h : mid f → mid f'` for every square `(u, v)` from
`f` to `f'`, compatible with `left` and `right`, identities and composites), the functorial cell
factorizations (`MorphismFamily.HasFunctorialCellFactorizations`,
`def:functorial-cell-factorizations`), the stages `(X_n, p_n)` and steps `x_n` of the small object
chain `A.smallObjectChain hatt f` of `f` (`def:small-object-chain`), and from `SmallObjectMaps.lean`
the maps `μ_n = (A.smallObjectMap hatt u v h n).val : X_n → X'_n` of the small object chains along a
square (`def:small-object-chain-map`). `IsColimit.desc` is the morphism out of a colimit cocone of
a chain given by a cocone (`def:chain-colimit`), and `ChainFrom.ofStepsCocone ℓ hℓ` the cocone of
compatible morphisms `ℓ_n` out of the stages (`def:chain-of-steps` (2)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- The morphism out of a colimit cocone of the chain of stages and steps given by compatible
morphisms `ℓ_n` out of the stages restricts to `ℓ_n` along the leg read on the stage `n` (no
blueprint node of its own; `lem:chain-colimit-desc` read on the stages). -/
theorem ofSteps_isColimit_desc_leg {obj : Nat → C.Obj}
    {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))} {Z B : C.Obj}
    {d : (ChainFrom.ofSteps obj step).CoconeAt Z} (hd : d.IsColimit)
    (ℓ : (n : Nat) → C.Hom (obj n) B) (hℓ : ∀ n : Nat, C.comp (ℓ (n + 1)) (step n) = ℓ n)
    (n : Nat) : C.comp (hd.desc (ChainFrom.ofStepsCocone ℓ hℓ)) (ChainFrom.ofStepsLeg d n) = ℓ n :=
  ofSteps_desc_leg d ℓ hℓ _ (hd.desc_leg _) n

/-- **The chosen colimit of the small object chain** (blueprint `def:small-object-factorization`,
the object `E(f)`): for a family `A` with attachments whose cell chains have colimits, and
`f : X → Y`, the vertex of the colimit cocone of the small object chain of `f` chosen from the
hypothesis on colimits. -/
noncomputable def MorphismFamily.smallObjectMid (A : MorphismFamily C) (hatt : A.HasAttachments)
    (hcol : A.HasCellChainColimits) {X Y : C.Obj} (f : C.Hom X Y) : C.Obj :=
  (hcol X (A.smallObjectChain hatt f) (A.isCellChain_smallObjectChain hatt f)).choose

/-- **The chosen colimit cocone of the small object chain** (blueprint
`def:small-object-factorization`, the cocone `γ^f`): the colimit cocone, with vertex
`smallObjectMid`, of the small object chain of `f`, chosen from the hypothesis on colimits. -/
noncomputable def MorphismFamily.smallObjectCocone (A : MorphismFamily C)
    (hatt : A.HasAttachments) (hcol : A.HasCellChainColimits) {X Y : C.Obj} (f : C.Hom X Y) :
    (A.smallObjectChain hatt f).CoconeAt (A.smallObjectMid hatt hcol f) :=
  (hcol X (A.smallObjectChain hatt f) (A.isCellChain_smallObjectChain hatt f)).choose_spec.choose

/-- The chosen cocone of the small object chain is a colimit (no blueprint node of its own; part of
the choice in `def:small-object-factorization`). -/
theorem MorphismFamily.smallObjectCocone_isColimit (A : MorphismFamily C)
    (hatt : A.HasAttachments) (hcol : A.HasCellChainColimits) {X Y : C.Obj} (f : C.Hom X Y) :
    (A.smallObjectCocone hatt hcol f).IsColimit :=
  (hcol X (A.smallObjectChain hatt f) (A.isCellChain_smallObjectChain hatt f)).choose_spec.choose_spec

/-- The morphisms `γ^{f'}_n ∘ μ_n` out of the stages of the small object chain of `f` are compatible
with its steps (no blueprint node of its own; the cocone that defines `E(u, v)` in
`def:small-object-factorization`): `γ'_{n+1} ∘ μ_{n+1} ∘ x_n = γ'_{n+1} ∘ x'_n ∘ μ_n = γ'_n ∘ μ_n`. -/
theorem MorphismFamily.smallObjectMap_leg_step (A : MorphismFamily C) (hatt : A.HasAttachments)
    (hcol : A.HasCellChainColimits) {X Y X' Y' : C.Obj} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    (u : C.Hom X X') (v : C.Hom Y Y') (h : C.comp f' u = C.comp v f) (n : Nat) :
    C.comp (C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f') (n + 1))
        (A.smallObjectMap hatt u v h (n + 1)).val) (A.smallObjectStep hatt f n)
      = C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f') n)
          (A.smallObjectMap hatt u v h n).val := by
  refine Eq.trans (C.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => C.comp _ t) (A.smallObjectMap_comp_step hatt u v h n)) ?_
  refine Eq.trans (C.assoc _ _ _).symm ?_
  exact congrArg (fun t => C.comp t (A.smallObjectMap hatt u v h n).val)
    (ChainFrom.ofStepsLeg_step (A.smallObjectCocone hatt hcol f') n)

/-- **The small object factorization** (blueprint `def:small-object-factorization`). Let `A` have
attachments and let `A`-cell chains have colimits. For `f : X → Y`, with the chosen colimit cocone
`γ^f` of its small object chain: `E(f)` is the vertex of `γ^f`, `L(f) = γ^f_0`, and `R(f)` is the
morphism with `R(f) ∘ γ^f_n = p_n` for every `n`. For a square `(u, v)` from `f` to `f'`,
`E(u, v)` is the morphism with `E(u, v) ∘ γ^f_n = γ^{f'}_n ∘ μ_n` for every `n`, where `μ_n` are the
maps of the small object chains along `(u, v)`. The conditions of a functorial factorization are
checked on the legs of `γ^f`: `lem:small-object-chain` (b), `lem:small-object-chain-map` and
`lem:small-object-chain-map-functorial`. -/
noncomputable def MorphismFamily.smallObjectFactorization (A : MorphismFamily C)
    (hatt : A.HasAttachments) (hcol : A.HasCellChainColimits) : FunctorialFactorization C where
  mid f := A.smallObjectMid hatt hcol f
  left f := (A.smallObjectCocone hatt hcol f).leg 0
  right f := (A.smallObjectCocone_isColimit hatt hcol f).desc
    (ChainFrom.ofStepsCocone (fun n => (A.smallObjectStage hatt f n).2)
      (A.smallObjectStage_comp_step hatt f))
  right_comp_left f := ofSteps_isColimit_desc_leg (A.smallObjectCocone_isColimit hatt hcol f)
    (fun n => (A.smallObjectStage hatt f n).2) (A.smallObjectStage_comp_step hatt f) 0
  map := fun {_ _ _ _} {f} {f'} u v h => (A.smallObjectCocone_isColimit hatt hcol f).desc
    (ChainFrom.ofStepsCocone
      (fun n => C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f') n)
        (A.smallObjectMap hatt u v h n).val)
      (A.smallObjectMap_leg_step hatt hcol u v h))
  map_left := fun {_ _ _ _} {f} {f'} u v h =>
    ofSteps_isColimit_desc_leg (A.smallObjectCocone_isColimit hatt hcol f)
      (fun n => C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f') n)
        (A.smallObjectMap hatt u v h n).val)
      (A.smallObjectMap_leg_step hatt hcol u v h) 0
  map_right := by
    intro X Y X' Y' f f' u v h
    -- On the legs: `R(f') ∘ E(u, v) ∘ γ_n = R(f') ∘ γ'_n ∘ μ_n = p'_n ∘ μ_n = v ∘ p_n`.
    refine ofSteps_hom_ext (A.smallObjectCocone_isColimit hatt hcol f) _ _ (fun n => ?_)
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp _ t) (ofSteps_isColimit_desc_leg _ _
      (A.smallObjectMap_leg_step hatt hcol u v h) n)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (A.smallObjectMap hatt u v h n).val)
      (ofSteps_isColimit_desc_leg _ _ (A.smallObjectStage_comp_step hatt f') n)) ?_
    refine Eq.trans (A.smallObjectMap hatt u v h n).property ?_
    refine Eq.trans (congrArg (fun t => C.comp v t)
      (ofSteps_isColimit_desc_leg (A.smallObjectCocone_isColimit hatt hcol f)
        (fun n => (A.smallObjectStage hatt f n).2) (A.smallObjectStage_comp_step hatt f) n).symm) ?_
    exact (C.assoc _ _ _).symm
  map_id := by
    intro X Y f h
    -- On the legs: `E(id, id) ∘ γ_n = γ_n ∘ μ_n = γ_n`.
    refine ofSteps_hom_ext (A.smallObjectCocone_isColimit hatt hcol f) _ _ (fun n => ?_)
    refine Eq.trans (ofSteps_isColimit_desc_leg _ _
      (A.smallObjectMap_leg_step hatt hcol (C.id X) (C.id Y) h) n) ?_
    refine Eq.trans (congrArg (fun t => C.comp _ t) (A.smallObjectMap_id hatt f h n)) ?_
    exact Eq.trans (C.comp_id _) (C.id_comp _).symm
  map_comp := by
    intro X Y X' Y' X'' Y'' f f' f'' u v u' v' h h' h''
    -- On the legs: both sides are `γ''_n ∘ μ'_n ∘ μ_n`.
    refine ofSteps_hom_ext (A.smallObjectCocone_isColimit hatt hcol f) _ _ (fun n => ?_)
    refine Eq.trans (ofSteps_isColimit_desc_leg _ _
      (A.smallObjectMap_leg_step hatt hcol (C.comp u' u) (C.comp v' v) h'') n) ?_
    refine Eq.trans (congrArg (fun t => C.comp _ t)
      (A.smallObjectMap_comp hatt u v u' v' h h' h'' n)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (A.smallObjectMap hatt u v h n).val)
      (ofSteps_isColimit_desc_leg (A.smallObjectCocone_isColimit hatt hcol f')
        (fun n => C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f'') n)
          (A.smallObjectMap hatt u' v' h' n).val)
        (A.smallObjectMap_leg_step hatt hcol u' v' h') n).symm) ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp _ t)
      (ofSteps_isColimit_desc_leg (A.smallObjectCocone_isColimit hatt hcol f)
        (fun n => C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f') n)
          (A.smallObjectMap hatt u v h n).val)
        (A.smallObjectMap_leg_step hatt hcol u v h) n).symm) ?_
    exact (C.assoc _ _ _).symm

/-- **The small object argument, functorial form** (blueprint
`thm:functorial-small-object-argument`). Let `A` be a family of morphisms of a category `C` such
that (i) `A` has attachments, (ii) every `A`-cell chain has a colimit cocone, and (iii) the source
`P_λ` of every member is small relative to `A`-cell chains. Then `A` has functorial cell
factorizations: the small object factorization has `L(f)` a relative `A`-cell complex and `R(f)`
`A`-injective for every `f`.

Proof. `L(f) = γ_0` is the first leg of a colimit cocone of the small object chain, an `A`-cell
chain (`lem:small-object-chain`). Given a square `(u, v)` from `A_λ` to `R(f)`, the morphism `u`
factors through a stage `X_n` by (iii), as `u = γ_n ∘ w`; then `q = (λ, w, v)` is a square to
`p_n`, and `γ_{n+1} ∘ c_q` is the lift. -/
theorem MorphismFamily.hasFunctorialCellFactorizations (A : MorphismFamily C)
    (hatt : A.HasAttachments) (hcol : A.HasCellChainColimits)
    (hsmall : ∀ l : A.Index, A.IsSmallRel (A.src l)) : A.HasFunctorialCellFactorizations := by
  refine ⟨A.smallObjectFactorization hatt hcol, fun X Y f => ?_, fun X Y f => ?_⟩
  · -- `L(f)` is the first leg of the chosen colimit cocone of an `A`-cell chain.
    exact ⟨A.smallObjectChain hatt f, A.smallObjectCocone hatt hcol f,
      A.isCellChain_smallObjectChain hatt f, A.smallObjectCocone_isColimit hatt hcol f, rfl⟩
  · -- `R(f)` is `A`-injective.
    have hpn : ∀ n : Nat, C.comp ((A.smallObjectFactorization hatt hcol).right f)
        (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f) n)
          = (A.smallObjectStage hatt f n).2 :=
      ofSteps_isColimit_desc_leg (A.smallObjectCocone_isColimit hatt hcol f) _
        (A.smallObjectStage_comp_step hatt f)
    intro l u v huv
    -- The morphism `u` factors through a stage, by smallness.
    obtain ⟨n, w, hw⟩ := ofSteps_exists_leg_factor (A.smallObjectCocone hatt hcol f)
      (hsmall l X (A.smallObjectChain hatt f) (A.isCellChain_smallObjectChain hatt f) _
        (A.smallObjectCocone hatt hcol f) (A.smallObjectCocone_isColimit hatt hcol f) u)
    -- The square `q = (λ, w, v)` to `p_n`.
    have hq : C.comp (A.smallObjectStage hatt f n).2 w = C.comp v (A.map l) := by
      refine Eq.trans (congrArg (fun t => C.comp t w) (hpn n).symm) ?_
      refine Eq.trans (C.assoc _ (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f) n) w) ?_
      exact Eq.trans (congrArg (fun t => C.comp ((A.smallObjectFactorization hatt hcol).right f) t)
        hw) huv
    let q : (A.squareMaps (A.smallObjectStage hatt f n).2).Index := ⟨l, ⟨(w, v), hq⟩⟩
    refine ⟨C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f) (n + 1))
      (A.smallObjectChar hatt f n q), ?_, ?_⟩
    · -- `γ_{n+1} ∘ c_q ∘ A_λ = γ_{n+1} ∘ x_n ∘ w = γ_n ∘ w = u`.
      refine Eq.trans (C.assoc _ (A.smallObjectChar hatt f n q) (A.map l)) ?_
      refine Eq.trans (congrArg (fun t =>
        C.comp (ChainFrom.ofStepsLeg (A.smallObjectCocone hatt hcol f) (n + 1)) t)
        ((A.smallObjectStep_isCellAttachment hatt f n).1.comm q)) ?_
      refine Eq.trans (C.assoc _ (A.smallObjectStep hatt f n) w).symm ?_
      refine Eq.trans (congrArg (fun t => C.comp t w)
        (ChainFrom.ofStepsLeg_step (A.smallObjectCocone hatt hcol f) n)) ?_
      exact hw
    · -- `R(f) ∘ γ_{n+1} ∘ c_q = p_{n+1} ∘ c_q = v`.
      refine Eq.trans (C.assoc _ _ (A.smallObjectChar hatt f n q)).symm ?_
      refine Eq.trans (congrArg (fun t => C.comp t (A.smallObjectChar hatt f n q)) (hpn (n + 1))) ?_
      exact (A.smallObjectStep_isCellAttachment hatt f n).2 q

/-- **The small object argument** (blueprint `thm:small-object-argument`). Let `A` be a family of
morphisms of a category `C` such that (i) `A` has attachments, (ii) every `A`-cell chain has a
colimit cocone, and (iii) the source `P_λ` of every member is small relative to `A`-cell chains.
Then `A` has cell factorizations: every morphism `f : X → Y` factors as `f = p ∘ j` with `j` a
relative `A`-cell complex and `p` `A`-injective. The functorial cell factorizations of
`thm:functorial-small-object-argument` are cell factorizations
(`lem:functorial-cell-factorizations`). -/
theorem MorphismFamily.hasCellFactorizations (A : MorphismFamily C) (hatt : A.HasAttachments)
    (hcol : A.HasCellChainColimits) (hsmall : ∀ l : A.Index, A.IsSmallRel (A.src l)) :
    A.HasCellFactorizations :=
  (A.hasFunctorialCellFactorizations hatt hcol hsmall).hasCellFactorizations

/-- **Cofibrations are the morphisms with the left lifting property against the injectives**
(blueprint `cor:cofibration-eq-llp`): if `A` has cell factorizations, then a morphism is an
`A`-cofibration if and only if it lies in `Llp(Inj A)`. One direction is
`IsCofibration.llp`; for the other, factor `f = p ∘ j` with `j` a relative `A`-cell complex and
`p` `A`-injective, and apply the retract argument (`isRetractUnder_of_hasLift`). -/
theorem MorphismFamily.isCofibration_iff_llp {A : MorphismFamily C}
    (hfac : A.HasCellFactorizations) {X Y : C.Obj} (f : C.Hom X Y) :
    A.IsCofibration f ↔ A.Llp f := by
  refine ⟨MorphismFamily.IsCofibration.llp, fun hf => ?_⟩
  obtain ⟨Z, j, p, hj, hp, hpj⟩ := hfac X Y f
  exact ⟨Z, j, hj, isRetractUnder_of_hasLift hpj (hf p hp)⟩

end HomotopyHypothesis.CategoryTheory
