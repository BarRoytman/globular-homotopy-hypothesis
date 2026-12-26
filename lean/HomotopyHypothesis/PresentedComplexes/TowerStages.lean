import HomotopyHypothesis.PresentedComplexes.TowerStageLevels

/-!
# The stages of a presentation as presented extensions

Let `λ : Θ → E` be a morphism of globular extensions, `P` a presentation of `λ` as a relative
cellular morphism, with stages `C_ℓ`, steps `F_ℓ`, filler data `K_ℓ = (I_ℓ, p_ℓ, h_ℓ)` and legs
`μ_ℓ`, and `s` a family of globular sum structures `s_g` in `Θ`, of tables `T_g`, on the arities
`a_g` of the generators `g = (ℓ, j)` of `P`. The file formalizes the subsection "The stages of a
presentation" of sec:presentedcomplexes-presented: the stages as presented extensions over `Θ`
(`towerStage`), the steps as cellular morphisms (`towerStageStep`) and the legs as morphisms to
`E_{P,s}` (`towerStageLeg`). The generators, outputs and maps `γ_ℓ` of the stages are defined in
`TowerStageGen.lean`, which also proves lem:tower-stage-leg, and lem:tower-stage-presents(1) is
proved in `TowerStageLevels.lean`.

For lem:tower-stage-presents(2), `towerStageStepRel` presents `F_ℓ` by the tower
`C_ℓ → C_{ℓ+1} → C_{ℓ+1} → ⋯` instead of the one-step presentation of lem:filling-one-step (in
`OneStep.lean`, which is not imported here).

## Background

A presentation `P : RelCellular λ` (def:rel-cellular) has the tower `P.tower`, with stages
`P.tower.chain.obj ℓ`, steps `P.tower.chain.step ℓ` and filler data `P.tower.fillers ℓ`, and a
colimit cocone `P.cocone` with legs `P.cocone.leg ℓ`; `P.genArity g` is `a_g`. The composite
`F_{<ℓ}` of the first `ℓ` steps is `chainUpTo P.tower.chain ℓ`, and the composite `F_{k,ℓ}` of the
steps from `k` to `ℓ` is `chainH P.tower.chain h` for a proof `h` of `k ≤ ℓ`
(def:tower-composite). A `GlobularSumOn Θ a` is a table with a colimit cocone of vertex `a` under
its diagram (def:globular-sum-structure).
Cells `ψ_X` of `D^T_D` present `F : C → D` over `λ` (`Presents`, def:outputs-present) if some
presentation of `F` has generators in bijection with the `X`, of arities in the image of `λ`, whose
fillers the comparisons `ζ` carry to the `ψ_X`. A presented extension (`PresentedExt`) is `E` with
a base `λ : Θ → E` and generators whose outputs present `λ` over `id_Θ`; `PresentedExt.Hom` and
`PresentedExt.CellularHom` are its morphisms and cellular morphisms, and `E_{P,s}` is
`PresentedExt.ofRelCellular` (def:presented-of-relcellular). The comparisons `ζ^σ_T` and
`ζ_{c,c'}` are `repCompare` and `sumCompare`, and `cellOfRestrict` reads a cell of the restriction
`σ^* Y` as a cell of `Y` (def:cell-to-restrict).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ E : GlobularExtension} {base : GlobularFunctor Θ E}

/-- The stage `ℓ` of `(P, s)` (def:presented-tower-stage): the presented extension over `Θ` with
underlying extension `C_ℓ`, base `F_{<ℓ}`, generators `Gen^ℓ_{T,n}` and outputs `ψ^ℓ_X`. -/
noncomputable def PresentedExt.towerStage (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) : PresentedExt Θ where
  ext := P.tower.chain.obj ℓ
  base := chainUpTo P.tower.chain ℓ
  Gen := TowerStageGen P s ℓ
  output := towerStageOutput P s
  presents := presents_towerStage P s ℓ

/-- A presentation of `F_ℓ` by the tower `C_ℓ → C_{ℓ+1} → C_{ℓ+1} → ⋯`, with filler data `K_ℓ` at
its first step and identities after, replacing the one-step presentation of lem:filling-one-step. -/
def PresentedExt.towerStageStepRel (P : RelCellular base) (ℓ : Nat) :
    RelCellular (P.tower.chain.step ℓ) :=
  towerStageCons (P.tower.fillers ℓ) (P.tower.free ℓ) (relCellularId (P.tower.chain.obj (ℓ + 1)))

/-- The new generators present the step (lem:tower-stage-presents(2)): the outputs of the
generators of stage `ℓ + 1` not of the form `old X`, the `new j`, present `F_ℓ` over `F_{<ℓ}`. -/
theorem PresentedExt.presents_towerStage_new (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) :
    Presents (chainUpTo P.tower.chain ℓ) (P.tower.chain.step ℓ)
      (fun T n => {X' : TowerStageGen P s (ℓ + 1) T n //
        ∀ X : TowerStageGen P s ℓ T n, TowerStageGen.old X ≠ X'})
      (fun X' => towerStageOutput P s X'.val) := by
  -- Step 1: the presentation `towerStageStepRel` of `F_ℓ`; its generator `(0, j)` goes to `new j`.
  refine ⟨towerStageStepRel P ℓ, fun r => match r with
      | ⟨0, j⟩ => ⟨_, _, ⟨TowerStageGen.new (P := P) (s := s) (ℓ := ℓ) j, fun X h => by cases h⟩⟩
      | ⟨_ + 1, x⟩ => Empty.elim x, ?_, ?_, ?_⟩
  · -- Step 2: injective, since `new j` goes to the generator `(ℓ, j)` of the tower.
    intro r r' h
    cases r with | mk k j => cases r' with | mk k' j' =>
    cases k with
    | succ k => exact Empty.elim j
    | zero =>
      cases k' with
      | succ k' => exact Empty.elim j'
      | zero =>
        have h1 : (⟨ℓ, j⟩ : P.tower.Gen) = ⟨ℓ, j'⟩ :=
          congrArg (fun z : Σ T : Table, Σ n : Nat, {X' : TowerStageGen P s (ℓ + 1) T n //
            ∀ X : TowerStageGen P s ℓ T n, TowerStageGen.old X ≠ X'} =>
              (towerStageToGen P s z.2.2.val).gen) h
        exact congrArg (Sigma.mk 0) (eq_of_heq (Sigma.mk.inj h1).right)
  · -- Step 3: surjective, since a generator of stage `ℓ + 1` that is not old is new.
    intro y
    cases y with | mk T y => cases y with | mk n y => cases y with | mk X' hX' =>
    cases X' with
    | old X => exact absurd rfl (hX' X)
    | new j => exact ⟨⟨0, j⟩, rfl⟩
  · -- Step 4: take the object `a_{(ℓ,j)}` and the structure `s_{(ℓ,j)}`; the filler is `h_{ℓ,j}`.
    intro r
    cases r with
    | mk k j =>
      cases k with
      | succ k => exact Empty.elim j
      | zero =>
        have h : (chainUpTo P.tower.chain ℓ).obj (P.genArity ⟨ℓ, j⟩)
            = (towerStageStepRel P ℓ).genArity ⟨0, j⟩ :=
          Eq.trans (towerStage_pair_obj P ℓ j).symm (Eq.trans (RelCellular.genArity_eq _ 0 j)
            ((towerStageStepRel P ℓ).tower.objSect.r_upTo 0 _)).symm
        refine ⟨P.genArity ⟨ℓ, j⟩, h, s ⟨ℓ, j⟩, ?_⟩
        refine congrArg (fun t => (⟨(s ⟨ℓ, j⟩).table, ((P.tower.fillers ℓ).pair j).dim,
          (sumCompare ((chainUpTo P.tower.chain (ℓ + 1)).mapCocone_isColimit
            (s ⟨ℓ, j⟩).isColimit) (chosenCocone (P.tower.chain.obj (ℓ + 1))
              (s ⟨ℓ, j⟩).table)).app _ t⟩ :
          Σ T : Table, Σ n : Nat, (tableRep (P.tower.chain.obj (ℓ + 1)) T).val.Cell (n + 1))) ?_
        -- Step 5: the two transports of `h_{ℓ,j}` agree.
        have hid := GlobularFunctor.id_cell (P.tower.chain.obj (ℓ + 1))
          ((P.tower.fillers ℓ).filler j).cell
        have hS := (towerStageStepRel P ℓ).genArity_spec ⟨0, j⟩
        have hA := (congrArg (P.tower.chain.step ℓ).obj h).symm
        exact Eq.trans
          (congrArg ((P.tower.chain.obj (ℓ + 1)).cat.comp (eqToHom hA))
            (congrArg ((P.tower.chain.obj (ℓ + 1)).cat.comp (eqToHom hS)) hid))
          (Eq.trans ((P.tower.chain.obj (ℓ + 1)).cat.assoc _ _ _).symm
            (congrArg (fun t => (P.tower.chain.obj (ℓ + 1)).cat.comp t
              ((P.tower.fillers ℓ).filler j).cell) (eqToHom_trans hS hA)))

/-- The step `F_ℓ`, with the inclusions `old` of `Gen^ℓ_{T,n}` into `Gen^{ℓ+1}_{T,n}`, as a cellular
morphism of presented extensions from stage `ℓ` to stage `ℓ + 1` (def:presented-tower-step). -/
noncomputable def PresentedExt.towerStageStep (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) :
    PresentedExt.CellularHom (towerStage P s ℓ) (towerStage P s (ℓ + 1)) where
  map := P.tower.chain.step ℓ
  base_comp := rfl
  gen X := TowerStageGen.old X
  gen_injective h := by
    cases h
    rfl
  output_gen _ := rfl
  presents_new := presents_towerStage_new P s ℓ

/-- The leg `μ_ℓ`, with the maps `γ_ℓ`, as a morphism of presented extensions from stage `ℓ` to
`E_{P,s}` (def:presented-tower-leg). -/
noncomputable def PresentedExt.towerStageLeg (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) :
    PresentedExt.Hom (towerStage P s ℓ) (ofRelCellular base P s) where
  map := P.cocone.leg ℓ
  base_comp := P.legUpTo ℓ
  gen X := towerStageToGen P s X
  gen_injective h := towerStageToGen_injective P s ℓ h
  output_gen X := towerStageLeg_output P s ℓ X
end HomotopyHypothesis.Globular
