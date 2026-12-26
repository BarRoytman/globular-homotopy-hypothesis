import HomotopyHypothesis.PresentedComplexes.PresentedHom

/-!
# The generators and outputs of the stages of a presentation

Let `λ : Θ → E` be a morphism of globular extensions, `P` a presentation of `λ` as a relative
cellular morphism, with stages `C_ℓ`, steps `F_ℓ`, filler data `K_ℓ = (I_ℓ, p_ℓ, h_ℓ)` and legs
`μ_ℓ`, and `s` a family of globular sum structures `s_g` in `Θ`, of tables `T_g`, on the arities
`a_g` of the generators `g = (ℓ, j)` of `P`. This file defines the generators `Gen^ℓ_{T,n}` of the
stages (`TowerStageGen`), their outputs `ψ^ℓ_X` (`towerStageOutput`) and the maps `γ_ℓ` to the
generators of `E_{P,s}` (`towerStageToGen`), all of def:tower-stage-generators, and proves
lem:tower-stage-leg: the maps `γ_ℓ` are injective (`towerStageToGen_injective`), and the output of
`γ_ℓ(X)` is the output of `X` read along the leg `μ_ℓ` (`towerStageLeg_output`).

The generators of the stages form one inductive family (rem:tower-stage-generators). The last
declarations of the file serve the proof of lem:tower-stage-presents(1) in
`TowerStageLevels.lean`. The theorem `towerStage_new_output` reads the output of a new generator
along a morphism, `towerStageOutput_eq` writes the output of every generator of stage `ℓ` as the
output of a new generator of an earlier stage read along a composite of steps, and
`exists_towerStageToGen` shows that every generator `(k, j)` of `P` with `k < ℓ` is in the image
of `γ_ℓ`. They have no blueprint node of their own.

## Background

A presentation `P : RelCellular λ` (def:rel-cellular) has the tower `P.tower`, with stages
`P.tower.chain.obj ℓ`, steps `P.tower.chain.step ℓ` and filler data `P.tower.fillers ℓ`, and a
colimit cocone `P.cocone` with legs `P.cocone.leg ℓ`; `P.genArity g` is `a_g`. The composite
`F_{<ℓ}` of the first `ℓ` steps is `chainUpTo P.tower.chain ℓ`, and the composite `F_{k,ℓ}` of the
steps from `k` to `ℓ` is `chainH P.tower.chain h` for a proof `h` of `k ≤ ℓ`
(def:tower-composite). A `GlobularSumOn Θ a` is a table with a colimit cocone of vertex `a` under
its diagram (def:globular-sum-structure).
The comparisons `ζ^σ_T` and `ζ_{c,c'}` are `repCompare` and `sumCompare`, and `cellOfRestrict`
reads a cell of the restriction `σ^* Y` as a cell of `Y` (def:cell-to-restrict). The output of a
generator of `E_{P,s}` is `relCellularOutput` (def:presented-of-relcellular).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ E : GlobularExtension} {base : GlobularFunctor Θ E}

/-- The generators `Gen^ℓ_{T,n}` of the stages of `(P, s)` (def:tower-stage-generators): none at
stage `0`, and at stage `ℓ + 1` the generators `old X` for `X` of stage `ℓ` and `new j` for
`j ∈ I_ℓ`, of arity table `T_{(ℓ,j)}` and dimension `d_{(ℓ,j)}`. -/
inductive PresentedExt.TowerStageGen (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) : Nat → Table → Nat → Type
  | old {ℓ : Nat} {T : Table} {n : Nat} (X : TowerStageGen P s ℓ T n) :
      TowerStageGen P s (ℓ + 1) T n
  | new {ℓ : Nat} (j : (P.tower.fillers ℓ).Index) :
      TowerStageGen P s (ℓ + 1) (s ⟨ℓ, j⟩).table ((P.tower.fillers ℓ).pair j).dim

/-- The pair `p_{ℓ,j}` lies at the object `F_{<ℓ}(a_{(ℓ,j)})` of `C_ℓ`
(lem:presentation-generator-arity(2), for the presentation `P`). -/
theorem PresentedExt.towerStage_pair_obj (P : RelCellular base) (ℓ : Nat)
    (j : (P.tower.fillers ℓ).Index) :
    ((P.tower.fillers ℓ).pair j).obj = (chainUpTo P.tower.chain ℓ).obj (P.genArity ⟨ℓ, j⟩) :=
  Eq.trans (P.tower.objSect.upTo_r ℓ _).symm
    (congrArg (chainUpTo P.tower.chain ℓ).obj (P.genArity_eq ℓ j).symm)

/-- The outputs `ψ^ℓ_X`, cells of `D^T_{C_ℓ}` (def:tower-stage-generators): `ψ^{ℓ+1}_{old X}` is
`ζ^{F_ℓ}_T(ψ^ℓ_X)`, read in `D^T_{C_{ℓ+1}}`, and `ψ^{ℓ+1}_{new j}` is `ζ(h_{ℓ,j})`, for the
comparison `ζ` from `(F_{<ℓ+1})_* s_{(ℓ,j)}` to the chosen cocone of `T_{(ℓ,j)}` in `C_{ℓ+1}`, with
`h_{ℓ,j}` transported to `F_{<ℓ+1}(a_{(ℓ,j)})` along `towerStage_pair_obj`. It is defined with the
recursor of `TowerStageGen`, one clause for each constructor; both clauses hold by definition. -/
noncomputable def PresentedExt.towerStageOutput (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    {ℓ : Nat} → {T : Table} → {n : Nat} → TowerStageGen P s ℓ T n →
      (tableRep (P.tower.chain.obj ℓ) T).val.Cell (n + 1) :=
  fun {ℓ} {T} {n} X =>
    @TowerStageGen.rec Θ E base P s
      (fun ℓ T n _ => (tableRep (P.tower.chain.obj ℓ) T).val.Cell (n + 1))
      (fun {ℓ} {T} {_} _ ψ =>
        Presheaf.cellOfRestrict (P.tower.chain.step ℓ) (tableRep (P.tower.chain.obj (ℓ + 1)) T).val
          ((repCompare (P.tower.chain.step ℓ) T).app _ ψ))
      (fun {ℓ} j =>
        (sumCompare ((chainUpTo P.tower.chain (ℓ + 1)).mapCocone_isColimit (s ⟨ℓ, j⟩).isColimit)
          (chosenCocone (P.tower.chain.obj (ℓ + 1)) (s ⟨ℓ, j⟩).table)).app _
          ((P.tower.chain.obj (ℓ + 1)).cat.comp
            (eqToHom (congrArg (P.tower.chain.step ℓ).obj (towerStage_pair_obj P ℓ j)))
            ((P.tower.fillers ℓ).filler j).cell))
      ℓ T n X

/-- The maps `γ_ℓ : Gen^ℓ_{T,n} → Gen^{E_{P,s}}_{T,n}` (def:tower-stage-generators): `γ_{ℓ+1}`
sends `old X` to `γ_ℓ(X)` and `new j` to the generator of `E_{P,s}` of `(ℓ, j)`. -/
def PresentedExt.towerStageToGen (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    {ℓ : Nat} → {T : Table} → {n : Nat} → TowerStageGen P s ℓ T n → RelCellularGen P s T n
  | _, _, _, TowerStageGen.old X => towerStageToGen P s X
  | _, _, _, TowerStageGen.new j => RelCellularGen.mk ⟨_, j⟩

/-- The generator `γ_ℓ(X)` comes from a generator of `P` of level less than `ℓ`. -/
theorem PresentedExt.towerStageToGen_level (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {ℓ : Nat} {T : Table} {n : Nat}
    (X : TowerStageGen P s ℓ T n) : (towerStageToGen P s X).gen.1 < ℓ := by
  induction X with
  | old X ih => exact Nat.lt_succ_of_lt ih
  | new j => exact Nat.lt_succ_self _

/-- Two generators of stage `ℓ`, of arity tables and dimensions not assumed equal, whose images
under `γ_ℓ` come from the same generator of `P` are equal with their tables and dimensions. -/
theorem PresentedExt.towerStageToGen_gen_injective (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {ℓ : Nat} {T T' : Table}
    {n n' : Nat} (X : TowerStageGen P s ℓ T n) :
    ∀ Y : TowerStageGen P s ℓ T' n',
      (towerStageToGen P s X).gen = (towerStageToGen P s Y).gen →
        (⟨T, n, X⟩ : Σ T : Table, Σ n : Nat, TowerStageGen P s ℓ T n) = ⟨T', n', Y⟩ := by
  induction X generalizing T' n' with
  | old X ih =>
    intro Y h
    cases Y with
    | old Y =>
      -- Step 1: two old generators: the induction hypothesis.
      exact congrArg (fun z : Σ T : Table, Σ n : Nat, TowerStageGen P s _ T n =>
        (⟨z.1, z.2.1, TowerStageGen.old z.2.2⟩ : Σ T : Table, Σ n : Nat,
          TowerStageGen P s (_ + 1) T n)) (ih Y h)
    | new j =>
      -- Step 2: an old generator comes from level below `ℓ`, the new generator `j` from level `ℓ`.
      exact absurd (towerStageToGen_level P s X) (Eq.subst (motive := fun k => ¬ k < _)
        (congrArg Sigma.fst h).symm (Nat.lt_irrefl _))
  | new j =>
    intro Y h
    cases Y with
    | old Y =>
      exact absurd (towerStageToGen_level P s Y) (Eq.subst (motive := fun k => ¬ k < _)
        (congrArg Sigma.fst h) (Nat.lt_irrefl _))
    | new j' =>
      -- Step 3: two new generators `(ℓ, j)` and `(ℓ, j')` are equal when `j = j'`.
      cases (eq_of_heq (Sigma.mk.inj h).2 : j = j')
      rfl

/-- The maps `γ_ℓ : Gen^ℓ_{T,n} → Gen^{E_{P,s}}_{T,n}` are injective (lem:tower-stage-leg(1)). -/
theorem PresentedExt.towerStageToGen_injective (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) {T : Table} {n : Nat} :
    Function.Injective (@towerStageToGen Θ E base P s ℓ T n) := by
  intro X Y h
  have h1 : (⟨T, n, X⟩ : Σ T : Table, Σ n : Nat, TowerStageGen P s ℓ T n) = ⟨T, n, Y⟩ :=
    towerStageToGen_gen_injective P s X Y (congrArg RelCellularGen.gen h)
  have h2 : (⟨n, X⟩ : Σ n : Nat, TowerStageGen P s ℓ T n) = ⟨n, Y⟩ := eq_of_heq (Sigma.mk.inj h1).2
  exact eq_of_heq (Sigma.mk.inj h2).2

/-- Comparisons `ζ` out of equal colimit cocones `c₁ = c₂` agree on `y` after `y` is transported
from the vertex of `c₁` to that of `c₂` (def:globular-sum-comparison). -/
theorem PresentedExt.towerStage_sumCompare_eq {D : GlobularExtension} {T : Table}
    {c₁ c₂ : Cocone (Functor.comp D.incl T.functor)} (h : c₁ = c₂) (hc₁ : IsColimit c₁)
    (hc₂ : IsColimit c₂) (c' : Cocone (Functor.comp D.incl T.functor)) {m : Nat}
    (y : D.Cell m c₁.pt) (e : c₁.pt = c₂.pt) :
    (sumCompare hc₁ c').app _ y = (sumCompare hc₂ c').app _ (D.cat.comp (eqToHom e) y) := by
  subst h
  rw [eqToHom_of_refl e, D.cat.id_comp]

/-- The legs keep outputs (lem:tower-stage-leg(2)): for every generator `X` of stage `ℓ`, the
output of `γ_ℓ(X)` in `E_{P,s}` is `ζ^{μ_ℓ}_T(ψ^ℓ_X)`, read in `D^T_E`. -/
theorem PresentedExt.towerStageLeg_output (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) {T : Table} {n : Nat}
    (X : TowerStageGen P s ℓ T n) :
    relCellularOutput P s (towerStageToGen P s X)
      = Presheaf.cellOfRestrict (P.cocone.leg ℓ) (tableRep E T).val
          ((repCompare (P.cocone.leg ℓ) T).app _ (towerStageOutput P s X)) := by
  induction X with
  | @old ℓ T n X ih =>
    -- Step 1: an old generator, by `μ_{ℓ+1} ∘ F_ℓ = μ_ℓ`, composition of comparisons, induction.
    refine Eq.trans ih ?_
    refine Eq.trans ?_ (cellOfRestrict_repCompare_comp (P.cocone.leg (ℓ + 1))
      (P.tower.chain.step ℓ) T (towerStageOutput P s X)).symm
    have hstep : GlobularFunctor.comp (P.cocone.leg (ℓ + 1)) (P.tower.chain.step ℓ)
        = P.cocone.leg ℓ := P.cocone.leg_step ℓ
    exact congrArg (fun G : GlobularFunctor (P.tower.chain.obj ℓ) E =>
      Presheaf.cellOfRestrict G (tableRep E T).val
        ((repCompare G T).app _ (towerStageOutput P s X)))
      hstep.symm
  | @new ℓ j =>
    -- Step 2: a new generator `j`, by lem:representable-comparison-image-cell for `h_{ℓ,j}`.
    have hS := (s ⟨ℓ, j⟩).isColimit
    have hrep := repCompare_sumCompare (P.cocone.leg (ℓ + 1))
      ((chainUpTo P.tower.chain (ℓ + 1)).mapCocone_isColimit hS)
      ((P.tower.chain.obj (ℓ + 1)).cat.comp
        (eqToHom (congrArg (P.tower.chain.step ℓ).obj (towerStage_pair_obj P ℓ j)))
        ((P.tower.fillers ℓ).filler j).cell)
    refine Eq.trans ?_ (Eq.trans (congrArg (Presheaf.cellOfRestrict (P.cocone.leg (ℓ + 1)) _) hrep)
      (Presheaf.cellOfRestrict_cellToRestrict (P.cocone.leg (ℓ + 1)) _ _)).symm
    -- Step 3: the image of `(F_{<ℓ+1})_* s_{(ℓ,j)}` under `μ_{ℓ+1}` is `λ_* s_{(ℓ,j)}`.
    have e2 : (P.cocone.leg (ℓ + 1)).obj ((chainUpTo P.tower.chain (ℓ + 1)).obj (P.genArity ⟨ℓ, j⟩))
        = base.obj (P.genArity ⟨ℓ, j⟩) :=
      congrArg (fun G : GlobularFunctor Θ E => G.obj (P.genArity ⟨ℓ, j⟩)) (P.legUpTo (ℓ + 1))
    have hco : (P.cocone.leg (ℓ + 1)).mapCocone
          ((chainUpTo P.tower.chain (ℓ + 1)).mapCocone (s ⟨ℓ, j⟩).cocone)
        = base.mapCocone (s ⟨ℓ, j⟩).cocone := by
      refine Cocone.ext _ _ e2 (fun v => ?_)
      exact Eq.trans (congrArg (E.cat.comp (eqToHom e2))
          (GlobularFunctor.comp_cell (P.cocone.leg (ℓ + 1)) (chainUpTo P.tower.chain (ℓ + 1))
            ((s ⟨ℓ, j⟩).leg v)).symm)
        (GlobularFunctor.cell_eq_of_eq (P.legUpTo (ℓ + 1)) ((s ⟨ℓ, j⟩).leg v) e2)
    refine Eq.trans ?_
      (towerStage_sumCompare_eq hco _ (base.mapCocone_isColimit hS) _ _ e2).symm
    -- Step 4: the two transports of `μ_{ℓ+1}(h_{ℓ,j})` agree.
    refine congrArg ((sumCompare (base.mapCocone_isColimit hS)
      (chosenCocone E (s ⟨ℓ, j⟩).table)).app _) ?_
    have e1 : (P.tower.chain.step ℓ).obj ((P.tower.fillers ℓ).pair j).obj
        = (P.tower.chain.step ℓ).obj ((chainUpTo P.tower.chain ℓ).obj (P.genArity ⟨ℓ, j⟩)) :=
      congrArg (P.tower.chain.step ℓ).obj (towerStage_pair_obj P ℓ j)
    have h1 := GlobularFunctor.cell_postcomp (P.cocone.leg (ℓ + 1)) (eqToHom e1)
      ((P.tower.fillers ℓ).filler j).cell
    have h2 := Functor.map_eqToHom (P.cocone.leg (ℓ + 1)).functor e1
    have h3 := eqToHom_trans (C := E.cat) (congrArg (P.cocone.leg (ℓ + 1)).functor.obj e1) e2
    have h4 := E.cat.assoc (eqToHom e2) (eqToHom (congrArg (P.cocone.leg (ℓ + 1)).functor.obj e1))
      ((P.cocone.leg (ℓ + 1)).cell ((P.tower.fillers ℓ).filler j).cell)
    refine Eq.trans ?_ (congrArg (E.cat.comp (eqToHom e2)) h1).symm
    refine Eq.trans ?_ (congrArg (fun t => E.cat.comp (eqToHom e2)
      (E.cat.comp t ((P.cocone.leg (ℓ + 1)).cell ((P.tower.fillers ℓ).filler j).cell))) h2).symm
    refine Eq.trans ?_ h4
    exact (congrArg (fun t => E.cat.comp t
      ((P.cocone.leg (ℓ + 1)).cell ((P.tower.fillers ℓ).filler j).cell)) h3).symm

/-- The output of a new generator read along a morphism (lem:representable-comparison-image-cell,
for the filler `h_{m,j}`): let `j ∈ I_m`, let `G : C_{m+1} → D` and `λ' : Θ → D` be morphisms of
globular extensions with `G ∘ F_{<m+1} = λ'`, and let `e` be an equation of the object
`G(F_m(p_{m,j}))` with `λ'(a_{(m,j)})`. Then `ζ^G_T(ψ^{m+1}_j)`, read in `D^T_D` for
`T = T_{(m,j)}`, is `ζ(G(h_{m,j}))`, for the comparison `ζ` from `λ'_* s_{(m,j)}` to the chosen
cocone of `T` in `D`, with `G(h_{m,j})` transported along `e`. -/
theorem PresentedExt.towerStage_new_output (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {m : Nat}
    (j : (P.tower.fillers m).Index) {D : GlobularExtension}
    (G : GlobularFunctor (P.tower.chain.obj (m + 1)) D) {base' : GlobularFunctor Θ D}
    (hG : GlobularFunctor.comp G (chainUpTo P.tower.chain (m + 1)) = base')
    (e : G.obj ((P.tower.chain.step m).obj ((P.tower.fillers m).pair j).obj)
      = base'.obj (P.genArity ⟨m, j⟩)) :
    Presheaf.cellOfRestrict G (tableRep D (s ⟨m, j⟩).table).val
        ((repCompare G (s ⟨m, j⟩).table).app _ (towerStageOutput P s (TowerStageGen.new j)))
      = (sumCompare (base'.mapCocone_isColimit (s ⟨m, j⟩).isColimit)
          (chosenCocone D (s ⟨m, j⟩).table)).app _
          (D.cat.comp (eqToHom e) (G.cell ((P.tower.fillers m).filler j).cell)) := by
  have hS := (s ⟨m, j⟩).isColimit
  have e1 : (P.tower.chain.step m).obj ((P.tower.fillers m).pair j).obj
      = (P.tower.chain.step m).obj ((chainUpTo P.tower.chain m).obj (P.genArity ⟨m, j⟩)) :=
    congrArg (P.tower.chain.step m).obj (towerStage_pair_obj P m j)
  -- Step 1: the comparison of the image of the filler (lem:representable-comparison-image-cell).
  have hrep := repCompare_sumCompare G ((chainUpTo P.tower.chain (m + 1)).mapCocone_isColimit hS)
    ((P.tower.chain.obj (m + 1)).cat.comp (eqToHom e1) ((P.tower.fillers m).filler j).cell)
  refine Eq.trans (Eq.trans (congrArg (Presheaf.cellOfRestrict G _) hrep)
    (Presheaf.cellOfRestrict_cellToRestrict G _ _)) ?_
  -- Step 2: the image under `G` of the image globular sum under `F_{<m+1}` is the image globular
  -- sum under `λ' = G ∘ F_{<m+1}`.
  have e2 : G.obj ((chainUpTo P.tower.chain (m + 1)).obj (P.genArity ⟨m, j⟩))
      = base'.obj (P.genArity ⟨m, j⟩) :=
    congrArg (fun G' : GlobularFunctor Θ D => G'.obj (P.genArity ⟨m, j⟩)) hG
  have hco : G.mapCocone ((chainUpTo P.tower.chain (m + 1)).mapCocone (s ⟨m, j⟩).cocone)
      = base'.mapCocone (s ⟨m, j⟩).cocone := by
    refine Cocone.ext _ _ e2 (fun v => ?_)
    exact Eq.trans (congrArg (D.cat.comp (eqToHom e2))
        (GlobularFunctor.comp_cell G (chainUpTo P.tower.chain (m + 1)) ((s ⟨m, j⟩).leg v)).symm)
      (GlobularFunctor.cell_eq_of_eq hG ((s ⟨m, j⟩).leg v) e2)
  refine Eq.trans (towerStage_sumCompare_eq hco _ (base'.mapCocone_isColimit hS) _ _ e2) ?_
  refine congrArg ((sumCompare (base'.mapCocone_isColimit hS)
    (chosenCocone D (s ⟨m, j⟩).table)).app _) ?_
  -- Step 3: the two transports of the image of the filler agree.
  have h1 := GlobularFunctor.cell_postcomp G (eqToHom e1) ((P.tower.fillers m).filler j).cell
  have h2 := Functor.map_eqToHom G.functor e1
  have h3 := eqToHom_trans (C := D.cat) (congrArg G.functor.obj e1) e2
  have h4 := D.cat.assoc (eqToHom e2) (eqToHom (congrArg G.functor.obj e1))
    (G.cell ((P.tower.fillers m).filler j).cell)
  refine Eq.trans (congrArg (D.cat.comp (eqToHom e2)) h1) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp (eqToHom e2)
    (D.cat.comp t (G.cell ((P.tower.fillers m).filler j).cell))) h2) ?_
  refine Eq.trans h4.symm ?_
  exact congrArg (fun t => D.cat.comp t (G.cell ((P.tower.fillers m).filler j).cell)) h3

/-- The output at stage `ℓ` of a generator `(k, j)` of `P` with `k < ℓ`: the output `ψ^{k+1}_j`
of the new generator `j` of stage `k + 1`, read along `F_{k+1,ℓ}` as a cell of `D^T_{C_ℓ}`. -/
noncomputable def PresentedExt.towerStageGenOutput (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) :
    {T : Table} → {n : Nat} → (Y : RelCellularGen P s T n) → Y.gen.1 < ℓ →
      (tableRep (P.tower.chain.obj ℓ) T).val.Cell (n + 1)
  | _, _, RelCellularGen.mk ⟨_, j⟩, h =>
    Presheaf.cellOfRestrict (chainH P.tower.chain h) _
      ((repCompare (chainH P.tower.chain h) _).app _ (towerStageOutput P s (TowerStageGen.new j)))

/-- Reading `towerStageGenOutput` along the step `F_ℓ` gives `towerStageGenOutput` at stage
`ℓ + 1`, because `F_{k+1,ℓ+1} = F_ℓ ∘ F_{k+1,ℓ}` (lem:tower-composite-laws(2)) and comparisons
compose (lem:representable-comparison-compose(b)). -/
theorem PresentedExt.towerStageGenOutput_succ (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) {T : Table} {n : Nat}
    (Y : RelCellularGen P s T n) (h : Y.gen.1 < ℓ) (h' : Y.gen.1 < ℓ + 1) :
    Presheaf.cellOfRestrict (P.tower.chain.step ℓ) (tableRep (P.tower.chain.obj (ℓ + 1)) T).val
        ((repCompare (P.tower.chain.step ℓ) T).app _ (towerStageGenOutput P s ℓ Y h))
      = towerStageGenOutput P s (ℓ + 1) Y h' := by
  cases Y with
  | mk r =>
    cases r with
    | mk k j =>
      refine Eq.trans (cellOfRestrict_repCompare_comp (P.tower.chain.step ℓ)
        (chainH P.tower.chain h) _ _) ?_
      exact congrArg (fun G => Presheaf.cellOfRestrict G (tableRep _ _).val
        ((repCompare G _).app _ (towerStageOutput P s (TowerStageGen.new j))))
        (chainH_succ P.tower.chain h).symm

/-- For a morphism `G : A → A` of globular extensions equal to the identity, the cell `ζ^G_T(x)`,
read back as a cell of `D^T_A`, is `x` (lem:representable-comparison-compose(a)). -/
theorem PresentedExt.towerStage_cellOfRestrict_repCompare_id {A : GlobularExtension}
    (G : GlobularFunctor A A) (hG : G = GlobularFunctor.id A) (T : Table) {k : Nat}
    (x : (tableRep A T).val.Cell k) :
    Presheaf.cellOfRestrict G (tableRep A T).val ((repCompare G T).app _ x) = x := by
  subst hG
  rw [repCompare_id]
  exact cellOfRestrict_id A _ x

/-- The output of a generator `X` of stage `ℓ` is the output of the new generator `j` of stage
`k + 1` read along `F_{k+1,ℓ}`, for the generator `(k, j)` of `P` with `γ_ℓ(X) = (k, j)`.
Induction on `X`. -/
theorem PresentedExt.towerStageOutput_eq (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {ℓ : Nat} {T : Table} {n : Nat}
    (X : TowerStageGen P s ℓ T n) :
    towerStageOutput P s X
      = towerStageGenOutput P s ℓ (towerStageToGen P s X) (towerStageToGen_level P s X) := by
  induction X with
  | @old ℓ T n X ih =>
    -- Step 1: an old generator: the induction hypothesis, read through the step `F_ℓ`.
    refine Eq.trans (congrArg (fun x => Presheaf.cellOfRestrict (P.tower.chain.step ℓ)
      (tableRep _ T).val ((repCompare (P.tower.chain.step ℓ) T).app _ x)) ih) ?_
    exact towerStageGenOutput_succ P s ℓ (towerStageToGen P s X) _ _
  | @new ℓ j =>
    -- Step 2: the new generator `j`: `F_{ℓ+1,ℓ+1}` is the identity.
    exact (towerStage_cellOfRestrict_repCompare_id _
      (chainUp_refl (C := extCat) P.tower.chain.obj P.tower.chain.step (ℓ + 1)) _ _).symm

/-- Every generator `(k, j)` of `P` with `k < ℓ` is `γ_ℓ(X)` for a generator `X` of stage `ℓ`, of
arity table `T_{(k,j)}` and dimension `d_{(k,j)}`. Induction on `ℓ`. -/
theorem PresentedExt.exists_towerStageToGen (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    ∀ (ℓ : Nat) (r : P.tower.Gen), r.1 < ℓ → ∃ X : TowerStageGen P s ℓ (s r).table
      (P.genSystem.pairDim r), towerStageToGen P s X = RelCellularGen.mk r
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | ℓ + 1, ⟨k, j⟩, h => by
    cases Nat.lt_or_ge k ℓ with
    | inl hk =>
      exact Exists.elim (exists_towerStageToGen P s ℓ ⟨k, j⟩ hk)
        (fun X hX => ⟨TowerStageGen.old X, hX⟩)
    | inr hk =>
      have hkℓ : k = ℓ := Nat.le_antisymm (Nat.le_of_lt_succ h) hk
      subst hkℓ
      exact ⟨TowerStageGen.new j, rfl⟩
end HomotopyHypothesis.Globular
