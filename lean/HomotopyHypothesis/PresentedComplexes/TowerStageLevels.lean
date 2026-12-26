import HomotopyHypothesis.PresentedComplexes.TowerStageGen

/-!
# The outputs of a stage present the composite of the steps

Let `λ : Θ → E` be a morphism of globular extensions, `P` a presentation of `λ` as a relative
cellular morphism, with stages `C_ℓ`, steps `F_ℓ` and filler data `K_ℓ`, and `s` a family of
globular sum structures in `Θ` on the arities of the generators of `P`. This file proves
lem:tower-stage-presents(1), `presents_towerStage`: the outputs `ψ^ℓ_X` of the generators of
stage `ℓ` present the composite `F_{<ℓ}` of the first `ℓ` steps over `id_Θ`.

The proof is the descending induction of the blueprint. A generator `X` of stage `ℓ` has level at
least `m` if `γ_ℓ(X)` comes from a generator `(k, j)` of `P` with `m ≤ k`
(`TowerStageAbove`). For `m ≤ ℓ`, `presents_towerStageAbove` shows that the outputs of these
generators present `F_{m,ℓ}` over `F_{<m}`. The base case `m = ℓ` is
`presents_towerStageAbove_top`. The step from `m + 1` to `m` is `presents_towerStageAbove_step`,
which puts the step `F_m` with the filler data `K_m` in front of a presentation of `F_{m+1,ℓ}` by
`towerStageCons`. At `m = 0` the composite `F_{0,ℓ}` is `F_{<ℓ}`, and `Presents.of_equiv`
(lem:presents-rename) drops the condition on the level.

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
fillers the comparisons `ζ` carry to the `ψ_X`. The generators `Gen^ℓ_{T,n}`, the outputs `ψ^ℓ_X`
and the maps `γ_ℓ` are `TowerStageGen`, `towerStageOutput` and `towerStageToGen`
(def:tower-stage-generators, in `TowerStageGen.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ E : GlobularExtension} {base : GlobularFunctor Θ E}

/-- The generators of stage `ℓ` of level at least `m`: the generators `X` of stage `ℓ` such that
`γ_ℓ(X)` comes from a generator `(k, j)` of `P` with `m ≤ k`. -/
abbrev PresentedExt.TowerStageAbove (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (m ℓ : Nat) (T : Table) (n : Nat) :
    Type :=
  {X : TowerStageGen P s ℓ T n // m ≤ (towerStageToGen P s X).gen.1}

/-- Two generators of stage `ℓ` of level at least `m`, of arity tables and dimensions not assumed
equal, whose images under `γ_ℓ` come from the same generator of `P` are equal with their tables
and dimensions. -/
theorem PresentedExt.towerStageAbove_ext (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {m ℓ : Nat}
    (z z' : Σ T : Table, Σ n : Nat, TowerStageAbove P s m ℓ T n)
    (h : (towerStageToGen P s z.2.2.val).gen = (towerStageToGen P s z'.2.2.val).gen) : z = z' := by
  have h1 := towerStageToGen_gen_injective P s z.2.2.val z'.2.2.val h
  cases z with | mk T z => cases z with | mk n z => cases z with | mk X hX =>
  cases z' with | mk T' z' => cases z' with | mk n' z' => cases z' with | mk X' hX' =>
  cases h1
  rfl

/-- The presentation of `F' ∘ F₀`, for `F₀` adjoining exactly the fillers of `K`, by the tower of a
presentation `R'` of `F'` with `F₀` in front; its legs are `F' ∘ F₀`, `F'` and those of `R'`. -/
def PresentedExt.towerStageCons {A B D : GlobularExtension} {F₀ : GlobularFunctor A B}
    (K : FillerData F₀) (hK : IsFillingBy K) {F' : GlobularFunctor B D} (R' : RelCellular F') :
    RelCellular (GlobularFunctor.comp F' F₀) where
  tower := {
    chain := { next := fun n => R'.tower.chain.obj n, step := fun n => match n with
      | 0 => F₀
      | k + 1 => R'.tower.chain.step k }
    fillers := fun n => match n with
      | 0 => K
      | k + 1 => R'.tower.fillers k
    free := fun n => match n with
      | 0 => hK
      | k + 1 => R'.tower.free k }
  cocone := {
    leg := fun n => match n with
      | 0 => GlobularFunctor.comp F' F₀
      | 1 => F'
      | k + 2 => R'.cocone.leg (k + 1)
    leg_step := fun n => match n with
      | 0 => rfl
      | 1 => Eq.trans (R'.cocone.leg_step 0) R'.leg_zero
      | k + 2 => R'.cocone.leg_step (k + 1) }
  leg_zero := rfl
  isColimit := by
    intro W e
    -- Step 1: the legs of a cocone after the first form a cocone under the tower of `R'`.
    refine Exists.elim (R'.isColimit W ⟨fun k => e.leg (k + 1), fun k => e.leg_step (k + 1)⟩)
      (fun μ hμ => ?_)
    have h1 : GlobularFunctor.comp μ F' = e.leg 1 :=
      Eq.trans (congrArg (GlobularFunctor.comp μ) R'.leg_zero.symm) (hμ.left 0)
    -- Step 2: its mediating morphism is the unique one for the given cocone.
    refine ⟨μ, fun n => ?_, fun μ' hμ' => hμ.right μ' (fun k => ?_)⟩
    · cases n with
      | zero => exact Eq.trans (congrArg (fun G => GlobularFunctor.comp G F₀) h1) (e.leg_step 0)
      | succ k =>
        cases k with
        | zero => exact h1
        | succ k => exact hμ.left (k + 1)
    · cases k with
      | zero => exact Eq.trans (congrArg (GlobularFunctor.comp μ') R'.leg_zero) (hμ' 1)
      | succ k => exact hμ' (k + 2)

/-- The inductive step of lem:tower-stage-presents(1): let `m < ℓ`. If the outputs of the
generators of stage `ℓ` of level at least `m + 1` present `F_{m+1,ℓ}` over `F_{<m+1}`, then the
outputs of the generators of level at least `m` present `F_{m,ℓ}` over `F_{<m}`. The presentation
is `towerStageCons` applied to `K_m` and the given presentation of `F_{m+1,ℓ}`. -/
theorem PresentedExt.presents_towerStageAbove_step (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) {m ℓ : Nat} (hm : m < ℓ)
    (h : Presents (chainUpTo P.tower.chain (m + 1)) (chainH P.tower.chain hm)
      (TowerStageAbove P s (m + 1) ℓ) (fun X => towerStageOutput P s X.val)) :
    Presents (chainUpTo P.tower.chain m) (chainH P.tower.chain (Nat.le_of_lt hm))
      (TowerStageAbove P s m ℓ) (fun X => towerStageOutput P s X.val) := by
  refine Exists.elim h (fun R' hR' => Exists.elim hR' (fun e' he' => ?_))
  refine Eq.subst (motive := fun F => Presents (chainUpTo P.tower.chain m) F
    (TowerStageAbove P s m ℓ) (fun X => towerStageOutput P s X.val))
    (chainH_step P.tower.chain hm) ?_
  -- Step 1: the generator of stage `ℓ` over `(m, j)`, for each filler `j` of step `m`.
  have hX : ∀ j : (P.tower.fillers m).Index, ∃ X : TowerStageGen P s ℓ (s ⟨m, j⟩).table
      ((P.tower.fillers m).pair j).dim, towerStageToGen P s X = RelCellularGen.mk ⟨m, j⟩ :=
    fun j => exists_towerStageToGen P s ℓ ⟨m, j⟩ hm
  have hXm : ∀ j : (P.tower.fillers m).Index,
      (towerStageToGen P s (Classical.choose (hX j))).gen = ⟨m, j⟩ :=
    fun j => congrArg RelCellularGen.gen (Classical.choose_spec (hX j))
  -- Step 2: step `m` in front of the presentation of `F_{m+1,ℓ}`: `(0, j)` goes to the generator
  -- over `(m, j)`, and `(k + 1, g)` to the image of `(k, g)`.
  refine ⟨towerStageCons (P.tower.fillers m) (P.tower.free m) R', fun r => match r with
      | ⟨0, j⟩ => ⟨_, _, ⟨Classical.choose (hX j), Eq.subst
          (motive := fun r : P.tower.Gen => m ≤ r.1) (hXm j).symm (Nat.le_refl m)⟩⟩
      | ⟨k + 1, g⟩ => ⟨(e' ⟨k, g⟩).1, (e' ⟨k, g⟩).2.1, ⟨(e' ⟨k, g⟩).2.2.val,
          Nat.le_of_succ_le (e' ⟨k, g⟩).2.2.property⟩⟩, ?_, ?_, ?_⟩
  · -- Step 3: injective: `(0, j)` goes over `(m, j)`, and `(k + 1, g)` over a level above `m`.
    intro r r' hr
    have hk := congrArg (fun z : Σ T : Table, Σ n : Nat, TowerStageAbove P s m ℓ T n =>
      (towerStageToGen P s z.2.2.val).gen) hr
    cases r with | mk k g => cases r' with | mk k' g' =>
    cases k with
    | zero =>
      cases k' with
      | zero =>
        have h1 : (⟨m, g⟩ : P.tower.Gen) = ⟨m, g'⟩ := Eq.trans (hXm g).symm (Eq.trans hk (hXm g'))
        exact congrArg (Sigma.mk 0) (eq_of_heq (Sigma.mk.inj h1).right)
      | succ k' =>
        exact absurd (Eq.subst (motive := fun r : P.tower.Gen => m + 1 ≤ r.1)
          (Eq.trans hk.symm (hXm g)) (e' ⟨k', g'⟩).2.2.property) (Nat.lt_irrefl m)
    | succ k =>
      cases k' with
      | zero =>
        exact absurd (Eq.subst (motive := fun r : P.tower.Gen => m + 1 ≤ r.1)
          (Eq.trans hk (hXm g')) (e' ⟨k, g⟩).2.2.property) (Nat.lt_irrefl m)
      | succ k' =>
        have h1 : (⟨k, g⟩ : R'.tower.Gen) = ⟨k', g'⟩ :=
          he'.left (towerStageAbove_ext P s (e' ⟨k, g⟩) (e' ⟨k', g'⟩) hk)
        cases h1
        rfl
  · -- Step 4: surjective: a generator of level `m` lies over some `(m, j)`; one of level above `m`
    -- is in the presentation of `F_{m+1,ℓ}`.
    intro z
    cases Nat.eq_or_lt_of_le z.2.2.property with
    | inl heq =>
      have hj : ∃ j : (P.tower.fillers m).Index,
          (⟨m, j⟩ : P.tower.Gen) = (towerStageToGen P s z.2.2.val).gen := by
        revert heq
        generalize (towerStageToGen P s z.2.2.val).gen = r
        intro heq
        cases r with
        | mk k j =>
          subst heq
          exact ⟨j, rfl⟩
      exact Exists.elim hj (fun j hj' =>
        ⟨⟨0, j⟩, towerStageAbove_ext P s _ z (Eq.trans (hXm j) hj')⟩)
    | inr hlt =>
      refine Exists.elim (he'.right.left ⟨z.1, z.2.1, ⟨z.2.2.val, hlt⟩⟩)
        (fun r' hr' => ⟨⟨r'.1 + 1, r'.2⟩, ?_⟩)
      exact congrArg (fun z' : Σ T : Table, Σ n : Nat, TowerStageAbove P s (m + 1) ℓ T n =>
        (⟨z'.1, z'.2.1, ⟨z'.2.2.val, Nat.le_of_succ_le z'.2.2.property⟩⟩ :
          Σ T : Table, Σ n : Nat, TowerStageAbove P s m ℓ T n)) hr'
  · -- Step 5: the outputs.
    intro r
    cases r with
    | mk k g =>
      cases k with
      | zero =>
        -- Step 5a: `(0, j)` has the arity `a_{(m,j)}` read in `C_m`, and its output is the
        -- filler of `j` read along `F_{m+1,ℓ}` (`towerStage_new_output`).
        have hq := (towerStageCons (P.tower.fillers m) (P.tower.free m) R').genArity_spec ⟨0, g⟩
        have ha := IsRelativeCellular.obj_injective
          ⟨towerStageCons (P.tower.fillers m) (P.tower.free m) R'⟩
          (Eq.trans (congrArg (GlobularFunctor.comp (chainH P.tower.chain hm)
            (P.tower.chain.step m)).obj (towerStage_pair_obj P m g).symm) hq)
        have hp := (congrArg (GlobularFunctor.comp (chainH P.tower.chain hm)
          (P.tower.chain.step m)).obj ha).symm
        have hc : ∀ Y : RelCellularGen P s (s ⟨m, g⟩).table ((P.tower.fillers m).pair g).dim,
            Y = RelCellularGen.mk ⟨m, g⟩ → ∀ h : Y.gen.1 < ℓ,
              towerStageGenOutput P s ℓ Y h
                = towerStageGenOutput P s ℓ (RelCellularGen.mk ⟨m, g⟩) hm := by
          intro Y hY h
          subst hY
          rfl
        refine ⟨P.genArity ⟨m, g⟩, ha, s ⟨m, g⟩, ?_⟩
        refine congrArg (fun t => (⟨(s ⟨m, g⟩).table, ((P.tower.fillers m).pair g).dim, t⟩ :
          Σ T : Table, Σ n : Nat, (tableRep (P.tower.chain.obj ℓ) T).val.Cell (n + 1))) ?_
        refine Eq.trans ?_ (Eq.trans (hc _ (Classical.choose_spec (hX g)) _).symm
          (towerStageOutput_eq P s (Classical.choose (hX g))).symm)
        refine Eq.trans ?_ (towerStage_new_output P s g (chainH P.tower.chain hm) rfl
          (Eq.trans hq hp)).symm
        exact congrArg ((sumCompare _ _).app _) (Eq.trans ((P.tower.chain.obj ℓ).cat.assoc _ _ _).symm
          (congrArg (fun t => (P.tower.chain.obj ℓ).cat.comp t _) (eqToHom_trans hq hp)))
      | succ k =>
        -- Step 5b: `(k + 1, g)` has the arity and the output of `(k, g)` in the presentation of
        -- `F_{m+1,ℓ}`, up to transports.
        refine Exists.elim (he'.right.right ⟨k, g⟩) (fun a ha => Exists.elim ha (fun h hh =>
          Exists.elim hh (fun s' hs => ?_)))
        have hq' := R'.genArity_spec ⟨k, g⟩
        have hq := (towerStageCons (P.tower.fillers m) (P.tower.free m) R').genArity_spec ⟨k + 1, g⟩
        have ha' := IsRelativeCellular.obj_injective
          ⟨towerStageCons (P.tower.fillers m) (P.tower.free m) R'⟩
          (Eq.trans (congrArg (chainH P.tower.chain hm).obj h) (Eq.trans hq'.symm hq))
        have hp := (congrArg (GlobularFunctor.comp (chainH P.tower.chain hm)
          (P.tower.chain.step m)).obj ha').symm
        have hp' := (congrArg (chainH P.tower.chain hm).obj h).symm
        refine ⟨a, ha', s', Eq.trans ?_ hs⟩
        refine congrArg (fun t => (⟨s'.table, ((R'.tower.fillers k).pair g).dim,
          (sumCompare ((GlobularFunctor.comp (chainH P.tower.chain hm)
            (chainUpTo P.tower.chain (m + 1))).mapCocone_isColimit s'.isColimit)
            (chosenCocone (P.tower.chain.obj ℓ) s'.table)).app _ t⟩ :
          Σ T : Table, Σ n : Nat, (tableRep (P.tower.chain.obj ℓ) T).val.Cell (n + 1))) ?_
        exact Eq.trans (Eq.trans ((P.tower.chain.obj ℓ).cat.assoc _ _ _).symm
            (congrArg (fun t => (P.tower.chain.obj ℓ).cat.comp t _) (eqToHom_trans hq hp)))
          (Eq.trans (congrArg (fun t => (P.tower.chain.obj ℓ).cat.comp t _)
            (eqToHom_trans hq' hp')).symm ((P.tower.chain.obj ℓ).cat.assoc _ _ _))

/-- The base case of lem:tower-stage-presents(1): stage `ℓ` has no generator of level at least
`ℓ`, and the identity `F_{ℓ,ℓ}` is presented by the presentation of def:id-rel-cellular, which
has no generators. The hypothesis `h : ℓ ≤ ℓ` is the one under which `F_{ℓ,ℓ}` is defined. -/
theorem PresentedExt.presents_towerStageAbove_top (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) (h : ℓ ≤ ℓ) :
    Presents (chainUpTo P.tower.chain ℓ) (chainH P.tower.chain h) (TowerStageAbove P s ℓ ℓ)
      (fun X => towerStageOutput P s X.val) := by
  refine Eq.subst (motive := fun F => Presents (chainUpTo P.tower.chain ℓ) F
    (TowerStageAbove P s ℓ ℓ) (fun X => towerStageOutput P s X.val))
    (chainUp_refl (C := extCat) P.tower.chain.obj P.tower.chain.step ℓ).symm ?_
  refine ⟨relCellularId _, fun r => Empty.elim r.2, fun r => Empty.elim r.2, fun z => ?_,
    fun r => Empty.elim r.2⟩
  exact absurd (Nat.lt_of_le_of_lt z.2.2.property (towerStageToGen_level P s z.2.2.val))
    (Nat.lt_irrefl ℓ)

/-- For `m ≤ ℓ`, the outputs of the generators of stage `ℓ` of level at least `m` present
`F_{m,ℓ}` over `F_{<m}`. This is the descending induction on `m` of the proof of
lem:tower-stage-presents(1), written as an induction on `d` with `m + d = ℓ`. -/
theorem PresentedExt.presents_towerStageAbove (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) :
    ∀ (d m : Nat) (hm : m ≤ ℓ), m + d = ℓ →
      Presents (chainUpTo P.tower.chain m) (chainH P.tower.chain hm) (TowerStageAbove P s m ℓ)
        (fun X => towerStageOutput P s X.val)
  | 0, m, hm, h => by
    subst h
    exact presents_towerStageAbove_top P s m hm
  | d + 1, m, _, h => by
    have hlt : m < ℓ := Eq.subst (motive := fun x => m + 1 ≤ x) (Eq.trans (Nat.succ_add m d) h)
      (Nat.le_add_right (m + 1) d)
    exact presents_towerStageAbove_step P s hlt
      (presents_towerStageAbove P s ℓ d (m + 1) hlt (Eq.trans (Nat.succ_add m d) h))

/-- The outputs of a stage present the composite of the steps (lem:tower-stage-presents(1)): the
cells `ψ^ℓ_X` of the generators of stage `ℓ` present `F_{<ℓ}` over `id_Θ`. -/
theorem PresentedExt.presents_towerStage (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) (ℓ : Nat) :
    Presents (GlobularFunctor.id Θ) (chainUpTo P.tower.chain ℓ) (TowerStageGen P s ℓ)
      (towerStageOutput P s) := by
  -- Step 1: every generator of stage `ℓ` has level at least `0`, and `F_{0,ℓ} = F_{<ℓ}`
  -- (`presents_towerStageAbove`, lem:tower-composite-laws).
  have h := presents_towerStageAbove P s ℓ ℓ 0 (Nat.zero_le ℓ) (Nat.zero_add ℓ)
  have hF : chainH P.tower.chain (Nat.zero_le ℓ) = chainUpTo P.tower.chain ℓ :=
    chainUpTo_eq P.tower.chain (Nat.zero_le ℓ)
  -- Step 2: forget the level.
  exact Presents.of_equiv (fun X => X.val) (fun {_ _} _ _ hX => Subtype.ext hX)
    (fun {_ _} X => ⟨⟨X, Nat.zero_le _⟩, rfl⟩) (fun {_ _} _ => rfl)
    (Eq.subst (motive := fun F => Presents (GlobularFunctor.id Θ) F (TowerStageAbove P s 0 ℓ)
      (fun X => towerStageOutput P s X.val)) hF h)
end HomotopyHypothesis.Globular
