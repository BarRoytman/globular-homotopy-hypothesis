import HomotopyHypothesis.FreeModels.RankedCellsChain

/-!
# The constructed solution is universal

The constructed solution of a natural system of ranked generators is universal. Blueprint chapter
"Free models on globular sets" (`ch:free-models`), section "Attaching ranked generators"
(`sec:ranked-cells`): Step 4 of the proof of `thm:ranked-cells-universal`.

Given a solution `y` at a morphism of models `f : X → Y`, morphisms `φ_k : X^{(k)} → Y` with
`φ_k ∘ b_k = f` and `φ_k(v^k_h) = y_h` for `r(h) < k` are built by recursion on `k`
(`solLift`): `φ_0 = f`, and `φ_{k+1} = ⟨φ_k, (y_h)_{r(h) = k}⟩_{i_k}` is the morphism out of the
attachment (`def:attachment-lift`, `IsAttachment.lift`) extending `φ_k` by the cells `y_h` at the
generators of rank `k`. Its boundary condition is the solution equation of `y_h` together with
naturality along `φ_k` (`solLift_bdry`). The `φ_k` form a cocone, and the mediating morphism `g`
out of the colimit (`ChainFrom.CoconeAt.IsColimit.desc`, `lem:chain-colimit-desc`) satisfies
`g ∘ f₀ = f` and `g(y⁰_h) = y_h`. Any other such `g'` satisfies `g' ∘ λ_k = φ_k` for every `k`, by
induction on `k` with `lem:attachment-hom-ext` (`IsAttachment.hom_ext`), so `g' = g` by
`lem:chain-colimit-hom-ext` (`ChainFrom.CoconeAt.IsColimit.hom_ext`); this is
`isUniversal_colim`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X : Mod E}

/-- A morphism of models `φ : X^{(k)} → Y` extends the solution `y` at `f` at stage `k` if
`φ ∘ b_k = f` and `φ(v^k_h) = y_h` for every generator `h` of rank less than `k`. -/
def RankedCells.IsLiftAt (S : RankedCells X) {Y : Mod E} (f : (modelCat E).Hom X Y)
    (y : (h : S.Gen) → Y.val.Cell (S.dim h)) (k : Nat)
    (φ : (modelCat E).Hom (S.stage k).model Y) : Prop :=
  (modelCat E).comp φ (S.stage k).base = f ∧
    ∀ (h : S.Gen) (hh : S.rank h < k), φ.app _ ((S.stage k).val h hh) = y h

/-- The boundary condition for extending a morphism `φ` that extends the solution at stage `k`,
by the cells `y_h` at the generators `h` of rank `k`: `∂y_h` is the image under `φ` of the
boundary datum of `K_k` at `h`. Indeed
`∂y_h = ∂_h(f, y) = ∂_h(φ ∘ b_k, (φ(v^k_{h'}))_{h'}) = φ(∂_h(b_k, v^k))`, by the
solution equation, the two properties of `φ`, and naturality along `φ` applied to the solution
`v^k` below `k` (`isSolBelow_stage`). -/
theorem RankedCells.solLift_bdry {S : RankedCells X} (hS : S.IsNatural) {Y : Mod E}
    {f : (modelCat E).Hom X Y} {y : (h : S.Gen) → Y.val.Cell (S.dim h)} (hy : S.IsSol f y)
    {k : Nat} {φ : (modelCat E).Hom (S.stage k).model Y} (hφ : S.IsLiftAt f y k φ)
    (a : (S.stageCells (S.stage k)).Index) :
    Y.val.bdryOf ((S.stageCells (S.stage k)).dim a) (y a.val)
      = Presheaf.Bdry.map φ ((S.stageCells (S.stage k)).dim a)
          ((S.stageCells (S.stage k)).bdry a) := by
  have hnat := hS a.val φ (S.stage k).base
    (fun h hh => (S.stage k).val h (Nat.lt_of_lt_of_le hh (Nat.le_of_eq a.property)))
    ((isSolBelow_stage hS k).mono (Nat.le_of_eq a.property))
  have hvals : (fun (h : S.Gen) (_ : S.rank h < S.rank a.val) => y h)
      = (fun h hh => φ.app _
          ((S.stage k).val h (Nat.lt_of_lt_of_le hh (Nat.le_of_eq a.property)))) := by
    funext h hh
    exact (hφ.right h (Nat.lt_of_lt_of_le hh (Nat.le_of_eq a.property))).symm
  refine Eq.trans (hy a.val) ?_
  refine Eq.trans (congrArg (fun t => S.bdry a.val Y t (fun h _ => y h)) hφ.left.symm) ?_
  refine Eq.trans (congrArg (S.bdry a.val Y ((modelCat E).comp φ (S.stage k).base)) hvals) ?_
  exact hnat

/-- The morphism `φ_{k+1}` from `φ_k`: the morphism out of the attachment `i_k` extending `φ_k` by
the cells `y_h` at the generators `h` of rank `k` (`lem:attachment-lift`), together with the proof
that it extends the solution at stage `k + 1`. -/
noncomputable def RankedCells.solLiftStep {S : RankedCells X} (hS : S.IsNatural) {Y : Mod E}
    {f : (modelCat E).Hom X Y} {y : (h : S.Gen) → Y.val.Cell (S.dim h)} (hy : S.IsSol f y)
    {k : Nat} (φ : {φ : (modelCat E).Hom (S.stage k).model Y // S.IsLiftAt f y k φ}) :
    {φ : (modelCat E).Hom (S.stage (k + 1)).model Y // S.IsLiftAt f y (k + 1) φ} :=
  ⟨(S.isAttachment_stageStep k).lift Y φ.val (fun a => y a.val) (solLift_bdry hS hy φ.property),
    ⟨by
      refine Eq.trans ((modelCat E).assoc _ (S.stageStep k) (S.stage k).base).symm ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp t (S.stage k).base)
        ((S.isAttachment_stageStep k).lift_comp Y φ.val (fun a => y a.val)
          (solLift_bdry hS hy φ.property))) ?_
      exact φ.property.left,
    fun h hh => by
      by_cases hlt : S.rank h < k
      · refine Eq.trans (congrArg (PresheafHom.app _ _) (S.stage_val_succ_of_lt hlt)) ?_
        refine Eq.trans (congrArg (fun t : (modelCat E).Hom (S.stage k).model Y =>
          t.app _ ((S.stage k).val h hlt))
          ((S.isAttachment_stageStep k).lift_comp Y φ.val (fun a => y a.val)
            (solLift_bdry hS hy φ.property))) ?_
        exact φ.property.right h hlt
      · have he : S.rank h = k := Nat.le_antisymm (Nat.le_of_lt_succ hh) (Nat.le_of_not_lt hlt)
        refine Eq.trans (congrArg (PresheafHom.app _ _) (S.stage_val_succ_of_eq he)) ?_
        exact (S.isAttachment_stageStep k).lift_cell Y φ.val (fun a => y a.val)
          (solLift_bdry hS hy φ.property) ⟨h, he⟩⟩⟩

/-- The morphisms `φ_k`, by recursion on `k`: `φ_0 = f`, and `φ_{k+1}` is given by
`solLiftStep`. -/
noncomputable def RankedCells.solLift {S : RankedCells X} (hS : S.IsNatural) {Y : Mod E}
    {f : (modelCat E).Hom X Y} {y : (h : S.Gen) → Y.val.Cell (S.dim h)} (hy : S.IsSol f y)
    (k : Nat) : {φ : (modelCat E).Hom (S.stage k).model Y // S.IsLiftAt f y k φ} :=
  Nat.rec (motive := fun k => {φ : (modelCat E).Hom (S.stage k).model Y // S.IsLiftAt f y k φ})
    ⟨f, (modelCat E).comp_id f, fun h hh => absurd hh (Nat.not_lt_zero (S.rank h))⟩
    (fun _ φ => solLiftStep hS hy φ) k

/-- The morphisms `φ_k` are compatible with the steps: `φ_{k+1} ∘ i_k = φ_k`
(`lem:attachment-lift`, `IsAttachment.lift_comp`). -/
theorem RankedCells.solLift_step {S : RankedCells X} (hS : S.IsNatural) {Y : Mod E}
    {f : (modelCat E).Hom X Y} {y : (h : S.Gen) → Y.val.Cell (S.dim h)} (hy : S.IsSol f y)
    (k : Nat) :
    (modelCat E).comp (solLift hS hy (k + 1)).val (S.stageStep k) = (solLift hS hy k).val :=
  (S.isAttachment_stageStep k).lift_comp Y (solLift hS hy k).val (fun a => y a.val)
    (solLift_bdry hS hy (solLift hS hy k).property)

/-- The cocone of the morphisms `φ_k` over the chain of stages. -/
noncomputable def RankedCells.solCocone {S : RankedCells X} (hS : S.IsNatural) {Y : Mod E}
    {f : (modelCat E).Hom X Y} {y : (h : S.Gen) → Y.val.Cell (S.dim h)} (hy : S.IsSol f y) :
    S.stageChain.CoconeAt Y :=
  S.stageCocone (fun k => (solLift hS hy k).val) (solLift_step hS hy)

/-- A morphism of models `g' : Z → Y` with `g' ∘ f₀ = f` and `g'(y⁰_h) = y_h` for every `h`
satisfies `g' ∘ λ_k = φ_k` for every `k`. By induction on `k`; at `k + 1` by
`lem:attachment-hom-ext` (`IsAttachment.hom_ext`): after `i_k` both give `φ_k`, and at an attached
cell `c_{k,h}` both give `y_h`. -/
theorem RankedCells.comp_stageLeg_eq_solLift {S : RankedCells X} (hS : S.IsNatural)
    {Y : Mod E} {f : (modelCat E).Hom X Y} {y : (h : S.Gen) → Y.val.Cell (S.dim h)}
    (hy : S.IsSol f y) (g' : (modelCat E).Hom S.colimModel Y)
    (hg' : (modelCat E).comp g' S.colimBase = f ∧ ∀ h, g'.app _ (S.colimGen h) = y h) :
    ∀ k : Nat, (modelCat E).comp g' (S.stageLeg k) = (solLift hS hy k).val := by
  intro k
  induction k with
  | zero => exact hg'.left
  | succ k ih =>
    refine (S.isAttachment_stageStep k).hom_ext _ _ ?_ (fun a => ?_)
    · refine Eq.trans ((modelCat E).assoc g' (S.stageLeg (k + 1)) (S.stageStep k)) ?_
      refine Eq.trans (congrArg ((modelCat E).comp g') (S.stageLegOf_step S.colimCocone k)) ?_
      exact Eq.trans ih (solLift_step hS hy k).symm
    · refine Eq.trans (congrArg (g'.app _) (S.stageLeg_attachCell a.property)) ?_
      refine Eq.trans (hg'.right a.val) ?_
      exact ((S.isAttachment_stageStep k).lift_cell Y (solLift hS hy k).val (fun a => y a.val)
        (solLift_bdry hS hy (solLift hS hy k).property) a).symm

/-- The constructed solution is universal (Step 4 of the proof of `thm:ranked-cells-universal`).
For a natural system `S`, the triple `(Z, f₀, y⁰)` of the colimit of the chain of stages, its base
and its cells is a universal solution of `S` (`def:ranked-cells-universal`). -/
theorem RankedCells.isUniversal_colim {S : RankedCells X} (hS : S.IsNatural) :
    S.IsUniversal S.colimModel S.colimBase S.colimGen := by
  refine ⟨isSol_colim hS, fun Y f y hy => ?_⟩
  have hcocone := S.colimCocone_isColimit
  refine ⟨hcocone.desc (solCocone hS hy), ⟨hcocone.desc_leg (solCocone hS hy) 0, fun h => ?_⟩,
    fun g' hg' => ?_⟩
  · have hleg := hcocone.desc_leg (solCocone hS hy) (S.rank h + 1)
    refine Eq.trans (congrArg (fun t : (modelCat E).Hom (S.stage (S.rank h + 1)).model Y =>
      t.app _ (attachCell (S.stage (S.rank h)).model (S.stageCells (S.stage (S.rank h)))
        ⟨h, rfl⟩)) hleg) ?_
    exact (S.isAttachment_stageStep (S.rank h)).lift_cell Y (solLift hS hy (S.rank h)).val
      (fun a => y a.val) (solLift_bdry hS hy (solLift hS hy (S.rank h)).property) ⟨h, rfl⟩
  · refine hcocone.hom_ext g' (hcocone.desc (solCocone hS hy))
      (S.comp_leg_of_stageLegOf S.colimCocone g' (hcocone.desc (solCocone hS hy)) (fun k => ?_))
    refine Eq.trans (comp_stageLeg_eq_solLift hS hy g' hg' k) ?_
    refine Eq.trans (S.stageLegOf_stageCocone (fun k => (solLift hS hy k).val)
      (solLift_step hS hy) k).symm ?_
    exact (S.stageLegOf_comp S.colimCocone (solCocone hS hy) (hcocone.desc (solCocone hS hy))
      (hcocone.desc_leg (solCocone hS hy)) k).symm

end HomotopyHypothesis.Model
