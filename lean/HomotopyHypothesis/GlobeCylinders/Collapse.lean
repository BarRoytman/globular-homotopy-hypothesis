import HomotopyHypothesis.GlobeCylinders.ConstantExists

/-!
# The collapse of the cylinder of a globe

This file formalizes the subsection "The collapse" of the section "The cylinders of the globe and
boundary complexes" (`sec:globecylinders-cylinders`). Let `Θ` be a globular completion, `E` a presented
extension over `Θ` with composition operations `O` on its globular extension, `Φ` a consistent filler
set on `E` defined at every marked generator, `χ` a family of constant cells, and `n ≥ 0`. The
*collapse datum* is the cylinder datum `(j_n, k_n, x)` for `(D^n, ∅)` in `D^{n+1}`, with the source
and target inclusions as bottom and top, and the component `j_n(g_v(χ_i))` at an attached cell `v` of
dimension `i < n` (a proper face of `γ_n`) and `γ_{n+1} ∗_n j_n(χ_n)` at `γ_n` (`collapseComp`,
`collapseDatum`, blueprint `def:globe-collapse`). It is compatible (`isCompatible_collapseDatum`): the
constant family `η_{D^n}` is compatible at every cell of `D^n` (`lem:constant-family-compatible`), so
`j_n` carries the conjugate of an attached cell `v` by `η_{D^n}` to the conjugate of `j_n(v)` by the
values of the datum (`lem:conjugate-natural`, `conjugate_collapseDatum`); at a proper face `v` the
value `j_n(η_{D^n}(v))` runs from there to `j_n(v) = k_n(v)`, and at `γ_n` the value runs from
`j_n(src χ_n)` to `tgt γ_{n+1} = k_n(γ_n)`. The collapse `ζ_n : Cyl(D^n, ∅) → D^{n+1}` is its lift
(`collapse`), and it satisfies `ζ_n ∘ β = j_n`, `ζ_n ∘ θ = k_n` and
`ζ_n ∘ (b_n)_♯ = j_n ∘ b_n ∘ ϖ_{∂D^n}` (`collapse_comp_bot`, `collapse_comp_top`, `collapse_comp_bdry`,
`lem:globe-collapse`).

## Background

`sourceInclusion E n` and `targetInclusion E n` are `j_n` and `k_n` (`def:source-inclusion`,
`def:target-inclusion`), naming the source and the target of `γ_{n+1}`. `O.whiskerL Y h m x` is the
composite `m ∗_j x` of `def:ops-composites`, with faces `lem:ops-composites-faces`. The other notation
is that of Constant.lean and ConstantExists.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The component of the collapse datum at a `k`-cell `z` of `D^n` (blueprint `def:globe-collapse`,
the components): `γ_{n+1} ∗_n j_n(χ_n)` when `k = n`, and `j_n(g_z(χ_k))` otherwise. No node of its
own. -/
noncomputable def collapseComp (O : CompositionOps E.ext)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n k : Nat)
    (z : (globeModel E.ext n).val.Cell k) : (globeModel E.ext (n + 1)).val.Cell (k + 1) :=
  if h : k = n then
    Eq.mpr (congrArg (fun j => (globeModel E.ext (n + 1)).val.Cell (j + 1)) h)
      (O.whiskerL (globeModel E.ext (n + 1)) (Nat.lt_succ_self n) (globeCell E.ext (n + 1))
        ((sourceInclusion E.ext n).app _ (χ n)))
  else (sourceInclusion E.ext n).app _ ((homOfCell z).app _ (χ k))

/-- The component at `γ_n`. No node of its own. -/
theorem collapseComp_self (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n : Nat)
    (z : (globeModel E.ext n).val.Cell n) :
    collapseComp O χ n n z = O.whiskerL (globeModel E.ext (n + 1)) (Nat.lt_succ_self n)
      (globeCell E.ext (n + 1)) ((sourceInclusion E.ext n).app _ (χ n)) :=
  dite_eq_left_of_eq_true (eq_true rfl)

/-- The components at the cells of lower dimension. No node of its own. -/
theorem collapseComp_ne (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n : Nat) {k : Nat}
    (hk : k ≠ n) (z : (globeModel E.ext n).val.Cell k) :
    collapseComp O χ n k z = (sourceInclusion E.ext n).app _ ((homOfCell z).app _ (χ k)) :=
  dite_eq_right_of_eq_false (eq_false hk)

/-- **The collapse** (blueprint `def:globe-collapse`), the datum. For a family `χ` of cells `χ_k` of
`D^k` and `n ≥ 0`, the cylinder datum `(j_n, k_n, x)` for `(D^n, ∅)` in `D^{n+1}` whose component at
an index with attached cell `z` is `collapseComp O χ n _ z`. -/
noncomputable def collapseDatum (O : CompositionOps E.ext)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n : Nat) :
    PairCylDatum (tableRepComplex E.ext (Table.point n)).emptyPair (globeModel E.ext (n + 1)) where
  bot := sourceInclusion E.ext n
  top := targetInclusion E.ext n
  comp a _ := collapseComp O χ n _ ((tableRepComplex E.ext (Table.point n)).pres.cellOf a).2
  agree_base := Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm
  agree _ ha := False.elim ha

/-- The value of the collapse datum at an attached cell `x = z_c` is its component
(`lem:pair-values-unfold` (b)). No node of its own. -/
theorem value_collapseDatum_of_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n : Nat)
    (c : (tableRepComplex E.ext (Table.point n)).pres.Idx) {k : Nat}
    {x : (globeModel E.ext n).val.Cell k}
    (hc : (tableRepComplex E.ext (Table.point n)).pres.cellOf c = ⟨k, x⟩) :
    value hΘ Φ (collapseDatum O χ n) x = some (collapseComp O χ n k x) := by
  have key : ∀ s : Σ k : Nat, (globeModel E.ext n).val.Cell k,
      s = (tableRepComplex E.ext (Table.point n)).pres.cellOf c →
      value hΘ Φ (collapseDatum O χ n) s.2 = some (collapseComp O χ n s.1 s.2) := by
    intro s hs
    subst hs
    exact value_cellOf hΘ Φ (collapseDatum O χ n) c (fun h => h)
  exact key ⟨k, x⟩ hc.symm

/-- The source and target inclusions agree at the proper faces of `γ_n`: both send
`ε_{k,n}^* γ_n` to `ε_{k,n+1}^* γ_{n+1}` (`lem:iterated-face-face`). No node of its own. -/
theorem sourceInclusion_cellFace (n k : Nat) (hk : k < n) (ε : Globe.Face) :
    (sourceInclusion E.ext n).app _ (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
      = (targetInclusion E.ext n).app _
          (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) := by
  refine Eq.trans (cellFace_map _ hk ε _) (Eq.trans ?_ (cellFace_map _ hk ε _).symm)
  refine Eq.trans (congrArg (cellFace _ hk ε) (homOfCell_globeCell _)) ?_
  refine Eq.trans (cellFace_cellFace _ hk (Nat.lt_succ_self n) ε Globe.Face.sigma _) ?_
  refine Eq.trans ?_ (congrArg (cellFace _ hk ε) (homOfCell_globeCell _)).symm
  exact (cellFace_cellFace _ hk (Nat.lt_succ_self n) ε Globe.Face.tau _).symm

/-- The values of the collapse datum at the proper faces of `γ_n` are the cells `j_n(g_v(χ_k))`
(`lem:pair-values-unfold` (b), `lem:globe-complex-cells` (2)). No node of its own. -/
theorem value_collapseDatum_face (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (n k : Nat) (hk : k < n)
    (ε : Globe.Face) :
    value hΘ Φ (collapseDatum O χ n) (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
      = some ((sourceInclusion E.ext n).app _
          ((homOfCell (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))).app _ (χ k))) :=
  Exists.elim ((globeComplex_attached (E := E.ext) n).2 k hk ε)
    (fun c hc => Eq.trans (value_collapseDatum_of_cellOf hΘ Φ χ n c hc)
      (congrArg some (collapseComp_ne χ n (Nat.ne_of_lt hk) _)))

/-- The conjugate of `j_n(v)` along a cell `v` of `D^n` by the values of the collapse datum is the
image under `j_n` of the conjugate of `v` along `v` by the constant family `η_{D^n}`, if the values at
the proper faces `u` of `v` are the cells `j_n(η_{D^n}(u))`: `lem:conjugate-natural` for `j_n`, whose
hypothesis is the compatibility of `η_{D^n}` at the proper faces of `v`
(`lem:constant-family-compatible`). A step of the proof of `def:globe-collapse`; no node of its
own. -/
theorem conjugate_collapseDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ) (n k : Nat)
    (v : (globeModel E.ext n).val.Cell k)
    (hvals : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      value hΘ Φ (collapseDatum O χ n) (cellFace (globeModel E.ext n).val hi ε v)
        = some ((sourceInclusion E.ext n).app _
            ((homOfCell (cellFace (globeModel E.ext n).val hi ε v)).app _ (χ i)))) :
    Model.conjugate O (globCells (globeModel E.ext n).val) (globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub))
        (globeModel E.ext (n + 1)) v ((sourceInclusion E.ext n).app _ v)
        (fun _ _ u _ => (value hΘ Φ (collapseDatum O χ n) u).getD
          (O.identity (globeModel E.ext (n + 1)) ((sourceInclusion E.ext n).app _ u)))
      = (sourceInclusion E.ext n).app _ (Model.conjugate O (globCells (globeModel E.ext n).val)
          (globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub)) (globeModel E.ext n) v v
          (fun i _ => constFamily χ (globeModel E.ext n) (globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub)) i)) :=
  (map_conjugateUpTo (O := O) (W := globCells (globeModel E.ext n).val) (A := globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub))
    (sourceInclusion E.ext n) (f₀ := fun _ z => z) (f₁ := fun _ z => z) (fun _ _ _ => rfl)
    (h := constFamily χ (globeModel E.ext n) (globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub))) (Nat.le_refl k) (Nat.le_refl k)
    v (fun i _ _ _ => isCompatibleAt_constFamily O χ i (fun j _ => hχ j) (globeModel E.ext n)
      (globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub)) (fun _ u => (tableRepComplex E.ext (Table.point n)).not_mem_emptyPair u) _)
    v (fun _ _ _ => rfl)
    (h' := fun _ _ u _ => (value hΘ Φ (collapseDatum O χ n) u).getD
      (O.identity (globeModel E.ext (n + 1)) ((sourceInclusion E.ext n).app _ u)))
    (fun i hi ε _ => congrArg (fun o => Option.getD o _) (hvals i hi ε)) k (Nat.le_refl k)).symm

/-- The collapse datum is compatible at every proper face `v = ε_{k,n}^* γ_n` of `γ_n`: its value
there is `j_n(η_{D^n}(v))`, whose source is the image under `j_n` of the conjugate of `v` by
`η_{D^n}` (`lem:constant-family-compatible`), the conjugate of `j_n(v)` by the values of the datum
(`conjugate_collapseDatum`; the faces of `v` are faces of `γ_n`), and whose target is
`j_n(v) = k_n(v)`. No node of its own. -/
theorem isCompatibleAt_collapseDatum_face (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    (n k : Nat) (hk : k < n) (ε : Globe.Face)
    (hv : ¬ (tableRepComplex E.ext (Table.point n)).emptyPair.Mem
      (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))) :
    (collapseDatum O χ n).IsCompatibleAt O (value hΘ Φ (collapseDatum O χ n))
      (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) hv := by
  have hval := value_collapseDatum_face hΘ Φ χ n k hk ε
  have hgen := isCompatibleAt_constFamily O χ k (fun j _ => hχ j) (globeModel E.ext n)
    (globSub ((tableRepComplex E.ext (Table.point n)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E.ext (Table.point n)).emptyPair.sub)) (fun _ u => (tableRepComplex E.ext (Table.point n)).not_mem_emptyPair u)
    (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n))
  have hconj := conjugate_collapseDatum hΘ Φ χ hχ n k
    (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) (fun i hi ε' => by
      rw [cellFace_cellFace _ hi hk ε' ε (globeCell E.ext n)]
      exact value_collapseDatum_face hΘ Φ χ n i (Nat.lt_trans hi hk) ε')
  refine ⟨_, hval, ?_, ?_⟩
  · refine Eq.trans (congrArg (fun o => (globeModel E.ext (n + 1)).val.src (Option.getD o _)) hval) ?_
    refine Eq.trans (Presheaf.map_src _ _).symm ?_
    exact Eq.trans (congrArg ((sourceInclusion E.ext n).app _) hgen.1) hconj.symm
  · refine Eq.trans (congrArg (fun o => (globeModel E.ext (n + 1)).val.tgt (Option.getD o _)) hval) ?_
    refine Eq.trans (Presheaf.map_tgt _ _).symm ?_
    exact Eq.trans (congrArg ((sourceInclusion E.ext n).app _) hgen.2)
      (sourceInclusion_cellFace n k hk ε)

/-- The collapse datum is compatible at every proper face of `γ_n` and its faces, which are proper
faces of `γ_n` (`isCompatibleAt_collapseDatum_face`). No node of its own. -/
theorem isCompatibleAtFaces_collapseDatum_face (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    (n k : Nat) (hk : k < n) (ε : Globe.Face) :
    IsCompatibleAtFaces hΘ Φ (collapseDatum O χ n)
      (cellFace (globeModel E.ext n).val hk ε (globeCell E.ext n)) := by
  refine ⟨fun hz => isCompatibleAt_collapseDatum_face hΘ Φ χ hχ n k hk ε hz, fun i hi ε' hy => ?_⟩
  have key : ∀ (y : (globeModel E.ext n).val.Cell i)
      (hyz : y = cellFace (globeModel E.ext n).val (Nat.lt_trans hi hk) ε' (globeCell E.ext n))
      (hy' : ¬ (tableRepComplex E.ext (Table.point n)).emptyPair.Mem y),
      (collapseDatum O χ n).IsCompatibleAt O (value hΘ Φ (collapseDatum O χ n)) y hy' := by
    intro y hyz hy'
    subst hyz
    exact isCompatibleAt_collapseDatum_face hΘ Φ χ hχ n i (Nat.lt_trans hi hk) ε' hy'
  exact key _ (cellFace_cellFace _ hi hk ε' ε (globeCell E.ext n)) hy

/-- The collapse datum is compatible at `γ_n` and its faces. The value at `γ_n` is
`γ_{n+1} ∗_n j_n(χ_n)`, which runs from `j_n(src χ_n)` to `tgt γ_{n+1} = k_n(γ_n)`
(`lem:ops-composites-faces` (1)); `src χ_n` is the conjugate of `γ_n` by `η_{D^n}`
(`def:constant-cells`), and `j_n` carries it to the conjugate of `j_n(γ_n)` by the values of the
datum at the proper faces (`conjugate_collapseDatum`). The faces are
`isCompatibleAtFaces_collapseDatum_face`. No node of its own. -/
theorem isCompatibleAtFaces_collapseDatum_top (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ) (n : Nat) :
    IsCompatibleAtFaces hΘ Φ (collapseDatum O χ n) (globeCell E.ext n) := by
  have hval : value hΘ Φ (collapseDatum O χ n) (globeCell E.ext n)
      = some (collapseComp O χ n n (globeCell E.ext n)) :=
    Exists.elim (globeComplex_attached (E := E.ext) n).1
      (fun c hc => value_collapseDatum_of_cellOf hΘ Φ χ n c hc)
  have hid : (homOfCell (globeCell E.ext n)).app _ (χ n) = χ n :=
    PresheafHom.congr_app (homOfCell_cellOfHom (PresheafHom.id (globeModel E.ext n).val)) _ (χ n)
  have hsrc := Eq.trans (congrArg (globeModel E.ext n).val.src hid.symm) (hχ n).1
  have htgt := Eq.trans (congrArg (globeModel E.ext n).val.tgt hid.symm) (hχ n).2
  have h₁ : (globeModel E.ext (n + 1)).val.src (globeCell E.ext (n + 1))
      = (globeModel E.ext (n + 1)).val.tgt ((sourceInclusion E.ext n).app _ (χ n)) :=
    Eq.trans (homOfCell_globeCell _).symm (Eq.trans (congrArg ((sourceInclusion E.ext n).app _)
      htgt.symm) (Presheaf.map_tgt _ (χ n)))
  have hconj := conjugate_collapseDatum hΘ Φ χ hχ n n (globeCell E.ext n)
    (fun i hi ε => value_collapseDatum_face hΘ Φ χ n i hi ε)
  refine ⟨fun hn => ⟨_, hval, ?_⟩, fun i hi ε hy => (isCompatibleAtFaces_collapseDatum_face hΘ Φ χ hχ
    n i hi ε).1 hy⟩
  refine (Model.isCompatibleAt_def O _ _ _ _ _ _ _).mpr ⟨?_, ?_⟩
  · refine Eq.trans (congrArg (fun o => (globeModel E.ext (n + 1)).val.src (Option.getD o _)) hval) ?_
    refine Eq.trans (congrArg (globeModel E.ext (n + 1)).val.src (collapseComp_self χ n _)) ?_
    refine Eq.trans (O.whiskerL_src_base _ _ _ h₁) ?_
    refine Eq.trans (Presheaf.map_src _ (χ n)).symm ?_
    exact Eq.trans (congrArg ((sourceInclusion E.ext n).app _) hsrc) hconj.symm
  · refine Eq.trans (congrArg (fun o => (globeModel E.ext (n + 1)).val.tgt (Option.getD o _)) hval) ?_
    refine Eq.trans (congrArg (globeModel E.ext (n + 1)).val.tgt (collapseComp_self χ n _)) ?_
    exact Eq.trans (O.whiskerL_tgt_base _ _ _ h₁) (homOfCell_globeCell _).symm

/-- **The collapse** (blueprint `lem:globe-collapse`, compatibility). Under the hypotheses of
`isCompatibleAtFaces_collapseDatum_top`, the collapse datum is compatible: the attached cells of `D^n`
are `γ_n` and its proper faces (`lem:globe-complex-cells`). -/
theorem isCompatible_collapseDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ) (n : Nat) :
    IsCompatible hΘ Φ (collapseDatum O χ n) := by
  intro a _
  cases globeComplex_cellOf n a with
  | inl h =>
    exact isCompatibleAtFaces_of_sigma_eq hΘ Φ _ h (isCompatibleAtFaces_collapseDatum_top hΘ Φ χ hχ n)
  | inr h =>
    exact Exists.elim h (fun k hk => Exists.elim hk (fun hk' hε => Exists.elim hε
      (fun ε he => isCompatibleAtFaces_of_sigma_eq hΘ Φ _ he
        (isCompatibleAtFaces_collapseDatum_face hΘ Φ χ hχ n k hk' ε))))

/-- **The collapse** (blueprint `def:globe-collapse`). Let `Θ` be a globular completion, `E` a
presented extension over `Θ` with composition operations `O` on its globular extension, `Φ` a
consistent filler set on `E` defined at every marked generator, `χ` a family of constant cells and
`n ≥ 0`. The collapse `ζ_n : Cyl(D^n, ∅) → D^{n+1}` is the lift of the collapse datum. -/
noncomputable def collapse (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) (n : Nat) :
    (modelCat E.ext).Hom (globeCyl hΘ Φ hΦ htot n).cx.model (globeModel E.ext (n + 1)) :=
  (globeCyl hΘ Φ hΦ htot n).lift (collapseDatum O χ n) (isCompatible_collapseDatum hΘ Φ χ hχ n)

end HomotopyHypothesis.GlobeCylinders
