import HomotopyHypothesis.SourceAttachments.Main
import HomotopyHypothesis.WeakEquivalences.Shapes
import HomotopyHypothesis.PresentedComplexes.SumCompare

/-!
# Source and target inclusions

This file formalizes the section "Source and target inclusions" (`sec:modelstructure-targets`) of
the blueprint chapter "The model structure on models of a coherator" (`ch:modelstructure`): the
globular identities of the source and target inclusions (`sourceInclusion_comp_sourceInclusion`,
`sourceInclusion_comp_targetInclusion`, `lem:globe-inclusions-globular`); over a globular extension
with fillers, a reversal `ρ : D^{n+1} → D^{n+1}` of the generic cell with cells `Φ`, `Ψ` between
`ρ ∘ ρ` and the identity (`exists_globeReversal`, `lem:globe-reversal`); that a `J_σ`-injective
morphism is `J_τ`-injective and conversely (`inj_targetInclusionFamily_of_inj_sourceInclusionFamily`,
`lem:target-inclusion-lifting`; `inj_sourceInclusionFamily_of_inj_targetInclusionFamily`,
`lem:source-inclusion-lifting`); and that `J_σ`, `J_τ` and `J_σ ∪ J_τ` have the same injectives and
the same cofibrations (`inj_sourceTarget_iff`, `isCofibration_sourceTarget_iff`,
`cor:source-target-generation`).

The formalization follows the blueprint: the lifts are built from squares of morphisms of models,
and no cell is read off a square. The lemma `CategoryTheory.Presheaf.parallel_symm`, that
parallelism of cells is symmetric, has no blueprint node; the blueprint uses it without comment.

## Background

`globeModel E n` is the globe model `D^n`, with its generic cell `globeCell E n` (`γ_n`), and
`homOfCell x : D^n → X` is the morphism `x̃` naming an `n`-cell `x` (`Models/Boundary.lean`,
`def:globe-model-maps`), with `cellOfHom g = g(γ_n)` its inverse (`lem:globe-model-represents`).
`sourceInclusion E n` and `targetInclusion E n` are `j_n = (src γ_{n+1})~` and
`k_n = (tgt γ_{n+1})~` (`def:source-inclusion`, `def:target-inclusion`), and
`sourceInclusionFamily E`, `targetInclusionFamily E` their families `J_σ`, `J_τ`, indexed by the
natural numbers. For a family `A` of morphisms, `A.Inj p` (`def:injective`) says that `p` has the
right lifting property against every member of `A`, `A.IsCofibration f`
(`def:generated-cofibration`) that `f` is a retract under its source of a relative `A`-cell
complex, and `A.union B` is the union `A ∪ B` (`def:family-union`). `HasFillers E`
(`def:has-fillers`) says that every parallel pair of `E` has a filler, and `HasCellFillers Y`
(`def:model-fillers`) the same for the cells of a model `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

/-- Parallelism of cells of a presheaf is symmetric (no blueprint node; `def:presheaf-parallel`
is symmetric in the two cells). -/
theorem Presheaf.parallel_symm {E : Globular.GlobularExtension} {X : Presheaf E.cat} :
    ∀ (n : Nat) {a b : X.Cell n}, X.Parallel n a b → X.Parallel n b a
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨h.left.symm, h.right.symm⟩

end HomotopyHypothesis.CategoryTheory

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The globular identities of the source and target inclusions** (blueprint
`lem:globe-inclusions-globular`, first equation): `j_{n+1} ∘ j_n = k_{n+1} ∘ j_n`. Both name
`src(src γ_{n+2}) = src(tgt γ_{n+2})` (`lem:presheaf-src-tgt-parallel`). -/
theorem sourceInclusion_comp_sourceInclusion (E : GlobularExtension) (n : Nat) :
    (modelCat E).comp (sourceInclusion E (n + 1)) (sourceInclusion E n)
      = (modelCat E).comp (targetInclusion E (n + 1)) (sourceInclusion E n) := by
  refine Eq.trans (comp_sourceInclusion _) (Eq.trans ?_ (comp_sourceInclusion _).symm)
  refine congrArg homOfCell ?_
  refine Eq.trans (congrArg (globeModel E (n + 2)).val.src
    (cellOfHom_homOfCell ((globeModel E (n + 2)).val.src (globeCell E (n + 2))))) ?_
  refine Eq.trans ?_ (congrArg (globeModel E (n + 2)).val.src
    (cellOfHom_homOfCell ((globeModel E (n + 2)).val.tgt (globeCell E (n + 2))))).symm
  exact ((globeModel E (n + 2)).val.parallel_src_tgt (n + 1) (globeCell E (n + 2))).left

/-- **The globular identities of the source and target inclusions** (blueprint
`lem:globe-inclusions-globular`, second equation): `j_{n+1} ∘ k_n = k_{n+1} ∘ k_n`. Both name
`tgt(src γ_{n+2}) = tgt(tgt γ_{n+2})` (`lem:presheaf-src-tgt-parallel`). -/
theorem sourceInclusion_comp_targetInclusion (E : GlobularExtension) (n : Nat) :
    (modelCat E).comp (sourceInclusion E (n + 1)) (targetInclusion E n)
      = (modelCat E).comp (targetInclusion E (n + 1)) (targetInclusion E n) := by
  refine Eq.trans (comp_targetInclusion _) (Eq.trans ?_ (comp_targetInclusion _).symm)
  refine congrArg homOfCell ?_
  refine Eq.trans (congrArg (globeModel E (n + 2)).val.tgt
    (cellOfHom_homOfCell ((globeModel E (n + 2)).val.src (globeCell E (n + 2))))) ?_
  refine Eq.trans ?_ (congrArg (globeModel E (n + 2)).val.tgt
    (cellOfHom_homOfCell ((globeModel E (n + 2)).val.tgt (globeCell E (n + 2))))).symm
  exact ((globeModel E (n + 2)).val.parallel_src_tgt (n + 1) (globeCell E (n + 2))).right

/-- **A reversal of the generic cell** (blueprint `lem:globe-reversal`). Let `E` be a globular
extension with fillers (`hE`) and `n ≥ 0`. There are morphisms of models `ρ : D^{n+1} → D^{n+1}`
with `ρ ∘ j_n = k_n` and `ρ ∘ k_n = j_n`, and `Φ, Ψ : D^{n+2} → D^{n+1}` with
`Φ ∘ j_{n+1} = ρ ∘ ρ`, `Φ ∘ k_{n+1} = id`, `Ψ ∘ j_{n+1} = id` and `Ψ ∘ k_{n+1} = ρ ∘ ρ`. Here `ρ`
names a filler `r` of the pair `(tgt γ, src γ)` of `D^{n+1}`, and `Φ`, `Ψ` name fillers of the pairs
`(ρ(r), γ)` and `(γ, ρ(r))`. -/
theorem exists_globeReversal (hE : HasFillers E) (n : Nat) :
    ∃ ρ : (modelCat E).Hom (globeModel E (n + 1)) (globeModel E (n + 1)),
      ((modelCat E).comp ρ (sourceInclusion E n) = targetInclusion E n ∧
        (modelCat E).comp ρ (targetInclusion E n) = sourceInclusion E n) ∧
      (∃ Φ : (modelCat E).Hom (globeModel E (n + 2)) (globeModel E (n + 1)),
        (modelCat E).comp Φ (sourceInclusion E (n + 1)) = (modelCat E).comp ρ ρ ∧
          (modelCat E).comp Φ (targetInclusion E (n + 1)) = (modelCat E).id _) ∧
      (∃ Ψ : (modelCat E).Hom (globeModel E (n + 2)) (globeModel E (n + 1)),
        (modelCat E).comp Ψ (sourceInclusion E (n + 1)) = (modelCat E).id _ ∧
          (modelCat E).comp Ψ (targetInclusion E (n + 1)) = (modelCat E).comp ρ ρ) := by
  -- `D^{n+1}` is a representable model, so it has fillers (`lem:representable-fillers`).
  have hF := hasCellFillers_yonedaModel hE (E.incl.obj (n + 1))
  let D := globeModel E (n + 1)
  let γ := globeCell E (n + 1)
  have hid : homOfCell γ = (modelCat E).id D := homOfGlobe_ext _ _ (homOfCell_globeCell γ)
  -- Step 1: a cell `r` from `tgt γ` to `src γ`, and `ρ = r~`.
  obtain ⟨r, hrs, hrt⟩ := hF n (D.val.tgt γ) (D.val.src γ)
    (Presheaf.parallel_symm n (D.val.parallel_src_tgt n γ))
  have hργ : (homOfCell r).app _ γ = r := homOfCell_globeCell r
  have hρj : (modelCat E).comp (homOfCell r) (sourceInclusion E n) = targetInclusion E n := by
    refine Eq.trans (comp_homOfCell _ _) (congrArg homOfCell ?_)
    refine Eq.trans (Presheaf.map_src (homOfCell r) γ) ?_
    exact Eq.trans (congrArg D.val.src hργ) hrs
  have hρk : (modelCat E).comp (homOfCell r) (targetInclusion E n) = sourceInclusion E n := by
    refine Eq.trans (comp_homOfCell _ _) (congrArg homOfCell ?_)
    refine Eq.trans (Presheaf.map_tgt (homOfCell r) γ) ?_
    exact Eq.trans (congrArg D.val.tgt hργ) hrt
  -- Step 2: `ρ ∘ ρ` names `ρ(r)`, which is parallel to `γ`; `Φ` and `Ψ` name fillers.
  have hρρ : (modelCat E).comp (homOfCell r) (homOfCell r) = homOfCell ((homOfCell r).app _ r) :=
    comp_homOfCell _ _
  have hs : D.val.src ((homOfCell r).app _ r) = D.val.src γ := by
    refine Eq.trans (Presheaf.map_src (homOfCell r) r).symm ?_
    refine Eq.trans (congrArg ((homOfCell r).app _) hrs) ?_
    refine Eq.trans (Presheaf.map_tgt (homOfCell r) γ) ?_
    exact Eq.trans (congrArg D.val.tgt hργ) hrt
  have ht : D.val.tgt ((homOfCell r).app _ r) = D.val.tgt γ := by
    refine Eq.trans (Presheaf.map_tgt (homOfCell r) r).symm ?_
    refine Eq.trans (congrArg ((homOfCell r).app _) hrt) ?_
    refine Eq.trans (Presheaf.map_src (homOfCell r) γ) ?_
    exact Eq.trans (congrArg D.val.src hργ) hrs
  obtain ⟨φ, hφs, hφt⟩ := hF (n + 1) ((homOfCell r).app _ r) γ ⟨hs, ht⟩
  obtain ⟨ψ, hψs, hψt⟩ := hF (n + 1) γ ((homOfCell r).app _ r) ⟨hs.symm, ht.symm⟩
  refine ⟨homOfCell r, ⟨hρj, hρk⟩, ⟨homOfCell φ, ?_, ?_⟩, ⟨homOfCell ψ, ?_, ?_⟩⟩
  · -- `Φ ∘ j_{n+1}` names `src φ = ρ(r)`.
    refine Eq.trans (comp_sourceInclusion _) (Eq.trans ?_ hρρ.symm)
    exact congrArg homOfCell (Eq.trans (congrArg D.val.src (cellOfHom_homOfCell φ)) hφs)
  · -- `Φ ∘ k_{n+1}` names `tgt φ = γ`.
    refine Eq.trans (comp_targetInclusion _) (Eq.trans ?_ hid)
    exact congrArg homOfCell (Eq.trans (congrArg D.val.tgt (cellOfHom_homOfCell φ)) hφt)
  · -- `Ψ ∘ j_{n+1}` names `src ψ = γ`.
    refine Eq.trans (comp_sourceInclusion _) (Eq.trans ?_ hid)
    exact congrArg homOfCell (Eq.trans (congrArg D.val.src (cellOfHom_homOfCell ψ)) hψs)
  · -- `Ψ ∘ k_{n+1}` names `tgt ψ = ρ(r)`.
    refine Eq.trans (comp_targetInclusion _) (Eq.trans ?_ hρρ.symm)
    exact congrArg homOfCell (Eq.trans (congrArg D.val.tgt (cellOfHom_homOfCell ψ)) hψt)

/-- **`J_σ`-injective morphisms are `J_τ`-injective** (blueprint `lem:target-inclusion-lifting`).
Let `E` be a globular extension with fillers (`hE`). Every `J_σ`-injective morphism of models `p`
is `J_τ`-injective: it has the right lifting property against every target inclusion `k_n`. -/
theorem inj_targetInclusionFamily_of_inj_sourceInclusionFamily (hE : HasFillers E) {X Y : Mod E}
    {p : (modelCat E).Hom X Y} (hp : (sourceInclusionFamily E).Inj p) :
    (targetInclusionFamily E).Inj p := by
  intro (n : Nat) u v huv
  obtain ⟨ρ, ⟨hρj, hρk⟩, ⟨Φ, hΦj, hΦk⟩, -⟩ := exists_globeReversal hE n
  -- Step 1: the square `(u, v ∘ ρ)` from `j_n`, since `v ∘ ρ ∘ j_n = v ∘ k_n = p ∘ u`.
  have h₁ : (modelCat E).comp p u
      = (modelCat E).comp ((modelCat E).comp v ρ) (sourceInclusion E n) := by
    refine Eq.trans huv ?_
    refine Eq.trans (congrArg ((modelCat E).comp v) hρj.symm) ?_
    exact ((modelCat E).assoc v ρ (sourceInclusion E n)).symm
  obtain ⟨w₁, hw₁j, hpw₁⟩ := hp n u ((modelCat E).comp v ρ) h₁
  -- Step 2: the square `(w₁ ∘ ρ, v ∘ Φ)` from `j_{n+1}`, since
  -- `p ∘ w₁ ∘ ρ = v ∘ ρ ∘ ρ = v ∘ Φ ∘ j_{n+1}`.
  have h₂ : (modelCat E).comp p ((modelCat E).comp w₁ ρ)
      = (modelCat E).comp ((modelCat E).comp v Φ) (sourceInclusion E (n + 1)) := by
    refine Eq.trans ((modelCat E).assoc p w₁ ρ).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t ρ) hpw₁) ?_
    refine Eq.trans ((modelCat E).assoc v ρ ρ) ?_
    refine Eq.trans (congrArg ((modelCat E).comp v) hΦj.symm) ?_
    exact ((modelCat E).assoc v Φ (sourceInclusion E (n + 1))).symm
  obtain ⟨w₂, hw₂j, hpw₂⟩ := hp (n + 1) ((modelCat E).comp w₁ ρ) ((modelCat E).comp v Φ) h₂
  -- Step 3: `w₂ ∘ k_{n+1}` lifts `(u, v)` (`lem:globe-inclusions-globular`).
  refine ⟨(modelCat E).comp w₂ (targetInclusion E (n + 1)), ?_, ?_⟩
  · show (modelCat E).comp ((modelCat E).comp w₂ (targetInclusion E (n + 1)))
      (targetInclusion E n) = u
    refine Eq.trans ((modelCat E).assoc w₂ _ _) ?_
    refine Eq.trans (congrArg ((modelCat E).comp w₂)
      (sourceInclusion_comp_targetInclusion E n).symm) ?_
    refine Eq.trans ((modelCat E).assoc w₂ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (targetInclusion E n)) hw₂j) ?_
    refine Eq.trans ((modelCat E).assoc w₁ ρ _) ?_
    exact Eq.trans (congrArg ((modelCat E).comp w₁) hρk) hw₁j
  · show (modelCat E).comp p ((modelCat E).comp w₂ (targetInclusion E (n + 1))) = v
    refine Eq.trans ((modelCat E).assoc p w₂ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (targetInclusion E (n + 1))) hpw₂) ?_
    refine Eq.trans ((modelCat E).assoc v Φ _) ?_
    exact Eq.trans (congrArg ((modelCat E).comp v) hΦk) ((modelCat E).comp_id v)

/-- **`J_τ`-injective morphisms are `J_σ`-injective** (blueprint `lem:source-inclusion-lifting`).
Let `E` be a globular extension with fillers (`hE`). Every `J_τ`-injective morphism of models `p`
is `J_σ`-injective: it has the right lifting property against every source inclusion `j_n`. -/
theorem inj_sourceInclusionFamily_of_inj_targetInclusionFamily (hE : HasFillers E) {X Y : Mod E}
    {p : (modelCat E).Hom X Y} (hp : (targetInclusionFamily E).Inj p) :
    (sourceInclusionFamily E).Inj p := by
  intro (n : Nat) u v huv
  obtain ⟨ρ, ⟨hρj, hρk⟩, -, ⟨Ψ, hΨj, hΨk⟩⟩ := exists_globeReversal hE n
  -- Step 1: the square `(u, v ∘ ρ)` from `k_n`, since `v ∘ ρ ∘ k_n = v ∘ j_n = p ∘ u`.
  have h₁ : (modelCat E).comp p u
      = (modelCat E).comp ((modelCat E).comp v ρ) (targetInclusion E n) := by
    refine Eq.trans huv ?_
    refine Eq.trans (congrArg ((modelCat E).comp v) hρk.symm) ?_
    exact ((modelCat E).assoc v ρ (targetInclusion E n)).symm
  obtain ⟨w₁, hw₁k, hpw₁⟩ := hp n u ((modelCat E).comp v ρ) h₁
  -- Step 2: the square `(w₁ ∘ ρ, v ∘ Ψ)` from `k_{n+1}`, since
  -- `p ∘ w₁ ∘ ρ = v ∘ ρ ∘ ρ = v ∘ Ψ ∘ k_{n+1}`.
  have h₂ : (modelCat E).comp p ((modelCat E).comp w₁ ρ)
      = (modelCat E).comp ((modelCat E).comp v Ψ) (targetInclusion E (n + 1)) := by
    refine Eq.trans ((modelCat E).assoc p w₁ ρ).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t ρ) hpw₁) ?_
    refine Eq.trans ((modelCat E).assoc v ρ ρ) ?_
    refine Eq.trans (congrArg ((modelCat E).comp v) hΨk.symm) ?_
    exact ((modelCat E).assoc v Ψ (targetInclusion E (n + 1))).symm
  obtain ⟨w₂, hw₂k, hpw₂⟩ := hp (n + 1) ((modelCat E).comp w₁ ρ) ((modelCat E).comp v Ψ) h₂
  -- Step 3: `w₂ ∘ j_{n+1}` lifts `(u, v)` (`lem:globe-inclusions-globular`).
  refine ⟨(modelCat E).comp w₂ (sourceInclusion E (n + 1)), ?_, ?_⟩
  · show (modelCat E).comp ((modelCat E).comp w₂ (sourceInclusion E (n + 1)))
      (sourceInclusion E n) = u
    refine Eq.trans ((modelCat E).assoc w₂ _ _) ?_
    refine Eq.trans (congrArg ((modelCat E).comp w₂)
      (sourceInclusion_comp_sourceInclusion E n)) ?_
    refine Eq.trans ((modelCat E).assoc w₂ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (sourceInclusion E n)) hw₂k) ?_
    refine Eq.trans ((modelCat E).assoc w₁ ρ _) ?_
    exact Eq.trans (congrArg ((modelCat E).comp w₁) hρj) hw₁k
  · show (modelCat E).comp p ((modelCat E).comp w₂ (sourceInclusion E (n + 1))) = v
    refine Eq.trans ((modelCat E).assoc p w₂ _).symm ?_
    refine Eq.trans (congrArg (fun t => (modelCat E).comp t (sourceInclusion E (n + 1))) hpw₂) ?_
    refine Eq.trans ((modelCat E).assoc v Ψ _) ?_
    exact Eq.trans (congrArg ((modelCat E).comp v) hΨj) ((modelCat E).comp_id v)

/-- **The source and the target inclusions have the same injectives** (blueprint
`cor:source-target-generation` (1)). Let `E` be a globular extension with fillers (`hE`). A
morphism of models `p` is `J_τ`-injective if and only if it is `J_σ`-injective, and
`(J_σ ∪ J_τ)`-injective if and only if it is `J_σ`-injective. -/
theorem inj_sourceTarget_iff (hE : HasFillers E) {X Y : Mod E} (p : (modelCat E).Hom X Y) :
    ((targetInclusionFamily E).Inj p ↔ (sourceInclusionFamily E).Inj p) ∧
      (((sourceInclusionFamily E).union (targetInclusionFamily E)).Inj p ↔
        (sourceInclusionFamily E).Inj p) :=
  ⟨⟨inj_sourceInclusionFamily_of_inj_targetInclusionFamily hE,
      inj_targetInclusionFamily_of_inj_sourceInclusionFamily hE⟩,
    Iff.trans (MorphismFamily.inj_union_iff _ _ p)
      ⟨fun h => h.left, fun h => ⟨h, inj_targetInclusionFamily_of_inj_sourceInclusionFamily hE h⟩⟩⟩

/-- **The source and the target inclusions generate the same cofibrations** (blueprint
`cor:source-target-generation` (2)). Let `E` be a globular extension with fillers (`hE`). A
morphism of models `f` is a `J_τ`-cofibration if and only if it is a `J_σ`-cofibration, and a
`(J_σ ∪ J_τ)`-cofibration if and only if it is a `J_σ`-cofibration. -/
theorem isCofibration_sourceTarget_iff (hE : HasFillers E) {X Y : Mod E}
    (f : (modelCat E).Hom X Y) :
    ((targetInclusionFamily E).IsCofibration f ↔ (sourceInclusionFamily E).IsCofibration f) ∧
      (((sourceInclusionFamily E).union (targetInclusionFamily E)).IsCofibration f ↔
        (sourceInclusionFamily E).IsCofibration f) := by
  -- The three families have cell factorizations: `J_σ` by `thm:model-small-object`, `J_τ` and
  -- `J_σ ∪ J_τ` by the small object argument (`lem:model-attachments`, `lem:model-small`).
  have hσ : (sourceInclusionFamily E).HasCellFactorizations :=
    (hasFunctorialCellFactorizations_sourceInclusionFamily E).hasCellFactorizations
  have hτ : (targetInclusionFamily E).HasCellFactorizations :=
    MorphismFamily.hasCellFactorizations _ (hasAttachments _) (hasCellChainColimits _)
      (fun n => isSmallRel_globeModel _ n)
  have hu : ((sourceInclusionFamily E).union (targetInclusionFamily E)).HasCellFactorizations :=
    MorphismFamily.hasCellFactorizations _ (hasAttachments _) (hasCellChainColimits _)
      (fun l => match l with
        | .inl n => isSmallRel_globeModel _ n
        | .inr n => isSmallRel_globeModel _ n)
  -- Families with the same injectives have the same class `Llp(Inj A)`.
  have hl : ∀ A : MorphismFamily (modelCat E),
      (∀ {X' Y' : Mod E} (q : (modelCat E).Hom X' Y'),
        A.Inj q ↔ (sourceInclusionFamily E).Inj q) →
        (A.Llp f ↔ (sourceInclusionFamily E).Llp f) :=
    fun A hA => ⟨fun h _ _ q hq => h q ((hA q).mpr hq), fun h _ _ q hq => h q ((hA q).mp hq)⟩
  -- `Cof A = Llp(Inj A)` for each of the three families (`cor:cofibration-eq-llp`).
  refine ⟨?_, ?_⟩
  · refine Iff.trans (MorphismFamily.isCofibration_iff_llp hτ f) ?_
    refine Iff.trans (hl _ (fun q => (inj_sourceTarget_iff hE q).left)) ?_
    exact (MorphismFamily.isCofibration_iff_llp hσ f).symm
  · refine Iff.trans (MorphismFamily.isCofibration_iff_llp hu f) ?_
    refine Iff.trans (hl _ (fun q => (inj_sourceTarget_iff hE q).right)) ?_
    exact (MorphismFamily.isCofibration_iff_llp hσ f).symm

end HomotopyHypothesis.Model
