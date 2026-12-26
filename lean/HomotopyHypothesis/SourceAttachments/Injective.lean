import HomotopyHypothesis.SourceAttachments.Pushout

/-!
# The injectives of the boundary inclusions and of the source inclusions, in cells

This file formalizes `lem:injective-cells` of the section "Relative J_σ-cell complexes"
(`sec:sourceattach-complexes`) of the blueprint chapter "Attaching cells along their sources"
(`ch:sourceattach`): a morphism of models is `I`-injective exactly when it lifts boundary data
with a filler in the target to fillers in the source (`inj_boundaryInclusionFamily_iff`), and
`J_σ`-injective exactly when it lifts an `(n+1)`-cell of the target out of the image of an `n`-cell
to an `(n+1)`-cell out of that `n`-cell (`inj_sourceInclusionFamily_iff`).

The formalization follows the blueprint. A morphism out of `D^n` is an `n`-cell
(`lem:globe-model-represents`), and a morphism out of `∂D^n` is a boundary datum of dimension `n`
(`thm:boundary-model-exists`); the proofs translate a square from a member of the family through
these bijections.

## Background

For an `n`-cell `x` of a presheaf, `homOfCell x : D^n → X` is the morphism `x̃` naming `x`, and
`cellOfHom g = g(γ_n)` is the cell named by `g : D^n → X` (`Models/Boundary.lean`,
`def:globe-model-maps`). The families `boundaryInclusionFamily E` (`I`, the boundary inclusions
`b_n : ∂D^n → D^n`, `Lifting/Models.lean`) and `sourceInclusionFamily E` (`J_σ`, the source
inclusions `j_n : D^n → D^{n+1}`, `Pushout.lean`) are indexed by the natural numbers. For a family
`A`, `A.Inj p` says that `p` has the right lifting property against every member of `A`
(`Lifting/Lifting.lean`, `def:injective`): every square `p ∘ u = v ∘ A_n` has a lift `w` with
`w ∘ A_n = u` and `p ∘ w = v`. `X.val.bdryOf n x` is the boundary `∂x` of an `n`-cell and
`Presheaf.Bdry.map p n β` the image `p(β)` of a boundary datum (`def:presheaf-bdry-map`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- **The `I`-injectives in cells** (blueprint `lem:injective-cells` (1)): a morphism of models
`p : X → Y` is `I`-injective if and only if for every `n`, every boundary datum `β` of `X` of
dimension `n` and every `n`-cell `b` of `Y` with `∂b = p(β)` there is an `n`-cell `a` of `X` with
`∂a = β` and `p(a) = b`. -/
theorem inj_boundaryInclusionFamily_iff {X Y : Mod E} (p : (modelCat E).Hom X Y) :
    (boundaryInclusionFamily E).Inj p ↔ ∀ (n : Nat) (β : X.val.Bdry n) (b : Y.val.Cell n),
      Y.val.bdryOf n b = Presheaf.Bdry.map p n β →
        ∃ a : X.val.Cell n, X.val.bdryOf n a = β ∧ p.app _ a = b := by
  refine ⟨fun hp n β b hb => ?_, fun h (n : Nat) u v huv => ?_⟩
  · -- "Only if": the square `(u, b̃)` with `u(u_n) = β`.
    obtain ⟨u, hu, _⟩ := (isBoundaryModel_bdryModel E n).universal X β
    have hsq : (modelCat E).comp (homOfCell b) ((boundaryInclusionFamily E).map n)
        = (modelCat E).comp p u := by
      refine (homOfCell_comp_bdryIncl_eq_iff b p u).mpr ?_
      exact Eq.trans hb (congrArg (Presheaf.Bdry.map p n) hu.symm)
    obtain ⟨w, hwu, hpw⟩ := hp n u (homOfCell b) hsq.symm
    refine ⟨cellOfHom w, ?_, ?_⟩
    · -- `∂(w γ) = (w ∘ b_n)(u_n) = u(u_n) = β`.
      refine Eq.trans (bdryMap_homOfCell_comp_bdryIncl (cellOfHom w)).symm ?_
      refine Eq.trans (congrArg (fun t : (modelCat E).Hom (globeModel E n) X =>
        Presheaf.Bdry.map ((modelCat E).comp t ((boundaryInclusionFamily E).map n)) n
          (bdryModelBdry E n)) (homOfCell_cellOfHom w)) ?_
      exact Eq.trans (congrArg (fun t => Presheaf.Bdry.map t n (bdryModelBdry E n)) hwu) hu
    · -- `p(w γ) = (p ∘ w)(γ) = b̃(γ) = b`.
      exact Eq.trans (congrArg cellOfHom hpw) (cellOfHom_homOfCell b)
  · -- "If": the boundary datum `u(u_n)` and the cell `v(γ_n)`.
    obtain ⟨a, ha, hpa⟩ := h n _ (cellOfHom v) (bdryOf_cellOfHom_of_comp_eq p u v huv.symm)
    refine ⟨homOfCell a, ?_, ?_⟩
    · -- `ã ∘ b_n = u`: both carry `u_n` to `∂a = u(u_n)`.
      exact bdryModel_hom_ext _ _ (Eq.trans (bdryMap_homOfCell_comp_bdryIncl a) ha)
    · -- `p ∘ ã = (p a)~ = (v γ)~ = v`.
      refine Eq.trans (comp_homOfCell p a) ?_
      exact Eq.trans (congrArg homOfCell hpa) (homOfCell_cellOfHom v)

/-- **The `J_σ`-injectives in cells** (blueprint `lem:injective-cells` (2)): a morphism of models
`p : X → Y` is `J_σ`-injective if and only if for every `n`, every `n`-cell `e` of `X` and every
`(n+1)`-cell `h` of `Y` with `src(h) = p(e)` there is an `(n+1)`-cell `h'` of `X` with
`src(h') = e` and `p(h') = h`. -/
theorem inj_sourceInclusionFamily_iff {X Y : Mod E} (p : (modelCat E).Hom X Y) :
    (sourceInclusionFamily E).Inj p ↔ ∀ (n : Nat) (e : X.val.Cell n) (h : Y.val.Cell (n + 1)),
      Y.val.src h = p.app _ e → ∃ h' : X.val.Cell (n + 1), X.val.src h' = e ∧ p.app _ h' = h := by
  refine ⟨fun hp n e h he => ?_, fun H (n : Nat) u v huv => ?_⟩
  · -- "Only if": the square `(ẽ, h̃)`, since `p ∘ ẽ = (p e)~ = (src h)~ = h̃ ∘ j_n`.
    have hsq : (modelCat E).comp p (homOfCell e)
        = (modelCat E).comp (homOfCell h) (sourceInclusion E n) :=
      Eq.trans (comp_homOfCell p e) (Eq.trans (congrArg homOfCell he.symm)
        (homOfCell_comp_sourceInclusion h).symm)
    obtain ⟨w, hwj, hpw⟩ := hp n (homOfCell e) (homOfCell h) hsq
    refine ⟨cellOfHom w, ?_, ?_⟩
    · -- `(src(w γ))~ = (w γ)~ ∘ j_n = w ∘ j_n = ẽ`.
      refine homOfCell_injective ?_
      refine Eq.trans (homOfCell_comp_sourceInclusion (cellOfHom w)).symm ?_
      refine Eq.trans (congrArg (fun t : (modelCat E).Hom (globeModel E (n + 1)) X =>
        (modelCat E).comp t (sourceInclusion E n)) (homOfCell_cellOfHom w)) ?_
      exact hwj
    · -- `(p(w γ))~ = p ∘ w = h̃`.
      refine homOfCell_injective ?_
      refine Eq.trans (comp_homOfCell p (cellOfHom w)).symm ?_
      refine Eq.trans (congrArg (fun t : (modelCat E).Hom (globeModel E (n + 1)) X =>
        (modelCat E).comp p t) (homOfCell_cellOfHom w)) ?_
      exact hpw
  · -- "If": the cells `u(γ_n)` and `v(γ_{n+1})`.
    have hsrc : Y.val.src (cellOfHom v) = p.app _ (cellOfHom u) := by
      refine homOfCell_injective ?_
      refine Eq.trans (homOfCell_comp_sourceInclusion (cellOfHom v)).symm ?_
      refine Eq.trans ?_ (comp_homOfCell p (cellOfHom u))
      refine Eq.trans (congrArg (fun t : (modelCat E).Hom (globeModel E (n + 1)) Y =>
        (modelCat E).comp t (sourceInclusion E n)) (homOfCell_cellOfHom v)) ?_
      refine Eq.trans huv.symm ?_
      exact congrArg (fun t : (modelCat E).Hom (globeModel E n) X => (modelCat E).comp p t)
        (homOfCell_cellOfHom u).symm
    obtain ⟨h', hh', hph'⟩ := H n (cellOfHom u) (cellOfHom v) hsrc
    refine ⟨homOfCell h', ?_, ?_⟩
    · -- `h̃' ∘ j_n = (src h')~ = (u γ)~ = u`.
      refine Eq.trans (homOfCell_comp_sourceInclusion h') ?_
      exact Eq.trans (congrArg homOfCell hh') (homOfCell_cellOfHom u)
    · -- `p ∘ h̃' = (p h')~ = (v γ)~ = v`.
      refine Eq.trans (comp_homOfCell p h') ?_
      exact Eq.trans (congrArg homOfCell hph') (homOfCell_cellOfHom v)

end HomotopyHypothesis.Model
