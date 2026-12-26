import HomotopyHypothesis.Composites.InsertLegs

/-!
# Inserting a filling step: the comparisons up to the threshold are isomorphisms

This file formalizes lem:insert-iso of the section "Inserting a filling step" (`sec:insertion`,
chapter/composites/insertion.tex) of the blueprint chapter "Composites of relative cellular
morphisms".

The notation is that of Composites/Insert.lean: `R` presents `h : A → X`, with stages `R_n` and
steps `r_n` adjoining exactly the fillers of filler data `K_n = (I_n, p_n, φ_n)`; the insertion of
filler data `L = (I, q, ψ)` over `J : X → X'` into `R` above the threshold `k` has stages `R'_n`,
steps `r'_n` adjoining the fillers `χ_n`, and comparisons `θ_n : R_n → R'_n`, and every index of `L`
is scheduled at a stage `s_i ≥ k`. For `n ≤ k` the comparison `θ_n` is an isomorphism of the
category of globular extensions (`RelCellular.insTheta_iso`, lem:insert-iso). As in the blueprint
proof, the inverses `θ̄_n` are built by induction on `n` (`RelCellular.insStage_iso`):
`θ̄_0 = id_A`. Given `θ̄_n` with `θ̄_n ∘ θ_n = id` and `θ_n ∘ θ̄_n = id`, and `n + 1 ≤ k`, no index
is scheduled at step `n`, so `r'_n` adjoins fillers only for the pairs `θ_n(p_{n,j})`; let
`θ̄_{n+1}` be a morphism that extends `r_n ∘ θ̄_n` along `r'_n`, carrying each `χ_{n,j}` to
`φ_{n,j}` (`RelCellular.insInvFillers`). Then `θ̄_{n+1} ∘ θ_{n+1}` and the identity both extend
`r_n` along `r_n`, carrying each `φ_{n,j}` to itself, and `θ_{n+1} ∘ θ̄_{n+1}` and the identity both
extend `r'_n` along `r'_n`, carrying each `χ_{n,j}` to itself, so both composites are identities by
the uniqueness in the universal properties of `r_n` and `r'_n`. The inverses, chosen once, give the
comparisons as isomorphisms (`RelCellular.insThetaInv`, `RelCellular.insThetaIso`).

## Background

Recall from Prerequisites/Iso.lean that an isomorphism `e` of a category (`Iso`, def:iso) has a
forward morphism `e.hom`, an inverse `e.inv` and the two equations `e.inv ∘ e.hom = id`
(`inv_hom`) and `e.hom ∘ e.inv = id` (`hom_inv`); here the category is `extCat`, the category of
globular extensions (def:ext-cat). The packaged cells, the moves of fillers and the extension
condition with packaged cells (`extends_iff_cellT`) are recalled in Composites/InsertLegs.lean;
`GlobularFunctor.id_cell` says that the image cell of a cell under an identity is the cell
(lem:image-cell-composite).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Insert

variable {A X X' : GlobularExtension} {h : GlobularFunctor A X} (R : RelCellular h)
  {J : GlobularFunctor X X'} (L : FillerData J) (k : Nat)

/-! ### The comparisons up to the threshold are isomorphisms -/

/-- The fillers prescribed for the next inverse, in the proof of blueprint lem:insert-iso. For a
natural number `n` with `n + 1 ≤ k` and a morphism `θ̄ : R'_n → R_n` (`ψ`) with `θ̄ ∘ θ_n = id`,
the family of fillers of the images under `r_n ∘ θ̄` of the pairs adjoined at step `n`: at
`j ∈ I_n`, the filler `φ_{n,j}`, read along `r_n = r_n ∘ (θ̄ ∘ θ_n)`. No index of `L` is scheduled
at `n`, since every scheduled stage is at least `k > n`. It has no blueprint node of its own. -/
noncomputable def RelCellular.insInvFillers (n : Nat) (hn : n + 1 ≤ k)
    (ψ : GlobularFunctor (R.insStage L k n).D (R.tower.chain.obj n))
    (h1 : GlobularFunctor.comp ψ (R.insStage L k n).θ = GlobularFunctor.id _) :
    (i : R.insIndex L k n) → Filler (R.tower.chain.obj (n + 1))
      (ParallelPair.map (GlobularFunctor.comp (R.tower.chain.step n) ψ)
        (R.insPair L k n (R.insStage L k n) i))
  | Sum.inl j => Filler.ofComp (Filler.cast
      (congrArg (fun t => GlobularFunctor.comp (R.tower.chain.step n) t) h1).symm
      ((R.tower.fillers n).filler j))
  | Sum.inr i => False.elim (Nat.not_succ_le_self n
      (Eq.subst (motive := fun t => n + 1 ≤ t) i.2 (Nat.le_trans hn (R.sched_ge L k i.1))))

/-- The induction of the proof of blueprint lem:insert-iso, at the stage data: for every natural
number `n ≤ k` there is a morphism `θ̄_n : R'_n → R_n` (`ψ`) with `θ̄_n ∘ θ_n = id` and
`θ_n ∘ θ̄_n = id`, where `θ_n` is the morphism of the stage datum at `n`. It has no blueprint node
of its own. -/
theorem RelCellular.insStage_iso : ∀ n : Nat, n ≤ k →
    ∃ ψ : GlobularFunctor (R.insStage L k n).D (R.tower.chain.obj n),
      GlobularFunctor.comp ψ (R.insStage L k n).θ = GlobularFunctor.id _ ∧
        GlobularFunctor.comp (R.insStage L k n).θ ψ = GlobularFunctor.id _
  | 0, _ => ⟨GlobularFunctor.id A, rfl, rfl⟩
  | n + 1, hn => by
    obtain ⟨ψ, h1, h2⟩ := RelCellular.insStage_iso n (Nat.le_of_succ_le hn)
    let G := GlobularFunctor.comp (R.tower.chain.step n) ψ
    let ff := R.insInvFillers L k n hn ψ h1
    obtain ⟨ψ', hψ'⟩ := R.insStep_isFillingBy L k n _ G ff |>.left
    obtain ⟨hψ1, hψ2⟩ := (extends_iff_cellT _ _ _).mp hψ'
    obtain ⟨hθ1, hθ2⟩ := (extends_iff_cellT _ _ _).mp (R.insNext_extends L k n (R.insStage L k n))
    refine ⟨ψ', ?_, ?_⟩
    · -- First half of the inductive step: `θ̄_{n+1} ∘ θ_{n+1}` and the identity both extend
      -- `r_n` along `r_n`, carrying each `φ_{n,j}` to itself.
      have hid : Extends (R.tower.fillers n) (R.tower.fillers n).filler (GlobularFunctor.id _) :=
        (extends_iff_cellT _ _ _).mpr ⟨rfl, fun j => congrArg (fun t => GlobularExtension.cellT _ t)
          (GlobularFunctor.id_cell _ _)⟩
      have hcomp : Extends (R.tower.fillers n) (R.tower.fillers n).filler
          (GlobularFunctor.comp ψ' (R.insStage L k (n + 1)).θ) := by
        refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun j => ?_⟩
        · refine Eq.trans (congrArg (fun t => GlobularFunctor.comp ψ' t) hθ1) ?_
          refine Eq.trans (congrArg (fun t => GlobularFunctor.comp t (R.insStage L k n).θ) hψ1) ?_
          exact congrArg (fun t => GlobularFunctor.comp (R.tower.chain.step n) t) h1
        · refine Eq.trans (GlobularFunctor.cellT_comp _ _ _) ?_
          refine Eq.trans (ψ'.cellT_congr (hθ2 j)) ?_
          refine Eq.trans (hψ2 (Sum.inl j)) ?_
          exact Filler.cast_cellT
            (congrArg (fun t => GlobularFunctor.comp (R.tower.chain.step n) t) h1).symm
            ((R.tower.fillers n).filler j)
      exact (R.tower.free n _ _ _).right _ _ hcomp hid
    · have hid : Extends (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
          FillerData (R.insStep L k n)) (chosenFillFiller (R.insPair L k n (R.insStage L k n)))
          (GlobularFunctor.id _) :=
        (extends_iff_cellT _ _ _).mpr ⟨rfl, fun j => congrArg (fun t => GlobularExtension.cellT _ t)
          (GlobularFunctor.id_cell _ _)⟩
      have hcomp : Extends (⟨_, _, chosenFillFiller (R.insPair L k n (R.insStage L k n))⟩ :
          FillerData (R.insStep L k n)) (chosenFillFiller (R.insPair L k n (R.insStage L k n)))
          (GlobularFunctor.comp (R.insStage L k (n + 1)).θ ψ') := by
        refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun i => ?_⟩
        · refine Eq.trans (congrArg (fun t => GlobularFunctor.comp (R.insStage L k (n + 1)).θ t)
            hψ1) ?_
          refine Eq.trans (congrArg (fun t => GlobularFunctor.comp t ψ) hθ1) ?_
          exact congrArg (fun t => GlobularFunctor.comp (R.insStep L k n) t) h2
        · match i with
          | Sum.inl j =>
            refine Eq.trans (GlobularFunctor.cellT_comp _ _ _) ?_
            refine Eq.trans ((R.insStage L k (n + 1)).θ.cellT_congr (hψ2 (Sum.inl j))) ?_
            refine Eq.trans ((R.insStage L k (n + 1)).θ.cellT_congr (Filler.cast_cellT
              (congrArg (fun t => GlobularFunctor.comp (R.tower.chain.step n) t) h1).symm
              ((R.tower.fillers n).filler j))) ?_
            exact hθ2 j
          | Sum.inr i => exact False.elim (Nat.not_succ_le_self n
              (Eq.subst (motive := fun t => n + 1 ≤ t) i.2 (Nat.le_trans hn (R.sched_ge L k i.1))))
      exact (R.insStep_isFillingBy L k n _ _ _).right _ _ hcomp hid

/-- The comparisons up to the threshold are isomorphisms (blueprint lem:insert-iso). For a
presentation `R` of `h : A → X`, filler data `L` over `J : X → X'`, a natural number `k` and a
natural number `n ≤ k`, the comparison `θ_n : R_n → R'_n` of the insertion of `L` into `R` above
`k` is an isomorphism of the category of globular extensions: there is an isomorphism
`e : R_n ≅ R'_n` with `e.hom = θ_n`. -/
theorem RelCellular.insTheta_iso (n : Nat) (hn : n ≤ k) :
    ∃ e : Iso (C := extCat) (R.tower.chain.obj n) ((R.insTower L k).chain.obj n),
      e.hom = R.insTheta L k n :=
  match n with
  | 0 => ⟨Iso.refl (C := extCat) A, rfl⟩
  | m + 1 => Exists.elim (R.insStage_iso L k (m + 1) hn) (fun ψ hψ =>
      ⟨{ hom := R.insTheta L k (m + 1), inv := ψ, inv_hom := hψ.left, hom_inv := hψ.right }, rfl⟩)

/-- The inverses of the comparisons up to the threshold: for `n ≤ k`, a chosen inverse
`θ̄_n : R'_n → R_n` of `θ_n`; at `0` it is the identity of `A`. It has no blueprint node of its
own; it is used for the isomorphisms `e_n` of the proof of thm:insert-rel-cellular. -/
noncomputable def RelCellular.insThetaInv (n : Nat) (hn : n ≤ k) :
    GlobularFunctor ((R.insTower L k).chain.obj n) (R.tower.chain.obj n) :=
  match n with
  | 0 => GlobularFunctor.id A
  | m + 1 => Classical.choose (R.insStage_iso L k (m + 1) hn)

/-- The comparisons up to the threshold, as isomorphisms: for `n ≤ k`, the isomorphism
`R_n ≅ R'_n` of the category of globular extensions with forward morphism `θ_n` and inverse the
chosen `θ̄_n`. It has no blueprint node of its own; it gives the isomorphisms `e_n` of the diagonal
in the proof of thm:insert-rel-cellular. -/
noncomputable def RelCellular.insThetaIso (n : Nat) (hn : n ≤ k) :
    Iso (C := extCat) (R.tower.chain.obj n) ((R.insTower L k).chain.obj n) where
  hom := R.insTheta L k n
  inv := R.insThetaInv L k n hn
  inv_hom := match n with
    | 0 => rfl
    | m + 1 => (Classical.choose_spec (R.insStage_iso L k (m + 1) hn)).left
  hom_inv := match n with
    | 0 => rfl
    | m + 1 => (Classical.choose_spec (R.insStage_iso L k (m + 1) hn)).right

end Insert

end HomotopyHypothesis.Globular
