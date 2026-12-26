import HomotopyHypothesis.Composites.Diagonal
import HomotopyHypothesis.Composites.InsertColimit

/-!
# Inserting a relative cellular morphism above a threshold, and composites

This file formalizes thm:insert-rel-cellular and thm:rel-cellular-comp of the section
"Composites" (`sec:composites`, chapter/composites/composites.tex) of the blueprint chapter
"Composites of relative cellular morphisms".

Let `P` present a morphism `F : A → B` of globular extensions (stages `P_n`, steps `p_n`, legs
`π_n`), let `Q` present a morphism `G : B → C` (stages `Q_m`, steps `G_m` adjoining exactly the
fillers of filler data `K^Q_m`, legs `μ_m : Q_m → C` with `μ_0 = G`), and let `k` be a natural
number. Step 1 of the blueprint proof of thm:insert-rel-cellular: the rows `P_m` present the
morphisms `G_{<m} ∘ F : A → Q_m`, where `G_{<m}` is the composite of the first `m` steps of `Q`
(`RelCellular.composeRowK`): `P_0 = P`, and `P_{m+1}` is the insertion of the step `G_m` into `P_m`
above the threshold `m + k` (def:insertion-presentation). The comparisons
`θ^m_n : (P_m)_n → (P_{m+1})_n` of the insertions (`RelCellular.composeRowTheta`) commute with the
steps (lem:insert-comparison), satisfy `π^{m+1}_n ∘ θ^m_n = G_m ∘ π^m_n` for the legs `π^m_n` of the
rows (lem:insert-legs), and are isomorphisms for `n ≤ m + k` (lem:insert-iso), in particular on the
diagonal, where they are the isomorphisms `e_n = θ^n_n`. Step 2: the diagonal of the rows, with
`B_m = Q_m`, `g_m = G_m` and the colimit cocone `ζ_m = μ_m`, presents `μ_0 ∘ (G_{<0} ∘ F) = G ∘ F`
(`RelCellular.composeK`, lem:diagonal-presentation). Step 3: its comparisons with the first row `P`
(`RelCellular.composeKTheta`, lem:diagonal-comparison) commute with the steps, carry the legs of `P`
to `G` after them, and are isomorphisms for `n ≤ k`, since then `θ^m_n` is an isomorphism for every
`m < n`, as `n ≤ k ≤ m + k`. This is the insertion of a relative cellular morphism above a threshold
(`RelCellular.exists_insert_rel`, thm:insert-rel-cellular); with any threshold, for instance `0`,
the diagonal presents `G ∘ F`, so the composite of two relative cellular morphisms is relative
cellular (`IsRelativeCellular.comp`, thm:rel-cellular-comp, restated as `isRelativeCellular_comp` in
Composites/Main.lean). As the blueprint proof says, the formalization builds the rows with the
insertion construction itself rather than with a choice from thm:insert-filling.

## Background

Recall from Composites/InsertColimit.lean the insertion `RelCellular.insert` of a filling step into
a presentation above a threshold (def:insertion-presentation), with its comparisons
`RelCellular.insTheta` (lem:insert-comparison, lem:insert-legs) and, below the threshold, the
comparisons as isomorphisms `RelCellular.insThetaIso` (lem:insert-iso); from
Composites/Diagonal.lean the diagonal presentation `RelCellular.diagonal` of a double chain of
presentations and its comparisons `diagTheta` (def:diagonal-presentation, lem:diagonal-presentation,
lem:diagonal-comparison); and from Cellular/Composite.lean the composite `chainUpTo c m` of the
first `m` steps of a chain (def:tower-composite). A morphism is relative cellular
(`IsRelativeCellular`, def:is-rel-cellular) when it has a presentation.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section ComposeK

variable {A B C : GlobularExtension} {F : GlobularFunctor A B} {G : GlobularFunctor B C}
  (P : RelCellular F) (Q : RelCellular G) (k : Nat)

/-- The rows of Step 1 of the proof of blueprint thm:insert-rel-cellular. For presentations `P`
of `F : A → B` and `Q` of `G : B → C` and a natural number `k`, the presentations `P_m` of
`G_{<m} ∘ F`, where `G_{<m}` is the composite of the first `m` steps of `Q`: `P_0 = P`, and
`P_{m+1}` is the insertion of the step `G_m` of `Q` into `P_m` above the threshold `m + k`
(def:insertion-presentation). It has no blueprint node of its own. -/
noncomputable def RelCellular.composeRowK :
    (m : Nat) → RelCellular (GlobularFunctor.comp (chainUpTo Q.tower.chain m) F)
  | 0 => P
  | m + 1 => (RelCellular.composeRowK m).insert (Q.tower.fillers m) (m + k) (Q.tower.free m)

/-- The comparisons between consecutive rows, in Step 1 of the proof of blueprint
thm:insert-rel-cellular: `θ^m_n : (P_m)_n → (P_{m+1})_n`, the comparisons of the insertion that
gives `P_{m+1}` (def:insertion). It has no blueprint node of its own. -/
noncomputable def RelCellular.composeRowTheta (m n : Nat) :
    GlobularFunctor ((P.composeRowK Q k m).tower.chain.obj n)
      ((P.composeRowK Q k (m + 1)).tower.chain.obj n) :=
  (P.composeRowK Q k m).insTheta (Q.tower.fillers m) (m + k) n

/-- The presentation `R` of `G ∘ F` of Step 2 of the proof of blueprint thm:insert-rel-cellular,
used also for thm:rel-cellular-comp. For presentations `P` of `F : A → B` and `Q` of `G : B → C`
and a natural number `k`, the diagonal presentation of the rows (def:diagonal-presentation), with
`B_m = Q_m`, `g_m = G_m` and the colimit cocone `ζ_m = μ_m`: stages `R_n = (P_n)_n`, steps
`r_n = p^{n+1}_n ∘ e_n` and legs `ρ_n = μ_n ∘ π^n_n`. It has no blueprint node of its own. -/
noncomputable def RelCellular.composeK : RelCellular (GlobularFunctor.comp G F) :=
  RelCellular.diagonal (B := fun m => Q.tower.chain.obj m)
    (f := fun m => GlobularFunctor.comp (chainUpTo Q.tower.chain m) F) (P.composeRowK Q k)
    (P.composeRowTheta Q k)
    (fun m n => (P.composeRowK Q k m).insTheta_step (Q.tower.fillers m) (m + k) n)
    (fun n => (P.composeRowK Q k n).insThetaIso (Q.tower.fillers n) (n + k) n
      (Nat.le_add_right n k))
    (fun m => Q.cocone.leg m) (fun m => Q.tower.chain.step m)
    (fun m n => ((P.composeRowK Q k m).insLeg_theta (Q.tower.fillers m) (m + k) n).symm)
    ((isChainColimit_iff _).mp Q.isColimit) (fun _ => rfl) (GlobularFunctor.comp G F)
    (congrArg (fun t => GlobularFunctor.comp t F) Q.leg_zero)

/-- The comparisons of Step 3 of the proof of blueprint thm:insert-rel-cellular:
`θ_n : P_n → R_n`, the comparison of the first row `P` with the diagonal, the composite
`θ^{n-1}_n ∘ ⋯ ∘ θ^0_n` down column `n` (def:diagonal-comparison). It has no blueprint node of its
own. -/
noncomputable def RelCellular.composeKTheta (n : Nat) :
    GlobularFunctor (P.tower.chain.obj n) ((P.composeK Q k).tower.chain.obj n) :=
  diagTheta (B := fun m => Q.tower.chain.obj m)
    (f := fun m => GlobularFunctor.comp (chainUpTo Q.tower.chain m) F) (P.composeRowK Q k)
    (P.composeRowTheta Q k)
    (fun n => (P.composeRowK Q k n).insThetaIso (Q.tower.fillers n) (n + k) n
      (Nat.le_add_right n k)) n

/-- Part (1) of blueprint thm:insert-rel-cellular for the presentation `R`:
`θ_{n+1} ∘ p_n = r_n ∘ θ_n` for every `n`, where `p_n` are the steps of `P` and `r_n` those of
`R`; by lem:diagonal-comparison (1). -/
theorem RelCellular.composeKTheta_step (n : Nat) :
    GlobularFunctor.comp (P.composeKTheta Q k (n + 1)) (P.tower.chain.step n)
      = GlobularFunctor.comp ((P.composeK Q k).tower.chain.step n) (P.composeKTheta Q k n) :=
  diagTheta_step (B := fun m => Q.tower.chain.obj m)
    (f := fun m => GlobularFunctor.comp (chainUpTo Q.tower.chain m) F) (P.composeRowK Q k)
    (P.composeRowTheta Q k)
    (fun m n => (P.composeRowK Q k m).insTheta_step (Q.tower.fillers m) (m + k) n)
    (fun n => (P.composeRowK Q k n).insThetaIso (Q.tower.fillers n) (n + k) n
      (Nat.le_add_right n k)) (fun _ => rfl) n

/-- Part (2) of blueprint thm:insert-rel-cellular for the presentation `R`:
`ρ_n ∘ θ_n = G ∘ π_n` for every `n`, where `π_n` are the legs of `P` and `ρ_n` those of `R`; by
lem:diagonal-comparison (2) and `μ_0 = G`. -/
theorem RelCellular.composeKTheta_leg (n : Nat) :
    GlobularFunctor.comp ((P.composeK Q k).cocone.leg n) (P.composeKTheta Q k n)
      = GlobularFunctor.comp G (P.cocone.leg n) := by
  have h := diagTheta_leg (B := fun m => Q.tower.chain.obj m)
    (f := fun m => GlobularFunctor.comp (chainUpTo Q.tower.chain m) F) (P.composeRowK Q k)
    (P.composeRowTheta Q k)
    (fun n => (P.composeRowK Q k n).insThetaIso (Q.tower.fillers n) (n + k) n
      (Nat.le_add_right n k))
    (fun m => Q.cocone.leg m) (fun m => Q.tower.chain.step m)
    (fun m n => ((P.composeRowK Q k m).insLeg_theta (Q.tower.fillers m) (m + k) n).symm)
    Q.cocone.leg_step n
  exact Eq.trans h (congrArg (fun t => GlobularFunctor.comp t (P.cocone.leg n)) Q.leg_zero)

/-- Part (3) of blueprint thm:insert-rel-cellular for the presentation `R`: for `n ≤ k`,
`θ_n : P_n → R_n` is an isomorphism of the category of globular extensions, since the comparison
`θ^m_n` between the rows `m` and `m + 1` is one for every `m < n`, as `n ≤ k ≤ m + k`
(lem:insert-iso, lem:diagonal-comparison (3)). -/
theorem RelCellular.composeKTheta_iso (n : Nat) (hn : n ≤ k) :
    ∃ e : Iso (C := extCat) (P.tower.chain.obj n) ((P.composeK Q k).tower.chain.obj n),
      e.hom = P.composeKTheta Q k n :=
  diagTheta_iso (B := fun m => Q.tower.chain.obj m)
    (f := fun m => GlobularFunctor.comp (chainUpTo Q.tower.chain m) F) (P.composeRowK Q k)
    (P.composeRowTheta Q k)
    (fun n => (P.composeRowK Q k n).insThetaIso (Q.tower.fillers n) (n + k) n
      (Nat.le_add_right n k)) n
    (fun m _ => (P.composeRowK Q k m).insTheta_iso (Q.tower.fillers m) (m + k) n
      (Nat.le_trans hn (Nat.le_add_left k m)))

end ComposeK

/-- Inserting a relative cellular morphism above a threshold (blueprint
thm:insert-rel-cellular). Let `P` be a presentation of a morphism `F : A → B` of globular
extensions, with stages `P_n`, steps `p_n` and legs `π_n`; let `G : B → C` be a relative cellular
morphism; and let `k` be a natural number. Then there are a presentation `R` of `G ∘ F`, with stages
`R_n`, steps `r_n` and legs `ρ_n`, and morphisms `θ_n : P_n → R_n` such that
`θ_{n+1} ∘ p_n = r_n ∘ θ_n` for every `n`, `ρ_n ∘ θ_n = G ∘ π_n` for every `n`, and `θ_n` is an
isomorphism of the category of globular extensions for every `n ≤ k`. -/
theorem RelCellular.exists_insert_rel {A B C : GlobularExtension} {F : GlobularFunctor A B}
    {G : GlobularFunctor B C} (P : RelCellular F) (hG : IsRelativeCellular G) (k : Nat) :
    ∃ (R : RelCellular (GlobularFunctor.comp G F))
      (θ : (n : Nat) → GlobularFunctor (P.tower.chain.obj n) (R.tower.chain.obj n)),
      (∀ n, GlobularFunctor.comp (θ (n + 1)) (P.tower.chain.step n)
        = GlobularFunctor.comp (R.tower.chain.step n) (θ n)) ∧
      (∀ n, GlobularFunctor.comp (R.cocone.leg n) (θ n) = GlobularFunctor.comp G (P.cocone.leg n)) ∧
      (∀ n, n ≤ k → ∃ e : Iso (C := extCat) (P.tower.chain.obj n) (R.tower.chain.obj n),
        e.hom = θ n) :=
  Nonempty.elim hG (fun Q => ⟨P.composeK Q k, P.composeKTheta Q k, P.composeKTheta_step Q k,
    P.composeKTheta_leg Q k, P.composeKTheta_iso Q k⟩)

/-- Composites of relative cellular morphisms (blueprint thm:rel-cellular-comp). For relative
cellular morphisms `F : A → B` and `G : B → C` of globular extensions (def:is-rel-cellular), the
composite `G ∘ F` is relative cellular: it is presented by the diagonal presentation of the proof
of thm:insert-rel-cellular, with threshold `0`. The restatement in Composites/Main.lean is
`isRelativeCellular_comp`. -/
theorem IsRelativeCellular.comp {A B C : GlobularExtension} {F : GlobularFunctor A B}
    {G : GlobularFunctor B C} (hG : IsRelativeCellular G) (hF : IsRelativeCellular F) :
    IsRelativeCellular (GlobularFunctor.comp G F) :=
  Nonempty.elim hG (fun Q => Nonempty.elim hF (fun P => ⟨P.composeK Q 0⟩))

end HomotopyHypothesis.Globular
