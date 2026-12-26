import HomotopyHypothesis.Globular.PresheafCell

/-!
# Morphisms into a globe, faces of cells of a globular set, and parallel pairs

This file proves the lemmas of the section "The category of globes" (`sec:globes`) that describe
the morphisms into a globe `D_{k+1}` through its two top faces, the faces of a cell of a globular
set (`def:gs-faces`, `lem:gs-face-face`, whose blueprint nodes are in the section "Main disks and
families"), and the lemma that the members of a parallel pair of cells of a presheaf agree along
proper faces (`lem:presheaf-pair-globular`, in the section "Cells and boundaries in a presheaf").

In the category of globes `𝔾` there is no morphism `D_m → D_n` when `n < m`
(`Globe.hom_elim_of_lt`, `lem:globe-hom-descend`), and a morphism `D_k → D_n` with `k < n` is a
face `ε_{k,n}` (`Globe.hom_eq_face_of_lt`, the description of `rem:globe-description`). A morphism
`φ : D_m → D_{k+1}` is the identity of `D_{k+1}` or a top face after a morphism into `D_k`,
`φ = ε_{k,k+1} ∘ ψ` (`Globe.eq_id_or_face_comp`, `lem:globe-top-face-factor`). A face determines
its label (`Globe.face_inj`, `lem:globe-face-label`), and a factorization through a top face is
unique: `ε_{k,k+1} ∘ ψ = ε'_{k,k+1} ∘ ψ'` gives `ψ = ψ'`, and `ε = ε'` unless `m < k`
(`Globe.face_comp_cancel`, `lem:globe-top-face-cancel`). When `m < k` the morphism `ψ` is itself a
face, and both composites are the face `D_m → D_{k+1}` with the label of `ψ`, whatever `ε` and `ε'`
are.

For a globular set `W`, the face with label `ε` of a `b`-cell `w` in dimension `a < b` is the
restriction `ε_{a,b}^* w` (`gsFace`), and a face of a face is the face with the label of the lower
one (`gsFace_gsFace`).

For a presheaf `X` on a globular extension `E`, the two members of a parallel pair of `k`-cells of
`X` restrict to the same `m`-cell along the image `ι(ψ)` of every morphism `ψ : D_m → D_k` with
`m < k` (`Presheaf.PairOf.restrict_face_of_lt`). Indeed `ψ` is a top face of `D_k` after a
morphism into `D_{k-1}`, and the two members have the same faces, which is what parallelism says
(`Presheaf.PairOf.restrictCell_face`).

## Background

Recall from `Globular/Globe.lean` that a morphism `D_n → D_m` of `𝔾` is the identity (when
`n = m`) or a face `ε_{n,m}` with a label `ε ∈ {σ, τ}` (when `n < m`). The classification
`Globe.classify` records which, with the label (`def:globe-kind`, `lem:globe-hom`), and a composite
whose first factor is the face `ε_{n,m}` is the face with the label `ε` (`Globe.comp_face`,
`lem:globe-comp-face`).

Recall from `Globular/PresheafCell.lean` that a parallel pair `p` of `k`-cells of `X`
(`Presheaf.PairOf`, `def:presheaf-parallel`) has two members, the `σ`-member `p_σ` (its source)
and the `τ`-member `p_τ` (its target) (`Presheaf.PairOf.face`, `def:presheaf-pair-face`). For
`k = j + 1` the `ε₀`-face of a `k`-cell is its restriction along `ι(ε₀_{j,j+1})`
(`Presheaf.restrictCell`, `def:presheaf-cell-face`), and the two members of `p` have the same
source and the same target.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.Globe

/-- **No morphisms to a lower globe** (blueprint `lem:globe-hom-descend`): for `n < m` there is no
morphism `D_m → D_n` in the category of globes. The proof is an induction on `n`: there is no
morphism `D_{m+1} → D_0`, and the morphisms `D_{m+1} → D_{n+1}` are the morphisms `D_m → D_n`. -/
theorem hom_elim_of_lt {m n : Nat} (h : n < m) (f : Hom m n) : False := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ m => exact Empty.elim f
  | succ n ih =>
    cases m with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ m => exact ih (Nat.lt_of_succ_lt_succ h) f

/-- A morphism of globes `f : D_k → D_n` with `k < n` is a face: `f = ε_{k,n}` for a label `ε`.
This is part of the description of `rem:globe-description` and has no blueprint node of its own.
Since `k ≠ n`, the classification of `f` is not an identity symbol, so it is `face(ε)` for a label
`ε` (`def:globe-kind`), and `f = ε_{k,n}` by `lem:globe-hom` (2). The proofs of
`eq_id_or_face_comp` and `face_comp_cancel` below use it in place of a case analysis of the
classification. -/
theorem hom_eq_face_of_lt {k n : Nat} (f : Hom k n) (h : k < n) :
    ∃ e : Face, f = face k n h e := by
  cases hc : classify k n f with
  | id => exact absurd h (Nat.lt_irrefl _)
  | face _ e => exact ⟨e, eq_face k n f h e hc⟩

/-- **Morphisms into a globe factor through its top faces** (blueprint `lem:globe-top-face-factor`):
a morphism `φ : D_m → D_{k+1}` of the category of globes is the identity of `D_{k+1}`, or there are
a label `ε` and a morphism `ψ : D_m → D_k` with `φ = ε_{k,k+1} ∘ ψ`.

The first alternative is stated as an equation `(m, φ) = (k + 1, id_{k+1})` of pairs of a dimension
and a morphism into `D_{k+1}`; it says that `m = k + 1` and `φ = id_{k+1}` at once. The proof
follows the blueprint: if `m < k + 1`, then `φ` is a face `ε_{m,k+1}`, which is
`ε_{k,k+1} ∘ ε_{m,k}` when `m < k` (`lem:globe-comp-face`) and `ε_{k,k+1} ∘ id_k` when `m = k`;
otherwise `m = k + 1` by `lem:globe-hom-descend`, and `φ` is the identity. -/
theorem eq_id_or_face_comp {m k : Nat} (φ : Hom m (k + 1)) :
    (⟨m, φ⟩ : Σ j : Nat, Hom j (k + 1)) = ⟨k + 1, Globe.id (k + 1)⟩ ∨
      ∃ (e : Face) (ψ : Hom m k), φ = comp (face k (k + 1) (Nat.lt_succ_self k) e) ψ := by
  cases Nat.lt_or_ge m (k + 1) with
  | inl hlt =>
    right
    refine Exists.elim (hom_eq_face_of_lt φ hlt) (fun e hφ => ⟨e, ?_⟩)
    cases Nat.lt_or_ge m k with
    | inl hmk =>
      refine ⟨face m k hmk e, ?_⟩
      exact Eq.trans hφ (comp_face m k (k + 1) _ hmk hlt e).symm
    | inr hkm =>
      have hm : m = k := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hkm
      subst hm
      refine ⟨Globe.id m, ?_⟩
      exact Eq.trans hφ (comp_id m (m + 1) _).symm
  | inr hge =>
    left
    cases Nat.lt_or_ge (k + 1) m with
    | inl hgt => exact False.elim (hom_elim_of_lt hgt φ)
    | inr hle =>
      have hm : m = k + 1 := Nat.le_antisymm hle hge
      subst hm
      exact congrArg (fun t => (⟨k + 1, t⟩ : Σ j : Nat, Hom j (k + 1))) (eq_id (k + 1) φ)

/-- **A face determines its label** (blueprint `lem:globe-face-label`): for `m < n` and labels
`ε, ε'`, if `ε_{m,n} = ε'_{m,n}`, then `ε = ε'`. The classification of a face records its label
(`classify_face`, `lem:globe-face-kind`). -/
theorem face_inj {m n : Nat} (h : m < n) {e e' : Face}
    (hf : face m n h e = face m n h e') : e = e' := by
  have hc := congrArg (classify m n) hf
  rw [classify_face, classify_face] at hc
  exact congrArg (fun c => Classify.label c Face.sigma) hc

/-- **Cancelling a top face** (blueprint `lem:globe-top-face-cancel`): for labels `ε, ε'` and
morphisms `ψ, ψ' : D_m → D_k` of the category of globes, if `ε_{k,k+1} ∘ ψ = ε'_{k,k+1} ∘ ψ'`, then
`ψ = ψ'`, and `ε = ε'` or `m < k`.

If `m < k`, then `ψ` and `ψ'` are faces, and the two composites are the faces `D_m → D_{k+1}` with
the labels of `ψ` and `ψ'` (`lem:globe-comp-face`); these labels agree (`lem:globe-face-label`), so
`ψ = ψ'`. If `m = k`, then `ψ = ψ' = id_k` and the hypothesis reads `ε_{k,k+1} = ε'_{k,k+1}`. The
case `m > k` is impossible (`lem:globe-hom-descend`). -/
theorem face_comp_cancel {m k : Nat} {e e' : Face} {ψ ψ' : Hom m k}
    (h : comp (face k (k + 1) (Nat.lt_succ_self k) e) ψ
      = comp (face k (k + 1) (Nat.lt_succ_self k) e') ψ') : ψ = ψ' ∧ (e = e' ∨ m < k) := by
  cases Nat.lt_or_ge m k with
  | inl hmk =>
    refine ⟨?_, Or.inr hmk⟩
    refine Exists.elim (hom_eq_face_of_lt ψ hmk) (fun l hψ => ?_)
    refine Exists.elim (hom_eq_face_of_lt ψ' hmk) (fun l' hψ' => ?_)
    have hlt : m < k + 1 := Nat.lt_succ_of_lt hmk
    have h1' : comp (face k (k + 1) (Nat.lt_succ_self k) e) ψ = face m (k + 1) hlt l := by
      rw [hψ]; exact comp_face m k (k + 1) _ hmk hlt l
    have h2' : comp (face k (k + 1) (Nat.lt_succ_self k) e') ψ' = face m (k + 1) hlt l' := by
      rw [hψ']; exact comp_face m k (k + 1) _ hmk hlt l'
    have hll : l = l' := face_inj hlt (Eq.trans h1'.symm (Eq.trans h h2'))
    subst hll
    exact Eq.trans hψ hψ'.symm
  | inr hkm =>
    cases Nat.lt_or_ge k m with
    | inl hgt => exact False.elim (hom_elim_of_lt hgt ψ)
    | inr hle =>
      have hm : m = k := Nat.le_antisymm hle hkm
      subst hm
      have hψ : ψ = Globe.id m := eq_id m ψ
      have hψ' : ψ' = Globe.id m := eq_id m ψ'
      refine ⟨Eq.trans hψ hψ'.symm, Or.inl ?_⟩
      have h0 := h
      rw [hψ, hψ', comp_id, comp_id] at h0
      exact face_inj _ h0

end HomotopyHypothesis.Globular.Globe

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Faces of a cell of a globular set** (blueprint `def:gs-faces`): for a globular set `W`, labels
`ε`, dimensions `a < b` and a `b`-cell `w` of `W`, the face of `w` with label `ε` in dimension `a`
is the restriction `ε_{a,b}^* w` of `w` along the face `ε_{a,b} : D_a → D_b` (`def:globe-face`). A
globular set is a presheaf on the category of globes (`def:globular-set`). -/
def gsFace (W : Presheaf Globe.category) {a b : Nat} (h : a < b) (e : Globe.Face)
    (w : W.obj b) : W.obj a :=
  W.restrict (Globe.face a b h e) w

/-- **A face of a face of a cell of a globular set** (blueprint `lem:gs-face-face`): for `a < b <
c`, labels `ε, ε'` and a `c`-cell `w` of a globular set `W`, `ε_{a,b}^*(ε'_{b,c}^* w) = ε_{a,c}^*
w`. The face of a face has the label of the lower face, whatever the label of the upper one. The
proof is the composition law of the presheaf `W`, followed by `lem:globe-comp-face`
(`Globe.comp_face`). -/
theorem gsFace_gsFace (W : Presheaf Globe.category) {a b c : Nat} (h : a < b) (h' : b < c)
    (e e' : Globe.Face) (w : W.obj c) :
    gsFace W h e (gsFace W h' e' w) = gsFace W (Nat.lt_trans h h') e w := by
  have h₁ : W.restrict (Globe.comp (Globe.face b c h' e') (Globe.face a b h e)) w
      = gsFace W h e (gsFace W h' e' w) :=
    W.restrict_comp (Globe.face b c h' e') (Globe.face a b h e) w
  have h₂ : Globe.comp (Globe.face b c h' e') (Globe.face a b h e)
      = Globe.face a c (Nat.lt_trans h h') e :=
    Globe.comp_face a b c (Globe.face b c h' e') h (Nat.lt_trans h h') e
  rw [h₂] at h₁
  exact h₁.symm

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.CategoryTheory

open Globular

variable {E : GlobularExtension}

/-- **The members of a parallel pair have the same faces** (blueprint `lem:presheaf-pair-globular`
(1)): for a parallel pair `p` of `(k + 1)`-cells of a presheaf `X` on `E` and labels `ε₀, ε, ε'`,
the `ε₀`-faces of the members `p_ε` and `p_ε'` are equal. For `ε ≠ ε'` this is the parallelism of
`p`: at the source for `ε₀ = σ`, and at the target for `ε₀ = τ`. -/
theorem Presheaf.PairOf.restrictCell_face {X : Presheaf E.cat} {k : Nat} (p : X.PairOf (k + 1))
    (e₀ e e' : Globe.Face) : X.restrictCell e₀ (p.face e) = X.restrictCell e₀ (p.face e') := by
  cases e₀ with
  | sigma =>
    cases e with
    | sigma =>
      cases e' with
      | sigma => rfl
      | tau => exact p.parallel.left
    | tau =>
      cases e' with
      | sigma => exact p.parallel.left.symm
      | tau => rfl
  | tau =>
    cases e with
    | sigma =>
      cases e' with
      | sigma => rfl
      | tau => exact p.parallel.right
    | tau =>
      cases e' with
      | sigma => exact p.parallel.right.symm
      | tau => rfl

/-- **The members of a parallel pair agree along proper faces** (blueprint
`lem:presheaf-pair-globular` (2)): for a parallel pair `p` of `k`-cells of a presheaf `X` on `E`, a
morphism `ψ : D_m → D_k` of the category of globes with `m < k`, and labels `ε, ε'`,
`ι(ψ)^*(p_ε) = ι(ψ)^*(p_ε')`.

The proof is that of the blueprint. Since `m < k`, `k = j + 1` and `ψ` is not the identity, so
`ψ = ε₀_{j,j+1} ∘ ψ₀` for a label `ε₀` and a morphism `ψ₀ : D_m → D_j`
(`lem:globe-top-face-factor`). Both sides are then the restrictions along `ι(ψ₀)` of the `ε₀`-faces
of the two members, which agree by part (1) (`restrictCell_face`). -/
theorem Presheaf.PairOf.restrict_face_of_lt {X : Presheaf E.cat} :
    ∀ {k m : Nat} (p : X.PairOf k) (ψ : Globe.Hom m k), m < k → ∀ e e' : Globe.Face,
      X.restrict (E.incl.map ψ) (p.face e) = X.restrict (E.incl.map ψ) (p.face e')
  | 0, _, _, _, hmk, _, _ => absurd hmk (Nat.not_lt_zero _)
  | k + 1, m, p, ψ, hmk, e, e' => by
    cases Globe.eq_id_or_face_comp ψ with
    | inl hid => exact absurd (congrArg Sigma.fst hid) (Nat.ne_of_lt hmk)
    | inr hface =>
      refine Exists.elim hface (fun e₀ he₀ => Exists.elim he₀ (fun ψ₀ hψ => ?_))
      have hmap : E.incl.map ψ = E.cat.comp (E.globeFace k e₀) (E.incl.map ψ₀) :=
        Eq.trans (congrArg (fun t => E.incl.map t) hψ) (E.incl.map_comp _ ψ₀)
      rw [hmap, X.restrict_comp, X.restrict_comp]
      exact congrArg (X.restrict (E.incl.map ψ₀)) (p.restrictCell_face e₀ e e')

end HomotopyHypothesis.CategoryTheory
