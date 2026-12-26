import HomotopyHypothesis.FreeModels.RankedCellsDefs

/-!
# Elementary facts on solutions

Elementary facts about solutions of a system of ranked generators: a solution below `N`
restricts to a solution below every `M ≤ N`; and two universal solutions are isomorphic under the
base by an isomorphism matching the generators. Blueprint chapter "Free models on globular sets"
(`ch:free-models`), section "Attaching ranked generators" (`sec:ranked-cells`). The first fact has
no blueprint node of its own (`rem:ranked-cells` states it) and is used in the proof of
`thm:ranked-cells-universal`; the second is `lem:ranked-cells-unique`, used in the proof of
`thm:ranked-cells-presentation`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X : Mod E}

/-- A solution below `N` restricts to a solution below every `M ≤ N`: for a system `S` of ranked
generators over `X`, a morphism of models `f : X → Y` and a solution `y` of `S` below `N` at `f`,
the restriction of `y` to the generators of rank less than `M` is a solution below `M` at `f`.
No blueprint node of its own; `rem:ranked-cells` states it. -/
theorem RankedCells.IsSolBelow.mono {S : RankedCells X} {Y : Mod E}
    {f : (modelCat E).Hom X Y} {N : Nat}
    {y : (h : S.Gen) → S.rank h < N → Y.val.Cell (S.dim h)} (hy : S.IsSolBelow f N y)
    {M : Nat} (hMN : M ≤ N) :
    S.IsSolBelow f M (fun h hh => y h (Nat.lt_of_lt_of_le hh hMN)) :=
  fun h hh => hy h (Nat.lt_of_lt_of_le hh hMN)

/-- Universal solutions are unique up to isomorphism (`lem:ranked-cells-unique`). For a system `S`
of ranked generators over `X` and two universal solutions `(Z₁, f₁, y₁)` and `(Z₂, f₂, y₂)` of `S`,
there is an isomorphism of models `e : Z₁ ≅ Z₂` with `e ∘ f₁ = f₂` and `e(y₁ h) = y₂ h` for every
generator `h`. The two comparison morphisms come from the two universal properties; each
composite satisfies the conditions that characterize the identity, so it is the identity by the
uniqueness clause. Naturality of `S` is not assumed. -/
theorem RankedCells.IsUniversal.exists_iso {S : RankedCells X} {Z₁ Z₂ : Mod E}
    {f₁ : (modelCat E).Hom X Z₁} {f₂ : (modelCat E).Hom X Z₂}
    {y₁ : (h : S.Gen) → Z₁.val.Cell (S.dim h)} {y₂ : (h : S.Gen) → Z₂.val.Cell (S.dim h)}
    (hu₁ : S.IsUniversal Z₁ f₁ y₁) (hu₂ : S.IsUniversal Z₂ f₂ y₂) :
    ∃ e : Iso (C := modelCat E) Z₁ Z₂,
      (modelCat E).comp e.hom f₁ = f₂ ∧ ∀ h, e.hom.app _ (y₁ h) = y₂ h := by
  refine Exists.elim (hu₁.right Z₂ f₂ y₂ hu₂.left) (fun u hu => ?_)
  refine Exists.elim (hu₂.right Z₁ f₁ y₁ hu₁.left) (fun v hv => ?_)
  refine Exists.elim (hu₁.right Z₁ f₁ y₁ hu₁.left) (fun w₁ hw₁ => ?_)
  refine Exists.elim (hu₂.right Z₂ f₂ y₂ hu₂.left) (fun w₂ hw₂ => ?_)
  have hvu : (modelCat E).comp v u = (modelCat E).id Z₁ := by
    have h1 : (modelCat E).comp v u = w₁ := by
      refine hw₁.right _ ⟨?_, fun h => ?_⟩
      · refine Eq.trans ((modelCat E).assoc v u f₁) ?_
        refine Eq.trans (congrArg ((modelCat E).comp v) hu.left.left) ?_
        exact hv.left.left
      · exact Eq.trans (congrArg (v.app _) (hu.left.right h)) (hv.left.right h)
    have h2 : (modelCat E).id Z₁ = w₁ :=
      hw₁.right _ ⟨(modelCat E).id_comp f₁, fun _ => rfl⟩
    exact Eq.trans h1 h2.symm
  have huv : (modelCat E).comp u v = (modelCat E).id Z₂ := by
    have h1 : (modelCat E).comp u v = w₂ := by
      refine hw₂.right _ ⟨?_, fun h => ?_⟩
      · refine Eq.trans ((modelCat E).assoc u v f₂) ?_
        refine Eq.trans (congrArg ((modelCat E).comp u) hv.left.left) ?_
        exact hu.left.left
      · exact Eq.trans (congrArg (u.app _) (hv.left.right h)) (hu.left.right h)
    have h2 : (modelCat E).id Z₂ = w₂ :=
      hw₂.right _ ⟨(modelCat E).id_comp f₂, fun _ => rfl⟩
    exact Eq.trans h1 h2.symm
  exact ⟨⟨u, v, hvu, huv⟩, hu.left.left, hu.left.right⟩

end HomotopyHypothesis.Model
