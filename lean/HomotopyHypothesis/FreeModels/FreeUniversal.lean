import HomotopyHypothesis.FreeModels.FreeRelative

/-!
# A universal solution of the standard system is free

Blueprint chapter "Free models on globular sets" (`ch:free-models`), section "Free models on
globular sets" (`sec:free-on`): `def:solution-map` and `lem:standard-system-free`. These enter the
proofs of `thm:free-on-exists` and `thm:free-on-relative-complex`.

Let `A ⊆ W` be a sub-globular set, `F_A` a model free on `A` through `η_A`, and `(Z, f₀, y⁰)` a
universal solution of the standard system `depthSystem W A η_A` (FreeModels/FreeRelative.lean).
Then `Z` is free on `W` through the morphism of globular sets `η_{f₀,y⁰}` with `v ↦ f₀(η_A(v))` for
`v` in `A` and `v ↦ y⁰_v` for `v` outside `A` (`isFreeOn_of_isUniversal`,
`lem:standard-system-free`, part (2)).
* A solution `y` at a morphism of models `f : F_A → Y` gives the morphism of globular sets
  `η_{f,y} : W → ι^* Y` (`solHom`, `def:solution-map`) with these values (`solVal`): its values
  have the faces prescribed by `W` by `faces_of_formula` (FreeModels/FreeRelative.lean), and it is
  a morphism of globular sets by `homOfFaces` (FreeModels/FreeSystem.lean). On `A` it is
  `ι^* f ∘ η_A` (`solHom_incl`).
* Conversely, a morphism of globular sets `φ : W → ι^* Y` and a morphism of models `g : F_A → Y`
  with `ι^* g ∘ η_A = φ|_A` give the solution `(φ(w))_w` at `g`, indexed by the cells `w` outside
  `A` (`isSol_of_hom`, `lem:standard-system-free`, part (1)).
So morphisms of globular sets `W → ι^* Y` correspond to pairs of a morphism of models `F_A → Y`
(freeness of `F_A`) and a solution at it, which correspond to morphisms of models `Z → Y`
(universality).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (W : Presheaf Globe.category) (A : SubPresheaf W) {FA : Mod E}
  (ηA : PresheafHom A.toPresheaf (globCells FA.val))

open Classical in
/-- The component of the morphism of globular sets of a solution (`def:solution-map`). For a
morphism of models `f : F_A → Y` and a family `y` of cells indexed by the cells outside `A`, the
cell `η_{f,y}(v)` at `v ∈ W_n` is `f(η_A(v))` if `v` lies in `A`, and `y_v` otherwise. -/
noncomputable def solVal {Y : Mod E} (f : (modelCat E).Hom FA Y)
    (y : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → Y.val.Cell h.1) (n : Nat)
    (v : W.obj n) : Y.val.Cell n :=
  if hA : A.mem n v then f.app _ (ηA.app n ⟨v, hA⟩) else y ⟨n, v, hA⟩

/-- On `A`, `η_{f,y}(v) = f(η_A(v))`. -/
theorem solVal_of_mem {Y : Mod E} (f : (modelCat E).Hom FA Y)
    (y : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → Y.val.Cell h.1) (n : Nat)
    (v : W.obj n) (hA : A.mem n v) : solVal W A ηA f y n v = f.app _ (ηA.app n ⟨v, hA⟩) :=
  dite_eq_left hA

/-- Outside `A`, `η_{f,y}(v) = y_v`, the cell of the generator `v`. -/
theorem solVal_of_not_mem {Y : Mod E} (f : (modelCat E).Hom FA Y)
    (y : (h : Σ n : Nat, {w : W.obj n // ¬ A.mem n w}) → Y.val.Cell h.1) (n : Nat)
    (v : W.obj n) (hA : ¬ A.mem n v) : solVal W A ηA f y n v = y ⟨n, v, hA⟩ :=
  dite_eq_right hA

/-- At a solution `y` at `f`, the cells `η_{f,y}(v)` have the faces prescribed by `W`:
`lem:faces-of-formula`, part (2) (`faces_of_formula`), for the sets of all cells, the hypothesis
holding on `A` by definition and outside `A` by the solution equations. The step of the proof of
`def:solution-map`; no blueprint node of its own. -/
theorem solVal_restrictCell {Y : Mod E} {f : (modelCat E).Hom FA Y}
    {y : (h : (depthSystem W A ηA).Gen) → Y.val.Cell ((depthSystem W A ηA).dim h)}
    (hsol : (depthSystem W A ηA).IsSol f y) :
    ∀ (m : Nat) (v : W.obj (m + 1)) (e : Globe.Face),
      Y.val.restrictCell e (solVal W A ηA f y (m + 1) v)
        = solVal W A ηA f y m (gsFace W (Nat.lt_succ_self m) e v) := by
  have hxS : ∀ (j : Nat) (v : W.obj (j + 1)), True → ¬ A.mem (j + 1) v →
      Y.val.bdryOf (j + 1) (solVal W A ηA f y (j + 1) v)
        = pairOrFirst Y.val
            (solVal W A ηA f y j (gsFace W (Nat.lt_succ_self j) Globe.Face.sigma v))
            (solVal W A ηA f y j (gsFace W (Nat.lt_succ_self j) Globe.Face.tau v)) := by
    intro j v _ hA
    refine Eq.trans (congrArg (Y.val.bdryOf (j + 1))
      (solVal_of_not_mem W A ηA f y (j + 1) v hA)) ?_
    exact hsol ⟨j + 1, v, hA⟩
  intro m v e
  have hfm := faces_of_formula W A ηA f (P := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun n v _ => solVal W A ηA f y n v) (fun n v _ hA => solVal_of_mem W A ηA f y n v hA) hxS m
  exact hfm.right v trivial e

/-- The morphism of globular sets of a solution (`def:solution-map`). For a solution `y` of the
standard system at a morphism of models `f : F_A → Y`, the morphism of globular sets
`η_{f,y} : W → ι^* Y` with components `solVal` (`def:hom-of-faces`). -/
noncomputable def solHom {Y : Mod E} (f : (modelCat E).Hom FA Y)
    (y : (h : (depthSystem W A ηA).Gen) → Y.val.Cell ((depthSystem W A ηA).dim h))
    (hsol : (depthSystem W A ηA).IsSol f y) : PresheafHom W (globCells Y.val) :=
  homOfFaces (solVal W A ηA f y) (solVal_restrictCell W A ηA hsol)

/-- On `A`, the morphism of globular sets of a solution `y` at `f` is `ι^* f ∘ η_A`:
`η_{f,y}|_A = ι^* f ∘ η_A`. No blueprint node of its own; used in the proof of
`thm:free-on-relative-complex` (Step 3). -/
theorem solHom_incl {Y : Mod E} (f : (modelCat E).Hom FA Y)
    (y : (h : (depthSystem W A ηA).Gen) → Y.val.Cell ((depthSystem W A ηA).dim h))
    (hsol : (depthSystem W A ηA).IsSol f y) :
    PresheafHom.comp (solHom W A ηA f y hsol) A.incl
      = PresheafHom.comp (PresheafHom.restrictAlong E.incl f) ηA :=
  PresheafHom.ext (fun a x => solVal_of_mem W A ηA f y a x.val x.property)

/-- Morphisms of globular sets give solutions (`lem:standard-system-free`, part (1)). For a
morphism of globular sets `φ : W → ι^* Y` and a morphism of models `g : F_A → Y` with
`ι^* g ∘ η_A = φ|_A`, the family `(φ(w))_w`, indexed by the generators `w` (the cells outside `A`),
is a solution of the standard system at `g`. In dimension `m + 1` the value of each face `u` of `w`
is `φ(u)`, which is the face of `φ(w)`, so the formula is `par(src φ(w), tgt φ(w)) = ∂φ(w)`
(`lem:pair-or-first`, part (2)). -/
theorem isSol_of_hom {Y : Mod E} (φ : PresheafHom W (globCells Y.val))
    (g : (modelCat E).Hom FA Y)
    (hg : PresheafHom.comp (PresheafHom.restrictAlong E.incl g) ηA = PresheafHom.comp φ A.incl) :
    (depthSystem W A ηA).IsSol g (fun h => φ.app h.1 h.2.val) := by
  intro h
  cases h with
  | mk n w =>
    cases n with
    | zero => rfl
    | succ m =>
      have hval : ∀ e : Globe.Face,
          depthVal W A ηA g (fun h' _ => φ.app h'.1 h'.2.val) m
            (gsFace W (Nat.lt_succ_self m) e w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) e w.val hA)
            = Y.val.restrictCell e (φ.app (m + 1) w.val) := by
        intro e
        refine Eq.trans ?_ (φ.naturality (Globe.face m (m + 1) (Nat.lt_succ_self m) e) w.val)
        by_cases hA : A.mem m (gsFace W (Nat.lt_succ_self m) e w.val)
        · exact Eq.trans (depthVal_of_mem W A ηA g _ m _ hA)
            (PresheafHom.congr_app hg m ⟨_, hA⟩)
        · exact depthVal_of_not_mem W A ηA g _ m _ _ hA
      show Y.val.bdryOf (m + 1) (φ.app (m + 1) w.val)
        = pairOrFirst Y.val
          (depthVal W A ηA g (fun h' _ => φ.app h'.1 h'.2.val) m
            (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.sigma w.val hA))
          (depthVal W A ηA g (fun h' _ => φ.app h'.1 h'.2.val) m
            (gsFace W (Nat.lt_succ_self m) Globe.Face.tau w.val)
            (fun hA => depth_face_lt W A (Nat.lt_succ_self m) Globe.Face.tau w.val hA))
      exact bdryOf_eq_pairOrFirst Y.val (φ.app (m + 1) w.val) (hval Globe.Face.sigma).symm
        (hval Globe.Face.tau).symm

/-- A universal solution of the standard system is free (`lem:standard-system-free`, part (2)). If
`F_A` is free on `A` through `η_A` and `(Z, f₀, y⁰)` is a universal solution of the standard
system of `A ⊆ W` over `(F_A, η_A)`, then `Z` is free on `W` through `η_{f₀,y⁰}` (`solHom`). For
`φ : W → ι^* Y`: the morphism `g_A : F_A → Y` with `ι^* g_A ∘ η_A = φ|_A` (freeness of `F_A`) and
the cells `φ(w)`, `w` outside `A`, form a solution (`isSol_of_hom`), whose morphism `Z → Y`
(universality) is the one wanted; a competitor `g'` satisfies `g' ∘ f₀ = g_A` (freeness of `F_A`
again) and sends `y⁰_w` to `φ(w)`, so it equals it (universality). -/
theorem isFreeOn_of_isUniversal (hA : IsFreeOn A.toPresheaf FA ηA) {Z : Mod E}
    {f₀ : (modelCat E).Hom FA Z}
    {y₀ : (h : (depthSystem W A ηA).Gen) → Z.val.Cell ((depthSystem W A ηA).dim h)}
    (hu : (depthSystem W A ηA).IsUniversal Z f₀ y₀) :
    IsFreeOn W Z (solHom W A ηA f₀ y₀ hu.left) := by
  intro Y φ
  refine Exists.elim (hA Y (PresheafHom.comp φ A.incl)) (fun gA hgA => ?_)
  have hsol : (depthSystem W A ηA).IsSol gA (fun h => φ.app h.1 h.2.val) :=
    isSol_of_hom W A ηA φ gA hgA.left
  refine Exists.elim (hu.right Y gA (fun h => φ.app h.1 h.2.val) hsol) (fun g hg => ?_)
  refine ⟨g, ?_, ?_⟩
  · refine PresheafHom.ext (fun a v => ?_)
    show g.app _ (solVal W A ηA f₀ y₀ a v) = φ.app a v
    by_cases hv : A.mem a v
    · rw [solVal_of_mem W A ηA f₀ y₀ a v hv]
      have h₁ : g.app _ (f₀.app _ (ηA.app a ⟨v, hv⟩)) = gA.app _ (ηA.app a ⟨v, hv⟩) :=
        PresheafHom.congr_app hg.left.left _ _
      exact Eq.trans h₁ (PresheafHom.congr_app hgA.left a ⟨v, hv⟩)
    · rw [solVal_of_not_mem W A ηA f₀ y₀ a v hv]
      exact hg.left.right ⟨a, v, hv⟩
  · intro g' hg'
    refine hg.right g' ⟨?_, fun h => ?_⟩
    · refine hgA.right _ (PresheafHom.ext (fun a x => ?_))
      have h₁ : g'.app _ (solVal W A ηA f₀ y₀ a x.val) = φ.app a x.val :=
        PresheafHom.congr_app hg' a x.val
      exact Eq.trans (congrArg (g'.app _)
        (solVal_of_mem W A ηA f₀ y₀ a x.val x.property).symm) h₁
    · have h₁ : g'.app _ (solVal W A ηA f₀ y₀ h.1 h.2.val) = φ.app h.1 h.2.val :=
        PresheafHom.congr_app hg' h.1 h.2.val
      exact Eq.trans (congrArg (g'.app _)
        (solVal_of_not_mem W A ηA f₀ y₀ h.1 h.2.val h.2.property).symm) h₁

end HomotopyHypothesis.Model
