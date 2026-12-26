import HomotopyHypothesis.RelativeCylinder.SetCylinderFaces

/-!
# Naturality of the system of cylinder generators

Let `E` be a globular extension with composition operations `O`, `W` a globular set, `A` a
sub-presheaf of `W`, `F_A` a model of `E` and `η_A : A → F_A` a morphism of globular sets into the
underlying globular set of `F_A`. This file proves Step 3 of the proof of
`thm:set-relative-cylinder-exists` (blueprint section `sec:relcylinders-setcylinders`): the system
`S` of the cylinder generators over `F_A` (`cylCells`, Step 1) is natural in the sense of
`def:ranked-cells-natural`. That is, let `g` be a cylinder generator, `Y` and `Y'` models,
`k : Y → Y'` and `f : F_A → Y` morphisms of models, and `y` a solution of `S` below the rank of `g`
at `f`. Then the boundary formula of `g` at `(k ∘ f, k(y))` is the image under `k` of the boundary
formula of `g` at `(f, y)`, where `k(y)` is the family `(k(y_c))_c`. Freeness of `F_A` on `A` is not
assumed.

The proof distinguishes the kind of the generator, as in the blueprint. For `b(w)` and `t(w)` with
`w` a `0`-cell, both sides are the boundary datum `()` of dimension `0`. For `b(w)` with `w` an
`(n+1)`-cell (`cylBdry_bot_map`), the formula at `(k ∘ f, k(y))` is the pair of the cells
`k(β_{f,y}(s_n(w)))` and `k(β_{f,y}(t_n(w)))` (`cylBotVal_map`); the cells `β_{f,y}(s_n(w))` and
`β_{f,y}(t_n(w))` are parallel by Step 2 (`cylBot_faces`), so `lem:pair-or-first` (3) applies. The
generators `t(w)` are treated in the same way (`cylBdry_top_map`). For `m(w)` (`cylBdry_mid_map`)
the source of the formula is the conjugate `χ_{f,y}(w)`, and `cylMidConj_map` proves
`χ_{k∘f,k(y)}(w) = k(χ_{f,y}(w))`: it writes `χ_{f,y}(w)` as the conjugate by the family extended by
identity cells (`lem:conjugate-family-extension`) and applies `lem:conjugate-natural` in the element
subfunctor `⟨w⟩` with the family `u ↦ k(y_{m(u)})`, which agrees with the image of the extended
family at the proper faces of `w`. Since
`χ_{f,y}(w)` and `θ_{f,y}(w)` are parallel by Step 2 (`cylMid_parallel`), `lem:pair-or-first` (3)
gives the equation at `m(w)`.

The formalization follows the blueprint proof, with one difference of organization: the blueprint
says that the hypotheses of `lem:conjugate-natural` were checked in Step 2, while `cylMidConj_map`
derives them again from the results of Step 2 in `SetCylinderFaces.lean`. It is also stated for
every bound `N` with `2 depth_A(w) < N`, not only for the rank `2 depth_A(w) + 1` of `m(w)`.

The main declaration is `cylCells_isNatural`, used for both parts of the theorem in
`SetCylinderExists.lean`. No declaration of this file is named in a blueprint `\lean` tag. In the
statements, the morphism `k ∘ f` is written `(modelCat E).comp k f` and the family `k(y)` is written
`fun h hh => k.app _ (y h hh)`.

## Background

The cylinder generators of `A ⊆ W` form the type `SetCylCell W A` (in
`RelativeCylinder/SetCylinder.lean`, `def:set-cylinder-generators`): for every `n`-cell `w ∉ A`
there are `b(w)`, `t(w)` of dimension `n` and rank `2 depth_A(w)`, and `m(w)` of dimension `n + 1`
and rank `2 depth_A(w) + 1`. The system `cylCells O ηA` and its boundary formulas `cylBdry` are
defined in `RelativeCylinder/SetCylinderCells.lean`: for `w` an `(n+1)`-cell the formula of `b(w)`
is `π(β_{f,y}(s_n(w)), β_{f,y}(t_n(w)))`, that of `t(w)` is `π(θ_{f,y}(s_n(w)), θ_{f,y}(t_n(w)))`,
and for `w` an `n`-cell the formula of `m(w)` is `π(χ_{f,y}(w), θ_{f,y}(w))`. Here `π` is the pair
of two cells (`def:pair-or-first`), `β_{f,y}(v)` and `θ_{f,y}(v)` (`cylBotVal`, `cylTopVal`) are
`f(η_A(v))` for `v ∈ A` and `y_{b(v)}`, `y_{t(v)}` otherwise, and `χ_{f,y}(w)` (`cylMidConj`) is the
conjugate of `β_{f,y}(w)` along `w` by the middle cells `u ↦ y_{m(u)}`, formed in `⟨w⟩` relative to
`⟨w⟩ ∩ A`. A family `y` of values of the generators of rank less than `N` is a solution below `N` at
`f` (`RankedCells.IsSolBelow`, in `FreeModels/RankedCellsDefs.lean`, `def:ranked-cells-solution`) if
the boundary datum of every `y_c` is the formula of `c` at `f` and at the values `y_{c'}` with
`c'` of rank less than that of `c`. Naturality of a system is `RankedCells.IsNatural` (same file,
`def:ranked-cells-natural`). The image `Presheaf.Bdry.map k m β` of a boundary datum `β` of dimension
`m` under `k` (in `Globular/PresheafCell.lean`, `def:presheaf-bdry-map`) is `()` for `m = 0` and the
pair `(k(a), k(b))` for a parallel pair `β = (a, b)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (O : CompositionOps E)
variable {W : Presheaf Globe.category} {A : SubPresheaf W}
variable {FA : Mod E} (ηA : PresheafHom A.toPresheaf (globCells FA.val))

/-- Step 3 of the proof of `thm:set-relative-cylinder-exists` at a generator `b(w)`, for an
`(n+1)`-cell `w ∉ A`: if `y` is a solution below the rank of `b(w)` at `f`, the formula of `b(w)` at
`(k ∘ f, k(y))` is the image under `k` of its formula at `(f, y)`. -/
theorem cylBdry_bot_map (n : Nat) (w : W.obj (n + 1)) (hw : ¬ A.mem (n + 1) w) {Y Y' : Mod E}
    (k : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    (y : (h : SetCylCell W A) → h.rank < (SetCylCell.bot (n + 1) w hw).rank → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f (SetCylCell.bot (n + 1) w hw).rank y) :
    cylBdry O ηA (SetCylCell.bot (n + 1) w hw) Y' ((modelCat E).comp k f)
        (fun h hh => k.app _ (y h hh))
      = Presheaf.Bdry.map k (n + 1) (cylBdry O ηA (SetCylCell.bot (n + 1) w hw) Y f y) := by
  have hpar := (cylBot_faces O ηA f y hsol n).1 w (cylFace_rank n w Globe.Face.sigma)
    (cylFace_rank n w Globe.Face.tau)
  have ha := cylBotVal_map ηA k f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)
    (cylFace_rank n w Globe.Face.sigma)
  have hb := cylBotVal_map ηA k f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w)
    (cylFace_rank n w Globe.Face.tau)
  have hab := congr (congrArg (pairOrFirst Y'.val) ha) hb
  exact Eq.trans hab (pairOrFirst_map k _ _ hpar)

/-- Step 3 of the proof of `thm:set-relative-cylinder-exists` at a generator `t(w)`, for an
`(n+1)`-cell `w ∉ A`: if `y` is a solution below the rank of `t(w)` at `f`, the formula of `t(w)` at
`(k ∘ f, k(y))` is the image under `k` of its formula at `(f, y)`. -/
theorem cylBdry_top_map (n : Nat) (w : W.obj (n + 1)) (hw : ¬ A.mem (n + 1) w) {Y Y' : Mod E}
    (k : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    (y : (h : SetCylCell W A) → h.rank < (SetCylCell.top (n + 1) w hw).rank → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f (SetCylCell.top (n + 1) w hw).rank y) :
    cylBdry O ηA (SetCylCell.top (n + 1) w hw) Y' ((modelCat E).comp k f)
        (fun h hh => k.app _ (y h hh))
      = Presheaf.Bdry.map k (n + 1) (cylBdry O ηA (SetCylCell.top (n + 1) w hw) Y f y) := by
  have hpar := (cylTop_faces O ηA f y hsol n).1 w (cylFace_rank n w Globe.Face.sigma)
    (cylFace_rank n w Globe.Face.tau)
  have ha := cylTopVal_map ηA k f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.sigma w)
    (cylFace_rank n w Globe.Face.sigma)
  have hb := cylTopVal_map ηA k f y n (gsFace W (Nat.lt_succ_self n) Globe.Face.tau w)
    (cylFace_rank n w Globe.Face.tau)
  have hab := congr (congrArg (pairOrFirst Y'.val) ha) hb
  exact Eq.trans hab (pairOrFirst_map k _ _ hpar)

/-- For a solution `y` below `N` at `f`, a morphism of models `k : Y → Y'` and an `n`-cell `w` of
`W` with `2 depth_A(w) < N`, `χ_{k∘f,k(y)}(w) = k(χ_{f,y}(w))`. This is the naturality of the source
in the formula of `m(w)`, used by `cylBdry_mid_map`. -/
theorem cylMidConj_map {Y Y' : Mod E} (k : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    {N : Nat} (y : (h : SetCylCell W A) → h.rank < N → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f N y) (n : Nat) (w : W.obj n)
    (hN : 2 * depth W A n w < N) :
    cylMidConj O ηA ((modelCat E).comp k f) (fun h hh => k.app _ (y h hh)) w hN
      = k.app _ (cylMidConj O ηA f y w hN) := by
  -- The hypotheses of `lem:conjugate-natural`, from Step 2. For a proper face `u` of `w` outside
  -- `A`, the target of `y_{m(u)}` is `θ_{f,y}(u)`, by the solution equation at `m(u)`, since
  -- `χ_{f,y}(u)` and `θ_{f,y}(u)` are parallel (`cylMid_parallel` at `u`). And `β_{f,y}` and
  -- `θ_{f,y}` agree on `⟨w⟩ ∩ A`.
  have hmt : ∀ (j : Nat) (hj : j < n) (u : (cylFaces w).obj j) (hu : ¬ A.mem j u.val),
      Y.val.tgt (cylMidVals y w hN j hj u hu) = cylTopFam ηA f y w hN j u := by
    intro j hj u hu
    have hpar := cylMid_parallel O ηA f y hsol j u.val (cylFaces_bot_rank w u hN)
    have h₁ := hsol (SetCylCell.mid j u.val hu) (cylFaces_mid_rank hj w u hu hN)
    exact congrArg Presheaf.PairOf.tgt (Eq.trans h₁ (pairOrFirst_of_parallel Y.val _ _ hpar))
  have hagree : ∀ (j : Nat) (u : (cylFaces w).obj j), (cylFacesSub A w).mem j u →
      cylBotFam ηA f y w hN j u = cylTopFam ηA f y w hN j u := fun j u h =>
    Eq.trans (cylBotVal_of_mem ηA f y j u.val h) (cylTopVal_of_mem ηA f y j u.val h).symm
  -- Write `χ_{f,y}(w)` as the conjugate by the extended family (`lem:conjugate-family-extension`),
  -- and apply `lem:conjugate-natural` to it with the family `u ↦ k(y_{m(u)})`, which agrees with
  -- the image of the extended family at the proper faces of `w`. Finally
  -- `k(β_{f,y}(w)) = β_{k∘f,k(y)}(w)`.
  have hconj : cylMidConj O ηA f y w hN
      = conjugateUpTo O (cylFaces w) (cylFacesSub A w) Y (Nat.le_refl n) (cylFacesTop w)
          (cylBotFam ηA f y w hN n (cylFacesTop w)) (fun j _ => cylMidFam O ηA f y w hN j) n
          (Nat.le_refl n) :=
    (conjugateUpTo_extendFamily Y (cylBotFam ηA f y w hN) (cylMidVals y w hN) (Nat.le_refl n)
      (Nat.le_refl n) _ _ n (Nat.le_refl n)).symm
  have hmap := map_conjugateUpTo k hagree (Nat.le_refl n) (Nat.le_refl n) (cylFacesTop w)
    (fun j hj ε hu => cylMidFam_compatible O ηA f y hsol w hN hmt j hj ε hu) _
    (fun i hi ε => cylBotFam_faces O ηA f y hsol w hN n (cylFacesTop w) hi ε)
    (h' := fun j hj u hu => k.app _ (cylMidVals y w hN j hj u hu))
    (fun j hj _ hu => (congrArg (k.app _) (extendFamily_of_lt O (cylFaces w) (cylFacesSub A w)
      (cylBotFam ηA f y w hN) (cylMidVals y w hN) hj _ hu)).symm) n (Nat.le_refl n)
  have hb := cylBotVal_map ηA k f y n w (fun _ => hN)
  rw [hconj, hmap]
  exact congrArg (fun x => conjugate O (cylFaces w) (cylFacesSub A w) Y' (cylFacesTop w) x
    (cylMidVals (fun h hh => k.app _ (y h hh)) w hN)) hb

/-- Step 3 of the proof of `thm:set-relative-cylinder-exists` at a generator `m(w)`, for an `n`-cell
`w ∉ A`: if `y` is a solution below the rank of `m(w)` at `f`, the formula of `m(w)` at
`(k ∘ f, k(y))` is the image under `k` of its formula at `(f, y)`. -/
theorem cylBdry_mid_map (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w) {Y Y' : Mod E}
    (k : (modelCat E).Hom Y Y') (f : (modelCat E).Hom FA Y)
    (y : (h : SetCylCell W A) → h.rank < (SetCylCell.mid n w hw).rank → Y.val.Cell h.dim)
    (hsol : (cylCells O ηA).IsSolBelow f (SetCylCell.mid n w hw).rank y) :
    cylBdry O ηA (SetCylCell.mid n w hw) Y' ((modelCat E).comp k f)
        (fun h hh => k.app _ (y h hh))
      = Presheaf.Bdry.map k (n + 1) (cylBdry O ηA (SetCylCell.mid n w hw) Y f y) := by
  have hN : 2 * depth W A n w < (SetCylCell.mid n w hw).rank := Nat.lt_succ_self _
  have hpar := cylMid_parallel O ηA f y hsol n w hN
  have hc := cylMidConj_map O ηA k f y hsol n w hN
  have ht := cylTopVal_map ηA k f y n w (fun _ => hN)
  have hct := congr (congrArg (pairOrFirst Y'.val) hc) ht
  exact Eq.trans hct (pairOrFirst_map k _ _ hpar)

/-- The system of the cylinder generators of `A ⊆ W` over `F_A` (`cylCells`) is natural
(`def:ranked-cells-natural`), for every model `F_A` and every morphism of globular sets
`η_A : A → F_A`. This is Step 3 of the proof of `thm:set-relative-cylinder-exists`; the proof
distinguishes the kind of the generator and the dimension of its cell. -/
theorem cylCells_isNatural : (cylCells O ηA).IsNatural := by
  intro g
  cases g with
  | bot n w hw =>
    cases n with
    | zero =>
      -- A generator of a `0`-cell: both sides are the boundary datum `()` of dimension `0`.
      intro Y Y' k f y _
      rfl
    | succ n =>
      intro Y Y' k f y hsol
      exact cylBdry_bot_map O ηA n w hw k f y hsol
  | top n w hw =>
    cases n with
    | zero =>
      intro Y Y' k f y _
      rfl
    | succ n =>
      intro Y Y' k f y hsol
      exact cylBdry_top_map O ηA n w hw k f y hsol
  | mid n w hw =>
    intro Y Y' k f y hsol
    exact cylBdry_mid_map O ηA n w hw k f y hsol

end HomotopyHypothesis.Model
