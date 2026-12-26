import HomotopyHypothesis.RelativeCylinder.SetCylinderNatural

/-!
# The cylinder datum of a solution, and universal solutions

Let `E` be a globular extension with composition operations `O`, `W` a globular set, `A` a
sub-presheaf of `W`, `F_A` a model of `E` and `η_A : A → F_A` a morphism of globular sets into the
underlying globular set of `F_A`. Let `S` be the system of ranked generators over `F_A` whose
generators are the cylinder generators of `A ⊆ W` (`cylCells`). This file carries out Steps 4
and 5 of the proof of `thm:set-relative-cylinder-exists` (blueprint section
`sec:relcylinders-setcylinders`).

Step 4. Let `y⁰` be a solution of `S` at a morphism of models `f₀ : F_A → Z`. Put
`β⁰(v) = f₀(η_A(v))` for `v ∈ A` and `β⁰(v) = y⁰_{b(v)}` otherwise (`cylBotTot`), define `θ⁰` in
the same way with the generators `t(v)` (`cylTopTot`), and put `μ⁰_w = y⁰_{m(w)}`. Then
`d⁰ = (β⁰, θ⁰, μ⁰)` is a cylinder datum for `A ⊆ W` in `Z` (`cylSolDatum`). The family `y⁰` is
the variable `y₀` of the code.

Step 5. If `F_A` is free on `A` through `η_A` and `(Z, f₀, y⁰)` is a universal solution of `S`,
then `(Z, d⁰)` is a relative cylinder of `A ⊆ W` (`isRelCylinder_of_isUniversal`). The proof reads
a cylinder datum `d` in a model `Y` as a family of values of the cylinder generators
(`cylDatumVal`) and shows that this family is a solution of `S` at the morphism `f : F_A → Y`
given by freeness (`isSol_cylDatumVal`).

The formalization departs from the blueprint proof of Step 4 in two places. The blueprint obtains
the faces of `β⁰` and `θ⁰` from those of the solutions below each rank (Step 2 (i)); here
`lem:faces-of-formula` is applied directly to `β⁰` and `θ⁰` on all cells of `W`
(`cylBotTot_faces`, `cylTopTot_faces`), and `homOfFaces` (`lem:maps-from-faces` (2)) makes them
morphisms of globular sets. The source condition on `μ⁰_w` does not use the parallelism of
Step 2 (ii): the source of `π(a, b)` is `a` for all cells `a` and `b` (`lem:pair-or-first` (1)).
Only the target condition uses it, through `cylMid_parallel`.

The main declarations are `cylSolDatum` and `isRelCylinder_of_isUniversal`. The proof of
`thm:set-relative-cylinder-exists` in `SetCylinderExists.lean` also uses `cylBotTot_of_mem` and
`cellOf_eq_of_carries`. No declaration of this file is named in a blueprint `\lean` tag: Steps 4
and 5 appear in the blueprint only inside the proof of `thm:set-relative-cylinder-exists`.

## Background

The cylinder generators of `A ⊆ W` form the type `SetCylCell W A` (in
`RelativeCylinder/SetCylinder.lean`, `def:set-cylinder-generators`): three generators `b(w)`,
`t(w)` and `m(w)` (constructors `bot n w hw`, `top n w hw`, `mid n w hw`) for every `n`-cell `w`
of `W` outside `A`, of dimensions `n`, `n` and `n + 1` and ranks `2 depth_A(w)`, `2 depth_A(w)` and
`2 depth_A(w) + 1`. Write `ι^*Y` for the underlying globular set of a model `Y`. A cylinder datum
`d = (β, θ, μ)` for `A ⊆ W` in `Y` (`CylDatum`, in the same file, `def:set-cylinder-datum`)
consists of two morphisms of globular sets `β, θ : W → ι^*Y` that agree on `A` and of cells
`μ_w ∈ Y_{n+1}` for the `n`-cells `w ∉ A`, with `s(μ_w) = (β(w))^μ`, the conjugate of `β(w)` along
`w` by `μ`, and `t(μ_w) = θ(w)`. A morphism of
models `g : Y → Y'` carries `d` to `d' = (β', θ', μ')` (`CylDatum.Carries`,
`def:set-cylinder-datum-image`) if `ι^*g ∘ β = β'`, `ι^*g ∘ θ = θ'` and `g(μ_w) = μ'_w` for every
`w ∉ A`; the cell of `d` at a generator `c` (`CylDatum.cellOf`) is `(n, β(w))`, `(n, θ(w))` or
`(n + 1, μ_w)` for `c = b(w)`, `t(w)` or `m(w)`. A relative cylinder `(Z, d)` of `A ⊆ W`
(`IsRelCylinder`, `def:set-relative-cylinder`) is a model with a cylinder datum such that for every
cylinder datum `d'` in a model `Y` exactly one morphism of models `Z → Y` carries `d` to `d'`.

A solution of `S` at a morphism of models `f : F_A → Y` (`RankedCells.IsSol`, in
`FreeModels/RankedCellsDefs.lean`, `def:ranked-cells-solution`) is a family `y` of cells
`y_c ∈ Y_{|c|}`, one for every cylinder generator `c`, such that the boundary of each `y_c` is the
boundary formula of `c` at `f` and at the values `y_{c'}` of the generators `c'` of smaller rank. A
universal solution `(Z, f₀, y⁰)` (`RankedCells.IsUniversal`, `def:ranked-cells-universal`) is a
solution `y⁰` at `f₀ : F_A → Z` such that for every solution `y` at a morphism `f : F_A → Y` there
is exactly one morphism of models `g : Z → Y` with `g ∘ f₀ = f` and `g(y⁰_c) = y_c` for every `c`;
its first component is the solution property. The boundary formulas of `S` (`cylBdry`, in
`SetCylinderCells.lean`) read, for values `y` of the generators of rank less than `N`, the bottom
cells `β_{f,y}(v)` and top cells `θ_{f,y}(v)` of the cells `v` available below `N` (`cylBotVal`,
`cylTopVal`, `CylAvail`: `v ∈ A` or `2 depth_A(v) < N`), equal to `f(η_A(v))` on `A` and to
`y_{b(v)}` and `y_{t(v)}` outside `A`, and the conjugate `χ_{f,y}(w)` of `β_{f,y}(w)` along `w` by
the middle cells `u ↦ y_{m(u)}`, formed in the element subfunctor `⟨w⟩` (`cylMidConj`). The
formula of `m(w)` is `π(χ_{f,y}(w), θ_{f,y}(w))`, where `π(a, b)` (`pairOrFirst`,
`def:pair-or-first`) is the pair `(a, b)` if `a` and `b` are parallel and `(a, a)` otherwise.
Finally, `F_A` is free on `A` through `η_A` (`IsFreeOn`, in `FreeModels/FreeDefs.lean`,
`def:free-on`) if for every model `Y` and every morphism of globular sets `φ : A → ι^*Y` there is
exactly one morphism of models `g : F_A → Y` with `ι^*g ∘ η_A = φ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (O : CompositionOps E)
variable {W : Presheaf Globe.category} {A : SubPresheaf W}

variable {FA : Mod E} (ηA : PresheafHom A.toPresheaf (globCells FA.val))

/-! ### Step 4: the cylinder datum of a solution -/

open Classical in

/-- The bottom cell `β⁰(v)` of a cell `v` of `W`, for a morphism of models `f₀ : F_A → Z` and a
family `y⁰` of values of all cylinder generators: `f₀(η_A(v))` if `v ∈ A`, and `y⁰_{b(v)}`
otherwise (Step 4 of the proof of `thm:set-relative-cylinder-exists`). It is the counterpart of
`cylBotVal` for a family without bound on the rank. -/
noncomputable def cylBotTot {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (k : Nat) (v : W.obj k) : Z.val.Cell k :=
  if h : A.mem k v then f₀.app _ (ηA.app k ⟨v, h⟩) else y₀ (SetCylCell.bot k v h)

open Classical in

/-- The top cell `θ⁰(v)` of a cell `v` of `W`: `f₀(η_A(v))` if `v ∈ A`, and `y⁰_{t(v)}` otherwise
(Step 4 of the proof of `thm:set-relative-cylinder-exists`). -/
noncomputable def cylTopTot {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (k : Nat) (v : W.obj k) : Z.val.Cell k :=
  if h : A.mem k v then f₀.app _ (ηA.app k ⟨v, h⟩) else y₀ (SetCylCell.top k v h)

/-- For a cell `v ∈ A`, `β⁰(v) = f₀(η_A(v))`. -/
theorem cylBotTot_of_mem {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (k : Nat) (v : W.obj k) (h : A.mem k v) :
    cylBotTot ηA f₀ y₀ k v = f₀.app _ (ηA.app k ⟨v, h⟩) :=
  dite_eq_left h

/-- For a cell `v ∉ A`, `β⁰(v) = y⁰_{b(v)}`. -/
theorem cylBotTot_of_not_mem {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (k : Nat) (v : W.obj k) (h : ¬ A.mem k v) :
    cylBotTot ηA f₀ y₀ k v = y₀ (SetCylCell.bot k v h) :=
  dite_eq_right h

/-- For a cell `v ∈ A`, `θ⁰(v) = f₀(η_A(v))`. -/
theorem cylTopTot_of_mem {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (k : Nat) (v : W.obj k) (h : A.mem k v) :
    cylTopTot ηA f₀ y₀ k v = f₀.app _ (ηA.app k ⟨v, h⟩) :=
  dite_eq_left h

/-- For a cell `v ∉ A`, `θ⁰(v) = y⁰_{t(v)}`. -/
theorem cylTopTot_of_not_mem {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (k : Nat) (v : W.obj k) (h : ¬ A.mem k v) :
    cylTopTot ηA f₀ y₀ k v = y₀ (SetCylCell.top k v h) :=
  dite_eq_right h

/-- Let `y⁰` be a solution of `S` at a morphism of models `f₀ : F_A → Z`. For every
`(n+1)`-cell `v` of `W` and each of the two labels `e`, the face of `β⁰(v)` with label `e` is `β⁰`
of the face of `v` with label `e`: the source and the target of `β⁰(v)` are `β⁰(s_n(v))` and
`β⁰(t_n(v))`. This is `lem:faces-of-formula` applied to `β⁰` on all cells of `W`:
on `A` the cells `β⁰(v)` are `f₀(η_A(v))`, and outside `A` the solution equation at `b(v)` is the
hypothesis of the lemma. -/
theorem cylBotTot_faces {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (hs : (cylCells O ηA).IsSol f₀ y₀)
    (n : Nat) (v : W.obj (n + 1)) (e : Globe.Face) :
    Z.val.restrictCell e (cylBotTot ηA f₀ y₀ (n + 1) v)
      = cylBotTot ηA f₀ y₀ n (gsFace W (Nat.lt_succ_self n) e v) := by
  have hxS : ∀ (m : Nat) (u : W.obj (m + 1)), True → ¬ A.mem (m + 1) u →
      Z.val.bdryOf (m + 1) (cylBotTot ηA f₀ y₀ (m + 1) u)
        = pairOrFirst Z.val
            (cylBotTot ηA f₀ y₀ m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma u))
            (cylBotTot ηA f₀ y₀ m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau u)) :=
    fun m u _ hA => Eq.trans
      (congrArg (Z.val.bdryOf (m + 1)) (cylBotTot_of_not_mem ηA f₀ y₀ (m + 1) u hA))
      (hs (SetCylCell.bot (m + 1) u hA))
  have hfm := faces_of_formula W A ηA f₀ (P := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun k u _ => cylBotTot ηA f₀ y₀ k u) (fun k u _ h => cylBotTot_of_mem ηA f₀ y₀ k u h) hxS n
  exact hfm.right v trivial e

/-- Let `y⁰` be a solution of `S` at `f₀ : F_A → Z`. For every `(n+1)`-cell `v` of `W`, the
source and the target of `θ⁰(v)` are `θ⁰(s_n(v))` and `θ⁰(t_n(v))`, by `lem:faces-of-formula`
with the solution equations at the generators `t(v)`. -/
theorem cylTopTot_faces {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (hs : (cylCells O ηA).IsSol f₀ y₀)
    (n : Nat) (v : W.obj (n + 1)) (e : Globe.Face) :
    Z.val.restrictCell e (cylTopTot ηA f₀ y₀ (n + 1) v)
      = cylTopTot ηA f₀ y₀ n (gsFace W (Nat.lt_succ_self n) e v) := by
  have hxS : ∀ (m : Nat) (u : W.obj (m + 1)), True → ¬ A.mem (m + 1) u →
      Z.val.bdryOf (m + 1) (cylTopTot ηA f₀ y₀ (m + 1) u)
        = pairOrFirst Z.val
            (cylTopTot ηA f₀ y₀ m (gsFace W (Nat.lt_succ_self m) Globe.Face.sigma u))
            (cylTopTot ηA f₀ y₀ m (gsFace W (Nat.lt_succ_self m) Globe.Face.tau u)) :=
    fun m u _ hA => Eq.trans
      (congrArg (Z.val.bdryOf (m + 1)) (cylTopTot_of_not_mem ηA f₀ y₀ (m + 1) u hA))
      (hs (SetCylCell.top (m + 1) u hA))
  have hfm := faces_of_formula W A ηA f₀ (P := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun k u _ => cylTopTot ηA f₀ y₀ k u) (fun k u _ h => cylTopTot_of_mem ηA f₀ y₀ k u h) hxS n
  exact hfm.right v trivial e

/-- Let `y⁰` be a solution of `S` at `f₀ : F_A → Z`. For every `n`-cell `w` of `W` outside `A`,
the boundary of `y⁰_{m(w)}` is `π(χ(w), θ⁰(w))`, where `χ(w)` is the conjugate of `β⁰(w)` along
`w` by the middle cells `u ↦ y⁰_{m(u)}`, formed in `⟨w⟩` (`cylMidConj` for the restriction of `y⁰`
to the generators of rank less than that of `m(w)`). This is the solution equation at `m(w)`. -/
theorem cylSol_mid_bdry {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (hs : (cylCells O ηA).IsSol f₀ y₀)
    (n : Nat) (w : W.obj n) (hw : ¬ A.mem n w) :
    Z.val.bdryOf (n + 1) (y₀ (SetCylCell.mid n w hw))
      = pairOrFirst Z.val
          (cylMidConj O ηA f₀ (fun h (_ : h.rank < (SetCylCell.mid n w hw).rank) => y₀ h) w
            (Nat.lt_succ_self _))
          (cylTopTot ηA f₀ y₀ n w) :=
  hs (SetCylCell.mid n w hw)

/-- The cylinder datum `d⁰ = (β⁰, θ⁰, μ⁰)` for `A ⊆ W` in `Z` of a solution `y⁰` of `S` at a
morphism of models `f₀ : F_A → Z` (Step 4 of the proof of `thm:set-relative-cylinder-exists`):
its bottom and top are `β⁰` and `θ⁰`, which agree on `A`, and its middle cell over `w ∉ A` is
`μ⁰_w = y⁰_{m(w)}`. -/
noncomputable def cylSolDatum {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (hs : (cylCells O ηA).IsSol f₀ y₀) :
    CylDatum O W A Z where
  bot := homOfFaces (cylBotTot ηA f₀ y₀) (cylBotTot_faces O ηA f₀ y₀ hs)
  top := homOfFaces (cylTopTot ηA f₀ y₀) (cylTopTot_faces O ηA f₀ y₀ hs)
  agree n w hw :=
    Eq.trans (cylBotTot_of_mem ηA f₀ y₀ n w hw) (cylTopTot_of_mem ηA f₀ y₀ n w hw).symm
  mid n w hw := y₀ (SetCylCell.mid n w hw)
  compatible n w hw := And.intro
    (by
      -- The source of `π(χ(w), θ⁰(w))` is `χ(w)` (`lem:pair-or-first` (1)), and
      -- `lem:conjugate-transport` for the inclusion of `⟨w⟩` into `W` identifies `χ(w)` with the
      -- conjugate of `β⁰(w)` along `w` by `μ⁰`, formed in `W`.
      have h₁ := Eq.trans (congrArg Presheaf.PairOf.src (cylSol_mid_bdry O ηA f₀ y₀ hs n w hw))
        (pairOrFirst_src _ _ _)
      have h₂ := conjugate_transport (O := O) (A' := cylFacesSub A w) (A := A)
        (SubPresheaf.ofElement w).incl (fun _ _ => Iff.rfl) Z (cylFacesTop w)
        (cylBotTot ηA f₀ y₀ n w) (fun k _ v hv => y₀ (SetCylCell.mid k v hv))
      exact Eq.trans h₁ h₂)
    (by
      -- `χ(w)` and `θ⁰(w)` are parallel (Step 2 (ii)), so `π(χ(w), θ⁰(w))` is their pair.
      have hpar := cylMid_parallel O ηA f₀
        (fun h (_ : h.rank < (SetCylCell.mid n w hw).rank) => y₀ h) (fun h _ => hs h) n w
        (Nat.lt_succ_self _)
      exact congrArg Presheaf.PairOf.tgt
        (Eq.trans (cylSol_mid_bdry O ηA f₀ y₀ hs n w hw) (pairOrFirst_of_parallel Z.val _ _ hpar)))

/-- The bottom of `d⁰` at a cell `v` of `W` is `β⁰(v)`, by definition. -/
theorem cylSolDatum_bot_app {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (hs : (cylCells O ηA).IsSol f₀ y₀)
    (k : Nat) (v : W.obj k) : (cylSolDatum O ηA f₀ y₀ hs).bot.app k v = cylBotTot ηA f₀ y₀ k v :=
  rfl

/-- The top of `d⁰` at a cell `v` of `W` is `θ⁰(v)`, by definition. -/
theorem cylSolDatum_top_app {Z : Mod E} (f₀ : (modelCat E).Hom FA Z)
    (y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim) (hs : (cylCells O ηA).IsSol f₀ y₀)
    (k : Nat) (v : W.obj k) : (cylSolDatum O ηA f₀ y₀ hs).top.app k v = cylTopTot ηA f₀ y₀ k v :=
  rfl


/-! ### Step 5: universal solutions are relative cylinders -/


/-- The family of values of the cylinder generators read from a cylinder datum `d = (β, θ, μ)`:
`β(w)` at `b(w)`, `θ(w)` at `t(w)` and `μ_w` at `m(w)` (Step 5 of the proof of
`thm:set-relative-cylinder-exists`). These are the cells of `CylDatum.cellOf`, without their
dimensions. -/
def cylDatumVal {Y : Mod E} (d : CylDatum O W A Y) : (h : SetCylCell W A) → Y.val.Cell h.dim
  | SetCylCell.bot n w _ => d.bot.app n w
  | SetCylCell.top n w _ => d.top.app n w
  | SetCylCell.mid n w hw => d.mid n w hw

variable {ηA}

/-- Let `d = (β, θ, μ)` be a cylinder datum for `A ⊆ W` in `Y`, `f : F_A → Y` a morphism of models
with `f(η_A(v)) = β(v)` for every cell `v` of `A`, and `y` the values read from `d`
(`cylDatumVal`), restricted to the generators of rank less than `N`. Then `β_{f,y}(v) = β(v)` for
every cell `v` of `W` available below `N`. -/
theorem cylBotVal_datum {Y : Mod E} (d : CylDatum O W A Y) {f : (modelCat E).Hom FA Y}
    (hf : ∀ (k : Nat) (v : W.obj k) (h : A.mem k v), f.app _ (ηA.app k ⟨v, h⟩) = d.bot.app k v)
    {N : Nat} (k : Nat) (v : W.obj k) (hv : CylAvail W A N k v) :
    cylBotVal ηA f (fun h (_ : h.rank < N) => cylDatumVal O d h) k v hv = d.bot.app k v := by
  by_cases h : A.mem k v
  · exact Eq.trans (cylBotVal_of_mem ηA f _ k v h) (hf k v h)
  · exact cylBotVal_of_not_mem ηA f _ k v hv h

/-- With `d`, `f` and `y` as in `cylBotVal_datum`, `θ_{f,y}(v) = θ(v)` for every cell `v` of `W`
available below `N`. On `A` this uses that `β` and `θ` agree there. -/
theorem cylTopVal_datum {Y : Mod E} (d : CylDatum O W A Y) {f : (modelCat E).Hom FA Y}
    (hf : ∀ (k : Nat) (v : W.obj k) (h : A.mem k v), f.app _ (ηA.app k ⟨v, h⟩) = d.bot.app k v)
    {N : Nat} (k : Nat) (v : W.obj k) (hv : CylAvail W A N k v) :
    cylTopVal ηA f (fun h (_ : h.rank < N) => cylDatumVal O d h) k v hv = d.top.app k v := by
  by_cases h : A.mem k v
  · exact Eq.trans (cylTopVal_of_mem ηA f _ k v h) (Eq.trans (hf k v h) (d.agree k v h))
  · exact cylTopVal_of_not_mem ηA f _ k v hv h

/-- Let `d = (β, θ, μ)` be a cylinder datum for `A ⊆ W` in a model `Y`, and `f : F_A → Y` a
morphism of models with `f(η_A(v)) = β(v)` for every cell `v` of `A`. Then the family `y` with
`y_{b(w)} = β(w)`, `y_{t(w)} = θ(w)` and `y_{m(w)} = μ_w` is a solution of `S` at `f` (Step 5 of
the proof of `thm:set-relative-cylinder-exists`). -/
theorem isSol_cylDatumVal {Y : Mod E} (d : CylDatum O W A Y) {f : (modelCat E).Hom FA Y}
    (hf : ∀ (k : Nat) (v : W.obj k) (h : A.mem k v), f.app _ (ηA.app k ⟨v, h⟩) = d.bot.app k v) :
    (cylCells O ηA).IsSol f (cylDatumVal O d) := by
  intro g
  cases g with
  | bot n w hw =>
    -- At `b(w)` and `t(w)`: for a `0`-cell both sides are the boundary datum `()`; otherwise the
    -- boundary of a cell is `π` of its source and target (`lem:pair-or-first` (2)), and `β` and
    -- `θ` commute with faces.
    cases n with
    | zero => rfl
    | succ n =>
      exact bdryOf_eq_pairOrFirst Y.val (d.bot.app (n + 1) w)
        (Eq.trans (d.bot.naturality (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.sigma)
          w).symm (cylBotVal_datum O d hf n _ (cylFace_rank n w Globe.Face.sigma)).symm)
        (Eq.trans (d.bot.naturality (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.tau)
          w).symm (cylBotVal_datum O d hf n _ (cylFace_rank n w Globe.Face.tau)).symm)
  | top n w hw =>
    cases n with
    | zero => rfl
    | succ n =>
      exact bdryOf_eq_pairOrFirst Y.val (d.top.app (n + 1) w)
        (Eq.trans (d.top.naturality (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.sigma)
          w).symm (cylTopVal_datum O d hf n _ (cylFace_rank n w Globe.Face.sigma)).symm)
        (Eq.trans (d.top.naturality (Globe.face n (n + 1) (Nat.lt_succ_self n) Globe.Face.tau)
          w).symm (cylTopVal_datum O d hf n _ (cylFace_rank n w Globe.Face.tau)).symm)
  | mid n w hw =>
    -- At `m(w)`: the source condition on `μ_w`, with `β_{f,y}(w) = β(w)` and
    -- `lem:conjugate-transport` for the inclusion of `⟨w⟩` into `W`, gives `s(μ_w) = χ_{f,y}(w)`;
    -- the target condition gives `t(μ_w) = θ(w) = θ_{f,y}(w)`.
    have hN : 2 * depth W A n w < (SetCylCell.mid n w hw).rank := Nat.lt_succ_self _
    have hb := cylBotVal_datum O d hf n w (fun _ => hN)
    have h₁ := conjugate_transport (O := O) (A' := cylFacesSub A w) (A := A)
      (SubPresheaf.ofElement w).incl (fun _ _ => Iff.rfl) Y (cylFacesTop w)
      (cylBotVal ηA f (fun h (_ : h.rank < (SetCylCell.mid n w hw).rank) => cylDatumVal O d h) n w
        (fun _ => hN))
      (fun k _ v hv => d.mid k v hv)
    have h₂ := congrArg (fun x => conjugate O W A Y w x (fun k _ v hv => d.mid k v hv)) hb
    exact bdryOf_eq_pairOrFirst Y.val (d.mid n w hw)
      (Eq.trans (d.mid_src n w hw) (Eq.trans h₂.symm h₁.symm))
      (Eq.trans (d.mid_tgt n w hw) (cylTopVal_datum O d hf n w (fun _ => hN)).symm)

/-- **A universal solution is a relative cylinder** (Step 5 of the proof of
`thm:set-relative-cylinder-exists`). Let `F_A` be a model free on `A` through `η_A`, and
`(Z, f₀, y⁰)` a universal solution of `S`. Then `(Z, d⁰)`, where `d⁰` is the cylinder datum of the
solution `y⁰` (`cylSolDatum`), is a relative cylinder of `A ⊆ W` (`def:set-relative-cylinder`). -/
theorem isRelCylinder_of_isUniversal (hA : IsFreeOn A.toPresheaf FA ηA) {Z : Mod E}
    {f₀ : (modelCat E).Hom FA Z} {y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim}
    (hu : (cylCells O ηA).IsUniversal Z f₀ y₀) :
    IsRelCylinder O W A Z (cylSolDatum O ηA f₀ y₀ hu.1) := by
  -- Let `d = (β, θ, μ)` be a cylinder datum in `Y`. Freeness gives `f : F_A → Y` with
  -- `f(η_A(v)) = β(v)` on `A`; the values read from `d` are a solution at `f`, and the universal
  -- property gives `g : Z → Y` with `g ∘ f₀ = f` and `g(y⁰_c) = y_c`.
  intro Y d
  refine Exists.elim (hA Y (PresheafHom.comp d.bot A.incl)) (fun f hf => ?_)
  have hfη : ∀ (k : Nat) (v : W.obj k) (h : A.mem k v),
      f.app _ (ηA.app k ⟨v, h⟩) = d.bot.app k v :=
    fun k v h => PresheafHom.congr_app hf.1 k ⟨v, h⟩
  refine Exists.elim (hu.2 Y f (cylDatumVal O d) (isSol_cylDatumVal O d hfη)) (fun g hg => ?_)
  -- Such a morphism carries `d⁰` to `d`: on `A`, `g(β⁰(v)) = f(η_A(v)) = β(v) = θ(v)`; outside
  -- `A` the equations are `g(y⁰_c) = y_c`.
  have hbot : ∀ (g' : (modelCat E).Hom Z Y), (modelCat E).comp g' f₀ = f →
      (∀ h, g'.app _ (y₀ h) = cylDatumVal O d h) →
      PresheafHom.comp (PresheafHom.restrictAlong E.incl g') (cylSolDatum O ηA f₀ y₀ hu.1).bot
        = d.bot := by
    intro g' hg₁ hg₂
    refine PresheafHom.ext (fun k v => ?_)
    by_cases h : A.mem k v
    · exact Eq.trans (congrArg (g'.app _) (cylBotTot_of_mem ηA f₀ y₀ k v h))
        (Eq.trans (PresheafHom.congr_app hg₁ _ (ηA.app k ⟨v, h⟩)) (hfη k v h))
    · exact Eq.trans (congrArg (g'.app _) (cylBotTot_of_not_mem ηA f₀ y₀ k v h))
        (hg₂ (SetCylCell.bot k v h))
  have htop : ∀ (g' : (modelCat E).Hom Z Y), (modelCat E).comp g' f₀ = f →
      (∀ h, g'.app _ (y₀ h) = cylDatumVal O d h) →
      PresheafHom.comp (PresheafHom.restrictAlong E.incl g') (cylSolDatum O ηA f₀ y₀ hu.1).top
        = d.top := by
    intro g' hg₁ hg₂
    refine PresheafHom.ext (fun k v => ?_)
    by_cases h : A.mem k v
    · exact Eq.trans (congrArg (g'.app _) (cylTopTot_of_mem ηA f₀ y₀ k v h))
        (Eq.trans (PresheafHom.congr_app hg₁ _ (ηA.app k ⟨v, h⟩))
          (Eq.trans (hfη k v h) (d.agree k v h)))
    · exact Eq.trans (congrArg (g'.app _) (cylTopTot_of_not_mem ηA f₀ y₀ k v h))
        (hg₂ (SetCylCell.top k v h))
  refine ⟨g, ⟨hbot g hg.1.1 hg.1.2, htop g hg.1.1 hg.1.2,
    fun n w hw => hg.1.2 (SetCylCell.mid n w hw)⟩, ?_⟩
  -- Uniqueness: a morphism `g'` carrying `d⁰` to `d` has `g' ∘ f₀ = f` by the uniqueness clause
  -- of freeness, and `g'(y⁰_c) = y_c` for every generator `c`; so `g' = g`.
  intro g' hc
  refine hg.2 g' ⟨?_, ?_⟩
  · refine hf.2 _ (PresheafHom.ext (fun k v => ?_))
    exact Eq.trans (congrArg (g'.app _) (cylBotTot_of_mem ηA f₀ y₀ k v.val v.property).symm)
      (PresheafHom.congr_app hc.1 k v.val)
  · intro h
    cases h with
    | bot n w hw =>
      exact Eq.trans (congrArg (g'.app _) (cylBotTot_of_not_mem ηA f₀ y₀ n w hw).symm)
        (PresheafHom.congr_app hc.1 n w)
    | top n w hw =>
      exact Eq.trans (congrArg (g'.app _) (cylTopTot_of_not_mem ηA f₀ y₀ n w hw).symm)
        (PresheafHom.congr_app hc.2.1 n w)
    | mid n w hw => exact hc.2.2 n w hw

/-- Let `y⁰` be a solution of `S` at `f₀ : F_A → Z`, `d` a cylinder datum for `A ⊆ W` in a model
`Y`, and `g : Z → Y` a morphism of models that carries `d⁰` to `d`. Then
`d(c) = (|c|, g(y⁰_c))` for every cylinder generator `c`. In the proof of
`thm:set-relative-cylinder-exists` (b) this is the equation `e(d⁰(c)) = d(c)`. -/
theorem cellOf_eq_of_carries {Z Y : Mod E} {f₀ : (modelCat E).Hom FA Z}
    {y₀ : (h : SetCylCell W A) → Z.val.Cell h.dim} (hs : (cylCells O ηA).IsSol f₀ y₀)
    {d : CylDatum O W A Y} {g : (modelCat E).Hom Z Y}
    (hc : (cylSolDatum O ηA f₀ y₀ hs).Carries d g) (c : SetCylCell W A) :
    d.cellOf c = ⟨c.dim, g.app _ (y₀ c)⟩ := by
  cases c with
  | bot n w hw =>
    exact congrArg (fun x => (⟨n, x⟩ : Σ k : Nat, Y.val.Cell k))
      (Eq.trans (PresheafHom.congr_app hc.1 n w).symm
        (congrArg (g.app _) (cylBotTot_of_not_mem ηA f₀ y₀ n w hw)))
  | top n w hw =>
    exact congrArg (fun x => (⟨n, x⟩ : Σ k : Nat, Y.val.Cell k))
      (Eq.trans (PresheafHom.congr_app hc.2.1 n w).symm
        (congrArg (g.app _) (cylTopTot_of_not_mem ηA f₀ y₀ n w hw)))
  | mid n w hw =>
    exact congrArg (fun x => (⟨n + 1, x⟩ : Σ k : Nat, Y.val.Cell k)) (hc.2.2 n w hw).symm

end HomotopyHypothesis.Model
