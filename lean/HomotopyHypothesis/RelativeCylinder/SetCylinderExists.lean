import HomotopyHypothesis.RelativeCylinder.SetCylinderSolutions
import HomotopyHypothesis.FreeModels.RankedCells
import HomotopyHypothesis.FreeModels.Free
import HomotopyHypothesis.Models.Complex

/-!
# Existence of relative cylinders of a sub-presheaf

Let `E` be a globular extension with composition operations `O`, `W` a globular set and `A` a
sub-presheaf of `W`. This file proves the theorem that relative cylinders of `A ⊆ W` exist and are
relative cell complexes over a model free on `A` (blueprint `thm:set-relative-cylinder-exists`, in
the section "Relative cylinders of sub-presheaves", `sec:relcylinders-setcylinders`). Part (a)
is `exists_relCylinder`, part (b) is `IsRelCylinder.exists_presentation`; these are the two
declarations of the file.

Part (b) says the following. Let `(Z, d)` be a relative cylinder of `A ⊆ W` with
`d = (β, θ, μ)`, let `F_A` be a model free on `A` through `η_A`, and let `j : F_A → Z` be a
morphism of models with `j(η_A(v)) = β(v)` for every cell `v` of `A`. Then `j` has a presentation
as a relative cell complex that attaches each of the cells `β(w)`, `θ(w)` and `μ_w`, for `w` a cell
of `W` outside `A`, exactly once, and no other cell. The cells `β(w)` and `θ(w)` are attached at
step `2 dp_A(w)` and the cell `μ_w` at step `2 dp_A(w) + 1`, where `dp_A(w)` is the depth of `w`
relative to `A`. The order of attachment is discussed in the blueprint remark
`rem:set-cylinder-construction`, which has no Lean declaration.

The two proofs assemble Steps 1 to 5 of the blueprint proof, which are proved in the earlier files
of the section. The cylinder generators form a system of ranked generators `cylCells` over a model
`F_A` with a morphism of globular sets `η_A : A → ι^*F_A` (Step 1, `SetCylinderCells.lean`). This
system is natural, `cylCells_isNatural` (Steps 2 and 3, `SetCylinderFaces.lean` and
`SetCylinderNatural.lean`). A solution of it gives a cylinder datum `cylSolDatum` (Step 4), and when
`F_A` is free on `A` through `η_A`, a universal solution with this datum is a relative cylinder,
`isRelCylinder_of_isUniversal` (Step 5); both are in `SetCylinderSolutions.lean`. The proofs below
follow the blueprint's proofs of (a) and (b).

## Background

A *cylinder datum* `d = (β, θ, μ)` for `A ⊆ W` in a model `Y` (`CylDatum O W A Y`, in
`RelativeCylinder/SetCylinder.lean`, blueprint `def:set-cylinder-datum`) consists of a bottom `β`
(`d.bot`) and a top `θ`, two morphisms of globular sets `W → ι^*Y` that agree on `A`, and of a
middle cell `μ_w` over every cell `w` of `W` outside `A`, running from the conjugate of `β(w)` along
`w` by `μ` to `θ(w)`. A *relative cylinder* of `A ⊆ W` (`IsRelCylinder O W A Z d`, same file,
`def:set-relative-cylinder`) is a model `Z` with a cylinder datum `d` in `Z` such that for every
model `Y` and every cylinder datum `d'` in `Y` exactly one morphism of models `Z → Y` carries `d` to
`d'`. The *cell of `d` at a cylinder generator* `c` (`d.cellOf c`, same file,
`def:set-cylinder-generators`) is `(n, β(w))`, `(n, θ(w))` or `(n + 1, μ_w)` for the generators
`b(w)`, `t(w)` and `m(w)` over an `n`-cell `w` outside `A`, and the rank `c.rank` of these
generators is `2 dp_A(w)`, `2 dp_A(w)` and `2 dp_A(w) + 1`.

The sub-presheaf `A` regarded as a globular set is `A.toPresheaf` (`def:sub-presheaf-presheaf`), and
`A.incl : A → W` is its inclusion. For a morphism of models `j`, the term
`PresheafHom.restrictAlong E.incl j` is the morphism of underlying globular sets `ι^*j`, which sends
a cell `x` to `j(x)`. A model `F` is *free on* a globular set `V` through a morphism of globular sets
`η : V → ι^*F` (`IsFreeOn V F η`, in `FreeModels/FreeDefs.lean`, `def:free-on`) if for every model
`Y` and every morphism of globular sets `φ : V → ι^*Y` there is exactly one morphism of models
`g : F → Y` with `ι^*g ∘ η = φ`.

A *presentation of a morphism of models `i : X → X'` as a relative cell complex*
(`RelCellComplex i`, in `Models/Complex.lean`, `def:rel-cell-complex`) is a chain of models
starting at `X`, each step of which attaches a set of cells, together with a colimit cocone with
vertex `X'` whose leg out of `X` is `i`. Such a presentation *attaches exactly the cells* `σ_s`,
`s ∈ S`, *with the stage clauses* `R_s` (`AttachesExactly`, same file, `def:attaches-exactly`) if
there is a bijection `e` onto `S` from the set of indices `(k, a)` of the presentation, `k` a step
and `a` an index of a cell attached at step `k`, such that for every index `(k, a)` the cell
attached for `(k, a)` is `σ_{e(k,a)}` and `R_{e(k,a)}(k)` holds.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} (O : CompositionOps E)
variable (W : Presheaf Globe.category) (A : SubPresheaf W)

/-- **Relative cylinders exist** (blueprint `thm:set-relative-cylinder-exists` (a)). Let `E` be a
globular extension with composition operations `O`, `W` a globular set and `A` a sub-presheaf of
`W`. Then there are a model `Z` of `E` and a cylinder datum `d` for `A ⊆ W` in `Z` such that
`(Z, d)` is a relative cylinder of `A ⊆ W`. -/
theorem exists_relCylinder : ∃ (Z : Mod E) (d : CylDatum O W A Z), IsRelCylinder O W A Z d :=
  -- Take a model `F_A` free on `A` (`thm:free-on-exists`) and a universal solution `(Z, f₀, y⁰)`
  -- of the natural system of cylinder generators over it (`thm:ranked-cells-universal`). By Step 5
  -- of the blueprint proof, the datum of this solution makes `Z` a relative cylinder.
  Exists.elim (exists_isFreeOn E A.toPresheaf) (fun _ hFA => Exists.elim hFA (fun ηA hA =>
    Exists.elim ((cylCells O ηA).exists_universal (cylCells_isNatural O ηA)) (fun Z hZ =>
      Exists.elim hZ (fun f₀ hf₀ => Exists.elim hf₀ (fun y₀ hu =>
        ⟨Z, cylSolDatum O ηA f₀ y₀ hu.1, isRelCylinder_of_isUniversal O hA hu⟩)))))

variable {O W A}

/-- **Presentation of a relative cylinder by depth** (blueprint `thm:set-relative-cylinder-exists`
(b)). Let `E` be a globular extension with composition operations `O`, `W` a globular set, `A` a
sub-presheaf of `W`, and `(Z, d)` a relative cylinder of `A ⊆ W` with `d = (β, θ, μ)`. Let `F_A` be
a model of `E` that is free on `A`, regarded as a globular set, through a morphism of globular sets
`η_A : A → ι^*F_A`, and let `j : F_A → Z` be a morphism of models with `j(η_A(v)) = β(v)` for every
cell `v` of `A`. Then `j` has a presentation `P` as a relative cell complex that attaches exactly the
cells `d(c)`, for `c` a cylinder generator of `A ⊆ W`, with the stage clauses `R_c`, where `R_c(k)`
holds if and only if `k` is the rank of `c`.

The hypothesis `hj` states the condition on `j` as an equation of morphisms of globular sets
`A → ι^*Z`, namely `ι^*j ∘ η_A = β ∘ ι_A` with `ι_A : A → W` the inclusion. -/
theorem IsRelCylinder.exists_presentation {Z : Mod E} {d : CylDatum O W A Z}
    (h : IsRelCylinder O W A Z d) {FA : Mod E} {ηA : PresheafHom A.toPresheaf (globCells FA.val)}
    (hA : IsFreeOn A.toPresheaf FA ηA) (j : (modelCat E).Hom FA Z)
    (hj : PresheafHom.comp (PresheafHom.restrictAlong E.incl j) ηA
      = PresheafHom.comp d.bot A.incl) :
    ∃ P : RelCellComplex j, P.AttachesExactly d.cellOf (fun c k => c.rank = k) := by
  -- Take a universal solution `(Z₀, f₀, y⁰)` of the system of cylinder generators over the given
  -- `F_A` (`thm:ranked-cells-universal`, with the naturality of Step 3).
  refine Exists.elim ((cylCells O ηA).exists_universal (cylCells_isNatural O ηA))
    (fun Z₀ hZ₀ => ?_)
  refine Exists.elim hZ₀ (fun f₀ hf₀ => Exists.elim hf₀ (fun y₀ hu => ?_))
  -- By Step 5 the datum `d⁰` of this solution makes `Z₀` a relative cylinder, so there is an
  -- isomorphism `e : Z₀ ≅ Z` carrying `d⁰` to `d` (`lem:set-relative-cylinder-unique`).
  refine Exists.elim (IsRelCylinder.exists_iso (isRelCylinder_of_isUniversal O hA hu) h)
    (fun e he => ?_)
  -- Take a presentation `P₀` of `f₀` that attaches exactly the cells `(|c|, y⁰_c)`, each at the
  -- step equal to the rank of `c` (`thm:ranked-cells-presentation`).
  refine Exists.elim (RankedCells.IsUniversal.exists_presentation (cylCells_isNatural O ηA) hu)
    (fun P₀ hP₀ => ?_)
  -- The morphisms `e ∘ f₀` and `j` are equal, since both are the unique morphism `g : F_A → Z`
  -- with `ι^*g ∘ η_A = β ∘ ι_A` given by the freeness of `F_A` (`def:free-on`), as in the
  -- blueprint proof.
  have hej : (modelCat E).comp e.hom f₀ = j := by
    refine Exists.elim (hA Z (PresheafHom.comp d.bot A.incl)) (fun g hg => ?_)
    have h₁ : (modelCat E).comp e.hom f₀ = g := hg.2 _ (PresheafHom.ext (fun k v =>
      Eq.trans (congrArg (e.hom.app _) (cylBotTot_of_mem ηA f₀ y₀ k v.val v.property).symm)
        (PresheafHom.congr_app he.1 k v.val)))
    exact Eq.trans h₁ (hg.2 j hj).symm
  -- Pushed along `e`, the presentation `P₀` attaches exactly the cells `e(d⁰(c)) = d(c)`
  -- (`lem:attaches-exactly-transport` (2)); it is a presentation of `e ∘ f₀ = j`.
  have hP : (P₀.pushIso e).AttachesExactly d.cellOf (fun c k => c.rank = k) :=
    hP₀.pushIso e (fun c => cellOf_eq_of_carries O hu.1 he c) (fun _ _ hk => hk)
  exact ⟨(P₀.pushIso e).ofEq hej, RelCellComplex.AttachesExactly.ofEq hej hP⟩

end HomotopyHypothesis.Model
