import HomotopyHypothesis.Cellular.Identity
import HomotopyHypothesis.ComplexRestriction.Cellular
import HomotopyHypothesis.Models.CompletionComplex

/-!
# The normal form of the morphisms of a cellular extension over a completion

This file formalizes def:normal-form-map and thm:cellular-morphisms of the section "Morphisms of a
cellular extension over a completion" (`sec:normal-form-morphisms`,
chapter/normalforms/morphisms.tex) of the blueprint chapter "Normal forms".

Let `Θ` be a globular completion and `F : Θ → D` a relative cellular morphism with a presentation
`P`, whose generators `g` have arities `a_g` in `Θ`, numbers `d_g` and fillers
`φ_g : ι(D_{d_g + 1}) → F(a_g)` (def:presentation-generators). For an object `Y` of `Θ`, every cell
`ι(D_k) → F(Y)` of `D` is exactly one of: `F(y)` for a unique `k`-cell `y` of `Y` in `Θ`; or
`w ∘ φ_g` for a unique generator `g` with `d_g + 1 = k` and a unique morphism `w : F(a_g) → F(Y)` of
`D` (`IsCompletion.normalFormMap_bijective`, thm:cellular-morphisms). "Exactly one of, with unique
data" is the bijectivity of the normal-form map `nf_{P,Y}` (`normalFormMap P Y`,
def:normal-form-map) from the disjoint union of the two kinds of data to the cells of `F(Y)` of all
dimensions. The rank for the normal form of morphisms, a natural number on each of these cells
(thm:cellular-morphisms-rank), is in NormalForm/MorphismRank.lean; the headline forms are in
NormalForm/Main.lean.

The proof reads the cells of `F(Y)` as the cells of the restricted representable
`F^* y(F(Y))`. The comparison `κ^F_Y : y(Y) → F^* y(F(Y))`, `f ↦ F(f)`, is a relative cell
complex of models of `Θ` that attaches exactly the cells `w ∘ φ_g`, one for every generator
`g` and every morphism `w : F(a_g) → F(Y)` (cor:representable-complex, for the cellular
extension `Θ`, thm:completion-cellular). Over the completion `Θ`, every cell of the top of a
relative cell complex is exactly one base cell or one attached cell
(thm:completion-complex-cells); here the base cells are the images `F(y)` of the cells `y` of
`Y` and the attached cells are the cells `w ∘ φ_g`. A `k`-cell of `F^* y(d)` is a morphism
`F(ι(D_k)) → d` of `D`, read as a `k`-cell of `d` by `globeRead`, the reverse identification of
def:cell-to-restrict for the representable `y(d)`, which is the identity on paper
(rem:normal-form-names).

The statement concerns morphisms of globular extensions only, so its declarations are in the
namespace `HomotopyHypothesis.Globular`.

## Background

Recall from Cellular/Generators.lean the generator system `P.genSystem` of a presentation
`P` of a relative cellular morphism `F : C → D` (def:presentation-generators): its generators
are the generators `g` of the tower of `P` (`P.tower.Gen`, def:tower-generator), each with
its arity in the source `a_g = P.genArity g`, an object of `C`, the number
`d_g = P.genSystem.pairDim g`, the dimension of the parallel pair that `g` fills, and the
filler `φ_g = P.genSystem.fill g`, a `(d_g + 1)`-cell of `D` at `F(a_g)`. Recall from
Globular/Cell.lean that a `k`-cell of an object `x` of a globular extension `E`
(`E.Cell k x`, def:cell) is a morphism `ι(D_k) → x` from the `k`-globe, and that the image
`F(y)` of a `k`-cell `y` under a morphism `F` of globular extensions (`F.cell y`,
def:image-cell) is `F` applied to `y`, read at the `k`-globe of the target along
`F(ι(D_k)) = ι(D_k)` (`F.obj_incl k`). Recall from ComplexRestriction/RestrictComplexes.lean
the index set `E_Γ(Z)` of a model `Z` of `D` for the generator system `Γ = Γ_P`
(`freeIdx P.genSystem Z`, def:free-index): the pairs `(g, w)` of a generator `g` and an element
`w ∈ Z(F(a_g))`. For the representable model `y(F(Y))` (`yonedaModel D (F.obj Y)`,
def:representable-model), an element at `F(a_g)` is a morphism `F(a_g) → F(Y)` of `D`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {C D : GlobularExtension}

/-- The reading `r` of the cells of a restricted representable, in the proof of blueprint
thm:cellular-morphisms. For a morphism `F : C → D` of globular extensions and an object `d` of
`D`, a morphism `F(ι(D_k)) → d` of `D`, which is a `k`-cell of the restricted representable
`F^* y(d)`, is read as a `k`-cell of `d` by composing it with the transport morphism
`ι'(D_k) → F(ι(D_k))` of the equation `ι'(D_k) = F(ι(D_k))`, where `ι'` is the functor of `D`
from the globes. This is the reverse identification of def:cell-to-restrict for the
representable `y(d)` (`Presheaf.cellOfRestrict`, which agrees with it by definition); on paper it
is the identity (rem:normal-form-names, rem:cell-to-restrict-encoding). It has no blueprint node
of its own. -/
def globeRead (F : GlobularFunctor C D) (d : D.cat.Obj) :
    (Σ k : Nat, D.cat.Hom (F.obj (C.incl.obj k)) d) → Σ k : Nat, D.Cell k d :=
  fun s => ⟨s.1, D.cat.comp s.2 (eqToHom (F.obj_incl s.1).symm)⟩

/-- The reading `r = globeRead F d` of the morphisms `F(ι(D_k)) → d` as `k`-cells of `d` is
injective and surjective: composition with a transport morphism is injective, and composition
with the transport morphism of the reverse equation undoes it. In the blueprint proof of
thm:cellular-morphisms this is lem:cell-to-restrict-inv; it has no blueprint node of its own. -/
theorem globeRead_bijective (F : GlobularFunctor C D) (d : D.cat.Obj) :
    Function.Injective (globeRead F d) ∧ Function.Surjective (globeRead F d) := by
  refine ⟨fun s s' h => ?_, fun t => ⟨⟨t.1, D.cat.comp t.2 (eqToHom (F.obj_incl t.1))⟩, ?_⟩⟩
  · match s, s', h with
    | ⟨k, f⟩, ⟨k', f'⟩, h' =>
      have h₁ := Sigma.mk.inj h'
      have hk : k = k' := h₁.left
      subst hk
      have hf : f = f' := comp_eqToHom_inj _ f f' (eq_of_heq h₁.right)
      subst hf
      rfl
  · refine congrArg (Sigma.mk t.1) ?_
    show D.cat.comp (D.cat.comp t.2 (eqToHom (F.obj_incl t.1))) (eqToHom (F.obj_incl t.1).symm)
      = t.2
    refine Eq.trans (D.cat.assoc _ _ _) ?_
    exact Eq.trans (congrArg (fun f => D.cat.comp t.2 f) (eqToHom_comp_symm _)) (D.cat.comp_id _)

/-- The normal-form map of morphisms (blueprint def:normal-form-map). For a morphism
`F : Θ → D` of globular extensions with a presentation `P` as a relative cellular morphism, whose
generators `g` have arities `a_g` in `Θ`, numbers `d_g` and cells `φ_g`
(def:presentation-generators), and an object `Y` of `Θ`, the map
`nf_{P,Y} : Cell_Θ(Y) ⊔ E_{Γ_P}(y(F(Y))) → Cell_D(F(Y))` to the cells of `D` at `F(Y)` of all
dimensions. Its second summand is the index set of the representable model `y(F(Y))`
(def:free-index, def:representable-model), whose elements are the pairs `(g, w)` of a generator
`g` and a morphism `w : F(a_g) → F(Y)` of `D`. A `k`-cell `y` of `Θ` at `Y` goes to its image
`F(y)`, and a pair `(g, w)` to the `(d_g + 1)`-cell `w ∘ φ_g`. -/
noncomputable def normalFormMap {Θ : GlobularExtension} {F : GlobularFunctor Θ D}
    (P : RelCellular F) (Y : Θ.cat.Obj) :
    Sum (Σ k : Nat, Θ.Cell k Y) (freeIdx P.genSystem (yonedaModel D (F.obj Y))) →
      Σ k : Nat, D.Cell k (F.obj Y)
  | Sum.inl ⟨k, y⟩ => ⟨k, F.cell y⟩
  | Sum.inr ⟨g, w⟩ => ⟨P.genSystem.pairDim g + 1, D.cat.comp w (P.genSystem.fill g)⟩

/-- The morphisms of a cellular extension over a completion (blueprint thm:cellular-morphisms).
Let `Θ` be a globular completion (def:completion), `F : Θ → D` a relative cellular morphism
with a presentation `P` (def:rel-cellular), whose generators `g` have arities `a_g` in `Θ`,
numbers `d_g` and fillers `φ_g : ι(D_{d_g + 1}) → F(a_g)` (def:presentation-generators), and
`Y` an object of `Θ`. Then every cell `ι(D_k) → F(Y)` of `D` is exactly one of: `F(y)` for a
unique `k`-cell `y` of `Y`; or `w ∘ φ_g` for a unique generator `g` with `d_g + 1 = k` and a
unique morphism `w : F(a_g) → F(Y)` of `D`. That is, the map `normalFormMap P Y`
(def:normal-form-map) is injective and surjective.

Proof: the comparison `κ^F_Y : y(Y) → F^* y(F(Y))` has a presentation `Q` attaching exactly
the cells `w ∘ φ_g`, through a bijection `e` from the index set of `Q` onto the pairs `(g, w)`
(cor:representable-complex, `Θ` being cellular by thm:completion-cellular). Over the completion
`Θ`, the map `ba_Q` sending a cell of `y(Y)` to its image under `κ^F_Y` and an index of `Q` to
its attached cell is injective and surjective (thm:completion-complex-cells). With `α` the
identity on the cells and `e` on the indices, `nf_{P,Y} ∘ α = r ∘ ba_Q`, where `r` is the
reading `globeRead` of the cells of `F^* y(F(Y))` as cells of `F(Y)`, a bijection; since `α` is
onto, the bijectivity of `ba_Q` and of `r` gives that of `nf_{P,Y}`. Only the surjectivity of
`e` is used. -/
theorem IsCompletion.normalFormMap_bijective {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {F : GlobularFunctor Θ D} (P : RelCellular F) (Y : Θ.cat.Obj) :
    Function.Injective (normalFormMap P Y) ∧ Function.Surjective (normalFormMap P Y) := by
  -- The presentation `Q` of `κ^F_Y` with its bijection `e` onto the pairs `(g, w)`, and the
  -- bijections `ba_Q` and `r` that are combined.
  obtain ⟨Q, e, _, he_surj, he⟩ := IsCellular.yonedaToRestrict_relCellComplex hΘ.isCellular P Y
  have hBi := Q.baseOrAttached_injective hΘ
  have hBs := Q.baseOrAttached_surjective hΘ
  have hT := globeRead_bijective F (F.obj Y)
  -- The map `α` (here `σ`): a cell of `y(Y)` is a cell of `Θ` at `Y`; an index of `Q` goes to
  -- the pair `(g, w)` given by `e`.
  let σ : Sum (Σ k : Nat, (yonedaModel Θ Y).val.Cell k) Q.Idx →
      Sum (Σ k : Nat, Θ.Cell k Y) (freeIdx P.genSystem (yonedaModel D (F.obj Y))) :=
    fun s => match s with
    | Sum.inl x => Sum.inl x
    | Sum.inr a => Sum.inr (e a)
  have hσ : Function.Surjective σ := by
    intro t
    match t with
    | Sum.inl x => exact ⟨Sum.inl x, rfl⟩
    | Sum.inr s => exact Exists.elim (he_surj s) (fun a ha => ⟨Sum.inr a, congrArg Sum.inr ha⟩)
  -- The factorization `nf_{P,Y} ∘ α = r ∘ ba_Q`.
  have hfac : ∀ s, normalFormMap P Y (σ s) = globeRead F (F.obj Y) (Q.baseOrAttached s) := by
    intro s
    match s with
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr a =>
      show normalFormMap P Y (Sum.inr (e a)) = globeRead F (F.obj Y) (Q.cellOf a)
      refine Eq.trans ?_ (congrArg (globeRead F (F.obj Y)) (he a).left)
      generalize e a = t
      match t with
      | ⟨g, w⟩ =>
        refine congrArg (Sigma.mk _) ?_
        show D.cat.comp w (P.genSystem.fill g) = D.cat.comp (D.cat.comp (D.cat.comp w
          (P.genSystem.fill g)) (eqToHom (F.obj_incl _))) (eqToHom (F.obj_incl _).symm)
        refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
        exact Eq.trans (D.cat.comp_id _).symm
          (congrArg (fun f => D.cat.comp _ f) (eqToHom_comp_symm _).symm)
  -- Injectivity and surjectivity, from those of `ba_Q` and `r`, since `α` is onto.
  refine ⟨fun x x' h => ?_, fun t => ?_⟩
  · refine Exists.elim (hσ x) (fun s hs => Exists.elim (hσ x') (fun s' hs' => ?_))
    subst hs
    subst hs'
    refine congrArg σ (hBi (hT.left ?_))
    exact Eq.trans (hfac s).symm (Eq.trans h (hfac s'))
  · refine Exists.elim (hT.right t) (fun u hu => Exists.elim (hBs u) (fun s hs => ⟨σ s, ?_⟩))
    exact Eq.trans (hfac s) (Eq.trans (congrArg _ hs) hu)

end HomotopyHypothesis.Globular
