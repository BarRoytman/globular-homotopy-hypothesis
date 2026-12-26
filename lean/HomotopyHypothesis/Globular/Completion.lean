import HomotopyHypothesis.Globular.TwoCell
import HomotopyHypothesis.Globular.Comparison

/-!
# Globular completions

This file formalizes most of the blueprint section "Globular completions" (`sec:completions`):
globular completions (blueprint `def:completion`), the two-cell between any two morphisms out of
`Θ₀` (blueprint `def:theta-zero-compare` to `def:theta-zero-two-cell`), tabularity from the first
two conditions of a completion (blueprint `lem:completion-tabular-two`), and equivalences of
globular extensions (blueprint `def:globular-equiv`). It also contains blueprint `lem:cell-postcomp`
of the section "Cells, parallel pairs and fillers". The theorems `thm:theta-zero-completion`,
`thm:completion-tabular` and `thm:completions-equivalent` are proved here as
`thetaZero_isCompletion`, `IsCompletion.isTabular` and `IsCompletion.nonempty_equiv`, and restated
under the names their blueprint nodes cite in `Globular/Main.lean`. The subsection on the cells of a
completion is formalized in `Globular/CompletionCells.lean`.

A globular completion is a bi-initial globular extension: every globular extension receives a
morphism from it, any two such morphisms are joined by a two-cell, and that two-cell is unique
(blueprint `rem:completion-bi-initial`). The two-cell between two morphisms `F, G : Θ₀ → E` has as
its components the transition morphisms `γ^{F,G}_T` (`thetaZeroCompare`), the mediating morphisms
between the images under `F` and under `G` of the tautological colimit of `T`. Every completion is
tabular, by comparing it with `Θ₀` both ways; the argument uses only the first two conditions of a
completion, and it is stated with these two as hypotheses (`isTabular_of_exists_hom_twoCell`), the
form that blueprint `prop:completion-initial` (in `Globular/ClassIso.lean`) needs. Any two
completions are equivalent, with unit and counit the two-cells that the second condition provides.
The proofs are those of the blueprint.

## Background

Recall from `Globular/TwoCell.lean` that a two-cell `α : F ⇒ G` between morphisms `F, G : E → E'` of
globular extensions (`TwoCell F G`, blueprint `def:two-cell`) is a natural isomorphism `α.iso`
between the underlying functors whose components carry the image `F(h)` of every cell `h` of `E` to
`G(h)` (field `cell`), and that two two-cells out of a tabular extension are equal
(`TwoCell.eq_of_isTabular`, blueprint `lem:two-cell-unique`). Recall from `Globular/ThetaZero.lean`
that `Θ₀` (`thetaZero`) is tabular (`isTabular_thetaZero`, blueprint `lem:theta-zero-tabular`), that
every cell of `Θ₀` at a table `T` is `t_{T,X} ∘ ι(y)` for a leg `t_{T,X}` of the tautological cocone
`tautCocone T` and a morphism `y` of the globes (`thetaZero_cell_eq`, blueprint
`lem:theta-zero-cell`), and that the tautological cocone is a colimit (`tautCocone_isColimit`). The
image `F_* c` of a cocone (`F.mapCocone c`, blueprint `def:image-cocone`) is that of
`Globular/Cell.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- A globular completion (blueprint `def:completion`): a globular extension `Θ` such that (1) every
globular extension `E` receives a morphism `Θ → E` (`exists_hom`); (2) any two morphisms
`F, G : Θ → E` are joined by a two-cell `F ⇒ G` (`exists_twoCell`); (3) any two two-cells
`α, β : F ⇒ G` are equal (`twoCell_unique`). -/
structure IsCompletion (Θ : GlobularExtension) : Prop where
  exists_hom : ∀ E : GlobularExtension, Nonempty (GlobularFunctor Θ E)
  exists_twoCell : ∀ {E : GlobularExtension} (F G : GlobularFunctor Θ E), Nonempty (TwoCell F G)
  twoCell_unique : ∀ {E : GlobularExtension} {F G : GlobularFunctor Θ E} (α β : TwoCell F G),
    α = β

/-- Images of composite cells (blueprint `lem:cell-postcomp`): for a morphism `F : E → E'` of
globular extensions, a morphism `u : Z → Z'` of `E` and an `n`-cell `y` of `E` at `Z`,
`F(u ∘ y) = F(u) ∘ F(y)`. -/
theorem GlobularFunctor.cell_postcomp {E E' : GlobularExtension} (F : GlobularFunctor E E')
    {n : Nat} {Z Z' : E.cat.Obj} (u : E.cat.Hom Z Z') (y : E.Cell n Z) :
    F.cell (E.cat.comp u y) = E'.cat.comp (F.functor.map u) (F.cell y) :=
  Eq.trans (congrArg (fun t => E'.cat.comp t (eqToHom (F.obj_incl n).symm))
    (F.functor.map_comp u y)) (E'.cat.assoc _ _ _)

section ThetaZeroTwoCell

variable {E : GlobularExtension} (F G : GlobularFunctor thetaZero E)

/-- The transition morphism `γ^{F,G}_T : F(T) → G(T)` from `F` to `G` at a table `T` (blueprint
`def:theta-zero-compare`), for morphisms `F, G : Θ₀ → E` of globular extensions: the mediating
morphism out of the image `F_* t_T` of the tautological cocone, a colimit by blueprint
`lem:image-cocone`, into the image `G_* t_T`. -/
noncomputable def thetaZeroCompare (T : Table) : E.cat.Hom (F.obj T) (G.obj T) :=
  (F.mapCocone_isColimit (tautCocone_isColimit T)).desc (G.mapCocone (tautCocone T))

/-- For morphisms `F, G : Θ₀ → E` of globular extensions, a table `T` and a vertex `X` of `T`,
`γ^{F,G}_T ∘ F(t_{T,X}) = G(t_{T,X})`, the images being image cells. This is the defining property
of `γ^{F,G}_T` (blueprint `def:theta-zero-compare`; no node of its own). -/
theorem thetaZeroCompare_leg (T : Table) (X : Zigzag.Vert T.width) :
    E.cat.comp (thetaZeroCompare F G T) (F.cell ((tautCocone T).leg X))
      = G.cell ((tautCocone T).leg X) :=
  (F.mapCocone_isColimit (tautCocone_isColimit T)).desc_leg (G.mapCocone (tautCocone T)) X

/-- The transition morphism carries images of cells to images of cells (blueprint
`lem:theta-zero-compare-cell`): for morphisms `F, G : Θ₀ → E` of globular extensions, a table `T`
and an `n`-cell `h` of `Θ₀` at `T`, `γ^{F,G}_T ∘ F(h) = G(h)`. -/
theorem thetaZeroCompare_cell (T : Table) {n : Nat} (h : thetaZero.Cell n T) :
    E.cat.comp (thetaZeroCompare F G T) (F.cell h) = G.cell h := by
  refine Exists.elim (thetaZero_cell_eq T h) (fun X hX => Exists.elim hX (fun y hy => ?_))
  subst hy
  refine Eq.trans (congrArg (fun t => E.cat.comp (thetaZeroCompare F G T) t)
    (F.cell_comp_incl ((tautCocone T).leg X) y)) ?_
  refine Eq.trans (E.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp t (E.incl.map y))
    (thetaZeroCompare_leg F G T X)) ?_
  exact (G.cell_comp_incl ((tautCocone T).leg X) y).symm

/-- The transition morphisms in the two directions are inverse (blueprint
`lem:theta-zero-compare-inv`): for morphisms `F, G : Θ₀ → E` of globular extensions and a table `T`,
`γ^{G,F}_T ∘ γ^{F,G}_T = id_{F(T)}`. -/
theorem thetaZeroCompare_inv (T : Table) :
    E.cat.comp (thetaZeroCompare G F T) (thetaZeroCompare F G T) = E.cat.id (F.obj T) := by
  refine (F.mapCocone_isColimit (tautCocone_isColimit T)).hom_ext _ _ (fun X => ?_)
  refine Eq.trans (E.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp (thetaZeroCompare G F T) t)
    (thetaZeroCompare_leg F G T X)) ?_
  refine Eq.trans (thetaZeroCompare_leg G F T X) ?_
  exact (E.cat.id_comp _).symm

/-- The transition morphisms are natural (blueprint `lem:theta-zero-compare-natural`): for morphisms
`F, G : Θ₀ → E` of globular extensions and a morphism `φ : S → T` of `Θ₀`,
`γ^{F,G}_T ∘ F(φ) = G(φ) ∘ γ^{F,G}_S`. -/
theorem thetaZeroCompare_naturality {S T : Table} (φ : thetaZero.cat.Hom S T) :
    E.cat.comp (thetaZeroCompare F G T) (F.functor.map φ)
      = E.cat.comp (G.functor.map φ) (thetaZeroCompare F G S) := by
  refine (F.mapCocone_isColimit (tautCocone_isColimit S)).hom_ext _ _ (fun X => ?_)
  show E.cat.comp (E.cat.comp (thetaZeroCompare F G T) (F.functor.map φ))
      (F.cell ((tautCocone S).leg X))
    = E.cat.comp (E.cat.comp (G.functor.map φ) (thetaZeroCompare F G S))
      (F.cell ((tautCocone S).leg X))
  refine Eq.trans (E.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => E.cat.comp (thetaZeroCompare F G T) t)
    (F.cell_postcomp φ ((tautCocone S).leg X))).symm ?_
  refine Eq.trans (thetaZeroCompare_cell F G T _) ?_
  refine Eq.trans (G.cell_postcomp φ ((tautCocone S).leg X)) ?_
  refine Eq.trans ?_ (E.cat.assoc _ _ _).symm
  exact congrArg (fun t => E.cat.comp (G.functor.map φ) t) (thetaZeroCompare_leg F G S X).symm

/-- The two-cell `γ^{F,G} : F ⇒ G` between two morphisms `F, G : Θ₀ → E` of globular extensions
(blueprint `def:theta-zero-two-cell`): its component at a table `T` is `γ^{F,G}_T`, with inverse
`γ^{G,F}_T`. -/
noncomputable def thetaZeroTwoCell : TwoCell F G where
  iso :=
    { app := fun T =>
        { hom := thetaZeroCompare F G T
          inv := thetaZeroCompare G F T
          inv_hom := thetaZeroCompare_inv F G T
          hom_inv := thetaZeroCompare_inv G F T }
      naturality := fun φ => thetaZeroCompare_naturality F G φ }
  cell h := thetaZeroCompare_cell F G _ h

end ThetaZeroTwoCell

/-- `Θ₀` is a globular completion (blueprint `thm:theta-zero-completion`, cited there under its
restatement `isCompletion_thetaZero` in `Globular/Main.lean`). The comparison morphisms give
condition (1), the two-cells `γ^{F,G}` condition (2), and condition (3) holds because `Θ₀` is
tabular and two-cells out of a tabular extension are unique. -/
theorem thetaZero_isCompletion : IsCompletion thetaZero where
  exists_hom E := ⟨compareGlobular E⟩
  exists_twoCell F G := ⟨thetaZeroTwoCell F G⟩
  twoCell_unique α β := TwoCell.eq_of_isTabular isTabular_thetaZero α β

/-- The first two conditions of a completion give tabularity (blueprint
`lem:completion-tabular-two`): let `Θ` be a globular extension such that every globular extension
`E` receives a morphism `Θ → E`, and such that any two morphisms `F, G : Θ → E`, into any globular
extension `E`, are joined by a two-cell `F ⇒ G`. Then `Θ` is tabular. As in the blueprint proof, for
a morphism `Ψ : Θ → Θ₀` and the comparison morphism `Φ_Θ : Θ₀ → Θ`, a two-cell `α : Φ_Θ ∘ Ψ ⇒ id_Θ`
has components `α_X : Φ_Θ(Ψ(X)) ≅ X`, so `Φ_Θ` is essentially surjective (blueprint `def:ess-surj`);
`Θ₀` is tabular, and `IsTabular.of_essSurj` (blueprint `lem:tabular-of-ess-surj`) applies.
Uniqueness of two-cells is not assumed. -/
theorem isTabular_of_exists_hom_twoCell {Θ : GlobularExtension}
    (hhom : ∀ E : GlobularExtension, Nonempty (GlobularFunctor Θ E))
    (hcell : ∀ {E : GlobularExtension} (F G : GlobularFunctor Θ E), Nonempty (TwoCell F G)) :
    IsTabular Θ :=
  Nonempty.elim (hhom thetaZero) (fun Ψ =>
    Nonempty.elim (hcell (GlobularFunctor.comp (compareGlobular Θ) Ψ) (GlobularFunctor.id Θ))
      (fun α => isTabular_thetaZero.of_essSurj (compareGlobular Θ)
        (fun X => ⟨Ψ.obj X, ⟨α.iso.app X⟩⟩)))

/-- Globular completions are tabular (blueprint `thm:completion-tabular`, cited there under its
restatement `isTabular_of_isCompletion` in `Globular/Main.lean`): conditions (1) and (2) of a
completion are the hypotheses of `isTabular_of_exists_hom_twoCell`. -/
theorem IsCompletion.isTabular {Θ : GlobularExtension} (hΘ : IsCompletion Θ) : IsTabular Θ :=
  isTabular_of_exists_hom_twoCell hΘ.exists_hom hΘ.exists_twoCell

/-- An equivalence from `E` to `E'` (blueprint `def:globular-equiv`): morphisms of globular
extensions `F : E → E'` (`hom`) and `G : E' → E` (`inv`) and two-cells `η : G ∘ F ⇒ id_E` (`unit`)
and `ε : F ∘ G ⇒ id_{E'}` (`counit`). No triangle identity is required (blueprint
`rem:globular-equiv`). -/
structure GlobularEquiv (E E' : GlobularExtension) where
  hom : GlobularFunctor E E'
  inv : GlobularFunctor E' E
  unit : TwoCell (GlobularFunctor.comp inv hom) (GlobularFunctor.id E)
  counit : TwoCell (GlobularFunctor.comp hom inv) (GlobularFunctor.id E')

/-- Any two globular completions are equivalent (blueprint `thm:completions-equivalent`, cited there
under its restatement `nonempty_globularEquiv_of_isCompletion` in `Globular/Main.lean`): for
globular completions `Θ` and `Θ'` there is an equivalence from `Θ` to `Θ'`, with morphisms
`F : Θ → Θ'` and `G : Θ' → Θ` from condition (1) and two-cells `G ∘ F ⇒ id_Θ` and `F ∘ G ⇒ id_{Θ'}`
from condition (2). -/
theorem IsCompletion.nonempty_equiv {Θ Θ' : GlobularExtension} (hΘ : IsCompletion Θ)
    (hΘ' : IsCompletion Θ') : Nonempty (GlobularEquiv Θ Θ') := by
  refine Nonempty.elim (hΘ.exists_hom Θ') (fun F => ?_)
  refine Nonempty.elim (hΘ'.exists_hom Θ) (fun G => ?_)
  refine Nonempty.elim (hΘ.exists_twoCell (GlobularFunctor.comp G F) (GlobularFunctor.id Θ))
    (fun η => ?_)
  refine Nonempty.elim (hΘ'.exists_twoCell (GlobularFunctor.comp F G) (GlobularFunctor.id Θ'))
    (fun ε => ?_)
  exact ⟨{ hom := F, inv := G, unit := η, counit := ε }⟩

end HomotopyHypothesis.Globular
