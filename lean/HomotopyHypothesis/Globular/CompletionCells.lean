import HomotopyHypothesis.Globular.TableCell
import HomotopyHypothesis.Globular.Completion

/-!
# The cells of a completion

This file formalizes the subsection "The cells of a completion" (`sec:completion-cells`) of the
blueprint section "Globular completions": blueprint `lem:two-cell-cell-injective`,
`thm:completion-table-cells` and `cor:completion-globes-full`. The theorem and the corollary are
proved here in two halves each, injectivity and surjectivity; the bijections cited by their
blueprint nodes, `tableCell_bijective_of_isCompletion` and `incl_map_bijective_of_isCompletion`, are
assembled from them in `Globular/Main.lean`.

Let `Θ` be a globular completion, `T` a table and `c` a colimit cocone under `ι ∘ Δ_T` in `Θ`, with
vertex `Z`. The map `c_♯ : [T]_n → Θ_n(Z)`, `[X, y] ↦ c_X ∘ ι(y)` (`tableCell`), is a bijection for
every `n` (`tableCell_injective_of_isCompletion`, `tableCell_surjective_of_isCompletion`): every
`n`-cell of the globular sum `Z` is named by exactly one cell of `T`. The proofs are those of the
blueprint. Injectivity carries the case of `Θ₀` along a morphism `F : Θ → Θ₀`. Surjectivity uses an
equivalence `(F, G, η, ε)` from `Θ` to `Θ₀`, and `F` is injective on cells because of the unit
`η : G ∘ F ⇒ id` (`GlobularFunctor.cell_injective_of_twoCell`); the counit `ε` is not used. At the
width-zero cocone of a point table `⟨n⟩`, whose vertex is `ι(D_n)`, the theorem says that `ι` is
bijective on the morphisms `D_k → D_n` (`incl_map_injective_of_isCompletion`,
`incl_map_surjective_of_isCompletion`).

## Background

Recall from `Globular/Completion.lean` that a globular completion (`IsCompletion`, blueprint
`def:completion`) has a morphism to every globular extension, and that any two morphisms out of it
are joined by exactly one two-cell; `Θ₀` is a completion (`thetaZero_isCompletion`, blueprint
`thm:theta-zero-completion`), and any two completions are equivalent (`IsCompletion.nonempty_equiv`,
blueprint `thm:completions-equivalent`): there are morphisms `F` (`hom`) and `G` (`inv`) both ways
with two-cells `η : G ∘ F ⇒ id` (`unit`) and `ε : F ∘ G ⇒ id` (`counit`) (`GlobularEquiv`, blueprint
`def:globular-equiv`). Recall from `Globular/TwoCell.lean` that a two-cell `α : F ⇒ G` (`TwoCell`,
blueprint `def:two-cell`) is a natural isomorphism whose component `α_Z` carries the image `F(y)` of
every cell `y` at `Z` to its image `G(y)` (the field `TwoCell.cell`). Recall from
`Globular/TableCell.lean` that `tableCell c` is the map `c_♯` of blueprint `def:table-cell-map`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Morphisms with a two-cell from a round trip are injective on cells (blueprint
`lem:two-cell-cell-injective`): for morphisms of globular extensions `F : E → E'` and `G : E' → E`
and a two-cell `η : G ∘ F ⇒ id_E`, the map `E_n(Z) → E'_n(F(Z))`, `y ↦ F(y)`, is injective for every
object `Z` and every `n`. Indeed `η_Z ∘ G(F(y)) = y`: the two-cell `η` carries the image of `y`
under `G ∘ F`, which is `G(F(y))`, to its image under the identity, which is `y` (blueprint
`lem:image-cell-composite`). -/
theorem GlobularFunctor.cell_injective_of_twoCell {E E' : GlobularExtension}
    {F : GlobularFunctor E E'} {G : GlobularFunctor E' E}
    (η : TwoCell (GlobularFunctor.comp G F) (GlobularFunctor.id E)) {n : Nat} {Z : E.cat.Obj} :
    Function.Injective (F.cell (n := n) (Z := Z)) := by
  intro y y' h
  have hy : ∀ w : E.Cell n Z, E.cat.comp (η.iso.app Z).hom (G.cell (F.cell w)) = w := fun w =>
    Eq.trans (congrArg (fun t => E.cat.comp (η.iso.app Z).hom t)
      (GlobularFunctor.comp_cell G F w).symm)
      (Eq.trans (η.cell w) (GlobularFunctor.id_cell E w))
  refine Eq.trans (hy y).symm (Eq.trans ?_ (hy y'))
  exact congrArg (fun t => E.cat.comp (η.iso.app Z).hom (G.cell t)) h

/-- Injectivity in blueprint `thm:completion-table-cells`: for a globular completion `Θ`, a table
`T` and a colimit cocone `c` under `ι ∘ Δ_T` in `Θ` with vertex `Z`, the map `c_♯ : [T]_n → Θ_n(Z)`
is injective. A morphism `F : Θ → Θ₀` carries `c_♯(x)` to `(F_* c)_♯(x)` (blueprint
`lem:table-cell-map-image`), `F_* c` is a colimit cocone (blueprint `lem:image-cocone`), and in `Θ₀`
the map `(F_* c)_♯` is injective (blueprint `lem:theta-zero-table-cells`). -/
theorem tableCell_injective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {T : Table} {c : Cocone (Functor.comp Θ.incl T.functor)} (hc : IsColimit c) {n : Nat} :
    Function.Injective (tableCell c (n := n)) := by
  refine Nonempty.elim (hΘ.exists_hom thetaZero) (fun F => ?_)
  intro x x' h
  refine tableCell_injective_thetaZero (F.mapCocone_isColimit hc) ?_
  exact Eq.trans (F.cell_tableCell c x).symm
    (Eq.trans (congrArg F.cell h) (F.cell_tableCell c x'))

/-- Surjectivity in blueprint `thm:completion-table-cells`: for a globular completion `Θ`, a table
`T` and a colimit cocone `c` under `ι ∘ Δ_T` in `Θ` with vertex `Z`, the map `c_♯ : [T]_n → Θ_n(Z)`
is surjective. Take an equivalence `(F, G, η, ε)` from `Θ` to `Θ₀`. For a cell `h` at `Z`, the cell
`F(h)` is `(F_* c)_♯(x)` for some `x`, since `F_* c` is a colimit cocone in `Θ₀` (blueprint
`lem:image-cocone`, `lem:theta-zero-table-cells`), and `(F_* c)_♯(x) = F(c_♯(x))` (blueprint
`lem:table-cell-map-image`); `F` is injective on cells by `η` (blueprint
`lem:two-cell-cell-injective`), so `h = c_♯(x)`. -/
theorem tableCell_surjective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {T : Table} {c : Cocone (Functor.comp Θ.incl T.functor)} (hc : IsColimit c) {n : Nat} :
    Function.Surjective (tableCell c (n := n)) := by
  refine Nonempty.elim (hΘ.nonempty_equiv thetaZero_isCompletion)
    (fun e => ?_)
  intro h
  refine Exists.elim (tableCell_surjective_thetaZero (e.hom.mapCocone_isColimit hc) (e.hom.cell h))
    (fun x hx => ⟨x, ?_⟩)
  exact GlobularFunctor.cell_injective_of_twoCell e.unit (Eq.trans (e.hom.cell_tableCell c x) hx)

/-- Injectivity in blueprint `cor:completion-globes-full`: for a globular completion `Θ` and
`k, n ≥ 0`, the map `y ↦ ι(y)` from the morphisms `D_k → D_n` of the globes to the morphisms
`ι(D_k) → ι(D_n)` of `Θ` is injective. At the width-zero cocone of `⟨n⟩`, a colimit (blueprint
`lem:point-colimit`), `c_♯[L_0, y] = ι(y)` (blueprint `lem:table-cell-map-point`), `c_♯` is
injective (blueprint `thm:completion-table-cells`), and `[L_0, y]` determines `y` (blueprint
`lem:point-table-cells-unique`). -/
theorem incl_map_injective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {k n : Nat} : Function.Injective (fun y : Globe.Hom k n => Θ.incl.map y) := by
  intro y y' h
  refine Table.point_cell_injective n ?_
  refine tableCell_injective_of_isCompletion hΘ (zeroCocone_isColimit Θ.incl (Table.point n) rfl) ?_
  exact Eq.trans (tableCell_zeroCocone Θ n y) (Eq.trans h (tableCell_zeroCocone Θ n y').symm)

/-- Surjectivity in blueprint `cor:completion-globes-full`: for a globular completion `Θ` and
`k, n ≥ 0`, every morphism `ι(D_k) → ι(D_n)` of `Θ` is `ι(y)` for a morphism `y : D_k → D_n` of the
globes. At the width-zero cocone `c` of `⟨n⟩`, a `k`-cell at `ι(D_n)` is `c_♯(x)` for a cell `x` of
`⟨n⟩` (blueprint `thm:completion-table-cells`), which is `[L_0, y]` for some `y` (blueprint
`lem:point-table-cells`), and `c_♯[L_0, y] = ι(y)` (blueprint `lem:table-cell-map-point`). -/
theorem incl_map_surjective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {k n : Nat} : Function.Surjective (fun y : Globe.Hom k n => Θ.incl.map y) := by
  intro h
  refine Exists.elim (tableCell_surjective_of_isCompletion hΘ
    (zeroCocone_isColimit Θ.incl (Table.point n) rfl) h) (fun x hx => ?_)
  refine Exists.elim (Table.point_cell n x) (fun y hy => ⟨y, ?_⟩)
  subst hy
  exact Eq.trans (tableCell_zeroCocone Θ n y).symm hx

end HomotopyHypothesis.Globular
