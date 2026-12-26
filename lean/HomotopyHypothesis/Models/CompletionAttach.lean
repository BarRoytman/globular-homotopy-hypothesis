import HomotopyHypothesis.Prerequisites.Elementary
import HomotopyHypothesis.Models.Nerve
import HomotopyHypothesis.Models.CompletionFormal

/-!
# Attaching cells over a globular completion is injective

Attaching cells to a model of a globular completion is injective at every object, and the
attached cells are new and pairwise distinct. This file formalizes def:completion-test-model,
lem:completion-attach-test, thm:completion-attach-injective and
cor:completion-attach-injective-globes of the section "Models of a completion"
(`sec:models-completion`, chapter/models/completion.tex) of the blueprint chapter on models. The
statement of part (1) of thm:completion-attach-injective named in the blueprint,
`attachment_injective_of_isCompletion`, is in `Models/Main.lean`; it is
`IsAttachment.injective_of_isCompletion` of this file.

Let `Θ` be a globular completion and `i : X → X'` a morphism of models attaching cells `c_a`
to the model `X` along cell data `K`. The attachment is tested against one model, the nerve
`N_Θ(ι^*X[K])` of the globular set of cells of the presheaf `X[K]` of formal cells
(`formalCellNerve`), a model by thm:nerve-model. Its universal property gives a morphism of
models `g' : X' → N_Θ(ι^*X[K])` with `g' ∘ i = u ∘ j` and `g'(c_a) = u(ξ_a)`, where
`j : X → X[K]` is `x ↦ [x]` and `u` is the unit of the nerve
(`IsAttachment.exists_hom_formalCellNerve`). At the globes, `u` is injective
(lem:nerve-unit-injective), `j` is injective, and the formal cells are new and pairwise
distinct (lem:completion-formal-cells). So `i` is injective on cells
(`IsAttachment.injective_globe_of_isCompletion`), no attached cell is the image of a cell of
`X` (`IsAttachment.cell_ne_of_isCompletion`), and distinct indices give distinct attached
cells (`IsAttachment.cell_injective_of_isCompletion`). A completion is tabular, so
injectivity on cells gives injectivity at every object
(`IsAttachment.injective_of_isCompletion`), and in particular at every object receiving a
globe (`attachInjectiveAtGlobes_of_isCompletion`).

## Background

Recall from `Models/Attach.lean` that `i : X → X'` attaches the cells `c_a` to the model `X`
along the cell data `K` (`IsAttachment`, def:is-attachment) when `∂c_a = i(β_a)` for every
`a` and, for every model `Y`, every morphism of models `g : X → Y` and cells `z_a` of `Y`
with `∂z_a = g(β_a)`, there is exactly one morphism of models `g' : X' → Y` with
`g' ∘ i = g` and `g'(c_a) = z_a`. A cell of a presheaf of dimension `m` is an element at the
globe `ι(D_m)`; cells of all dimensions are compared as pairs `(m, x)` of a dimension and a
cell, and an equation of such pairs says that the dimensions agree and then the cells.
`sigma_eq_of_map_eq` (`Prerequisites/Elementary.lean`) carries such an equation back along a
family of maps injective at every globe.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ : GlobularExtension}

/-- The test model of an attachment (blueprint def:completion-test-model): for a globular
completion `Θ`, a model `X` of `Θ` and cell data `K` on `X`, the nerve `N_Θ(ι^*X[K])` of the
globular set of cells of the presheaf `X[K]` of formal cells, a model by thm:nerve-model. -/
def formalCellNerve (hΘ : IsCompletion Θ) (X : Mod Θ) (K : CellData X.val) : Mod Θ :=
  ⟨nerve Θ ((formalCellPresheaf X.val K).restrictAlong Θ.incl),
    isModel_nerve_of_isCompletion hΘ _⟩

section TestModel

variable {X X' : Mod Θ} {i : (modelCat Θ).Hom X X'} {K : CellData X.val}
  {cell : (a : K.Index) → X'.val.Cell (K.dim a)}

/-- An attachment maps to its test model (blueprint lem:completion-attach-test). Let `Θ` be a
globular completion and `i : X → X'` a morphism of models attaching cells `c_a` to the model `X`
along `K`. There is a morphism of models `g' : X' → N_Θ(ι^*X[K])` with `g' ∘ i = u ∘ j`, where
`j : X → X[K]` is the canonical morphism `x ↦ [x]` and `u` is the unit of the nerve at `X[K]`,
and with `g'(c_a) = u(ξ_a)` for every `a`. It is given by the universal property of the
attachment: the cell `u(ξ_a)` has boundary `u(∂ξ_a) = u(j(β_a))` (lem:presheaf-bdry-of-map,
lem:bdry-formal-cell, lem:presheaf-bdry-map-comp). -/
theorem IsAttachment.exists_hom_formalCellNerve (hΘ : IsCompletion Θ) (h : IsAttachment i K cell) :
    ∃ g' : (modelCat Θ).Hom X' (formalCellNerve hΘ X K),
      (modelCat Θ).comp g' i = PresheafHom.comp (nerveUnit Θ (formalCellPresheaf X.val K))
          (formalCellBase X.val K) ∧
        ∀ a : K.Index, g'.app _ (cell a)
          = (nerveUnit Θ (formalCellPresheaf X.val K)).app _ (formalCell X.val K a) := by
  refine Exists.elim (h.universal (formalCellNerve hΘ X K)
    (PresheafHom.comp (nerveUnit Θ (formalCellPresheaf X.val K)) (formalCellBase X.val K))
    (fun a => (nerveUnit Θ (formalCellPresheaf X.val K)).app _ (formalCell X.val K a))
    (fun a => ?_)) (fun g' hg' => ⟨g', hg'.left⟩)
  refine Eq.trans (Presheaf.bdryOf_map (nerveUnit Θ (formalCellPresheaf X.val K)) (K.dim a)
    (formalCell X.val K a)).symm ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (nerveUnit Θ (formalCellPresheaf X.val K)) (K.dim a))
    (bdryOf_formalCell X.val K a)) ?_
  exact (Presheaf.Bdry.map_comp _ _ (K.dim a) (K.bdry a)).symm

/-- Over a completion, attaching cells is injective on cells: the case of the globes of part (1)
of thm:completion-attach-injective, and the step of its proof that uses the test model. For a
globular completion `Θ` and `i : X → X'` attaching cells along `K` to a model `X` of `Θ`, the map
`i : X(ι(D_m)) → X'(ι(D_m))` is injective for every `m`. With the morphism `g'` of
lem:completion-attach-test, `g' ∘ i = u ∘ j`, and `u` (lem:nerve-unit-injective) and `j`
(lem:completion-formal-cells) are injective on cells. No blueprint node of its own. -/
theorem IsAttachment.injective_globe_of_isCompletion (hΘ : IsCompletion Θ)
    (h : IsAttachment i K cell) (m : Nat) : Function.Injective (i.app (Θ.incl.obj m)) := by
  refine Exists.elim (h.exists_hom_formalCellNerve hΘ) (fun g' hg' => ?_)
  intro x x' hxx
  refine formalCellBase_injective_of_isCompletion hΘ X.val K m ?_
  refine nerveUnit_injective_globe Θ (formalCellPresheaf X.val K) m ?_
  have h1 := congrArg (fun t : (modelCat Θ).Hom X (formalCellNerve hΘ X K) => t.app _ x) hg'.left
  have h2 := congrArg (fun t : (modelCat Θ).Hom X (formalCellNerve hΘ X K) => t.app _ x') hg'.left
  exact Eq.trans h1.symm (Eq.trans (congrArg (g'.app _) hxx) h2)

/-- Over a completion, no attached cell is the image of a cell of the base (blueprint
thm:completion-attach-injective, part (2)): for a globular completion `Θ`, `i : X → X'` attaching
cells `c_a` along `K` to a model `X` of `Θ`, a cell `x` of `X` of dimension `m` and an index `a`,
`(m, i(x)) ≠ (dim a, c_a)` as cells of `X'`, dimensions included. Under the morphism `g'` of
lem:completion-attach-test the two cells go to `u([x])` and `u(ξ_a)`; `u` is injective on cells
(lem:nerve-unit-injective), so `[x]` and `ξ_a` would be equal cells of `X[K]`, which they are not
(lem:completion-formal-cells). -/
theorem IsAttachment.cell_ne_of_isCompletion (hΘ : IsCompletion Θ) (h : IsAttachment i K cell)
    {m : Nat} (x : X.val.Cell m) (a : K.Index) :
    (⟨m, i.app _ x⟩ : Σ j : Nat, X'.val.Cell j) ≠ ⟨K.dim a, cell a⟩ := by
  refine Exists.elim (h.exists_hom_formalCellNerve hΘ) (fun g' hg' => ?_)
  intro hxa
  have h1 := congrArg (fun w : Σ j : Nat, X'.val.Cell j =>
    (⟨w.1, g'.app _ w.2⟩ : Σ j : Nat, (formalCellNerve hΘ X K).val.Cell j)) hxa
  have hx : g'.app _ (i.app _ x)
      = (nerveUnit Θ (formalCellPresheaf X.val K)).app _ ((formalCellBase X.val K).app _ x) :=
    congrArg (fun t : (modelCat Θ).Hom X (formalCellNerve hΘ X K) => t.app _ x) hg'.left
  have h2 : (⟨m, (nerveUnit Θ (formalCellPresheaf X.val K)).app _
        ((formalCellBase X.val K).app _ x)⟩ : Σ j : Nat, (formalCellNerve hΘ X K).val.Cell j)
      = ⟨K.dim a, (nerveUnit Θ (formalCellPresheaf X.val K)).app _ (formalCell X.val K a)⟩ := by
    rw [← hx, ← hg'.right a]
    exact h1
  exact formalCell_ne_base_of_isCompletion hΘ X.val K x a
    (sigma_eq_of_map_eq (fun j => (nerveUnit Θ (formalCellPresheaf X.val K)).app (Θ.incl.obj j))
      (nerveUnit_injective_globe Θ (formalCellPresheaf X.val K)) h2)

/-- Over a completion, distinct indices give distinct attached cells (blueprint
thm:completion-attach-injective, part (3)): for a globular completion `Θ` and `i : X → X'`
attaching cells `c_a` along `K` to a model `X` of `Θ`, if `(dim a, c_a) = (dim a', c_a')` as cells
of `X'`, then `a = a'`. Through the morphism `g'` of lem:completion-attach-test and the
injectivity of `u` on cells (lem:nerve-unit-injective), `ξ_a = ξ_a'` as cells of `X[K]`, so
`a = a'` (lem:completion-formal-cells). -/
theorem IsAttachment.cell_injective_of_isCompletion (hΘ : IsCompletion Θ)
    (h : IsAttachment i K cell) {a a' : K.Index}
    (haa : (⟨K.dim a, cell a⟩ : Σ j : Nat, X'.val.Cell j) = ⟨K.dim a', cell a'⟩) : a = a' := by
  refine Exists.elim (h.exists_hom_formalCellNerve hΘ) (fun g' hg' => ?_)
  have h1 := congrArg (fun w : Σ j : Nat, X'.val.Cell j =>
    (⟨w.1, g'.app _ w.2⟩ : Σ j : Nat, (formalCellNerve hΘ X K).val.Cell j)) haa
  have h2 : (⟨K.dim a, (nerveUnit Θ (formalCellPresheaf X.val K)).app _ (formalCell X.val K a)⟩ :
        Σ j : Nat, (formalCellNerve hΘ X K).val.Cell j)
      = ⟨K.dim a', (nerveUnit Θ (formalCellPresheaf X.val K)).app _ (formalCell X.val K a')⟩ := by
    rw [← hg'.right a, ← hg'.right a']
    exact h1
  exact formalCell_injective_of_isCompletion hΘ X.val K
    (sigma_eq_of_map_eq (fun j => (nerveUnit Θ (formalCellPresheaf X.val K)).app (Θ.incl.obj j))
      (nerveUnit_injective_globe Θ (formalCellPresheaf X.val K)) h2)

/-- Over a completion, attaching cells is injective at every object (blueprint
thm:completion-attach-injective, part (1); the blueprint names the form
`attachment_injective_of_isCompletion` of `Models/Main.lean`). For a globular completion `Θ` and
a morphism of models `i : X → X'` attaching cells along `K` to a model `X` of `Θ`, the map
`i : X(b) → X'(b)` is injective for every object `b` of `Θ`. A completion is tabular
(thm:completion-tabular), and over a tabular extension a morphism out of a model that is
injective on cells is injective at every object (lem:tabular-injective-cells); `i` is injective
on cells by `injective_globe_of_isCompletion`. -/
theorem IsAttachment.injective_of_isCompletion (hΘ : IsCompletion Θ) (h : IsAttachment i K cell)
    (b : Θ.cat.Obj) : Function.Injective (i.app b) :=
  injective_of_injective_globes hΘ.isTabular i
    (h.injective_globe_of_isCompletion hΘ) b

end TestModel

/-- Over a completion, attaching cells is injective at the objects receiving a globe (blueprint
cor:completion-attach-injective-globes): for every globular completion `Θ`, attaching cells to
models of `Θ` is injective at the objects receiving a globe, since it is injective at every
object (thm:completion-attach-injective). It is the hypothesis on the source of the restriction
theorem for relative cellular morphisms (thm:tower-restriction), for a completion as the
source. -/
theorem attachInjectiveAtGlobes_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ) :
    AttachInjectiveAtGlobes Θ :=
  fun b _ _ _ _ _ _ h => h.injective_of_isCompletion hΘ b

end HomotopyHypothesis.Model
