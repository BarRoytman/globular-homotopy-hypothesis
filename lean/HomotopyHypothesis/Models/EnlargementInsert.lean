import HomotopyHypothesis.Models.Enlargement
import HomotopyHypothesis.Models.AttachExists

/-!
# Inserting an attachment made at the target of a presentation: the inserted chain

This file formalizes def:presentation-insert-cells, def:presentation-insert-step,
def:presentation-insert, the new cells of def:presentation-insert-new-cells, and part (1) of
lem:presentation-insert, in the section "Composites of relative cell complexes"
(`sec:models-flatten`, chapter/models/flatten.tex) of the blueprint chapter on models.

Let `P` be a presentation of `f : X → Z` (def:rel-cell-complex), with stages `P_n`, steps `x_n`
attaching the cells `c_{n,a}` along the cell data `K_n`, and legs `λ_n : P_n → Z`, and let `L_n` be
cell data on the stage `P_n`, for every `n`. Pushed to `Z` along the legs and taken together they
are one family of cell data `L̂` on `Z` (`insCells`, the sum over `n` of `λ_n(L_n)`). The insertion
re-attaches each `L_n` at step `n` of `P`, together with the cells of `P`:
* the inserted chain `X = P'_0 → P'_1 → ⋯` (`insChain`) has as stage `n + 1` the attachment
  (`attachModel`, def:attach-model) of the cell data `h_n(K_n) ⊔ h_n(L_n)` to stage `n`, where
  `h_n : P_n → P'_n` is the comparison morphism (`insHom`); the comparison morphism at `n + 1`
  extends `h_n` over the step `x_n` of `P` by the universal property of that step, sending each
  old cell `c_{n,a}` to the attached cell of index `a` (`insStep_exists`);
* the comparison morphisms commute with the steps (`insHom_step`), and each step of the inserted
  chain attaches the old cells `h_{n+1}(c_{n,a})` and the new cells of `L_n` (`insAttach`).

The cocone of the insertion with vertex the target `Z'` of an attachment `g : Z → Z'` of these
cells, and the enlargement of `P` along `g` that results, are in
`Models/EnlargementInsertCocone.lean`.

The declarations of this file and of the next are internal to the construction and live in the
namespace `RelCellComplex.Insert`, except the enlargement `insertExt`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

namespace RelCellComplex.Insert

variable {X Z : Mod E} {f : (modelCat E).Hom X Z} (P : RelCellComplex f)
  (L : (n : Nat) → CellData (P.chain.obj n).val)

/-- The cell data of an insertion (blueprint def:presentation-insert-cells): all the cell data
`L_n`, pushed to `Z` along the legs `λ_n` and taken together, `L̂ = ⊔_n λ_n(L_n)`
(`CellData.sigma`, `CellData.map`, def:cell-data-operations). -/
def insCells : CellData Z.val :=
  CellData.sigma (fun n => (L n).map (P.cocone.leg n))

/-- The cell data of step `n` at `ψ` (blueprint def:presentation-insert-step, part (1)): for a
model `V` and a morphism of models `ψ : P_n → V`, the sum `ψ(K_n) ⊔ ψ(L_n)` on `V`. -/
abbrev insK (n : Nat) {V : Mod E} (ψ : (modelCat E).Hom (P.chain.obj n) V) : CellData V.val :=
  ((P.cells n).map ψ).sum ((L n).map ψ)

/-- The old cells of `P` at step `n` have admissible images in the attachment of
`ψ(K_n) ⊔ ψ(L_n)` to `V`: the boundary of the attached cell of an old index `a` is the image of
the boundary datum `β_{n,a}` under `ψ` followed by the attaching morphism
(thm:attachment-exists). No blueprint node. -/
theorem insStep_bdry (n : Nat) (V : Mod E) (ψ : (modelCat E).Hom (P.chain.obj n) V)
    (b : (P.cells n).Index) :
    (attachModel V (insK P L n ψ)).val.bdryOf _ (attachCell V (insK P L n ψ) (Sum.inl b))
      = Presheaf.Bdry.map ((modelCat E).comp (attachIncl V (insK P L n ψ)) ψ) _
          ((P.cells n).bdry b) :=
  Eq.trans ((isAttachment_attachIncl V (insK P L n ψ)).bdry_cell (Sum.inl b))
    (Presheaf.Bdry.map_comp (attachIncl V (insK P L n ψ)) ψ _ _).symm

/-- A morphism `ψ : P_n → V` extends over step `n` of `P`: there is `ψ' : P_{n+1} → V'`, where
`ι : V → V'` is the attachment of `ψ(K_n) ⊔ ψ(L_n)` to `V`, with `ψ' ∘ x_n = ι ∘ ψ` and sending
each old cell `c_{n,a}` to the attached cell of index `a`. By the universal property of the step
`x_n` (def:is-attachment), with the boundaries of `insStep_bdry`. No blueprint node. -/
theorem insStep_exists (n : Nat) (V : Mod E) (ψ : (modelCat E).Hom (P.chain.obj n) V) :
    ∃ ψ' : (modelCat E).Hom (P.chain.next n) (attachModel V (insK P L n ψ)),
      ((modelCat E).comp ψ' (P.chain.step n) = (modelCat E).comp (attachIncl V (insK P L n ψ)) ψ ∧
        ∀ b : (P.cells n).Index,
          ψ'.app _ (P.newCell n b) = attachCell V (insK P L n ψ) (Sum.inl b)) :=
  Exists.elim ((P.attach n).universal _ _ _ (insStep_bdry P L n V ψ))
    (fun ψ' h => ⟨ψ', h.left⟩)

/-- The step `n` at `ψ` (blueprint def:presentation-insert-step, part (2)): the model `V'`
obtained from `V` by attaching the cells of `ψ(K_n) ⊔ ψ(L_n)` (`attachModel`, def:attach-model),
with the extension `ψ' : P_{n+1} → V'` of `ψ` over step `n` of `P`, picked by choice
(`insStep_exists`). -/
noncomputable def insStep (n : Nat) (V : Mod E) (ψ : (modelCat E).Hom (P.chain.obj n) V) :
    Σ V' : Mod E, (modelCat E).Hom (P.chain.next n) V' :=
  ⟨attachModel V (insK P L n ψ), Classical.choose (insStep_exists P L n V ψ)⟩

/-- The stages `P'_{n+1}` of the inserted chain, each with its comparison morphism
`h_{n+1} : P_{n+1} → P'_{n+1}`, by recursion (blueprint def:presentation-insert): stage `1` is the
step `0` at `ψ = id_X`, and stage `n + 2` is the step `n + 1` at `h_{n+1}`. -/
noncomputable def insNext : (n : Nat) → Σ V' : Mod E, (modelCat E).Hom (P.chain.next n) V'
  | 0 => insStep P L 0 X ((modelCat E).id X)
  | k + 1 => insStep P L (k + 1) (insNext k).1 (insNext k).2

/-- The inserted chain `X = P'_0 → P'_1 → ⋯` (blueprint def:presentation-insert): stage `n + 1` is
the attachment of `h_n(K_n) ⊔ h_n(L_n)` to stage `n`, where `h_n : P_n → P'_n` is the comparison
morphism, and step `x'_n` is the attaching morphism (`attachIncl`). -/
noncomputable def insChain : ChainFrom (modelCat E) X where
  next n := (insNext P L n).1
  step n := match n with
    | 0 => attachIncl X (insK P L 0 ((modelCat E).id X))
    | k + 1 => attachIncl (insNext P L k).1 (insK P L (k + 1) (insNext P L k).2)

/-- The comparison morphisms `h_n : P_n → P'_n` from the stages of `P` to those of the inserted
chain (blueprint def:presentation-insert): `h_0 = id_X`, and `h_{n+1}` the chosen extension of the
step `n` at `h_n`. -/
noncomputable def insHom : (n : Nat) → (modelCat E).Hom (P.chain.obj n) ((insChain P L).obj n)
  | 0 => (modelCat E).id X
  | k + 1 => (insNext P L k).2

/-- The new cells `e'_{n,b}` attached at step `n` of the inserted chain (blueprint
def:presentation-insert-new-cells): the attached cells of the indices `b` of `L_n`. -/
noncomputable def insNewCell : (n : Nat) → (a : (L n).Index) →
    ((insChain P L).next n).val.Cell ((L n).dim a)
  | 0, a => attachCell X (insK P L 0 ((modelCat E).id X)) (Sum.inr a)
  | k + 1, a => attachCell (insNext P L k).1 (insK P L (k + 1) (insNext P L k).2) (Sum.inr a)

/-- The comparison morphisms commute with the steps, `h_{n+1} ∘ x_n = x'_n ∘ h_n`
(`insStep_exists`); stated in def:presentation-insert, no blueprint node of its own. -/
theorem insHom_step (n : Nat) :
    (modelCat E).comp (insHom P L (n + 1)) (P.chain.step n)
      = (modelCat E).comp ((insChain P L).step n) (insHom P L n) := by
  cases n with
  | zero => exact (Classical.choose_spec (insStep_exists P L 0 X ((modelCat E).id X))).left
  | succ k =>
    exact (Classical.choose_spec
      (insStep_exists P L (k + 1) (insNext P L k).1 (insNext P L k).2)).left

/-- The steps of the inserted chain are attachments (blueprint lem:presentation-insert, part (1)):
step `x'_n` attaches the cells `h_{n+1}(c_{n,a})` and the new cells `e'_{n,b}` to `P'_n` along the
sum `h_n(K_n) ⊔ h_n(L_n)`. It is the attaching morphism of that sum (`isAttachment_attachIncl`,
thm:attachment-exists), and `h_{n+1}` sends each `c_{n,a}` to the attached cell of index `a`
(`insStep_exists`), so the two families of cells agree (`IsAttachment.congr_cell`). -/
theorem insAttach (n : Nat) :
    IsAttachment ((insChain P L).step n)
      (((P.cells n).map (insHom P L n)).sum ((L n).map (insHom P L n)))
      (CellData.sumCell (fun b => (insHom P L (n + 1)).app _ (P.newCell n b))
        (insNewCell P L n)) := by
  cases n with
  | zero =>
    refine (isAttachment_attachIncl X (insK P L 0 ((modelCat E).id X))).congr_cell (fun q => ?_)
    cases q with
    | inl b =>
      exact ((Classical.choose_spec (insStep_exists P L 0 X ((modelCat E).id X))).right b).symm
    | inr a => rfl
  | succ k =>
    refine (isAttachment_attachIncl (insNext P L k).1
      (insK P L (k + 1) (insNext P L k).2)).congr_cell (fun q => ?_)
    cases q with
    | inl b =>
      exact ((Classical.choose_spec
        (insStep_exists P L (k + 1) (insNext P L k).1 (insNext P L k).2)).right b).symm
    | inr a => rfl

end RelCellComplex.Insert

end HomotopyHypothesis.Model
