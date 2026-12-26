import HomotopyHypothesis.RelativeCylinder.PairCylinderMap
import HomotopyHypothesis.RelativeCylinder.Functors
import HomotopyHypothesis.WeakEquivalences.Shapes

/-!
# The boundary complex and cylinders of complexes

This file formalizes `def:boundary-complex` and `def:complex-cylinders` of the section "The cylinders
of the globe and boundary complexes" (`sec:globecylinders-cylinders`) of the chapter "Cylinders of
globes and boundaries". Let `E` be a
globular extension and `n ≥ 0`. The boundary model `∂D^n` of `def:boundary-model-construction` has a
presentation, relative to the empty model, that attaches exactly its globular cells
`e_{k+1,n}(c^k_ε)`, `k < n`, `ε ∈ {σ, τ}` (`lem:boundary-model-complex`); one is chosen, with the
bijection from its indices onto the pairs `(k, ε)` (the positions of the indices), and the complex is
the *boundary complex*
(`bdryComplex`, `bdryComplexLabel`, blueprint `def:boundary-complex`), as the representable complex
of a table chooses its presentation (`def:representable-complex`). For a complex `Z`, the pair
`(Z, ∅)` has the empty set of indices (`RelComplex.emptyPair`); no cell of `Z` lies in its
subcomplex, since the base map out of the empty model is injective on cells and has no cell in its
image (`lem:submodel-on-empty`; `RelComplex.not_mem_emptyPair`).

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations
`O` on its globular extension, and `Φ` a consistent filler set on `E` defined at every marked
generator. Every pair over `E` has a cylinder relative to `Φ` (`lem:filler-set-defined-everywhere`
(b)). For a complex `Z` over `E`, `Cyl(Z, ∅)` is the chosen cylinder of `(Z, ∅)` (`complexCyl`), and
for a morphism of models `f : Z → Z'` between complexes, `f_♯ : Cyl(Z, ∅) → Cyl(Z', ∅)` is the map of
cylinders along `f` (`complexCylMap`, `def:pair-cylinder-map`): `f` is a morphism of pairs under the
empty model (`RelComplex.isMorphismUnder_emptyPair`, `def:pair-morphism-under`), and the datum of `Cyl(Z', ∅)` is compatible at every cell and its faces
(`lem:filler-set-defined-everywhere` (c)). These are blueprint `def:complex-cylinders`.

## Background

`CellComplex E` (`def:presented-complex`) is a complex over `E` relative to the empty model: a model
`model`, the base map `base` out of the empty model and a presentation `pres` of it. `bdryModel E n`
is `∂D^n`, `bdryModelBdry E n` its universal boundary datum, `attachIncl` and `attachCell` the
morphism and the cells of an attachment (`def:attach-model`), and `chainUp` the composites of a chain
(`def:chain-composite`); `∂D^0` is the empty model by definition. `Q.AttachesExactly cell stage`
(`def:attaches-exactly`) says that there is a bijection from the indices of `Q` onto the index set of
the family `cell` matching the attached cells and the stage clauses. `ComplexPair E B`
(`def:complex-pair`) is a pair `(Z, A)`, and `PairCylinder hΘ Φ P` (`def:pair-cylinder`) a cylinder
of a pair; `pairCyl` is the chosen one (`def:chosen-pair-cylinder`), and `PairCylinder.mapAlong` the
map along a morphism of pairs (`def:pair-cylinder-map`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-! ### The boundary complex -/

variable (E : GlobularExtension) in
/-- **The boundary complex** (blueprint `def:boundary-complex`), the complex. For a globular
extension `E` and `n ≥ 0`, the complex `(∂D^n, e_{0,n}, Q)` over `E`, where `e_{0,n} : ∂D^0 → ∂D^n`
is the composite of the attachments of `def:boundary-model-construction`, a morphism out of the
empty model, and `Q` is a presentation of it chosen once among those given by
`lem:boundary-model-complex` (`Model.exists_bdryModelPres`), which attach exactly the cells
`e_{k+1,n}(c^k_ε)`. -/
noncomputable def bdryComplex (n : Nat) : CellComplex E where
  model := bdryModel E n
  base := chainUp (bdryModel E)
    (fun k => attachIncl (bdryModel E k) (CellData.pair (bdryModelBdry E k))) (Nat.zero_le n)
  pres := Classical.choose (exists_bdryModelPres E n)

variable (E : GlobularExtension) in
/-- **The boundary complex** (blueprint `def:boundary-complex`), the positions. The bijection
`lb_n` from the indices of the boundary complex onto the pairs `(k, ε)` of `k < n` and a label
`ε ∈ {σ, τ}` that witnesses that its presentation attaches exactly the cells `e_{k+1,n}(c^k_ε)`
(`def:attaches-exactly`). -/
noncomputable def bdryComplexLabel (n : Nat) (a : (bdryComplex E n).pres.Idx) : Fin n × Globe.Face :=
  Classical.choose (Classical.choose_spec (exists_bdryModelPres E n)) a

/-- The positions of the indices of the boundary complex form a bijection, and the index at position
`(k, ε)` attaches the `k`-cell `e_{k+1,n}(c^k_ε)` at step `k` (the defining property of
`def:boundary-complex`, read off `def:attaches-exactly`; no node of its own). -/
theorem bdryComplexLabel_spec (E : GlobularExtension) (n : Nat) :
    Function.Injective (bdryComplexLabel E n) ∧ Function.Surjective (bdryComplexLabel E n) ∧
      ∀ a, (⟨(bdryComplexLabel E n a).1.val, (chainUp (bdryModel E)
          (fun k => attachIncl (bdryModel E k) (CellData.pair (bdryModelBdry E k)))
          (bdryComplexLabel E n a).1.isLt).app _ (attachCell (bdryModel E (bdryComplexLabel E n a).1.val)
            (CellData.pair (bdryModelBdry E (bdryComplexLabel E n a).1.val))
            (bdryComplexLabel E n a).2)⟩ : Σ k : Nat, (bdryModel E n).val.Cell k)
        = (bdryComplex E n).pres.cellOf a ∧
        (bdryComplex E n).pres.step a = (bdryComplexLabel E n a).1.val := by
  have he := Classical.choose_spec (Classical.choose_spec (exists_bdryModelPres E n))
  exact ⟨he.1, he.2.1, fun a => ⟨(he.2.2 a).1, (he.2.2 a).2⟩⟩

/-! ### Pairs with the empty set of indices -/

/-- **The pair `(Z, ∅)` of a complex** (blueprint `def:complex-cylinders`, the pair). For a
complex `Z` over a globular extension `E`, the pair of complexes formed by `Z` and the empty set of
indices, which is closed. -/
def _root_.HomotopyHypothesis.Model.RelComplex.emptyPair {E : GlobularExtension} (Z : CellComplex E) : ComplexPair E (emptyModel E) where
  cx := Z
  sub := fun _ => False
  closed := fun _ ha => False.elim ha

/-- No cell of a complex `Z` lies in the subcomplex of `(Z, ∅)` (`lem:submodel-on-empty`): the base
map out of the empty model is injective on cells, and the empty model has no cell. No node of its
own. -/
theorem _root_.HomotopyHypothesis.Model.RelComplex.not_mem_emptyPair {E : GlobularExtension} (Z : CellComplex E) {k : Nat}
    (z : Z.model.val.Cell k) : ¬ Z.emptyPair.Mem z := fun hm =>
  Exists.elim ((Z.pres.mem_submodelOn_empty_iff (fun _ x _ _ => Empty.elim x)
    (S := fun _ => False) (fun _ h => h) z).mp hm) (fun x _ => Empty.elim x)

/-- Every morphism of models between complexes is a morphism of pairs between their pairs with the
empty set of indices: no cell lies in either subcomplex. No node of its own. -/
theorem _root_.HomotopyHypothesis.Model.RelComplex.mem_emptyPair_iff {E : GlobularExtension} {Z Z' : CellComplex E}
    (f : (modelCat E).Hom Z.model Z'.model) {k : Nat} (z : Z.model.val.Cell k) :
    Z.emptyPair.Mem z ↔ Z'.emptyPair.Mem (f.app _ z) :=
  ⟨fun h => absurd h (Z.not_mem_emptyPair z), fun h => absurd h (Z'.not_mem_emptyPair _)⟩

/-- Every morphism of models `f : Z → Z'` between complexes is a morphism of pairs under the empty
model from `(Z, ∅)` to `(Z', ∅)` (`def:pair-morphism-under`): morphisms out of the empty model are
equal (`eq_emptyHom`), and no cell lies in either subcomplex. No node of its own. -/
theorem _root_.HomotopyHypothesis.Model.RelComplex.isMorphismUnder_emptyPair {E : GlobularExtension}
    {Z Z' : CellComplex E} (f : (modelCat E).Hom Z.model Z'.model) :
    Z.emptyPair.IsMorphismUnder Z'.emptyPair f :=
  ⟨Eq.trans (eq_emptyHom _) (eq_emptyHom _).symm, RelComplex.mem_emptyPair_iff f⟩

/-! ### Cylinders of complexes -/

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Cylinders of complexes** (blueprint `def:complex-cylinders`, the cylinder). Let `Θ` be a
globular completion, `E` a presented extension over `Θ` with composition operations `O` on its
globular extension, `Φ` a consistent filler set on `E` defined at every marked generator, and `Z` a
complex over `E`. The cylinder `Cyl(Z, ∅)` is the chosen cylinder of the pair `(Z, ∅)` relative to
`Φ` (`def:chosen-pair-cylinder`); `Φ` is defined at the faces of `(Z, ∅)` by
`lem:filler-set-defined-everywhere` (a). -/
noncomputable def complexCyl (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) (Z : CellComplex E.ext) : PairCylinder hΘ Φ Z.emptyPair :=
  pairCyl hΘ Φ hΦ Z.emptyPair (definedAtFaces_of_total hΘ Φ htot Z.emptyPair)

/-- The datum of a cylinder of `(Z', ∅)` is compatible at every cell and its faces, here at the
images `f(z_a)` of the attached cells of `Z` under a morphism of models `f : Z → Z'`
(`lem:filler-set-defined-everywhere` (c), from the compatibility of the datum). It is the
hypothesis of `def:pair-cylinder-map` for `f`; no node of its own. -/
theorem complexCyl_compatible (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {Z Z' : CellComplex E.ext} (f : (modelCat E.ext).Hom Z.model Z'.model)
    (a : Z.pres.Idx) (_ : ¬ Z.emptyPair.sub a) :
    IsCompatibleAtFaces hΘ Φ (complexCyl hΘ Φ hΦ htot Z').datum (f.app _ (Z.pres.cellOf a).2) :=
  isCompatibleAtFaces_of_total hΘ Φ hΦ htot _
    (complexCyl hΘ Φ hΦ htot Z').compatible.isCompatibleAtAttached _

/-- **Cylinders of complexes** (blueprint `def:complex-cylinders`, the maps). Under the hypotheses
of `complexCyl`, for complexes `Z`, `Z'` over `E` and a morphism of models `f : Z → Z'`, the map
`f_♯ : Cyl(Z, ∅) → Cyl(Z', ∅)` along `f` (`def:pair-cylinder-map`). The morphism `f` is a morphism of
pairs under the empty model, and the datum of `Cyl(Z', ∅)` is compatible at the cells `f(z_a)` and
their faces (`complexCyl_compatible`). -/
noncomputable def complexCylMap (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (hΦ : IsConsistent hΘ Φ)
    (htot : Φ.IsTotal) {Z Z' : CellComplex E.ext} (f : (modelCat E.ext).Hom Z.model Z'.model) :
    (modelCat E.ext).Hom (complexCyl hΘ Φ hΦ htot Z).cx.model (complexCyl hΘ Φ hΦ htot Z').cx.model :=
  (complexCyl hΘ Φ hΦ htot Z).mapAlong (complexCyl hΘ Φ hΦ htot Z') f
    (RelComplex.isMorphismUnder_emptyPair f) (complexCyl_compatible hΘ Φ hΦ htot f)

end HomotopyHypothesis.GlobeCylinders
