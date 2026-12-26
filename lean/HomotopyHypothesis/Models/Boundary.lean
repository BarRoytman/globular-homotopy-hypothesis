import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Models.Model

/-!
# Globe models and boundary models

This file formalizes the section "Globes and boundaries as models" of the blueprint chapter on
models: def:globe-cell, def:globe-model-maps, lem:globe-model-represents, def:boundary-model,
def:boundary-inclusion and lem:boundary-inclusion-bdry.

The `n`-globe model `D^n` represents `n`-cells: morphisms of presheaves from its underlying
presheaf to a presheaf `X` on `E` correspond to the `n`-cells of `X`, through the generic `n`-cell
`γ_n`, the identity of `ι(D_n)`. A boundary model of dimension `n` is a model `S` with a boundary
datum `u` of dimension `n` that is universal: every boundary datum of dimension `n` in any model is
the image of `u` under exactly one morphism of models out of `S`. The definition is this
representing property, so it does not presuppose colimits of models. The boundary inclusion
`S → D^n` is the morphism carrying `u` to the boundary of the generic `n`-cell. In dimension `0`
there is exactly one boundary datum, so a boundary model of dimension `0` is an initial model
(rem:model-boundary-model).

The maps `cellOfHom` and `homOfCell` and their three lemmas are stated for presheaves `X` on `E`
and morphisms of presheaves out of the underlying presheaf `(globeModel E n).val` of `D^n`, as in
the blueprint, since none uses the model condition; a morphism of models `D^n → X` is such a
morphism (`modelCat_Hom`). Boundary models and boundary inclusions are stated for models, since
their universal property ranges over models.

Boundary models exist in every dimension, for every globular extension: `Models/BoundaryExists.lean`
builds the boundary model `bdryModel E n`, with its universal boundary datum `bdryModelBdry E n`,
by attaching cells, and proves `isBoundaryModel_bdryModel` (thm:boundary-model-exists); the
existence form is `exists_boundaryModel` in `Models/Main.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- The generic `n`-cell `γ_n` (blueprint def:globe-cell): the identity of `ι(D_n)`, an `n`-cell of
the `n`-globe model `D^n`. -/
def globeCell (E : GlobularExtension) (n : Nat) : (globeModel E n).val.Cell n :=
  E.cat.id (E.incl.obj n)

/-- The `n`-cell named by a morphism of presheaves `g : D^n → X` (blueprint def:globe-model-maps),
for a presheaf `X` on `E`: the image `g(γ_n)` of the generic `n`-cell, which is the Yoneda
evaluation `yonedaEval g` (def:yoneda-maps) by definition. -/
def cellOfHom {X : Presheaf E.cat} {n : Nat} (g : PresheafHom (globeModel E n).val X) :
    X.Cell n :=
  g.app _ (globeCell E n)

/-- The morphism of presheaves `x̃ : D^n → X` naming an `n`-cell `x` of a presheaf `X` on `E`
(blueprint def:globe-model-maps): the Yoneda morphism `yonedaElt x` (def:yoneda-maps), with
`x̃(f) = f^* x`. -/
def homOfCell {X : Presheaf E.cat} {n : Nat} (x : X.Cell n) :
    PresheafHom (globeModel E n).val X :=
  yonedaElt x

/-- The `n`-globe model represents `n`-cells (blueprint lem:globe-model-represents): the cell
named by the morphism naming `x` is `x`. -/
theorem cellOfHom_homOfCell {X : Presheaf E.cat} {n : Nat} (x : X.Cell n) :
    cellOfHom (homOfCell x) = x :=
  yonedaEval_elt x

/-- The `n`-globe model represents `n`-cells (blueprint lem:globe-model-represents): the morphism
naming the cell `g(γ_n)` is `g`. -/
theorem homOfCell_cellOfHom {X : Presheaf E.cat} {n : Nat}
    (g : PresheafHom (globeModel E n).val X) : homOfCell (cellOfHom g) = g :=
  yonedaElt_eval g

/-- The morphism naming an `n`-cell `x` carries the generic cell to `x`, `x̃(γ_n) = x` (blueprint
lem:globe-model-represents). -/
theorem homOfCell_globeCell {X : Presheaf E.cat} {n : Nat} (x : X.Cell n) :
    (homOfCell x).app _ (globeCell E n) = x :=
  yonedaEval_elt x

/-- Boundary models (blueprint def:boundary-model). For `n ≥ 0`, a model `S` of `E` and a boundary
datum `u` of `S` of dimension `n`, the pair `(S, u)` is a boundary model of dimension `n` if for
every model `Y` and every boundary datum `β` of `Y` of dimension `n` there is exactly one morphism
of models `g : S → Y` with `g(u) = β`. The datum `u` is the universal boundary datum. -/
structure IsBoundaryModel (S : Mod E) (n : Nat) (u : S.val.Bdry n) : Prop where
  universal : ∀ (Y : Mod E) (β : Y.val.Bdry n), ∃ g : (modelCat E).Hom S Y,
    Presheaf.Bdry.map g n u = β ∧
      ∀ g' : (modelCat E).Hom S Y, Presheaf.Bdry.map g' n u = β → g' = g

/-- The boundary inclusion `j : S → D^n` of a boundary model `(S, u)` of dimension `n` (blueprint
def:boundary-inclusion): the morphism given by the universal property of `(S, u)` for the model
`D^n` and the boundary `∂γ_n` of the generic `n`-cell, the unique morphism with `j(u) = ∂γ_n`. -/
noncomputable def bdryIncl {S : Mod E} {n : Nat} {u : S.val.Bdry n}
    (h : IsBoundaryModel S n u) : (modelCat E).Hom S (globeModel E n) :=
  (h.universal (globeModel E n) ((globeModel E n).val.bdryOf n (globeCell E n))).choose

/-- The boundary inclusion on the universal boundary datum (blueprint lem:boundary-inclusion-bdry):
the boundary inclusion `j : S → D^n` of a boundary model `(S, u)` of dimension `n` satisfies
`j(u) = ∂γ_n`. This is the existence clause of the universal property from which `j` was chosen. -/
theorem bdryIncl_bdry {S : Mod E} {n : Nat} {u : S.val.Bdry n} (h : IsBoundaryModel S n u) :
    Presheaf.Bdry.map (bdryIncl h) n u = (globeModel E n).val.bdryOf n (globeCell E n) :=
  (h.universal (globeModel E n)
    ((globeModel E n).val.bdryOf n (globeCell E n))).choose_spec.left

end HomotopyHypothesis.Model
