import HomotopyHypothesis.GlobeCylinders.GlobularCells

/-!
# Constant cells and constant homotopies

This file formalizes the first half of the subsection "Constant homotopies" of the section "The
cylinders of the globe and boundary complexes" (`sec:globecylinders-cylinders`). Let `E` be a
globular extension with composition operations `O`. For a family `χ = (χ_k)_{k ≥ 0}` of
`(k+1)`-cells `χ_k` of `D^k` and a model `Y`, the constant family `η_Y` assigns to every `k`-cell `v`
of `Y` the image `g_v(χ_k)` of `χ_k` under the morphism `g_v` naming `v` (`constFamily`); `χ` is a
*family of constant cells* if for every `m` the family `η_{D^m}` is compatible at the generic cell
`γ_m` with the identities, that is, `χ_m` runs from the conjugate of `γ_m` by `η_{D^m}` to `γ_m`
(`IsConstantCellAt`, `IsConstantCells`, blueprint `def:constant-cells`). If `χ_j` is constant for
every `j ≤ k`, then `η_Y` is compatible with the identities at every `k`-cell `y` of every model `Y`
(`isCompatibleAt_constFamily`, `lem:constant-family-compatible`): with `g = g_y`, the family `η_Y`
read along `g` is `g ∘ η_{D^k}`, so it is compatible at `γ_k` with `g` and `g`, the image under `g` of
the constancy of `χ_k` (`lem:conjugate-natural`), and `lem:compatible-transport` along `g` moves this
compatibility to `η_Y` at `g(γ_k) = y`. For a complex `Z`, the *constant datum* is
`(id_Z, id_Z, (g_{z_a}(χ_{dim z_a}))_a)` for `(Z, ∅)` in `Z` (`constDatum`, `def:constant-datum`).

Let `Θ` be a globular completion and `E` a presented extension over `Θ` with composition operations
`O` on its globular extension. For a family of constant cells and a complex `Z` closed under faces,
the constant datum of `Z` is compatible relative to every filler set (`isCompatible_constDatum`,
`lem:constant-homotopy-cells` (2)): its values at an attached cell and at the proper faces of that
cell, which are attached, are the cells of `η_Z`, so compatibility there is that of `η_Z`.

## Background

`globeModel E m` is `D^m = y(ι(D_m))`, `globeCell E m` its generic cell `γ_m`, `homOfCell v` the
morphism naming a cell `v` (`def:globe-model-maps`), and `tableRepComplex E (Table.point m)` the
representable complex of the point table, whose model is `D^m`. `Model.IsCompatibleAt O W A f₀ f₁ h v`
is compatibility of middle cells at a cell of a globular set (`def:compatible-at`), formed with the
conjugate `Model.conjugate` (`def:conjugate-along`); here `W` is the globular set of the cells of a
model and `A` a sub-presheaf of it with no cell, for `D^m` the cells of the subcomplex of `(D^m, ∅)`.
`PresheafHom.restrictAlong E.incl g` is a morphism of models `g` read as a morphism of globular
sets. `IsFaceClosed Z` (`def:face-closed-complex`), `RelComplex.emptyPair Z` (the pair
`(Z, ∅)`), `PairCylDatum`, `value`, `IsCompatible` and `IsCompatibleAtFaces` are as in the earlier
files of the chapter.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.GlobeCylinders

open CategoryTheory Globular Model FillerSet

/-! ### Constant cells and the constant datum -/

variable {E : GlobularExtension}

/-- **Families of constant cells** (blueprint `def:constant-cells`), the constant family. For a
family `χ` of `(k+1)`-cells `χ_k` of `D^k`, a model `Y` and a sub-presheaf `A` of the cells of `Y`,
the family of middle cells `η_Y` on the cells of `Y` that assigns to a `k`-cell `v` the cell
`g_v(χ_k)`, the image of `χ_k` under the morphism `g_v : D^k → Y` naming `v`. -/
def constFamily (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (Y : Mod E)
    (A : SubPresheaf (globCells Y.val)) : MiddleCells (globCells Y.val) A Y :=
  fun k v _ => (homOfCell v).app _ (χ k)

/-- **Families of constant cells** (blueprint `def:constant-cells`), the condition at one
dimension. The cell `χ_m` is constant if the family `η_{D^m}` is compatible at the generic cell `γ_m`
with the identities: `g_{γ_m}(χ_m)`, which is `χ_m`, runs from the conjugate of `γ_m` along `γ_m` by
`η_{D^m}` to `γ_m`. The subcomplex of `(D^m, ∅)` has no cell. -/
def IsConstantCellAt (O : CompositionOps E) (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1))
    (m : Nat) : Prop :=
  Model.IsCompatibleAt O (globCells (globeModel E m).val) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point m)).emptyPair.sub))
    (fun _ z => z) (fun _ z => z) (constFamily χ (globeModel E m) (globSub ((tableRepComplex E (Table.point m)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point m)).emptyPair.sub))) (globeCell E m)
    ((tableRepComplex E (Table.point m)).not_mem_emptyPair (globeCell E m))

/-- **Families of constant cells** (blueprint `def:constant-cells`). A family `χ` of
`(k+1)`-cells `χ_k` of `D^k` is a family of constant cells if `χ_m` is constant for every `m`. -/
def IsConstantCells (O : CompositionOps E) (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) :
    Prop :=
  ∀ m : Nat, IsConstantCellAt O χ m

/-- **The constant datum** (blueprint `def:constant-datum`). For a family `χ` of `(k+1)`-cells of
`D^k` and a complex `Z` over `E`, the cylinder datum `(id_Z, id_Z, x)` for `(Z, ∅)` in `Z` with
component `x_a = g_{z_a}(χ_k)` at an index `a` whose attached cell `z_a` has dimension `k`. -/
def constDatum (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (Z : CellComplex E) :
    PairCylDatum Z.emptyPair Z.model where
  bot := (modelCat E).id Z.model
  top := (modelCat E).id Z.model
  comp a _ := (homOfCell (Z.pres.cellOf a).2).app _ (χ (Z.pres.cellOf a).1)
  agree_base := rfl
  agree _ ha := False.elim ha

/-- `(g ∘ g_x)(y) = g_{g(x)}(y)`, read at a cell `y`: the naturality of the cells named by morphisms
(`comp_homOfCell`). No node of its own. -/
theorem homOfCell_map_app {X Y : Mod E} (g : (modelCat E).Hom X Y) {k j : Nat}
    (x : X.val.Cell k) (y : (globeModel E k).val.Cell j) :
    (homOfCell (g.app _ x)).app _ y = g.app _ ((homOfCell x).app _ y) :=
  (PresheafHom.congr_app (comp_homOfCell g x) _ y).symm

/-! ### Constant families are compatible -/

/-- The step of `lem:constant-family-compatible` at one dimension `k` (no node of its own): if `χ_k`
is constant and `η_{D^k}` is compatible with the identities at the proper faces of `γ_k`, then for
every model `Y`, every sub-presheaf `A` of its cells with no cell, and every `k`-cell `y` of `Y`, the
family `η_Y` is compatible at `y` with the identities. With `g = g_y`, `η_Y(g(w)) = g(η_{D^k}(w))`, so
`g` carries the conjugate of `γ_k` along `γ_k` by `η_{D^k}`, the source of `χ_k`, to the conjugate of
`g(γ_k)` along `γ_k` by `η_Y ∘ g` (`lem:conjugate-natural`, whose hypothesis is the compatibility at the
faces), and the target of `χ_k` to `g(γ_k)`: the family `η_Y ∘ g` is compatible at `γ_k` with `g` and
`g`. `lem:compatible-transport` along `g` (neither sub-presheaf has a cell) carries this to `η_Y` at
`g(γ_k) = y`. -/
theorem isCompatibleAt_constFamily_of_faces (O : CompositionOps E)
    (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (k : Nat) (hk : IsConstantCellAt O χ k)
    (hfaces : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (hv : ¬ (globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub)).mem i (gsFace (globCells (globeModel E k).val) hi ε (globeCell E k))),
      Model.IsCompatibleAt O (globCells (globeModel E k).val) (globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub)) (fun _ z => z)
        (fun _ z => z) (constFamily χ (globeModel E k) (globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub))) _ hv)
    (Y : Mod E) (A : SubPresheaf (globCells Y.val))
    (hA : ∀ (i : Nat) (v : (globCells Y.val).obj i), ¬ A.mem i v) (y : Y.val.Cell k) :
    Model.IsCompatibleAt O (globCells Y.val) A (fun _ z => z) (fun _ z => z) (constFamily χ Y A) y
      (hA k y) := by
  have hgk : (homOfCell y).app _ (globeCell E k) = y := homOfCell_globeCell y
  have hid : (homOfCell (globeCell E k)).app _ (χ k) = χ k :=
    PresheafHom.congr_app (homOfCell_cellOfHom (PresheafHom.id (globeModel E k).val)) _ (χ k)
  -- The constancy of `χ_k`: its source is the conjugate of `γ_k` by `η_{D^k}`, its target `γ_k`.
  have hsrc := Eq.trans (congrArg (globeModel E k).val.src hid.symm) hk.1
  have htgt := Eq.trans (congrArg (globeModel E k).val.tgt hid.symm) hk.2
  -- `g = g_y` carries that conjugate to the conjugate of `g(γ_k)` along `γ_k` by `η_Y ∘ g`.
  have hnat := map_conjugateUpTo (O := O) (W := globCells (globeModel E k).val)
    (A := globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub)) (homOfCell y) (f₀ := fun _ z => z) (f₁ := fun _ z => z)
    (fun _ _ _ => rfl) (h := constFamily χ (globeModel E k) (globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub))) (Nat.le_refl k)
    (Nat.le_refl k) (globeCell E k) hfaces (globeCell E k) (fun _ _ _ => rfl)
    (h' := fun i _ v _ => constFamily χ Y A i ((homOfCell y).app _ v) (hA i _))
    (fun _ _ _ _ => homOfCell_map_app (homOfCell y) _ _) k (Nat.le_refl k)
  -- So `η_Y ∘ g` is compatible at `γ_k` with `g` and `g`: its cell there is `g(χ_k)`.
  have hcg : Model.IsCompatibleAt O (globCells (globeModel E k).val)
      (globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub))
      (fun _ z => (homOfCell y).app _ z) (fun _ z => (homOfCell y).app _ z)
      (fun i v _ => constFamily χ Y A i ((homOfCell y).app _ v) (hA i _)) (globeCell E k)
      ((tableRepComplex E (Table.point k)).not_mem_emptyPair (globeCell E k)) := by
    have hcell : constFamily χ Y A k ((homOfCell y).app _ (globeCell E k)) (hA k _)
        = (homOfCell y).app _ (χ k) :=
      Eq.trans (homOfCell_map_app (homOfCell y) (globeCell E k) (χ k))
        (congrArg ((homOfCell y).app _) hid)
    refine ⟨?_, ?_⟩
    · refine Eq.trans (congrArg Y.val.src hcell) (Eq.trans (Presheaf.map_src _ (χ k)).symm ?_)
      exact Eq.trans (congrArg ((homOfCell y).app _) hsrc) hnat
    · refine Eq.trans (congrArg Y.val.tgt hcell) (Eq.trans (Presheaf.map_tgt _ (χ k)).symm ?_)
      exact congrArg ((homOfCell y).app _) htgt
  -- `lem:compatible-transport` along `g` read as a morphism of globular sets (neither sub-presheaf has
  -- a cell) carries it to `η_Y` at `g(γ_k) = y`, with the identities.
  have key : ∀ (w : Y.val.Cell k) (hw : (homOfCell y).app _ (globeCell E k) = w),
      Model.IsCompatibleAt O (globCells Y.val) A (fun _ z => z) (fun _ z => z) (constFamily χ Y A) w
        (hA k w) := by
    intro w hw
    subst hw
    exact (Model.isCompatibleAt_transport_iff (O := O) (A := A)
      (A' := globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub))
      (PresheafHom.restrictAlong E.incl (homOfCell y))
      (fun i v => ⟨fun h => absurd h ((tableRepComplex E (Table.point k)).not_mem_emptyPair v),
        fun h => absurd h (hA i _)⟩)
      (f₀ := fun _ z => z) (f₁ := fun _ z => z) (h := constFamily χ Y A)
      (f'₀ := fun _ z => (homOfCell y).app _ z) (f'₁ := fun _ z => (homOfCell y).app _ z)
      (h' := fun i v _ => constFamily χ Y A i ((homOfCell y).app _ v) (hA i _)) (globeCell E k)
      ((tableRepComplex E (Table.point k)).not_mem_emptyPair (globeCell E k)) rfl rfl rfl
      (fun _ _ _ _ => rfl)).mp hcg
  exact key y hgk

/-- `lem:constant-family-compatible` with a bound `N` on the dimension, by induction on `N`. No node
of its own. -/
theorem isCompatibleAt_constFamily_below (O : CompositionOps E)
    (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) :
    ∀ (N k : Nat), k ≤ N → (∀ j : Nat, j ≤ k → IsConstantCellAt O χ j) →
      ∀ (Y : Mod E) (A : SubPresheaf (globCells Y.val))
        (hA : ∀ (i : Nat) (v : (globCells Y.val).obj i), ¬ A.mem i v) (y : Y.val.Cell k),
        Model.IsCompatibleAt O (globCells Y.val) A (fun _ z => z) (fun _ z => z)
          (constFamily χ Y A) y (hA k y) := by
  intro N
  induction N with
  | zero =>
    intro k hk hχ Y A hA y
    exact isCompatibleAt_constFamily_of_faces O χ k (hχ k (Nat.le_refl k))
      (fun i hi => absurd (Nat.lt_of_lt_of_le hi hk) (Nat.not_lt_zero i)) Y A hA y
  | succ N ih =>
    intro k hk hχ Y A hA y
    exact isCompatibleAt_constFamily_of_faces O χ k (hχ k (Nat.le_refl k))
      (fun i hi _ _ => ih i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi hk))
        (fun j hj => hχ j (Nat.le_trans hj (Nat.le_of_lt hi))) (globeModel E k)
        (globSub ((tableRepComplex E (Table.point k)).emptyPair.cx.pres.submodelOn
        (tableRepComplex E (Table.point k)).emptyPair.sub)) (fun _ v => (tableRepComplex E (Table.point k)).not_mem_emptyPair v) _)
      Y A hA y

/-- **Constant families are compatible** (blueprint `lem:constant-family-compatible`). Let `E` be a
globular extension with composition operations `O`, `χ` a family of `(k+1)`-cells `χ_k` of `D^k`, and
`k ≥ 0` such that `χ_j` is constant for every `j ≤ k` (`def:constant-cells`). Then for every model
`Y` of `E`, every sub-presheaf `A` of the cells of `Y` with no cell, and every `k`-cell `y` of `Y`, the
family `η_Y` of `constFamily` is compatible at `y` with the identities: `g_y(χ_k)` runs from the
conjugate of `y` along `y` by `η_Y` to `y`. -/
theorem isCompatibleAt_constFamily (O : CompositionOps E)
    (χ : (k : Nat) → (globeModel E k).val.Cell (k + 1)) (k : Nat)
    (hχ : ∀ j : Nat, j ≤ k → IsConstantCellAt O χ j) (Y : Mod E) (A : SubPresheaf (globCells Y.val))
    (hA : ∀ (i : Nat) (v : (globCells Y.val).obj i), ¬ A.mem i v) (y : Y.val.Cell k) :
    Model.IsCompatibleAt O (globCells Y.val) A (fun _ z => z) (fun _ z => z) (constFamily χ Y A) y
      (hA k y) :=
  isCompatibleAt_constFamily_below O χ k k (Nat.le_refl k) hχ Y A hA y

/-! ### Compatibility of the constant datum -/

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- The value of the constant datum at an attached cell `x = z_c` is the component
`g_x(χ_{dim x})` (`lem:pair-values-unfold` (b)). No node of its own. -/
theorem value_constDatum_of_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (Z : CellComplex E.ext)
    (c : Z.pres.Idx) {k : Nat} {x : Z.model.val.Cell k} (hc : Z.pres.cellOf c = ⟨k, x⟩) :
    value hΘ Φ (constDatum χ Z) x = some ((homOfCell x).app _ (χ k)) := by
  have key : ∀ s : Σ k : Nat, Z.model.val.Cell k, s = Z.pres.cellOf c →
      value hΘ Φ (constDatum χ Z) s.2 = some ((homOfCell s.2).app _ (χ s.1)) := by
    intro s hs
    subst hs
    exact value_cellOf hΘ Φ (constDatum χ Z) c (fun h => h)
  exact key ⟨k, x⟩ hc.symm

/-- The constant datum of a complex `Z` closed under faces is compatible at every attached cell `z_b`
(a step of the proof of `lem:constant-homotopy-cells` (2); no node of its own): its values at `z_b`
and at the proper faces of `z_b`, which are attached cells, are the cells of `η_Z`
(`lem:pair-values-unfold` (b)), so compatibility at `z_b` is that of `η_Z`
(`lem:compatible-transport` with the identity of the cells of `Z`, `lem:constant-family-compatible`). -/
theorem isCompatibleAt_constDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    {Z : CellComplex E.ext} (hZ : IsFaceClosed Z) (b : Z.pres.Idx) :
    (constDatum χ Z).IsCompatibleAt O (value hΘ Φ (constDatum χ Z)) (Z.pres.cellOf b).2
      (Z.not_mem_emptyPair _) := by
  have hv := value_cellOf hΘ Φ (constDatum χ Z) b (fun h => h)
  refine ⟨_, hv, ?_⟩
  refine (Model.isCompatibleAt_transport_iff (O := O)
    (A := globSub (Z.emptyPair.cx.pres.submodelOn Z.emptyPair.sub))
    (A' := globSub (Z.emptyPair.cx.pres.submodelOn Z.emptyPair.sub))
    (PresheafHom.id (globCells Z.model.val)) (fun _ _ => Iff.rfl) (f₀ := fun _ z => z)
    (f₁ := fun _ z => z) (h := constFamily χ Z.model (globSub (Z.emptyPair.cx.pres.submodelOn
      Z.emptyPair.sub))) _ _ rfl rfl ?_ ?_).mpr
    (isCompatibleAt_constFamily O χ _ (fun j _ => hχ j) Z.model
      (globSub (Z.emptyPair.cx.pres.submodelOn Z.emptyPair.sub))
      (fun _ v => Z.not_mem_emptyPair v) (Z.pres.cellOf b).2)
  · exact congrArg (fun o => Option.getD o _) hv
  · intro i hi ε _
    refine Exists.elim (hZ b i hi ε) (fun c hc => ?_)
    exact congrArg (fun o => Option.getD o _) (value_constDatum_of_cellOf hΘ Φ χ Z c hc)

/-- **Constant cells and the constant datum**, part (2) (blueprint `lem:constant-homotopy-cells`
(2)). Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition
operations `O` on its globular extension, `Φ` a filler set on `E`, `χ` a family of constant cells and
`Z` a complex over `E` closed under faces. Then the constant datum of `Z` is compatible relative to
`Φ`: at an attached cell `z_a` and at its proper faces, which are attached cells, by
`isCompatibleAt_constDatum`. -/
theorem isCompatible_constDatum (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1)) (hχ : IsConstantCells O χ)
    {Z : CellComplex E.ext} (hZ : IsFaceClosed Z) : IsCompatible hΘ Φ (constDatum χ Z) := by
  have key : ∀ (s : Σ k : Nat, Z.model.val.Cell k) (hs : ¬ Z.emptyPair.Mem s.2),
      (∃ c, Z.pres.cellOf c = s) →
      (constDatum χ Z).IsCompatibleAt O (value hΘ Φ (constDatum χ Z)) s.2 hs := by
    intro s hs hc
    refine Exists.elim hc (fun c hc' => ?_)
    subst hc'
    exact isCompatibleAt_constDatum hΘ Φ χ hχ hZ c
  intro a _
  exact ⟨fun hz => key _ hz ⟨a, rfl⟩, fun i hi ε hy => key ⟨i, _⟩ hy (hZ a i hi ε)⟩

end HomotopyHypothesis.GlobeCylinders
