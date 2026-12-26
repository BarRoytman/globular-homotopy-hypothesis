import HomotopyHypothesis.PresentedComplexes.SumCompare
import HomotopyHypothesis.Restriction.FreeModel
import HomotopyHypothesis.Globular.RestrictCell
import HomotopyHypothesis.Models.Submodel

/-!
# Representables of a table along a morphism of globular extensions

This file formalizes the first part of the blueprint section "Representables along a morphism of
globular extensions" (`sec:presentedcomplexes-basechange`). Let `σ : E → E'` be a morphism of
globular extensions and `T` a table of width `k`. The comparison morphism
`ζ^σ_T : D^T_E → σ^* D^T_{E'}` (`repCompare`, blueprint `def:representable-comparison`) is the
morphism of models of `E` named by the main disks of `D^T_{E'}`, each read as a cell of the
restriction. It sends the generating cell of each cell of `[T]` in `D^T_E` to the generating cell
of the same cell in `D^T_{E'}` (`repCompare_tableGen`), and it exhibits `D^T_{E'}` as the free
model of `E'` on `D^T_E` along `σ` (`isFreeModel_repCompare`); these are the two parts of
`thm:representable-comparison-free`. The comparison morphism along the identity is the identity,
and along a composite it is the composite of the restricted comparison morphisms (`repCompare_id`,
`repCompare_comp`, `lem:representable-comparison-compose`). The last part defines the restriction
`σ^*A` of a sub-presheaf `A` of a model `Y` of `E'` (`restrictSub`, `def:restrict-sub`) and proves
that it is a submodel of `σ^*Y` when `A` is a submodel of `Y`
(`isClosedUnderAmalgamation_restrictSub`, `lem:restrict-sub-closed`). The section continues in
`RepImage.lean`.

The proofs are those of the blueprint. The blueprint uses inside its proofs that the
identification of the cells of `Y` with the cells of `σ^*Y`, and its reverse, commute with
restriction along the morphisms of globes; the file names the two resulting morphisms of
underlying globular sets (`cellToRestrictHom`, `cellOfRestrictHom`). The values of `ζ^σ_T` at
the main disks (`repCompare_disk`), which determine it, are the starting point of every
computation with comparison morphisms here and in later files.

## Background

Throughout, a position `i ≤ k` of a table `T` of width `k` is an element `i : Fin (T.width + 1)`,
and `T.label (Sum.inl i)` is the dimension `a_i` of the long vertex `L_i`.

The restriction `σ^*Y` of a model `Y` of `E'` (`restrictModel`, in `Restriction/Restrict.lean`,
`def:restrict-model`) is the model of `E` with `(σ^*Y)(b) = Y(σ(b))`, and `σ^*u`
(`restrictModelHom`) is the restriction of a morphism of models `u`. The identification of the
`n`-cells of `Y` with the `n`-cells of `σ^*Y` is `Presheaf.cellToRestrict`, and its reverse is
`Presheaf.cellOfRestrict` (`Globular/RestrictCell.lean`, `def:cell-to-restrict`). On paper both
are the identity; in Lean each is the restriction along a transport morphism between
`σ(ι(D_n))` and `ι(D_n)`, because these objects are equal by a proof and not by definition
(`rem:cell-to-restrict-encoding`).

A morphism of models `η : X → σ^*Z` exhibits `Z` as a free model of `E'` on `X` along `σ`
(`IsFreeModel`, in `Restriction/FreeModel.lean`, `def:free-model`) when every morphism of models
`f : X → σ^*W`, for `W` a model of `E'`, is `σ^*(u) ∘ η` for exactly one morphism of models
`u : Z → W`. The underlying globular set `globCells X` of a presheaf `X` on `E`
(`FreeModels/FreeDefs.lean`, `def:underlying-globular-set`) is its restriction along
`ι : 𝔾 → E`; its `n`-cells are the `n`-cells of `X`. A family over `T` in a globular set `W`
(`Table.IsFamily`, in `Globular/TableFamilies.lean`, `def:table-family`) is a tuple `(x_0, …, x_k)` with
`x_i` an `a_i`-cell of `W` satisfying the gluing equations `s_{b_j}(x_j) = t_{b_j}(x_{j+1})` for
`j < k`.

From `Representables.lean` (`def:table-representable`, `def:family-morphism`): the representable
`D^T_E` (`tableRep E T`) is the representable model at the vertex of the chosen globular sum of
`T` in `E` (`chosenCocone E T`, a colimit cocone by `chosenCocone_isColimit`); its main disk at
`i` (`tableDisk E T i`) is the leg of the chosen globular sum at `L_i`; `tableGen E T` is the
morphism of globular sets `[T] → D^T_E` sending a cell of `[T]` to its generating cell; and for a
globular sum `c` of `T` and a family `y` over `T` in a model `Y`, `familyMap` is the morphism of
models `⟨y⟩_c` out of the representable of the vertex of `c` that sends the leg at `L_i` to `y_i`.

A sub-presheaf `A` of a presheaf `Y` (`SubPresheaf`, in `Prerequisites/SubPresheaf.lean`,
`def:sub-presheaf`) is a family of subsets `A(b) ⊆ Y(b)` closed under restriction. It is closed
under amalgamation in `Y` (`IsClosedUnderAmalgamation`, in `Models/Submodel.lean`,
`def:submodel`) when, for every table `U` and every colimit cocone `c` under the diagram of `U`,
an element at the vertex of `c` whose restrictions along all legs of `c` lie in `A` lies itself in
`A`. When `Y` is a model, such a sub-presheaf is a submodel of `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' E'' : GlobularExtension}

/-! ### Reading cells in a restriction -/

/-- The identification of the cells of a model `Y` of `E'` with the cells of `σ^*Y`
(`def:cell-to-restrict`), as a morphism of underlying globular sets `Y → σ^*Y`. It is natural by
`lem:cell-to-restrict-globe`. -/
def cellToRestrictHom (σ : GlobularFunctor E E') (Y : Mod E') :
    PresheafHom (globCells Y.val) (globCells (restrictModel σ Y).val) where
  app _ y := Presheaf.cellToRestrict σ Y.val y
  naturality g y := (Presheaf.cellToRestrict_restrict_incl σ Y.val g y).symm

/-- The component of `cellToRestrictHom` in dimension `n` is the identification of
`def:cell-to-restrict`; the equation holds by definition. -/
theorem cellToRestrictHom_app (σ : GlobularFunctor E E') (Y : Mod E') {n : Nat}
    (y : Y.val.Cell n) : (cellToRestrictHom σ Y).app n y = Presheaf.cellToRestrict σ Y.val y :=
  rfl

/-- The reverse identification of `def:cell-to-restrict`, reading the cells of `σ^*Y` as cells of
`Y`, as a morphism of underlying globular sets `σ^*Y → Y`. It is natural because it is inverse to
the identification (`lem:cell-to-restrict-inv`), which is natural
(`lem:cell-to-restrict-globe`). -/
def cellOfRestrictHom (σ : GlobularFunctor E E') (Y : Mod E') :
    PresheafHom (globCells (restrictModel σ Y).val) (globCells Y.val) where
  app _ x := Presheaf.cellOfRestrict σ Y.val x
  naturality g x := by
    refine Presheaf.cellToRestrict_injective σ Y.val ?_
    refine Eq.trans (Presheaf.cellToRestrict_cellOfRestrict σ Y.val _) ?_
    refine Eq.trans ?_ (Presheaf.cellToRestrict_restrict_incl σ Y.val g _)
    rw [Presheaf.cellToRestrict_cellOfRestrict σ Y.val x]
    rfl

/-- A family over a table `T` in a model `Y` of `E'`, read cell by cell in `σ^*Y`, is a family over
`T` in `σ^*Y` (`lem:table-family-natural` (a) applied to `cellToRestrictHom`). This is the step
of the proof of `def:representable-comparison` that makes the construction well defined. -/
theorem isFamily_cellToRestrict {T : Table} (σ : GlobularFunctor E E') (Y : Mod E')
    {y : (i : Fin (T.width + 1)) → Y.val.Cell (T.label (Sum.inl i))}
    (hy : T.IsFamily (globCells Y.val) y) :
    T.IsFamily (globCells (restrictModel σ Y).val)
      (fun i => Presheaf.cellToRestrict σ Y.val (y i)) :=
  T.isFamily_map (cellToRestrictHom σ Y) hy

/-! ### The comparison morphism -/

/-- The comparison morphism of a representable (`def:representable-comparison`). For a morphism of
globular extensions `σ : E → E'` and a table `T` of width `k`, it is the morphism of models of `E`
`ζ^σ_T = ⟨m'_0, …, m'_k⟩ : D^T_E → σ^* D^T_{E'}` named (`def:family-morphism`) by the main disks
`m'_i` of `D^T_{E'}`, each read as a cell of `σ^* D^T_{E'}`. -/
noncomputable def repCompare (σ : GlobularFunctor E E') (T : Table) :
    (modelCat E).Hom (tableRep E T) (restrictModel σ (tableRep E' T)) :=
  familyMap (chosenCocone_isColimit E T) (restrictModel σ (tableRep E' T))
    (fun i => Presheaf.cellToRestrict σ (tableRep E' T).val (tableDisk E' T i))
    (isFamily_cellToRestrict σ (tableRep E' T)
      (isFamily_legs (c := chosenCocone E' T) (tableRep E' T) ((modelCat E').id _)))

/-- For every position `i ≤ k`, the comparison morphism `ζ^σ_T` sends the main disk of `D^T_E` at
`i` to the main disk of `D^T_{E'}` at `i`, read in `σ^* D^T_{E'}` (proof of
`def:representable-comparison`, by `thm:table-representable-families` (b)). These values
determine `ζ^σ_T` (`thm:table-representable-families` (c)). -/
theorem repCompare_disk (σ : GlobularFunctor E E') (T : Table) (i : Fin (T.width + 1)) :
    (repCompare σ T).app _ (tableDisk E T i)
      = Presheaf.cellToRestrict σ (tableRep E' T).val (tableDisk E' T i) :=
  familyMap_leg (chosenCocone_isColimit E T) _ _ _ i

/-- The comparison morphism fixes the generating cells (`thm:representable-comparison-free` (a)).
Let `σ : E → E'` be a morphism of globular extensions, `T` a table, `n ≥ 0` and `e` an `n`-cell of
`[T]`. Then `ζ^σ_T` sends the generating cell of `e` in `D^T_E` to the generating cell of `e` in
`D^T_{E'}`, read as an `n`-cell of `σ^* D^T_{E'}`. -/
theorem repCompare_tableGen (σ : GlobularFunctor E E') (T : Table) {n : Nat} (e : T.Cells n) :
    (repCompare σ T).app _ ((tableGen E T).app n e)
      = Presheaf.cellToRestrict σ (tableRep E' T).val ((tableGen E' T).app n e) := by
  -- As functions of `e`, both sides are morphisms of globular sets `[T] → σ^* D^T_{E'}`; they
  -- agree at the main disks of `[T]`, hence everywhere (`lem:table-family-hom` (b)).
  have h : PresheafHom.comp (PresheafHom.restrictAlong E.incl (repCompare σ T)) (tableGen E T)
      = PresheafHom.comp (cellToRestrictHom σ (tableRep E' T)) (tableGen E' T) := by
    refine T.hom_ext_disk _ _ (fun i => ?_)
    show (repCompare σ T).app _ ((tableGen E T).app _ (T.disk i))
      = Presheaf.cellToRestrict σ (tableRep E' T).val ((tableGen E' T).app _ (T.disk i))
    rw [tableGen_disk, tableGen_disk]
    exact repCompare_disk σ T i
  exact PresheafHom.congr_app h n e

/-- The representable over the target is free on the representable over the source
(`thm:representable-comparison-free` (b)). Let `σ : E → E'` be a morphism of globular extensions
and `T` a table. Then the comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}` exhibits `D^T_{E'}` as
a free model of `E'` on `D^T_E` along `σ`: for every model `W` of `E'` and every morphism of models
`f : D^T_E → σ^* W` there is exactly one morphism of models `f' : D^T_{E'} → W` with
`σ^*(f') ∘ ζ^σ_T = f`. -/
theorem isFreeModel_repCompare (σ : GlobularFunctor E E') (T : Table) :
    IsFreeModel σ (repCompare σ T) := by
  intro W f
  -- Step 1 of the blueprint proof: the cells `f(m_i)`, read in `W` through the reverse
  -- identification, form a family `y` over `T` in `W`; `f'` is the morphism `⟨y⟩` it names.
  have hfam : T.IsFamily (globCells W.val)
      (fun i => Presheaf.cellOfRestrict σ W.val (f.app _ (tableDisk E T i))) :=
    T.isFamily_map (cellOfRestrictHom σ W)
      (isFamily_legs (c := chosenCocone E T) (restrictModel σ W) f)
  refine ⟨familyMap (chosenCocone_isColimit E' T) W _ hfam, ?_, fun u' hu' => ?_⟩
  -- Step 2, existence: `σ^*(f') ∘ ζ^σ_T` and `f` agree at the main disks of `D^T_E`
  -- (`lem:cell-to-restrict-map`, `lem:cell-to-restrict-inv`), hence are equal.
  · refine hom_ext_legs (chosenCocone_isColimit E T) _ _ (fun i => ?_)
    show (restrictModelHom σ (familyMap (chosenCocone_isColimit E' T) W _ hfam)).app _
        ((repCompare σ T).app _ (tableDisk E T i)) = f.app _ (tableDisk E T i)
    rw [repCompare_disk]
    refine Eq.trans (Presheaf.cellToRestrict_map σ _ (tableDisk E' T i)) ?_
    have hleg : (familyMap (chosenCocone_isColimit E' T) W _ hfam).app _ (tableDisk E' T i)
        = Presheaf.cellOfRestrict σ W.val (f.app _ (tableDisk E T i)) :=
      familyMap_leg (chosenCocone_isColimit E' T) W _ hfam i
    rw [hleg]
    exact Presheaf.cellToRestrict_cellOfRestrict σ W.val _
  -- Step 3, uniqueness: a second factorization `u'` agrees with `f'` at the main disks of
  -- `D^T_{E'}`, because the identification of cells is injective (`lem:cell-to-restrict-inv`).
  · refine hom_ext_legs (chosenCocone_isColimit E' T) _ _ (fun i => ?_)
    show u'.app _ (tableDisk E' T i)
      = (familyMap (chosenCocone_isColimit E' T) W _ hfam).app _ (tableDisk E' T i)
    refine Eq.trans ?_ (familyMap_leg (chosenCocone_isColimit E' T) W _ hfam i).symm
    refine Presheaf.cellToRestrict_injective σ W.val ?_
    refine Eq.trans (Presheaf.cellToRestrict_map σ u' (tableDisk E' T i)).symm ?_
    refine Eq.trans ?_ (Presheaf.cellToRestrict_cellOfRestrict σ W.val _).symm
    have hdisk : (restrictModelHom σ u').app _ ((repCompare σ T).app _ (tableDisk E T i))
        = f.app _ (tableDisk E T i) :=
      PresheafHom.congr_app hu' _ (tableDisk E T i)
    rw [← repCompare_disk]
    exact hdisk

/-- Comparison morphisms along identities (`lem:representable-comparison-compose` (a)). For every
globular extension `E` and every table `T`, the comparison morphism of `D^T_E` along the identity
morphism of `E` is the identity morphism of `D^T_E`. The restriction of `D^T_E` along the identity
is `D^T_E` by definition, so the two sides have the same type. -/
theorem repCompare_id (T : Table) :
    repCompare (GlobularFunctor.id E) T = (modelCat E).id (tableRep E T) :=
  hom_ext_legs (chosenCocone_isColimit E T) _ _ (fun i =>
    Eq.trans (repCompare_disk (GlobularFunctor.id E) T i)
      (Presheaf.cellToRestrict_id E (tableRep E T).val (tableDisk E T i)))

/-- Comparison morphisms along composites (`lem:representable-comparison-compose` (b)). For
morphisms of globular extensions `σ : E → E'` and `τ : E' → E''` and a table `T`,
`ζ^{τ∘σ}_T = σ^*(ζ^τ_T) ∘ ζ^σ_T` as morphisms of models from `D^T_E` to
`(τ∘σ)^* D^T_{E''} = σ^*(τ^* D^T_{E''})`. Here `GlobularFunctor.comp τ σ` is `τ ∘ σ`, and the
restriction along it is the restriction along `τ` followed by the restriction along `σ` by
definition. -/
theorem repCompare_comp (σ : GlobularFunctor E E') (τ : GlobularFunctor E' E'') (T : Table) :
    repCompare (GlobularFunctor.comp τ σ) T
      = (modelCat E).comp (restrictModelHom σ (repCompare τ T)) (repCompare σ T) := by
  refine hom_ext_legs (chosenCocone_isColimit E T) _ _ (fun i => ?_)
  show (repCompare (GlobularFunctor.comp τ σ) T).app _ (tableDisk E T i)
    = (restrictModelHom σ (repCompare τ T)).app _ ((repCompare σ T).app _ (tableDisk E T i))
  rw [repCompare_disk, repCompare_disk]
  -- Both sides send the main disk at `i` to the main disk of `D^T_{E''}` at `i`, read along `τ`
  -- and then along `σ` (`lem:cell-to-restrict-map`, `lem:cell-to-restrict-comp`).
  refine Eq.trans ?_ (Presheaf.cellToRestrict_map σ (repCompare τ T) (tableDisk E' T i)).symm
  rw [repCompare_disk]
  exact Presheaf.cellToRestrict_comp τ σ (tableRep E'' T).val (tableDisk E'' T i)

/-! ### Restricting sub-presheaves -/

/-- The restriction of a sub-presheaf (`def:restrict-sub`). For a morphism of globular extensions
`σ : E → E'`, a model `Y` of `E'` and a sub-presheaf `A` of `Y`, it is the sub-presheaf `σ^* A` of
`σ^* Y` given at an object `b` of `E` by `(σ^* A)(b) = A(σ(b)) ⊆ Y(σ(b)) = (σ^* Y)(b)`. -/
def restrictSub (σ : GlobularFunctor E E') {Y : Mod E'} (A : SubPresheaf Y.val) :
    SubPresheaf (restrictModel σ Y).val where
  mem b y := A.mem (σ.obj b) y
  restrict_mem f _ h := A.restrict_mem (σ.functor.map f) h

/-- An element lies in `σ^* A` at `b` exactly when it lies in `A` at `σ(b)`; the equivalence holds
by definition (`def:restrict-sub`). -/
theorem mem_restrictSub (σ : GlobularFunctor E E') {Y : Mod E'} (A : SubPresheaf Y.val)
    (b : E.cat.Obj) (y : (restrictModel σ Y).val.obj b) :
    (restrictSub σ A).mem b y ↔ A.mem (σ.obj b) y := Iff.rfl

/-- The restriction of a submodel is a submodel (`lem:restrict-sub-closed`). Let `σ : E → E'` be a
morphism of globular extensions, `Y` a model of `E'` and `A` a submodel of `Y`. Then `σ^* A` is a
submodel of `σ^* Y`. Submodels are encoded as sub-presheaves closed under amalgamation. -/
theorem isClosedUnderAmalgamation_restrictSub (σ : GlobularFunctor E E') {Y : Mod E'}
    {A : SubPresheaf Y.val} (hA : IsClosedUnderAmalgamation Y.val A) :
    IsClosedUnderAmalgamation (restrictModel σ Y).val (restrictSub σ A) := by
  intro T c hc x hx
  -- Steps 1 and 3 of the blueprint proof: the image cocone `σ_* c` is a colimit cocone
  -- (`lem:image-cocone`), and closure of `A` at `σ_* c` reduces the claim to the restrictions of
  -- `x` along its legs `σ(c_v)`.
  refine hA T (σ.mapCocone c) (σ.mapCocone_isColimit hc) x (fun v => ?_)
  -- Step 2: the restriction of `x` along `c_v` in `σ^* Y`, read in `Y`, lies in `A`, since the
  -- reverse identification is a restriction (`rem:cell-to-restrict-encoding`).
  have hmem : A.mem _ (Presheaf.cellOfRestrict σ Y.val
      ((restrictModel σ Y).val.restrict (c.leg v) x)) :=
    A.restrict_mem _ (hx v)
  -- That cell is the restriction of `x` along the image cell `σ(c_v)` in `Y`
  -- (`lem:cell-to-restrict-restrict-cell`, `lem:cell-to-restrict-inv`).
  have heq : Presheaf.cellOfRestrict σ Y.val ((restrictModel σ Y).val.restrict (c.leg v) x)
      = Y.val.restrict (σ.cell (c.leg v)) x :=
    Eq.trans (congrArg (Presheaf.cellOfRestrict σ Y.val)
        (Presheaf.cellToRestrict_restrict_cell σ Y.val (c.leg v) x).symm)
      (Presheaf.cellOfRestrict_cellToRestrict σ Y.val _)
  exact Eq.subst (motive := fun z => A.mem _ z) heq hmem

end HomotopyHypothesis.Model
