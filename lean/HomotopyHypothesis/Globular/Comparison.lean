import HomotopyHypothesis.Globular.ThetaZero

/-!
# The comparison morphism from Θ₀ to a globular extension

This file formalizes the subsection "Comparison with a globular extension"
(`sec:theta-zero-compare`) of the blueprint section on the globular extension `Θ₀`: blueprint
`def:chosen-cocone` to `def:compare`. For a globular extension `E` it constructs the comparison
morphism `Φ_E : Θ₀ → E` (`compareGlobular E`), the existence half of the statement that `Θ₀` is a
globular completion.

Each table `T` gets a chosen colimit cocone `c^E_T` under `ι_E ∘ T` with vertex `|T|_E`
(`chosenCocone`). For a table of width zero it is the width-zero cocone, whose vertex is the globe
itself, so that `Φ_E` commutes with the functors from the globes as an equation of functors
(blueprint `rem:chosen-point`); the case distinction is made on a natural number equal to the width
(`chosenCoconeAux`), so that the chosen cocone of a point table is the width-zero cocone by
definition (`chosenCocone_point`). A cell `[X, y]` of `T` lifts to the cell
`lift^E_T [X, y] = c^E_T(X) ∘ ι_E(y)` of `E` at `|T|_E` (`liftCell`, blueprint `def:lift-cell`). A
morphism `φ : S → T` of `Θ₀` goes to the mediating morphism `Φ_E(φ) : |S|_E → |T|_E` out of `c^E_S`
into the cocone `d^E_φ` whose leg at a long vertex `L_i` is the lift of `φ[L_i, id]`
(`compareCocone`, `compareMap`, blueprint `def:compare-map`). The proofs are those of the blueprint.

Some declarations have no blueprint node of their own. `compareMap_leg` is the defining equation of
`Φ_E(φ)` at the long vertices. `Table.cell_short` is the equation
`[L_j, id ∘ σ] = [L_{j+1}, id ∘ τ]` in the proof of blueprint `def:compare-map`. `liftCell_cell`,
`compareFunctor_obj` and `compareFunctor_map` are unfolding equations, and
`chosenCoconeAux_isColimit` is the case split of the proof of blueprint `lem:chosen-cocone-colimit`.

## Background

Recall from `Globular/ThetaZero.lean` that `Θ₀` (`thetaZero`, blueprint `def:theta-zero`) has the
tables as objects and the morphisms `φ : S → T` of globular sets between their globular sets as
morphisms (`thetaZeroCat`), that the cells of a table `T` are the classes `[X, y]` (`T.cell X y`) of
a vertex `X` and a morphism `y : D_n → D_{T(X)}` of the globes, and that `tautCocone T` is the
tautological cocone of `T`, with legs `t_{T,X}` (`tautLeg T X`, blueprint `def:taut-cocone`). Recall
from `Globular/Extension.lean` that `zeroCocone` is the width-zero cocone of blueprint
`def:zero-cocone`. A cocone `c` has vertex `c.pt` and legs `c.leg X`, and for a colimit `hc`,
`hc.desc d` is the mediating morphism into a cocone `d` (blueprint `def:colimit`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The chosen cocone of a table `T` in `E` (blueprint `def:chosen-cocone`), defined by cases on a
natural number `w` equal to the width of `T`: the width-zero cocone (blueprint `def:zero-cocone`) if
`w = 0`, and otherwise a colimit cocone chosen by the axiom of choice among those that exist by
blueprint `def:globular-extension`. The chosen cocone itself is the case `w = width(T)`
(`chosenCocone`). -/
noncomputable def chosenCoconeAux (E : GlobularExtension) (T : Table) :
    (w : Nat) → T.width = w → Cocone (Functor.comp E.incl T.functor)
  | 0, h => zeroCocone E.incl T h
  | _ + 1, _ => Classical.choose (E.table_colimit T)

/-- The cocone `chosenCoconeAux E T w h` is a colimit of `ι_E ∘ T`: at width zero it is the
width-zero cocone, a colimit by blueprint `lem:point-colimit`, and at positive width it was chosen
among the colimit cocones. This is the case split of the proof of blueprint
`lem:chosen-cocone-colimit`; it has no node of its own. -/
theorem chosenCoconeAux_isColimit (E : GlobularExtension) (T : Table) :
    ∀ (w : Nat) (h : T.width = w), IsColimit (chosenCoconeAux E T w h)
  | 0, h => zeroCocone_isColimit E.incl T h
  | _ + 1, _ => Classical.choose_spec (E.table_colimit T)

/-- The chosen cocone `c^E_T` of a table `T` in a globular extension `E` (blueprint
`def:chosen-cocone`), with vertex `|T|_E`. -/
noncomputable def chosenCocone (E : GlobularExtension) (T : Table) :
    Cocone (Functor.comp E.incl T.functor) :=
  chosenCoconeAux E T T.width rfl

/-- The chosen cocones are colimits (blueprint `lem:chosen-cocone-colimit`): for a globular
extension `E` and a table `T`, the chosen cocone `c^E_T` is a colimit of `ι_E ∘ T`. -/
theorem chosenCocone_isColimit (E : GlobularExtension) (T : Table) :
    IsColimit (chosenCocone E T) :=
  chosenCoconeAux_isColimit E T T.width rfl

/-- The chosen cocone of a point table (blueprint `lem:chosen-cocone-point`): for a globular
extension `E` and `n ≥ 0`, the chosen cocone of the point table `⟨n⟩` is the width-zero cocone of
`⟨n⟩`, with vertex `ι_E(D_n)` and only leg `ι_E(id_{D_n})`. It holds by definition. -/
theorem chosenCocone_point (E : GlobularExtension) (n : Nat) :
    chosenCocone E (Table.point n) = zeroCocone E.incl (Table.point n) rfl := rfl

/-- Lifting the cells of a table (blueprint `def:lift-cell`): for a globular extension `E` and a
table `T`, the map `lift^E_T` from the `n`-cells of `T` to the `n`-cells of `E` at `|T|_E` with
`lift^E_T [X, y] = c^E_T(X) ∘ ι_E(y)`. It is well defined by the cocone condition of `c^E_T`, as in
the blueprint proof. -/
noncomputable def liftCell (E : GlobularExtension) (T : Table) {n : Nat} :
    T.Cells n → E.Cell n (chosenCocone E T).pt :=
  Quot.lift (fun r => E.cat.comp ((chosenCocone E T).leg r.1) (E.incl.map r.2)) (by
    intro r r' h
    cases h with
    | edge e y =>
      -- The cocone condition of `c^E_T` at the path consisting of the edge `e` alone.
      have hc : E.cat.comp ((chosenCocone E T).leg _) (E.incl.map (T.edgeHom e))
          = (chosenCocone E T).leg _ :=
        Eq.trans (congrArg (fun g => E.cat.comp ((chosenCocone E T).leg _) (E.incl.map g))
          (T.mapPath_edge e).symm)
          ((chosenCocone E T).leg_comp (Path.cons e (Path.nil (G := Zigzag.graph T.width) _)))
      show E.cat.comp ((chosenCocone E T).leg _) (E.incl.map y)
        = E.cat.comp ((chosenCocone E T).leg _) (E.incl.map (Globe.comp (T.edgeHom e) y))
      refine Eq.trans ?_ (congrArg (fun t => E.cat.comp ((chosenCocone E T).leg _) t)
        (E.incl.map_comp (T.edgeHom e) y)).symm
      refine Eq.trans ?_ (E.cat.assoc _ _ _)
      exact congrArg (fun t => E.cat.comp t (E.incl.map y)) hc.symm)

/-- For a vertex `X` of a table `T` and a morphism `y : D_n → D_{T(X)}` of the globes,
`lift^E_T [X, y] = c^E_T(X) ∘ ι_E(y)` (unfolding equation of blueprint `def:lift-cell`; no node of
its own). -/
theorem liftCell_cell (E : GlobularExtension) (T : Table) {n : Nat} (X : Zigzag.Vert T.width)
    (y : Globe.Hom n (T.label X)) :
    liftCell E T (T.cell X y) = E.cat.comp ((chosenCocone E T).leg X) (E.incl.map y) := rfl

/-- Lifting commutes with restriction (blueprint `lem:lift-cell-restrict`): for a globular extension
`E`, a table `T`, a morphism `f : D_m → D_n` of the globes and an `n`-cell `x` of `T`,
`lift^E_T(T(f)(x)) = lift^E_T(x) ∘ ι_E(f)`. -/
theorem liftCell_restrict (E : GlobularExtension) (T : Table) {m n : Nat} (f : Globe.Hom m n)
    (x : T.Cells n) :
    liftCell E T (T.restrictCell f x) = E.cat.comp (liftCell E T x) (E.incl.map f) := by
  induction x using Quot.ind with
  | mk r =>
    show E.cat.comp ((chosenCocone E T).leg r.1) (E.incl.map (Globe.comp r.2 f))
      = E.cat.comp (E.cat.comp ((chosenCocone E T).leg r.1) (E.incl.map r.2)) (E.incl.map f)
    refine Eq.trans (congrArg (fun t => E.cat.comp ((chosenCocone E T).leg r.1) t)
      (E.incl.map_comp r.2 f)) ?_
    exact (E.cat.assoc _ _ _).symm

/-- For a table `S` and `j < width(S)`, with `σ = S(λ_j)` and `τ = S(ρ_j)` the morphisms of the
globes at the two edges `λ_j : S_j → L_j` and `ρ_j : S_j → L_{j+1}` out of the short vertex `S_j`
(`Zigzag.Edge.left j`, `Zigzag.Edge.right j`), the cells `[L_j, id ∘ σ]` and
`[L_{j+1}, id ∘ τ]` of `S` are equal; both are `[S_j, id]`. This is the chain of equations in the
proof of blueprint `def:compare-map`; it has no node of its own. -/
theorem Table.cell_short (S : Table) (j : Fin S.width) :
    S.cell (Sum.inl j.castSucc)
        (Globe.comp (Globe.id _) (S.edgeHom (Zigzag.Edge.left j)))
      = S.cell (Sum.inl j.succ) (Globe.comp (Globe.id _) (S.edgeHom (Zigzag.Edge.right j))) := by
  refine Eq.trans (congrArg (S.cell _) (Globe.id_comp _ _ _)) ?_
  refine Eq.trans (congrArg (S.cell _) (Globe.comp_id _ _ _).symm) ?_
  refine Eq.trans (S.cell_edge (Zigzag.Edge.left j) (Globe.id _)).symm ?_
  refine Eq.trans (S.cell_edge (Zigzag.Edge.right j) (Globe.id _)) ?_
  refine Eq.trans (congrArg (S.cell _) (Globe.comp_id _ _ _)) ?_
  exact congrArg (S.cell _) (Globe.id_comp _ _ _).symm

/-- The cocone `d^E_φ` of a morphism `φ : S → T` of `Θ₀` (blueprint `def:compare-map`): the cocone
under `ι_E ∘ S` with vertex `|T|_E` given by its long legs `d^E_φ(L_i) = lift^E_T(φ[L_i, id])`
(blueprint `def:cocone-of-long`). The gluing equation at a short vertex is `Table.cell_short`, read
through `φ` and `lift^E_T`. -/
noncomputable def compareCocone (E : GlobularExtension) {S T : Table}
    (φ : thetaZeroCat.Hom S T) : Cocone (Functor.comp E.incl S.functor) :=
  coconeOfLong E.incl S (chosenCocone E T).pt
    (fun i => liftCell E T (φ.app _ (S.cell (Sum.inl i) (Globe.id _))))
    (fun j => by
      refine Eq.trans (liftCell_restrict E T _ _).symm ?_
      refine Eq.trans (congrArg (liftCell E T) (φ.naturality _ _).symm) ?_
      refine Eq.trans ?_ (liftCell_restrict E T _ _)
      refine Eq.trans ?_ (congrArg (liftCell E T) (φ.naturality _ _))
      exact congrArg (fun z => liftCell E T (φ.app _ z)) (S.cell_short j))

/-- The comparison `Φ_E(φ) : |S|_E → |T|_E` of a morphism `φ : S → T` of `Θ₀` (blueprint
`def:compare-map`): the mediating morphism out of the colimit `c^E_S` into the cocone `d^E_φ`. -/
noncomputable def compareMap (E : GlobularExtension) {S T : Table}
    (φ : thetaZeroCat.Hom S T) : E.cat.Hom (chosenCocone E S).pt (chosenCocone E T).pt :=
  (chosenCocone_isColimit E S).desc (compareCocone E φ)

/-- For a morphism `φ : S → T` of `Θ₀` and a long vertex `L_i` of `S`,
`Φ_E(φ) ∘ c^E_S(L_i) = lift^E_T(φ[L_i, id])`. This is the defining equation of `Φ_E(φ)` at the long
vertices (blueprint `def:compare-map`; no node of its own). -/
theorem compareMap_leg (E : GlobularExtension) {S T : Table} (φ : thetaZeroCat.Hom S T)
    (i : Fin (S.width + 1)) :
    E.cat.comp (compareMap E φ) ((chosenCocone E S).leg (Sum.inl i))
      = liftCell E T (φ.app _ (S.cell (Sum.inl i) (Globe.id _))) :=
  (chosenCocone_isColimit E S).desc_leg (compareCocone E φ) (Sum.inl i)

/-- The comparison carries lifted cells to lifted cells (blueprint `lem:compare-lift-cell`): for a
globular extension `E`, a morphism `φ : S → T` of `Θ₀` and an `n`-cell `x` of `S`,
`Φ_E(φ) ∘ lift^E_S(x) = lift^E_T(φ(x))`. -/
theorem compareMap_liftCell (E : GlobularExtension) {S T : Table} (φ : thetaZeroCat.Hom S T)
    {n : Nat} (x : S.Cells n) :
    E.cat.comp (compareMap E φ) (liftCell E S x) = liftCell E T (φ.app n x) := by
  induction x using Quot.ind with
  | mk r =>
    cases r with
    | mk X y =>
      show E.cat.comp (compareMap E φ) (E.cat.comp ((chosenCocone E S).leg X) (E.incl.map y))
        = liftCell E T (φ.app n (S.cell X y))
      refine Eq.trans (E.cat.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => E.cat.comp t (E.incl.map y))
        ((chosenCocone_isColimit E S).desc_leg (compareCocone E φ) X)) ?_
      cases X with
      | inl i =>
        show E.cat.comp (liftCell E T (φ.app _ (S.cell (Sum.inl i) (Globe.id _)))) (E.incl.map y)
          = liftCell E T (φ.app n (S.cell (Sum.inl i) y))
        refine Eq.trans (liftCell_restrict E T y _).symm ?_
        refine Eq.trans (congrArg (liftCell E T) (φ.naturality y _).symm) ?_
        exact congrArg (fun z => liftCell E T (φ.app n (S.cell (Sum.inl i) z)))
          (Globe.id_comp _ _ y)
      | inr j =>
        show E.cat.comp (E.cat.comp (liftCell E T (φ.app _ (S.cell (Sum.inl j.castSucc)
            (Globe.id _)))) (E.incl.map (S.edgeHom (Zigzag.Edge.left j)))) (E.incl.map y)
          = liftCell E T (φ.app n (S.cell (Sum.inr j) y))
        refine Eq.trans (E.cat.assoc _ _ _) ?_
        refine Eq.trans (congrArg (fun t => E.cat.comp _ t)
          (E.incl.map_comp (S.edgeHom (Zigzag.Edge.left j)) y).symm) ?_
        refine Eq.trans (liftCell_restrict E T _ _).symm ?_
        refine Eq.trans (congrArg (liftCell E T) (φ.naturality _ _).symm) ?_
        refine congrArg (fun z => liftCell E T (φ.app n z)) ?_
        refine Eq.trans (congrArg (S.cell _) (Globe.id_comp _ _ _)) ?_
        exact (S.cell_edge (Zigzag.Edge.left j) y).symm

/-- The comparison preserves identities (blueprint `lem:compare-functorial`): for a globular
extension `E` and a table `T`, `Φ_E(id_T) = id_{|T|_E}`. -/
theorem compareMap_id (E : GlobularExtension) (T : Table) :
    compareMap E (thetaZeroCat.id T) = E.cat.id (chosenCocone E T).pt := by
  refine cocone_hom_ext_long E.incl T (chosenCocone_isColimit E T) _ _ (fun i => ?_)
  refine Eq.trans (compareMap_leg E (thetaZeroCat.id T) i) ?_
  show E.cat.comp ((chosenCocone E T).leg (Sum.inl i)) (E.incl.map (Globe.id _))
    = E.cat.comp (E.cat.id _) ((chosenCocone E T).leg (Sum.inl i))
  have h1 : E.incl.map (Globe.id (T.label (Sum.inl i))) = E.cat.id _ := E.incl.map_id _
  refine Eq.trans (congrArg (fun t => E.cat.comp ((chosenCocone E T).leg (Sum.inl i)) t) h1) ?_
  exact Eq.trans (E.cat.comp_id _) (E.cat.id_comp _).symm

/-- The comparison preserves composites (blueprint `lem:compare-functorial`): for a globular
extension `E` and morphisms `φ : S → T` and `ψ : T → U` of `Θ₀`, `Φ_E(ψ ∘ φ) = Φ_E(ψ) ∘ Φ_E(φ)`. -/
theorem compareMap_comp (E : GlobularExtension) {S T U : Table} (ψ : thetaZeroCat.Hom T U)
    (φ : thetaZeroCat.Hom S T) :
    compareMap E (thetaZeroCat.comp ψ φ) = E.cat.comp (compareMap E ψ) (compareMap E φ) := by
  refine cocone_hom_ext_long E.incl S (chosenCocone_isColimit E S) _ _ (fun i => ?_)
  refine Eq.trans (compareMap_leg E (thetaZeroCat.comp ψ φ) i) ?_
  refine Eq.trans ?_ (E.cat.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun t => E.cat.comp (compareMap E ψ) t)
    (compareMap_leg E φ i)).symm
  exact (compareMap_liftCell E ψ _).symm

/-- The comparison functor `Φ_E : Θ₀ → E` (blueprint `def:compare-functor`): it sends a table `T` to
`|T|_E` and a morphism `φ` to `Φ_E(φ)`. -/
noncomputable def compareFunctor (E : GlobularExtension) : Functor thetaZero.cat E.cat where
  obj T := (chosenCocone E T).pt
  map φ := compareMap E φ
  map_id T := compareMap_id E T
  map_comp ψ φ := compareMap_comp E ψ φ

/-- The comparison functor sends a table `T` to `|T|_E` (unfolding equation of blueprint
`def:compare-functor`; no node of its own). -/
theorem compareFunctor_obj (E : GlobularExtension) (T : Table) :
    (compareFunctor E).obj T = (chosenCocone E T).pt := rfl

/-- The comparison functor sends a morphism `φ` of `Θ₀` to `Φ_E(φ)` (unfolding equation of blueprint
`def:compare-functor`; no node of its own). -/
theorem compareFunctor_map (E : GlobularExtension) {S T : Table} (φ : thetaZeroCat.Hom S T) :
    (compareFunctor E).map φ = compareMap E φ := rfl

/-- The comparison on the morphisms of the globes (blueprint `lem:compare-globes`): for a globular
extension `E` and a morphism `g : D_n → D_m` of the globes, `Φ_E(ι_{Θ₀}(g)) = ι_E(g)`. -/
theorem compareMap_pointMap (E : GlobularExtension) {n m : Nat} (g : Globe.Hom n m) :
    compareMap E (pointMap g) = E.incl.map g := by
  refine cocone_hom_ext_long E.incl (Table.point n) (chosenCocone_isColimit E (Table.point n))
    _ _ (fun i => ?_)
  refine Eq.trans (compareMap_leg E (pointMap g) i) ?_
  match i with
  | ⟨0, _⟩ =>
    show E.cat.comp (E.incl.map (Globe.id m)) (E.incl.map (Globe.comp g (Globe.id n)))
      = E.cat.comp (E.incl.map g) (E.incl.map (Globe.id n))
    have hm : E.incl.map (Globe.id m) = E.cat.id _ := E.incl.map_id m
    have hn : E.incl.map (Globe.id n) = E.cat.id _ := E.incl.map_id n
    refine Eq.trans (congrArg (fun t => E.cat.comp t _) hm) ?_
    refine Eq.trans (E.cat.id_comp _) ?_
    refine Eq.trans (congrArg (fun t => E.incl.map t) (Globe.comp_id _ _ g)) ?_
    refine Eq.trans (E.cat.comp_id _).symm ?_
    exact congrArg (fun t => E.cat.comp (E.incl.map g) t) hn.symm
  | ⟨k + 1, hk⟩ => exact absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero k)

/-- The comparison commutes with the globes (blueprint `lem:compare-globes`): for a globular
extension `E`, `Φ_E ∘ ι_{Θ₀} = ι_E` as an equation of functors from the globes to `E`. -/
theorem compare_globes (E : GlobularExtension) :
    Functor.comp (compareFunctor E) thetaZero.incl = E.incl :=
  Functor.ext _ _ (funext fun _ => rfl) (fun g => heq_of_eq (compareMap_pointMap E g))

/-- The comparison carries tautological legs to chosen legs (blueprint `lem:compare-taut-leg`): for
a globular extension `E`, a table `T` and a vertex `X` of `T`, `Φ_E(t_{T,X}) = c^E_T(X)`, both
morphisms `ι_E(D_{T(X)}) → |T|_E`. -/
theorem compareMap_tautLeg (E : GlobularExtension) (T : Table) (X : Zigzag.Vert T.width) :
    compareMap E (tautLeg T X) = (chosenCocone E T).leg X := by
  refine cocone_hom_ext_long E.incl (Table.point (T.label X))
    (chosenCocone_isColimit E (Table.point (T.label X))) _ _ (fun i => ?_)
  refine Eq.trans (compareMap_leg E (tautLeg T X) i) ?_
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => exact absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero k)

/-- The comparison preserves the tautological colimits (blueprint `lem:compare-preserves`): for a
globular extension `E` and a table `T`, the image under the functor `Φ_E` of the tautological cocone
of `T` is a colimit of `Φ_E ∘ ι_{Θ₀} ∘ T`. -/
theorem compare_tautCocone_isColimit (E : GlobularExtension) (T : Table) :
    IsColimit (Cocone.map (compareFunctor E) (tautCocone T)) := by
  intro d
  -- Since `Φ_E ∘ ι_{Θ₀} = ι_E` (`compareMap_pointMap`), the legs of `d` form a cocone `d'` under
  -- `ι_E ∘ T` with the same vertex; `m` is its mediating morphism out of `c^E_T`.
  let d' : Cocone (Functor.comp E.incl T.functor) :=
    { pt := d.pt
      leg := fun X => d.leg X
      leg_comp := fun {_ Y} p => Eq.trans
        (congrArg (fun t => E.cat.comp (d.leg Y) t) (compareMap_pointMap E (T.mapPath p)).symm)
        (d.leg_comp p) }
  refine Exists.elim (chosenCocone_isColimit E T d')
    (fun m hm => ⟨m, fun X => ?_, fun m' hm' => ?_⟩)
  · show E.cat.comp m (compareMap E (tautLeg T X)) = d.leg X
    refine Eq.trans (congrArg (fun t => E.cat.comp m t) (compareMap_tautLeg E T X)) ?_
    exact hm.left X
  · refine hm.right m' (fun X => ?_)
    refine Eq.trans (congrArg (fun t => E.cat.comp m' t) (compareMap_tautLeg E T X).symm) ?_
    exact hm' X

/-- The comparison morphism `Φ_E : Θ₀ → E` of globular extensions (blueprint `def:compare`): the
comparison functor, with condition (1) of blueprint `def:globular-functor` from `compare_globes`,
and condition (2) from `compare_tautCocone_isColimit`, since the tautological cocone is a colimit of
the same diagram (blueprint `lem:taut-cocone-colimit`) and a functor that carries one colimit cocone
under a diagram to a colimit carries every colimit cocone under it to a colimit (blueprint
`lem:colimit-map-of-map`). -/
noncomputable def compareGlobular (E : GlobularExtension) : GlobularFunctor thetaZero E where
  functor := compareFunctor E
  globes := compare_globes E
  preserves T c hc :=
    IsColimit.map_of_map (compareFunctor E) (tautCocone T) c (tautCocone_isColimit T) hc
      (compare_tautCocone_isColimit E T)

end HomotopyHypothesis.Globular
