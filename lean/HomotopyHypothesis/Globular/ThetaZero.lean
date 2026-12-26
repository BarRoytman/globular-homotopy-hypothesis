import HomotopyHypothesis.Globular.TableSet
import HomotopyHypothesis.Globular.TableCocone

/-!
# The globular extension Θ₀

This file formalizes the subsection "The category Θ₀" of the section "The globular extension Θ₀"
(`sec:theta-zero`) of the blueprint chapter on globular extensions: the category `Θ₀`
(`def:theta-zero-cat`), its functor from the globes (`def:theta-zero-incl`), the tautological cocone
(`def:taut-cocone`, `lem:taut-cocone-colimit`), the globular extension `Θ₀` (`def:theta-zero`), and
the lemmas `lem:theta-zero-names-table`, `lem:theta-zero-tabular` and `lem:theta-zero-cell`.

The objects of `Θ₀` are the tables, and a morphism `S → T` is a morphism of globular sets
`[S] → [T]`, so the category laws are those of globular sets and hold by definition. The `n`-globe
is the point table `⟨n⟩`, and the image of a morphism of globes `g` is postcomposition with `g`,
`[L_0, y] ↦ [L_0, g ∘ y]`. Each table `T` is the vertex of the tautological cocone, whose leg at a
vertex `X` sends `[L_0, y]` to `[X, y]`; this cocone is a colimit.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **The category Θ₀** (blueprint `def:theta-zero-cat`): its objects are the tables, a morphism
`S → T` is a morphism of globular sets `[S] → [T]`, and identities and composites are those of the
category of globular sets (`def:globular-set`). -/
def thetaZeroCat : SmallCategory where
  Obj := Table
  Hom S T := globularSetCat.Hom S.cellSet T.cellSet
  id T := globularSetCat.id T.cellSet
  comp g f := globularSetCat.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A morphism `S → T` of `Θ₀` is a morphism of globular sets `[S] → [T]`. The equation holds by
definition and has no blueprint node of its own. -/
theorem thetaZeroCat_Hom (S T : Table) :
    thetaZeroCat.Hom S T = PresheafHom S.cellSet T.cellSet := rfl

/-- The cell `[L_0, y]` of the point table `⟨n⟩` named by a morphism of globes `y : D_k → D_n`. It
has no blueprint node of its own; every cell of `⟨n⟩` is of this form (`lem:point-table-cells`). -/
abbrev pointCell (n : Nat) {k : Nat} (y : Globe.Hom k n) : (Table.point n).Cells k :=
  (Table.point n).cell (Table.pointVert n) y

/-- The gluing relation of a point table is empty, since the zigzag of width `0` has no edges; so
any function of representatives of `⟨n⟩` descends to classes. It has no blueprint node of its own;
the blueprint uses it in the proofs of `def:theta-zero-incl`, `def:taut-cocone` and
`lem:point-table-cells-unique`. -/
theorem point_glue_elim (n k : Nat) {P : Prop} (r r' : (Table.point n).Rep k)
    (h : (Table.point n).Glue k r r') : P := by
  cases h with
  | edge e _ =>
    cases e with
    | left i => exact absurd i.isLt (Nat.not_lt_zero _)
    | right i => exact absurd i.isLt (Nat.not_lt_zero _)

/-- The image `ι_{Θ₀}(g) : [⟨n⟩] → [⟨m⟩]` of a morphism of globes `g : D_n → D_m` (blueprint
`def:theta-zero-incl`): the morphism of globular sets `[L_0, y] ↦ [L_0, g ∘ y]`. -/
def pointMap {n m : Nat} (g : Globe.Hom n m) :
    PresheafHom (Table.point n).cellSet (Table.point m).cellSet where
  app _ := Quot.lift (fun r => (Table.point m).cell r.1 (Globe.comp g r.2))
    (fun r r' h => point_glue_elim n _ r r' h)
  naturality f x := by
    induction x using Quot.ind with
    | mk r => exact congrArg ((Table.point m).cell r.1) (Globe.assoc _ _ _ _ g r.2 f).symm

/-- `ι_{Θ₀}(g)` sends `[L_0, y]` to `[L_0, g ∘ y]`. The equation holds by definition and has no
blueprint node of its own. -/
theorem pointMap_cell {n m k : Nat} (g : Globe.Hom n m) (X : Zigzag.Vert 0)
    (y : Globe.Hom k n) :
    (pointMap g).app k ((Table.point n).cell X y) = (Table.point m).cell X (Globe.comp g y) :=
  rfl

/-- **The functor from the globes into Θ₀** (blueprint `def:theta-zero-incl`): `ι_{Θ₀} : 𝔾 → Θ₀`
sends `D_n` to the point table `⟨n⟩` and a morphism of globes `g` to `ι_{Θ₀}(g)` (`pointMap g`). -/
def thetaZeroIncl : Functor Globe.category thetaZeroCat where
  obj n := Table.point n
  map g := pointMap g
  map_id n := PresheafHom.ext (fun k x => by
    induction x using Quot.ind with
    | mk r => exact congrArg ((Table.point n).cell r.1) (Globe.id_comp _ _ r.2))
  map_comp {_ _ Z} g f := PresheafHom.ext (fun k x => by
    induction x using Quot.ind with
    | mk r => exact congrArg ((Table.point Z).cell r.1) (Globe.assoc _ _ _ _ g f r.2))

/-- `ι_{Θ₀}` sends the `n`-globe to the point table `⟨n⟩`. The equation holds by definition and has
no blueprint node of its own. -/
theorem thetaZeroIncl_obj (n : Nat) : thetaZeroIncl.obj n = Table.point n := rfl

/-- `ι_{Θ₀}` sends a morphism of globes `g` to the morphism of globular sets `ι_{Θ₀}(g)`
(`pointMap g`). The equation holds by definition and has no blueprint node of its own. -/
theorem thetaZeroIncl_map {n m : Nat} (g : Globe.Hom n m) : thetaZeroIncl.map g = pointMap g :=
  rfl

/-- The leg `t_{T,X} : ι_{Θ₀}(D_{T(X)}) → T` of the tautological cocone at a vertex `X` (blueprint
`def:taut-cocone`): the morphism of globular sets `[⟨T(X)⟩] → [T]`, `[L_0, y] ↦ [X, y]`. -/
def tautLeg (T : Table) (X : Zigzag.Vert T.width) :
    PresheafHom (Table.point (T.label X)).cellSet T.cellSet where
  app _ := Quot.lift (fun r => T.cell X r.2)
    (fun r r' h => point_glue_elim (T.label X) _ r r' h)
  naturality f x := by
    induction x using Quot.ind with
    | mk _ => rfl

/-- The leg `t_{T,X}` sends `[L_0, y]` to `[X, y]`. The equation holds by definition and has no
blueprint node of its own. -/
theorem tautLeg_cell (T : Table) (X : Zigzag.Vert T.width) {k : Nat}
    (y : Globe.Hom k (T.label X)) : (tautLeg T X).app k (pointCell (T.label X) y) = T.cell X y :=
  rfl

/-- **The tautological cocone** (blueprint `def:taut-cocone`): the cocone `t_T` under `ι_{Θ₀} ∘ Δ_T`
with vertex `T` and leg `t_{T,X}` at each vertex `X`. The cocone condition is
`lem:table-cell-path`. -/
def tautCocone (T : Table) : Cocone (Functor.comp thetaZeroIncl T.functor) where
  pt := T
  leg X := tautLeg T X
  leg_comp {X Y} p := PresheafHom.ext (fun k x => by
    induction x using Quot.ind with
    | mk r => exact (T.cell_mapPath p r.2).symm)

/-- The mediating morphism out of the tautological cocone (first step of the proof of blueprint
`lem:taut-cocone-colimit`): for a cocone `d` under `ι_{Θ₀} ∘ Δ_T`, the morphism of globular sets
`u : [T] → [d.pt]` with `u[X, y] = d(X)[L_0, y]`. It respects the gluing relation by the cocone
condition of `d` at the paths consisting of one edge. -/
def tautDesc (T : Table) (d : Cocone (Functor.comp thetaZeroIncl T.functor)) :
    PresheafHom T.cellSet d.pt.cellSet where
  app k := Quot.lift (fun r => (d.leg r.1).app k (pointCell (T.label r.1) r.2)) (by
    intro r r' h
    cases h with
    | edge e y =>
      -- The cocone condition of `d` at the path consisting of `e` alone gives
      -- `d(Y)[L_0, Δ_T(e) ∘ y] = d(X)[L_0, y]`.
      have hc := congrArg (fun φ : PresheafHom _ _ => φ.app k (pointCell _ y))
        (d.leg_comp (Path.cons e (Path.nil (G := Zigzag.graph T.width) _)))
      refine Eq.trans hc.symm ?_
      exact congrArg (fun g => (d.leg _).app k (pointCell _ (Globe.comp g y)))
        (T.mapPath_edge e))
  naturality f x := by
    induction x using Quot.ind with
    | mk r => exact (d.leg r.1).naturality f (pointCell (T.label r.1) r.2)

/-- The mediating morphism `u` sends `[X, y]` to `d(X)[L_0, y]`. The equation holds by definition;
it is the formula for `u` in the first step of the proof of `lem:taut-cocone-colimit` and has no
blueprint node of its own. -/
theorem tautDesc_cell (T : Table) (d : Cocone (Functor.comp thetaZeroIncl T.functor))
    (X : Zigzag.Vert T.width) {k : Nat} (y : Globe.Hom k (T.label X)) :
    (tautDesc T d).app k (T.cell X y) = (d.leg X).app k (pointCell (T.label X) y) := rfl

/-- **The tautological cocone is a colimit** (blueprint `lem:taut-cocone-colimit`): for every table
`T`, `t_T` is a colimit of `ι_{Θ₀} ∘ Δ_T` in `Θ₀`. The mediating morphism is `tautDesc`; it
commutes with the legs because every cell of a point table is `[L_0, y]` (`lem:point-table-cells`),
and it is unique because every cell of `[T]` is a class `[X, y]`. -/
theorem tautCocone_isColimit (T : Table) : IsColimit (tautCocone T) := by
  intro d
  refine ⟨tautDesc T d, fun X => ?_, fun m' hm' => ?_⟩
  · refine PresheafHom.ext (fun k x => ?_)
    refine Exists.elim (Table.point_cell (T.label X) x) (fun y hy => ?_)
    subst hy
    rfl
  · refine PresheafHom.ext (fun k x => ?_)
    induction x using Quot.ind with
    | mk r =>
      exact congrArg (fun φ : PresheafHom _ _ => φ.app k (pointCell (T.label r.1) r.2)) (hm' r.1)

/-- **The globular extension Θ₀** (blueprint `def:theta-zero`): the category `Θ₀` with the functor
`ι_{Θ₀}`. The diagram of every table `T` has the colimit cocone `t_T`. -/
def thetaZero : GlobularExtension where
  cat := thetaZeroCat
  incl := thetaZeroIncl
  table_colimit T := ⟨tautCocone T, tautCocone_isColimit T⟩

/-- The category of the globular extension `Θ₀` is the category `Θ₀` of `def:theta-zero-cat`. The
equation holds by definition and has no blueprint node of its own. -/
theorem thetaZero_cat : thetaZero.cat = thetaZeroCat := rfl

/-- The functor from the globes of the globular extension `Θ₀` is `ι_{Θ₀}` of
`def:theta-zero-incl`. The equation holds by definition and has no blueprint node of its own. -/
theorem thetaZero_incl : thetaZero.incl = thetaZeroIncl := rfl

/-- **Every table is a globular sum of itself in Θ₀** (blueprint `lem:theta-zero-names-table`): for
every table `T`, the object `T` of `Θ₀` is a globular sum of `T`, the vertex of the colimit cocone
`t_T`. -/
theorem isTableColimit_thetaZero (T : Table) : IsTableColimit thetaZero T T :=
  ⟨tautCocone T, tautCocone_isColimit T, rfl⟩

/-- **Θ₀ is tabular** (blueprint `lem:theta-zero-tabular`): every object `T` of `Θ₀` is a globular
sum of `T` itself. -/
theorem isTabular_thetaZero : IsTabular thetaZero :=
  fun T => ⟨T, isTableColimit_thetaZero T⟩

/-- **The cells of Θ₀** (blueprint `lem:theta-zero-cell`): for a table `T` and an `n`-cell `h` of
`Θ₀` at `T`, there are a vertex `X` of the zigzag of `T` and a morphism of globes
`y : D_n → D_{T(X)}` with `h = t_{T,X} ∘ ι_{Θ₀}(y)`. The pair `(X, y)` is a representative of the
image under `h` of the generic cell `[L_0, id_n]`, and both sides agree on every cell
`[L_0, z] = [L_0, id_n ∘ z]` by the naturality of `h` at `z`. -/
theorem thetaZero_cell_eq (T : Table) {n : Nat} (h : thetaZero.Cell n T) :
    ∃ (X : Zigzag.Vert T.width) (y : Globe.Hom n (T.label X)),
      h = thetaZero.cat.comp ((tautCocone T).leg X) (thetaZero.incl.map y) := by
  refine Exists.elim (Quot.exists_rep (h.app n (pointCell n (Globe.id n)))) (fun r hr => ?_)
  refine ⟨r.1, r.2, PresheafHom.ext (fun k x => ?_)⟩
  refine Exists.elim (Table.point_cell n x) (fun z hz => ?_)
  subst hz
  -- The cell `[L_0, z]` is the restriction along `z` of the generic cell `[L_0, id_n]`.
  have hgen : pointCell n z = (Table.point n).cellSet.restrict z (pointCell n (Globe.id n)) :=
    congrArg (pointCell n) (Globe.id_comp _ _ z).symm
  refine Eq.trans (congrArg (h.app k) hgen) ?_
  refine Eq.trans (h.naturality z (pointCell n (Globe.id n))) ?_
  refine Eq.trans (congrArg (T.cellSet.restrict z) hr.symm) ?_
  rfl

end HomotopyHypothesis.Globular
