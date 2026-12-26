import HomotopyHypothesis.Supports.Built
import HomotopyHypothesis.Supports.Submodel
import HomotopyHypothesis.Models.SubmodelMaps
import HomotopyHypothesis.Globular.CompletionCells
import HomotopyHypothesis.Cellular.Objects

/-!
# Elements built from a set of attached cells

Elements built from a set of attached cells: through their cells at the images of objects of the
completion, at globes, closure under amalgamation, saturation, and the inclusion into the
submodel on the set. Blueprint chapter "Supports and subcomplexes" (`ch:supports`), section
"Cells built from a set" (`sec:supports-built`): `lem:built-components`, `lem:built-globe`,
`lem:built-amalgamation`, `lem:built-base`, `lem:built-saturation` and `lem:built-in-submodel`.
The object of `Θ` that the blueprint writes `b'` is the binder `Y'` here.

Let `F : Θ → D` be a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, with generators `g`, arities `a_g`, numbers `d_g` and cells `φ_g`, and `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex; for
`S ⊆ A_Q`, `Y^P_S` is the sub-presheaf of the elements of `Y` built from `S`
(`def:built-elements`, Supports/Built.lean). Over a completion `Θ`:
* an element `w ∈ Y(F(Y'))`, for an object `Y'` of `Θ`, is built from `S` if and only if its
  cells `F(u)^* w`, for the cells `u` of `Θ` at `Y'`, are (`IsCompletion.mem_builtSub_iff`), by
  induction on morphisms (`lem:morphism-induction`); at a globe this reads: an `m`-cell is built
  as an element if and only if its restrictions along the morphisms of globes are
  (`IsCompletion.mem_builtSub_globe_iff`);
* `Y^P_S` is closed under amalgamation (`IsCompletion.isClosedUnderAmalgamation_builtSub`);
* saturation: if a generated cell `φ_g^* w` is built from `S`, so is the element `w`
  (`IsCompletion.mem_builtSub_of_gen`).
Over any `Θ`, the elements of the base are built from every set, and an element built from `S`
is, as a cell, built from `S` (`base_mem_builtSub`, `cellBuiltFrom_of_mem_builtSub`). Over a
tabular `Θ`, every cell built from `S` lies in the submodel `Y_S` on `S`, and `Y^P_S ⊆ Y_S`
(`IsTabular.cellBuiltFrom_mem_submodelOn`, `IsTabular.builtSub_le_submodelOn`).

## Background

Recall from Globular/Cell.lean: a `k`-cell of an object `b` of `D` (`D.Cell k b`, `def:cell`) is a
morphism `ι(D_k) → b`; for a morphism of globes `γ : D_k → D_m` (`Globe.Hom k m`,
`def:globe-morphisms`), `D.incl.map γ : ι(D_k) → ι(D_m)` is its image under the functor `ι` from
the globes; and `F.cell c` is the image `F(c)` of a cell `c` of `Θ`, read at the globe of `D`
along the equation `F(ι(D_k)) = ι(D_k)` (`def:image-cell`, `rem:transport`). In a globular
completion, every cell of `ι(D_m)` is the image of a morphism of globes
(`cor:completion-globes-full`), and the cells of a globular sum are the cells of its table
(`thm:completion-table-cells`; Globular/CompletionCells.lean). A globular extension is tabular
(`IsTabular`, `def:tabular`) when each of its objects is the vertex of a colimit cocone under the
diagram of a table, and the target of a relative cellular morphism out of a tabular extension is
tabular (`IsTabular.of_isRelativeCellular`, `cor:tabular-of-rel-cellular`, Cellular/Objects.lean).
Closure under amalgamation is `def:submodel` (Models/Submodel.lean), and `Q.submodelOn S` is the
submodel `Y_S` on `S` (`def:submodel-on`, Supports/Submodel.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section BuiltElements

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- Elements at the image of an object of the completion (`lem:built-components`). Let `Θ`
be a globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P`
as a relative cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as
a relative cell complex, `S ⊆ A_Q`, `Y'` an object of `Θ` and `w ∈ Y(F(Y'))`. Then `w` is built
from `S` if and only if `F(u)^* w` is built from `S` for every `k` and every `k`-cell `u` of `Θ`
at `Y'`. "Only if": restriction along `F(u)`. "If": induction on the cells `h` of `D` at `F(Y')`
(`lem:morphism-induction`), for the property "`h^* w` is built from `S`". It holds at a cell
`F(u)` by hypothesis; at a cell `w' ∘ φ_g`, the cell `(w' ∘ φ_g)^* w = φ_g^*(w'^* w)` is built by
the rule for generated cells, since its cells `F(u)^*(w'^* w) = (w' ∘ F(u))^* w` are built by the
induction hypothesis. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.mem_builtSub_iff
    (hΘ : IsCompletion Θ) (S : Q.Idx → Prop) (Y' : Θ.cat.Obj) (w : Y.val.obj (F.obj Y')) :
    (builtSub P Q S).mem _ w ↔
      ∀ (k : Nat) (c : Θ.Cell k Y'), CellBuiltFrom P Q S ⟨k, Y.val.restrict (F.cell c) w⟩ := by
  refine Iff.intro (fun h k c => h k (F.cell c)) (fun h k h' => ?_)
  -- Induction on morphisms (`lem:morphism-induction`): at an image `F(c)` the hypothesis
  -- applies; a cell `w' ∘ φ_g` restricts `w` to the generated cell `φ_g^*(w'^* w)`, whose cells
  -- `F(c)^*(w'^* w) = (w' ∘ F(c))^* w` are built by the induction hypothesis.
  refine hΘ.morphism_induction P Y' (fun t => CellBuiltFrom P Q S ⟨t.1, Y.val.restrict t.2 w⟩)
    (fun k y => h k y) (fun g w' ih _ _ => ?_) ⟨k, h'⟩
  refine Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨P.genSystem.pairDim g + 1, t⟩)
    (Y.val.restrict_comp w' (P.genSystem.fill g) w).symm ?_
  refine CellBuiltFrom.generated g (Y.val.restrict w' w) (fun k c => ?_)
  exact Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩)
    (Y.val.restrict_comp w' (F.cell c) w) (ih k c)

/-- Elements at a globe (`lem:built-globe`). Let `Θ` be a globular completion, `F : Θ → D`
a morphism of globular extensions with a presentation `P` as a relative cellular morphism, `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, `S ⊆ A_Q`,
`m ≥ 0` and `y` an `m`-cell of `Y`. Then `y`, as an element of `Y(ι(D_m))`, is built from `S` if
and only if `ι(γ)^* y` is built from `S` for every `k ≥ 0` and every morphism of globes
`γ : D_k → D_m` (`def:globe-morphisms`). It is `lem:built-components` at
the object `ι(D_m)` of `Θ`, after the identification `F(ι(D_m)) = ι(D_m)` (`rem:transport`): the
cells of `ι(D_m)` in the completion `Θ` are the images of the morphisms of globes
(`cor:completion-globes-full`). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.mem_builtSub_globe_iff
    (hΘ : IsCompletion Θ) (S : Q.Idx → Prop) (m : Nat) (y : Y.val.Cell m) :
    (builtSub P Q S).mem _ y ↔
      ∀ (k : Nat) (γ : Globe.Hom k m),
        CellBuiltFrom P Q S ⟨k, Y.val.restrict (D.incl.map γ) y⟩ := by
  refine Iff.intro (fun h k γ => h k (D.incl.map γ)) (fun hγ k h => ?_)
  -- Read `y` at `F(ι(D_m))` along `F(ι(D_m)) = ι(D_m)`, and apply `lem:built-components` at that
  -- object.
  have e := F.obj_incl m
  have hw := (hΘ.mem_builtSub_iff P Q S (Θ.incl.obj m) (Y.val.restrict (eqToHom e) y)).mpr
    (fun k c => ?_)
  · have h1 := hw k (D.cat.comp (eqToHom e.symm) h)
    refine Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩) ?_ h1
    refine Eq.trans (Y.val.restrict_comp (eqToHom e.symm) h _) ?_
    exact congrArg (Y.val.restrict h) (Presheaf.restrict_eqToHom_symm Y.val e.symm y)
  · obtain ⟨γ, hγc⟩ := incl_map_surjective_of_isCompletion hΘ c
    have hc : c = Θ.incl.map γ := hγc.symm
    subst hc
    have hF : F.cell (Θ.incl.map γ) = D.cat.comp (eqToHom e.symm) (D.incl.map γ) :=
      F.map_incl γ
    refine Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩) ?_ (hγ k γ)
    refine Eq.trans ?_ (congrArg (fun t => Y.val.restrict t (Y.val.restrict (eqToHom e) y)) hF).symm
    refine Eq.trans ?_ (Y.val.restrict_comp (eqToHom e.symm) (D.incl.map γ) _).symm
    exact congrArg (Y.val.restrict (D.incl.map γ))
      (Presheaf.restrict_eqToHom_symm Y.val e.symm y).symm

/-- Built elements are closed under amalgamation (`lem:built-amalgamation`). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as
a relative cell complex. For every `S ⊆ A_Q`, the sub-presheaf `Y^P_S` is closed under
amalgamation in `Y`. For a colimit cocone `c` of a table in
`D` and `x ∈ Y(|c|)` whose restrictions along the legs are built from `S`: the image `F(c')` of a
colimit cocone `c'` of the same table in `Θ` is a colimit cocone (`lem:image-cocone`), so there is
an isomorphism `e : F(|c'|) → |c|` compatible with the legs (`lem:colimit-unique`). Every cell of
`|c'|` is a leg of `c'` after a morphism of globes (`thm:completion-table-cells`,
`lem:image-cell-globe`), so the cells `F(u)^*(e^* x)` are cells of the restrictions of `x` along
the legs of `c`, and `e^* x` is built by `lem:built-components`; then so is
`x = (e^{-1})^*(e^* x)`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.isClosedUnderAmalgamation_builtSub
    (hΘ : IsCompletion Θ) (S : Q.Idx → Prop) :
    IsClosedUnderAmalgamation Y.val (builtSub P Q S) := by
  intro T c hc x hx
  -- Compare `c` with the image of a colimit cocone of `T` in `Θ`.
  obtain ⟨c', hc'⟩ := Θ.table_colimit T
  obtain ⟨e, he⟩ := IsColimit.exists_iso_leg (F.mapCocone_isColimit hc') hc
  have hx'' : (builtSub P Q S).mem _ (Y.val.restrict e.hom x) := by
    refine (hΘ.mem_builtSub_iff P Q S c'.pt (Y.val.restrict e.hom x)).mpr (fun k u => ?_)
    obtain ⟨r, hr⟩ := tableCell_surjective_of_isCompletion hΘ hc' u
    subst hr
    induction r using Quot.ind with
    | mk r =>
      have h1 : F.cell (tableCell c' (T.cell r.1 r.2))
          = D.cat.comp (F.cell (c'.leg r.1)) (D.incl.map r.2) := F.cell_comp_incl (c'.leg r.1) r.2
      have h2 : Y.val.restrict (F.cell (c'.leg r.1)) (Y.val.restrict e.hom x)
          = Y.val.restrict (c.leg r.1) x :=
        Eq.trans (Y.val.restrict_comp e.hom (F.cell (c'.leg r.1)) x).symm
          (congrArg (fun t => Y.val.restrict t x) (he r.1))
      refine Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, Y.val.restrict t _⟩) h1.symm ?_
      refine Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩)
        (Y.val.restrict_comp (F.cell (c'.leg r.1)) (D.incl.map r.2) _).symm ?_
      refine Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, Y.val.restrict _ t⟩) h2.symm ?_
      exact hx r.1 k (D.incl.map r.2)
  have hback : Y.val.restrict e.inv (Y.val.restrict e.hom x) = x :=
    Eq.trans (Y.val.restrict_comp e.hom e.inv x).symm
      (Eq.trans (congrArg (fun t => Y.val.restrict t x) e.hom_inv) (Y.val.restrict_id _ x))
  exact Eq.subst (motive := fun t => (builtSub P Q S).mem _ t) hback
    ((builtSub P Q S).restrict_mem e.inv hx'')

/-- Elements of the base are built from every set (`lem:built-base`, part (1)). For a
morphism `F : Θ → D` of globular extensions with a presentation `P` as a relative cellular
morphism, a presentation `Q` of a morphism of models `i : X → Y` of `D` as a relative cell
complex, every `S ⊆ A_Q`, every object `b` and every `x ∈ X(b)`, the element `i(x)` is built
from `S`: its cells `h^*(i(x)) = i(h^* x)` are old cells (`def:presheaf-hom`). Nothing is assumed
of `Θ`. -/
theorem base_mem_builtSub (S : Q.Idx → Prop) {b : D.cat.Obj} (x : X.val.obj b) :
    (builtSub P Q S).mem b (i.app b x) := fun k h =>
  Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨k, t⟩) (i.naturality h x)
    (CellBuiltFrom.old k (X.val.restrict h x))

/-- Saturation (`lem:built-saturation`). Let `Θ` be a globular completion, `F : Θ → D` a
morphism of globular extensions with a presentation `P` as a relative cellular morphism, `Q` a
presentation of a morphism of models `i : X → Y` of `D` as a relative cell complex, `S ⊆ A_Q`, `g`
a generator and `w' ∈ Y(F(a_g))`. If the cell `φ_g^* w'` is built from `S`, then the element `w'`
is built from `S`: every cell `F(u)^* w'` is built from `S` (`lem:built-inversion`, part (2)), and
`lem:built-components` applies. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.mem_builtSub_of_gen (hΘ : IsCompletion Θ)
    (S : Q.Idx → Prop) (g : P.tower.Gen) (w' : Y.val.obj (F.obj (P.genArity g)))
    (h : CellBuiltFrom P Q S ⟨P.genSystem.pairDim g + 1, Y.val.restrict (P.genSystem.fill g) w'⟩) :
    (builtSub P Q S).mem _ w' :=
  (hΘ.mem_builtSub_iff P Q S _ w').mpr ((hΘ.cellBuiltFrom_gen_iff P Q S g w').mp h)

/-- Built elements are built cells (`lem:built-base`, part (2)). For a morphism `F : Θ → D`
of globular extensions with a presentation `P` as a relative cellular morphism, a presentation
`Q` of a morphism of models `i : X → Y` of `D` as a relative cell complex, `S ⊆ A_Q` and a cell
`y` of `Y` of some dimension `k` (a pair `⟨k, y⟩`): if `y`, as an element of `Y(ι(D_k))`, is
built from `S`, then `y` is built from `S` as a cell, being its own restriction along the
identity. Nothing is assumed of `Θ`. -/
theorem cellBuiltFrom_of_mem_builtSub {S : Q.Idx → Prop} {y : Σ k : Nat, Y.val.Cell k}
    (hy : (builtSub P Q S).mem _ y.2) : CellBuiltFrom P Q S y :=
  Eq.subst (motive := fun t => CellBuiltFrom P Q S ⟨y.1, t⟩) (Y.val.restrict_id _ _)
    (hy y.1 (D.cat.id _))

/-- Built cells lie in the submodel (`lem:built-in-submodel`, part (1)). Let `Θ` be a
tabular globular extension, `F : Θ → D` a morphism of globular extensions with a presentation
`P` as a relative cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of
`D` as a relative cell complex, and `S ⊆ A_Q`. Every cell of `Y` built from `S` lies in `Y_S`.
By induction on the derivation: the old cells and the `z_s`, `s ∈ S`, lie in `Y_S`
(`lem:submodel-on-generators`); a generated cell `φ_g^* w` all of whose cells `F(u)^* w` lie in
`Y_S` is a restriction of `w`, which lies in the submodel `Y_S` by `lem:image-object-cells`,
part (1), since `Θ` is tabular. -/
theorem _root_.HomotopyHypothesis.Globular.IsTabular.cellBuiltFrom_mem_submodelOn
    (hΘ : IsTabular Θ) {S : Q.Idx → Prop} {y : Σ k : Nat, Y.val.Cell k}
    (hy : CellBuiltFrom P Q S y) : (Q.submodelOn S).mem _ y.2 := by
  induction hy with
  | old k x => exact Q.base_mem_submodelOn S x
  | attached a ha => exact Q.cellOf_mem_submodelOn ha
  | generated g w _ ih =>
    exact (Q.submodelOn S).restrict_mem (P.genSystem.fill g)
      (hΘ.mem_of_forall_cell_mem F (Q.isClosedUnderAmalgamation_submodelOn S) _ w ih)

/-- Built elements lie in the submodel (`lem:built-in-submodel`, part (2)). Let `Θ` be a
tabular globular extension, `F : Θ → D` a morphism of globular extensions with a presentation
`P` as a relative cellular morphism, and `Q` a presentation of a morphism of models `i : X → Y`
of `D` as a relative cell complex. For every `S ⊆ A_Q`: `Y^P_S ⊆ Y_S`. The extension
`D` is tabular (`cor:tabular-of-rel-cellular`), so every object `b` of `D` is the vertex of a
colimit cocone `c` of a table; the restrictions of an element `y` built from `S` along the legs
of `c` are built cells, which lie in `Y_S` by the first part, and `Y_S` is closed under
amalgamation (`lem:submodel-on-generators`). -/
theorem _root_.HomotopyHypothesis.Globular.IsTabular.builtSub_le_submodelOn (hΘ : IsTabular Θ)
    (S : Q.Idx → Prop) : (builtSub P Q S).Le (Q.submodelOn S) := by
  have hDtab : IsTabular D := IsTabular.of_isRelativeCellular ⟨P⟩ hΘ
  intro b y hy
  obtain ⟨T, c, hc, hpt⟩ := hDtab b
  subst hpt
  exact Q.isClosedUnderAmalgamation_submodelOn S T c hc y
    (fun v => hΘ.cellBuiltFrom_mem_submodelOn P Q (hy _ (c.leg v)))

end BuiltElements

end HomotopyHypothesis.Model
