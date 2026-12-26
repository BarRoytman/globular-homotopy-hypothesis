import HomotopyHypothesis.Prerequisites.PresheafRestrict
import HomotopyHypothesis.Globular.PresheafCell

/-!
# Cells and boundary data of a restricted presheaf

This file formalizes the section "Cells of a restricted presheaf" (`sec:presheaf-cells-restrict`) of
the blueprint chapter on globular extensions: the identification of cells (`def:cell-to-restrict`,
`lem:cell-to-restrict-inv`), its compatibility with restriction along morphisms of globes, faces
and parallelism (`lem:cell-to-restrict-globe`, `lem:cell-to-restrict-face`,
`lem:cell-to-restrict-parallel`), the identification of boundary data (`def:bdry-to-restrict`,
`lem:bdry-to-restrict-bdry`), its compatibility with morphisms of presheaves
(`lem:cell-to-restrict-map`, `lem:cell-of-restrict-map`), with identities and composites
(`lem:cell-to-restrict-comp`), and with the action of cells (`lem:cell-to-restrict-restrict-cell`).

Let `F : C → D` be a morphism of globular extensions and `Y` a presheaf on `D`. An `n`-cell of the
restriction `F^*Y` is an element of `Y(F(ι_C(D_n)))`, and `F(ι_C(D_n)) = ι_D(D_n)`
(`GlobularFunctor.obj_incl`) is an equation proved, not a definitional identity
(`rem:cell-to-restrict-encoding`). Restriction along the transport morphism of this equation
(`eqToHom`) carries an `n`-cell `y` of `Y` to an `n`-cell of `F^*Y`, the identification of `y`
(`Presheaf.cellToRestrict`); restriction along the transport morphism of the reverse equation is its
inverse (`Presheaf.cellOfRestrict`). The identification commutes with restriction along every
morphism of globes (`Presheaf.cellToRestrict_restrict_incl`), because `F` commutes with the functors
from the globes. Hence it commutes with sources and targets, and it carries parallel pairs to
parallel pairs and boundary data to boundary data (`Presheaf.bdryToRestrict`), compatibly with
taking boundaries (`Presheaf.bdryOf_cellToRestrict`) and with morphisms of presheaves
(`Presheaf.cellToRestrict_map`, `Presheaf.cellOfRestrict_map`, `Presheaf.bdryToRestrict_map`). A
cell `s` of `C` acts on `F^*Y` as its image `F(s)` acts on `Y`
(`Presheaf.cellToRestrict_restrict_cell`). On paper the cells of `F^*Y` are the cells of `Y`, and
these declarations are that identification.

Five facts about the reverse identification have no blueprint node of their own; later chapters use
them in proofs. Along the identity of `E` it is the identity (`Globular.cellOfRestrict_id`), and
along a composite `G ∘ F` it is the reverse identification along `F` followed by the one along `G`
(`Globular.cellOfRestrict_comp`); these are the two rules that `lem:cell-to-restrict-comp` states
for the identification itself. It commutes with sources and targets (`Model.cellOfRestrict_src`,
`Model.cellOfRestrict_tgt`, the reverse form of `lem:cell-to-restrict-face`) and with restriction
along morphisms of globes (`Model.cellOfRestrict_restrict_incl`, the reverse form of
`lem:cell-to-restrict-globe`). Each follows from the corresponding fact about the identification
and `lem:cell-to-restrict-inv`, except the first, which holds because the transport morphism of the
equation `ι(D_n) = ι(D_n)` is the identity.

Later files rely on the definitional form of the two maps (`cellToRestrict` is restriction along
`eqToHom (F.obj_incl k)`, `cellOfRestrict` restriction along `eqToHom (F.obj_incl k).symm`), and
prove facts about them by unfolding it.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

open Globular

variable {C D : GlobularExtension}

/-- **The identification of cells** (blueprint `def:cell-to-restrict`): for a morphism of globular
extensions `F : C → D`, a presheaf `Y` on `D` and an `n`-cell `y` of `Y`, the `n`-cell of the
restriction `F^*Y` that `y` is read as: the restriction of `y` along the transport morphism of the
equation `F(ι_C(D_n)) = ι_D(D_n)`. -/
def Presheaf.cellToRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat) {k : Nat}
    (y : Y.Cell k) : (Y.restrictAlong F.functor).Cell k :=
  Y.restrict (eqToHom (F.obj_incl k)) y

/-- **The reverse identification of cells** (blueprint `def:cell-to-restrict`): an `n`-cell `x` of
`F^*Y`, read as an `n`-cell of `Y`: the restriction of `x` along the transport morphism of the
equation `ι_D(D_n) = F(ι_C(D_n))`. -/
def Presheaf.cellOfRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat) {k : Nat}
    (x : (Y.restrictAlong F.functor).Cell k) : Y.Cell k :=
  Y.restrict (eqToHom (F.obj_incl k).symm) x

/-- **The identification is a bijection**, first half (blueprint `lem:cell-to-restrict-inv`): an
`n`-cell of `Y` read in `F^*Y` and back is itself. -/
theorem Presheaf.cellOfRestrict_cellToRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    {k : Nat} (y : Y.Cell k) : Y.cellOfRestrict F (Y.cellToRestrict F y) = y := by
  refine Eq.trans (Y.restrict_comp _ _ y).symm ?_
  refine Eq.trans (congrArg (fun t => Y.restrict t y) (eqToHom_comp_symm (F.obj_incl k))) ?_
  exact Y.restrict_id _ y

/-- **The identification is a bijection**, second half (blueprint `lem:cell-to-restrict-inv`): an
`n`-cell of `F^*Y` read in `Y` and back is itself. -/
theorem Presheaf.cellToRestrict_cellOfRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    {k : Nat} (x : (Y.restrictAlong F.functor).Cell k) :
    Y.cellToRestrict F (Y.cellOfRestrict F x) = x := by
  refine Eq.trans (Y.restrict_comp _ _ x).symm ?_
  refine Eq.trans (congrArg (fun t => Y.restrict t x) (eqToHom_symm_comp (F.obj_incl k))) ?_
  exact Y.restrict_id _ x

/-- **Distinct cells stay distinct** (blueprint `lem:cell-to-restrict-inv`): the identification of
the `n`-cells of `Y` with `n`-cells of `F^*Y` is injective, its reverse being a left inverse. -/
theorem Presheaf.cellToRestrict_injective (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    {k : Nat} : Function.Injective (Y.cellToRestrict F (k := k)) := fun y y' h =>
  Eq.trans (Y.cellOfRestrict_cellToRestrict F y).symm
    (Eq.trans (congrArg (Y.cellOfRestrict F) h) (Y.cellOfRestrict_cellToRestrict F y'))

/-- **Restriction along morphisms of globes** (blueprint `lem:cell-to-restrict-globe`): for a
morphism of globes `g : D_n → D_m` and an `m`-cell `y` of `Y`, the restriction of `y`, read in
`F^*Y`, along `ι_C(g)` in `F^*Y` is the restriction of `y` along `ι_D(g)` in `Y`, read in `F^*Y`.
The proof uses that `F(ι_C(g))` is `ι_D(g)` read through the equations of the globes, which is the
equation of functors `F ∘ ι_C = ι_D` at `g` (`Functor.map_eq_of_eq`). -/
theorem Presheaf.cellToRestrict_restrict_incl (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    {n m : Nat} (g : Globe.Hom n m) (y : Y.Cell m) :
    (Y.restrictAlong F.functor).restrict (C.incl.map g) (Y.cellToRestrict F y)
      = Y.cellToRestrict F (Y.restrict (D.incl.map g) y) := by
  show Y.restrict (F.functor.map (C.incl.map g)) (Y.restrict (eqToHom (F.obj_incl m)) y)
    = Y.restrict (eqToHom (F.obj_incl n)) (Y.restrict (D.incl.map g) y)
  refine Eq.trans (Y.restrict_comp _ _ y).symm ?_
  refine Eq.trans (congrArg (fun t => Y.restrict t y) (Functor.map_eq_of_eq F.globes g)) ?_
  exact Y.restrict_comp _ _ y

/-- **Faces** (blueprint `lem:cell-to-restrict-face`): for an `(m + 1)`-cell `y` of `Y` and a label
`ε`, the `ε`-face in `F^*Y` of `y` read in `F^*Y` is the `ε`-face of `y` in `Y`, read in `F^*Y`. It
is `lem:cell-to-restrict-globe` for `g = ε_{m,m+1}`. -/
theorem Presheaf.cellToRestrict_restrictCell (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    {m : Nat} (e : Globe.Face) (y : Y.Cell (m + 1)) :
    (Y.restrictAlong F.functor).restrictCell e (Y.cellToRestrict F y)
      = Y.cellToRestrict F (Y.restrictCell e y) :=
  Y.cellToRestrict_restrict_incl F (Globe.face m (m + 1) (Nat.lt_succ_self m) e) y

/-- **Sources** (blueprint `lem:cell-to-restrict-face`): the source in `F^*Y` of an `(m + 1)`-cell
`y` of `Y` read in `F^*Y` is the source of `y` in `Y`, read in `F^*Y`. -/
theorem Presheaf.cellToRestrict_src (F : GlobularFunctor C D) (Y : Presheaf D.cat) {m : Nat}
    (y : Y.Cell (m + 1)) :
    (Y.restrictAlong F.functor).src (Y.cellToRestrict F y) = Y.cellToRestrict F (Y.src y) :=
  Y.cellToRestrict_restrictCell F Globe.Face.sigma y

/-- **Targets** (blueprint `lem:cell-to-restrict-face`): the target in `F^*Y` of an `(m + 1)`-cell
`y` of `Y` read in `F^*Y` is the target of `y` in `Y`, read in `F^*Y`. -/
theorem Presheaf.cellToRestrict_tgt (F : GlobularFunctor C D) (Y : Presheaf D.cat) {m : Nat}
    (y : Y.Cell (m + 1)) :
    (Y.restrictAlong F.functor).tgt (Y.cellToRestrict F y) = Y.cellToRestrict F (Y.tgt y) :=
  Y.cellToRestrict_restrictCell F Globe.Face.tau y

/-- **Parallel cells** (blueprint `lem:cell-to-restrict-parallel`): if two `m`-cells `s, t` of `Y`
are parallel in `Y`, they are parallel in `F^*Y`. The proof is by cases on `m`, from the lemmas on
sources and targets. -/
theorem Presheaf.parallel_cellToRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat) :
    ∀ (m : Nat) (s t : Y.Cell m), Y.Parallel m s t →
      (Y.restrictAlong F.functor).Parallel m (Y.cellToRestrict F s) (Y.cellToRestrict F t)
  | 0, _, _, _ => trivial
  | _ + 1, s, t, h =>
    ⟨Eq.trans (Y.cellToRestrict_src F s)
        (Eq.trans (congrArg (Y.cellToRestrict F) h.left) (Y.cellToRestrict_src F t).symm),
      Eq.trans (Y.cellToRestrict_tgt F s)
        (Eq.trans (congrArg (Y.cellToRestrict F) h.right) (Y.cellToRestrict_tgt F t).symm)⟩

/-- **The identification of boundary data** (blueprint `def:bdry-to-restrict`): a boundary datum of
`Y` of dimension `n`, read as a boundary datum of `F^*Y`. It is the point for `n = 0`, and for
`n = m + 1` the parallel pair whose members are those of the given pair, read in `F^*Y`. -/
def Presheaf.bdryToRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat) :
    (n : Nat) → Y.Bdry n → (Y.restrictAlong F.functor).Bdry n
  | 0, _ => ()
  | m + 1, p =>
    ⟨Y.cellToRestrict F p.src, Y.cellToRestrict F p.tgt,
      Y.parallel_cellToRestrict F m p.src p.tgt p.parallel⟩

/-- **Boundaries of cells of a restricted presheaf** (blueprint `lem:bdry-to-restrict-bdry` (1)):
distinct boundary data of `Y` of dimension `n` are distinct as boundary data of `F^*Y`. -/
theorem Presheaf.bdryToRestrict_injective (F : GlobularFunctor C D) (Y : Presheaf D.cat) :
    ∀ (n : Nat) (β β' : Y.Bdry n), Y.bdryToRestrict F n β = Y.bdryToRestrict F n β' → β = β'
  | 0, (), (), _ => rfl
  | _ + 1, _, _, h => Presheaf.PairOf.ext
      (Y.cellToRestrict_injective F (congrArg Presheaf.PairOf.src h))
      (Y.cellToRestrict_injective F (congrArg Presheaf.PairOf.tgt h))

/-- **Boundaries of cells of a restricted presheaf** (blueprint `lem:bdry-to-restrict-bdry` (2)):
for an `n`-cell `y` of `Y`, the boundary in `F^*Y` of `y` read in `F^*Y` is the boundary of `y` in
`Y`, read in `F^*Y`. -/
theorem Presheaf.bdryOf_cellToRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat) :
    ∀ (n : Nat) (y : Y.Cell n),
      (Y.restrictAlong F.functor).bdryOf n (Y.cellToRestrict F y)
        = Y.bdryToRestrict F n (Y.bdryOf n y)
  | 0, _ => rfl
  | _ + 1, y => Presheaf.PairOf.ext (Y.cellToRestrict_src F y) (Y.cellToRestrict_tgt F y)

/-- **Boundaries of cells of a restricted presheaf** (blueprint `lem:bdry-to-restrict-bdry` (3)):
for a boundary datum `β` of `Y` and an `n`-cell `x` of `F^*Y` whose boundary in `F^*Y` is `β` read
in `F^*Y`, the boundary in `Y` of `x` read in `Y` is `β`. -/
theorem Presheaf.bdryOf_cellOfRestrict (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    (n : Nat) (β : Y.Bdry n) (x : (Y.restrictAlong F.functor).Cell n)
    (h : (Y.restrictAlong F.functor).bdryOf n x = Y.bdryToRestrict F n β) :
    Y.bdryOf n (Y.cellOfRestrict F x) = β := by
  refine Y.bdryToRestrict_injective F n _ _ ?_
  refine Eq.trans (Y.bdryOf_cellToRestrict F n _).symm ?_
  refine Eq.trans ?_ h
  exact congrArg ((Y.restrictAlong F.functor).bdryOf n) (Y.cellToRestrict_cellOfRestrict F x)

/-- **Morphisms of presheaves and cells** (blueprint `lem:cell-to-restrict-map` (1)): for a morphism
of presheaves `g : Y → W` on `D` and an `n`-cell `y` of `Y`, `(F^*g)(y) = g(y)` as `n`-cells of
`F^*W`, both cells read in the restrictions. It is the naturality of `g` at the transport morphism
of the identification. -/
theorem Presheaf.cellToRestrict_map (F : GlobularFunctor C D) {Y W : Presheaf D.cat}
    (g : PresheafHom Y W) {k : Nat} (y : Y.Cell k) :
    (PresheafHom.restrictAlong F.functor g).app _ (Y.cellToRestrict F y)
      = W.cellToRestrict F (g.app _ y) :=
  g.naturality _ y

/-- **The reverse identification and morphisms of presheaves** (blueprint
`lem:cell-of-restrict-map`): for a morphism of presheaves `g : Y → W` on `D` and an `n`-cell `x` of
`F^*Y`, `g(x) = (F^*g)(x)` as `n`-cells of `W`, where on the left `x` is read in `Y` and on the
right `(F^*g)(x)` is read in `W`. It is the naturality of `g` at the transport morphism of the
reverse identification.
-/
theorem Presheaf.cellOfRestrict_map (F : GlobularFunctor C D) {Y W : Presheaf D.cat}
    (g : PresheafHom Y W) {k : Nat} (x : (Y.restrictAlong F.functor).Cell k) :
    g.app _ (Y.cellOfRestrict F x)
      = W.cellOfRestrict F ((PresheafHom.restrictAlong F.functor g).app _ x) :=
  g.naturality _ x

/-- **Morphisms of presheaves and boundary data** (blueprint `lem:cell-to-restrict-map` (2)): for a
morphism of presheaves `g : Y → W` on `D` and a boundary datum `β` of `Y`, `(F^*g)(β) = g(β)` as
boundary data of `F^*W`, both read in the restrictions. -/
theorem Presheaf.bdryToRestrict_map (F : GlobularFunctor C D) {Y W : Presheaf D.cat}
    (g : PresheafHom Y W) :
    ∀ (n : Nat) (β : Y.Bdry n),
      Presheaf.Bdry.map (PresheafHom.restrictAlong F.functor g) n (Y.bdryToRestrict F n β)
        = W.bdryToRestrict F n (Presheaf.Bdry.map g n β)
  | 0, _ => rfl
  | _ + 1, p => Presheaf.PairOf.ext (Presheaf.cellToRestrict_map F g p.src)
      (Presheaf.cellToRestrict_map F g p.tgt)

/-- **Morphisms of presheaves and boundaries** (blueprint `lem:cell-to-restrict-map` (3)): for a
morphism of presheaves `g : Y → W` on `D`, a boundary datum `β` of `Y` and an `n`-cell `x` of `W`
with `∂x = g(β)` in `W`, the boundary in `F^*W` of `x` read in `F^*W` is `(F^*g)(β)`, with `β` read
in `F^*Y`. It is how the boundary condition of attached cells is read after restriction. -/
theorem Presheaf.bdryOf_cellToRestrict_of_eq_map (F : GlobularFunctor C D)
    {Y W : Presheaf D.cat} (g : PresheafHom Y W) (n : Nat) (β : Y.Bdry n) (x : W.Cell n)
    (h : W.bdryOf n x = Presheaf.Bdry.map g n β) :
    (W.restrictAlong F.functor).bdryOf n (W.cellToRestrict F x)
      = Presheaf.Bdry.map (PresheafHom.restrictAlong F.functor g) n (Y.bdryToRestrict F n β) :=
  Eq.trans (W.bdryOf_cellToRestrict F n x)
    (Eq.trans (congrArg (W.bdryToRestrict F n) h) (Presheaf.bdryToRestrict_map F g n β).symm)

/-- **Identity morphisms** (blueprint `lem:cell-to-restrict-comp` (1)): the identification of the
`n`-cells of a presheaf `Y` on `E` with the `n`-cells of its restriction along the identity of `E`
is the identity map, since the transport morphism of `ι(D_n) = ι(D_n)` is the identity. -/
theorem Presheaf.cellToRestrict_id (E : GlobularExtension) (Y : Presheaf E.cat) {k : Nat}
    (y : Y.Cell k) : Y.cellToRestrict (GlobularFunctor.id E) y = y :=
  Eq.trans (congrArg (fun t => Y.restrict t y) (eqToHom_of_refl _)) (Y.restrict_id _ y)

/-- **Composite morphisms** (blueprint `lem:cell-to-restrict-comp` (2)): for morphisms of globular
extensions `F : C → D` and `G : D → B`, a presheaf `Y` on `B` and an `n`-cell `y` of `Y`, the
identification along `G ∘ F` sends `y` to the image of `y` under the identification along `G`,
followed by the identification along `F` for the presheaf `G^*Y`. Both sides are restrictions along
transport morphisms of equations between the same objects, and these transport morphisms are
equal. -/
theorem Presheaf.cellToRestrict_comp {B : GlobularExtension} (G : GlobularFunctor D B)
    (F : GlobularFunctor C D) (Y : Presheaf B.cat) {k : Nat} (y : Y.Cell k) :
    Y.cellToRestrict (GlobularFunctor.comp G F) y
      = (Y.restrictAlong G.functor).cellToRestrict F (Y.cellToRestrict G y) := by
  show Y.restrict (eqToHom ((GlobularFunctor.comp G F).obj_incl k)) y
    = Y.restrict (G.functor.map (eqToHom (F.obj_incl k)))
        (Y.restrict (eqToHom (G.obj_incl k)) y)
  refine Eq.trans ?_ (Y.restrict_comp _ _ y)
  refine congrArg (fun t => Y.restrict t y) ?_
  refine Eq.trans ?_ (congrArg (fun t => B.cat.comp (eqToHom (G.obj_incl k)) t)
    (Functor.map_eqToHom G.functor (F.obj_incl k))).symm
  exact (eqToHom_trans _ _).symm

/-- **A cell acts on the restriction as its image acts** (blueprint
`lem:cell-to-restrict-restrict-cell`): for a `d`-cell `s : ι_C(D_d) → S` of `C` and an element
`w ∈ Y(F(S))`, the restriction of `w` along the image cell `F(s)`, a `d`-cell of `Y`, read as a
`d`-cell of `F^*Y`, is the restriction of `w` along `s` in `F^*Y`. The image cell is the transport
morphism of `ι_D(D_d) = F(ι_C(D_d))` followed by `F(s)`, and the identification cancels that
transport morphism. -/
theorem Presheaf.cellToRestrict_restrict_cell (F : GlobularFunctor C D) (Y : Presheaf D.cat)
    {d : Nat} {S : C.cat.Obj} (s : C.Cell d S) (w : Y.obj (F.obj S)) :
    Y.cellToRestrict F (Y.restrict (F.cell s) w) = (Y.restrictAlong F.functor).restrict s w := by
  show Y.restrict (eqToHom (F.obj_incl d))
      (Y.restrict (D.cat.comp (F.functor.map s) (eqToHom (F.obj_incl d).symm)) w)
    = Y.restrict (F.functor.map s) w
  refine Eq.trans (Y.restrict_comp _ _ w).symm ?_
  refine congrArg (fun t => Y.restrict t w) ?_
  refine Eq.trans (D.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp (F.functor.map s) t)
    (eqToHom_symm_comp (F.obj_incl d))) ?_
  exact D.cat.comp_id _

end HomotopyHypothesis.CategoryTheory

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The reverse identification along the identity (used in the proof of `def:presented-hom` (2)).
For a globular extension `E`, a presheaf `Y` on `E` and an `n`-cell `x` of the restriction of `Y`
along the identity of `E`, the reverse identification sends `x` to `x`. The restriction along the
identity is `Y` by definition, so the two sides have the same type. The blueprint derives this from
`lem:cell-to-restrict-comp` (1) and `lem:cell-to-restrict-inv`; the proof here is direct, since the
transport morphism of the equation `ι(D_n) = ι(D_n)` is the identity. -/
theorem cellOfRestrict_id (E : GlobularExtension) (Y : Presheaf E.cat) {k : Nat} (x : Y.Cell k) :
    Y.cellOfRestrict (GlobularFunctor.id E) x = x :=
  Eq.trans (congrArg (fun t => Y.restrict t x) (eqToHom_of_refl _)) (Y.restrict_id _ x)

/-- The reverse identification along a composite (used in the proof of `def:presented-hom` (3)).
For morphisms of globular extensions `F : A → B` and `G : B → C`, a presheaf `Y` on `C` and an
`n`-cell `x` of `F^*(G^*Y)`, reading `x` as an `n`-cell of `G^*Y` along `F` and then as an `n`-cell
of `Y` along `G` is reading it as an `n`-cell of `Y` along `G ∘ F`. The presheaf `F^*(G^*Y)` is
`(G ∘ F)^*Y` by definition. The two sides agree after the identification along `G ∘ F`, which is
injective (`lem:cell-to-restrict-inv`), and there the claim is `lem:cell-to-restrict-comp` (2). -/
theorem cellOfRestrict_comp {A B C : GlobularExtension} (G : GlobularFunctor B C)
    (F : GlobularFunctor A B) (Y : Presheaf C.cat) {k : Nat}
    (x : ((Y.restrictAlong G.functor).restrictAlong F.functor).Cell k) :
    Y.cellOfRestrict G ((Y.restrictAlong G.functor).cellOfRestrict F x)
      = Y.cellOfRestrict (GlobularFunctor.comp G F) x := by
  refine Presheaf.cellToRestrict_injective (GlobularFunctor.comp G F) Y ?_
  refine Eq.trans (Presheaf.cellToRestrict_comp G F Y _) ?_
  rw [Presheaf.cellToRestrict_cellOfRestrict, Presheaf.cellToRestrict_cellOfRestrict]
  exact (Presheaf.cellToRestrict_cellOfRestrict (GlobularFunctor.comp G F) Y x).symm

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- Reading a cell of a restriction commutes with sources. Let `σ : E → E'` be a morphism of
globular extensions, `Y` a presheaf on `E'`, `m ≥ 0`, and `x` an `(m + 1)`-cell of `σ^*Y`. The
source of `x` in `σ^*Y`, read as an `m`-cell of `Y`, is the source in `Y` of `x` read as an
`(m + 1)`-cell of `Y`. This is the reverse form of lem:cell-to-restrict-face and has no blueprint
node of its own; it is used in the proof of part (c) of thm:free-complex. -/
theorem cellOfRestrict_src (σ : GlobularFunctor E E') (Y : Presheaf E'.cat) {m : Nat}
    (x : (Y.restrictAlong σ.functor).Cell (m + 1)) :
    Y.cellOfRestrict σ ((Y.restrictAlong σ.functor).src x) = Y.src (Y.cellOfRestrict σ x) := by
  refine Y.cellToRestrict_injective σ ?_
  refine Eq.trans (Y.cellToRestrict_cellOfRestrict σ _) ?_
  refine Eq.trans ?_ (Y.cellToRestrict_src σ _)
  exact congrArg (Y.restrictAlong σ.functor).src (Y.cellToRestrict_cellOfRestrict σ x).symm

/-- Reading a cell of a restriction commutes with targets. Let `σ : E → E'` be a morphism of
globular extensions, `Y` a presheaf on `E'`, `m ≥ 0`, and `x` an `(m + 1)`-cell of `σ^*Y`. The
target of `x` in `σ^*Y`, read as an `m`-cell of `Y`, is the target in `Y` of `x` read as an
`(m + 1)`-cell of `Y`. This is the reverse form of lem:cell-to-restrict-face and has no blueprint
node of its own; it is used in the proof of part (c) of thm:free-complex. -/
theorem cellOfRestrict_tgt (σ : GlobularFunctor E E') (Y : Presheaf E'.cat) {m : Nat}
    (x : (Y.restrictAlong σ.functor).Cell (m + 1)) :
    Y.cellOfRestrict σ ((Y.restrictAlong σ.functor).tgt x) = Y.tgt (Y.cellOfRestrict σ x) := by
  refine Y.cellToRestrict_injective σ ?_
  refine Eq.trans (Y.cellToRestrict_cellOfRestrict σ _) ?_
  refine Eq.trans ?_ (Y.cellToRestrict_tgt σ _)
  exact congrArg (Y.restrictAlong σ.functor).tgt (Y.cellToRestrict_cellOfRestrict σ x).symm

/-- Reading back commutes with restriction along morphisms of globes: for a morphism of globular
extensions `σ : E → E'`, a presheaf `Y` on `E'`, a morphism of globes `g : D_n → D_m` and an
`m`-cell `x` of `σ^* Y`, the restriction of `x` along `ι(g)` in `σ^* Y`, read in `Y`, is the
restriction along `ι(g)` of `x` read in `Y`. It is `lem:cell-to-restrict-globe` for the reverse
identification, obtained from it by `lem:cell-to-restrict-inv`; used in the proof of
`lem:repcell-image-faces`. -/
theorem cellOfRestrict_restrict_incl (σ : GlobularFunctor E E') (Y : Presheaf E'.cat)
    {n m : Nat} (g : Globe.Hom n m) (x : (Y.restrictAlong σ.functor).Cell m) :
    Y.cellOfRestrict σ ((Y.restrictAlong σ.functor).restrict (E.incl.map g) x)
      = Y.restrict (E'.incl.map g) (Y.cellOfRestrict σ x) := by
  refine Presheaf.cellToRestrict_injective σ Y ?_
  refine Eq.trans (Presheaf.cellToRestrict_cellOfRestrict σ Y _) ?_
  refine Eq.trans ?_ (Presheaf.cellToRestrict_restrict_incl σ Y g _)
  rw [Presheaf.cellToRestrict_cellOfRestrict σ Y x]

end HomotopyHypothesis.Model
