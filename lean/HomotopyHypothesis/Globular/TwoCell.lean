import HomotopyHypothesis.Prerequisites.NatIso
import HomotopyHypothesis.Globular.TableCocone

/-!
# Two-cells between morphisms of globular extensions

This file formalizes the first part of the section "Two-cells" (`sec:twocells`) of the blueprint
chapter on globular extensions: two-cells (`def:two-cell`), two-cells from the condition at the
globes (`lem:two-cell-of-globes`, `def:two-cell-of-globes`), identity, inverse and composite
two-cells (`def:two-cell-ops`), and the lemmas `lem:two-cell-ext` and `lem:two-cell-unique`.
Whiskering and the two-cell of an equation are in `Globular/Whisker.lean`.

A two-cell `F ⇒ G` is a natural isomorphism of the underlying functors that carries the image under
`F` of every cell to its image under `G` (the field `cell`). This is equivalent to asking that the
natural isomorphism be the identity at every globe (`rem:two-cell-classical`):
`TwoCell.ofGlobes` builds a two-cell from the condition at the globes alone. The definition is
stated for all cells because that is the form in which two-cells are used. Out of a tabular
extension there is at most one two-cell between two morphisms, whatever the target
(`TwoCell.eq_of_isTabular`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The condition of a two-cell (blueprint `def:two-cell`): for morphisms `F, G : E → E'` of
globular extensions, a natural isomorphism `α : F ≅ G` of the underlying functors satisfies
`α_Z ∘ F(y) = G(y)` for every `n`-cell `y` at every object `Z`, where `F(y)` and `G(y)` are image
cells. -/
abbrev IsTwoCell {E E' : GlobularExtension} {F G : GlobularFunctor E E'}
    (iso : NatIso F.functor G.functor) : Prop :=
  ∀ {n : Nat} {Z : E.cat.Obj} (y : E.Cell n Z), E'.cat.comp (iso.app Z).hom (F.cell y) = G.cell y

/-- **Two-cell** (blueprint `def:two-cell`): a two-cell `α : F ⇒ G` between morphisms of globular
extensions `F, G : E → E'` is a natural isomorphism `α : F ≅ G` of the underlying functors (`iso`)
with `α_Z ∘ F(y) = G(y)` for every `n`-cell `y` at every object `Z` (`cell`). -/
structure TwoCell {E E' : GlobularExtension} (F G : GlobularFunctor E E') where
  iso : NatIso F.functor G.functor
  cell : ∀ {n : Nat} {Z : E.cat.Obj} (y : E.Cell n Z),
    E'.cat.comp (iso.app Z).hom (F.cell y) = G.cell y

/-- The component `α_Z : F(Z) → G(Z)` of a two-cell at an object `Z` (blueprint `def:two-cell`): the
forward morphism of the component of the natural isomorphism. -/
abbrev TwoCell.app {E E' : GlobularExtension} {F G : GlobularFunctor E E'} (α : TwoCell F G)
    (Z : E.cat.Obj) : E'.cat.Hom (F.obj Z) (G.obj Z) :=
  (α.iso.app Z).hom

/-- **Two-cells from the globes** (blueprint `lem:two-cell-of-globes`): a natural isomorphism
`α : F ≅ G` with `α_{ι(D_n)} ∘ F(id_{ι(D_n)}) = G(id_{ι(D_n)})` for every `n` (`globes`), where
`F(id_{ι(D_n)})` and `G(id_{ι(D_n)})` are image cells, satisfies the condition of a two-cell. -/
theorem TwoCell.cell_of_globes {E E' : GlobularExtension} {F G : GlobularFunctor E E'}
    (iso : NatIso F.functor G.functor)
    (globes : ∀ n : Nat, E'.cat.comp (iso.app (E.incl.obj n)).hom (F.cell (E.cat.id _))
      = G.cell (E.cat.id (E.incl.obj n))) : IsTwoCell iso := by
  intro n Z y
  -- Step 1 of the blueprint proof: the image cells of `id_{ι(D_n)}` are the transport
  -- morphisms `t_F` and `t_G`, so the hypothesis reads `α_{ι(D_n)} ∘ t_F = t_G`.
  have hF : F.cell (E.cat.id (E.incl.obj n)) = eqToHom (F.obj_incl n).symm :=
    Eq.trans (congrArg (fun t => E'.cat.comp t (eqToHom (F.obj_incl n).symm))
      (F.functor.map_id _)) (E'.cat.id_comp _)
  have hG : G.cell (E.cat.id (E.incl.obj n)) = eqToHom (G.obj_incl n).symm :=
    Eq.trans (congrArg (fun t => E'.cat.comp t (eqToHom (G.obj_incl n).symm))
      (G.functor.map_id _)) (E'.cat.id_comp _)
  show E'.cat.comp (iso.app Z).hom (E'.cat.comp (F.functor.map y) (eqToHom (F.obj_incl n).symm))
    = E'.cat.comp (G.functor.map y) (eqToHom (G.obj_incl n).symm)
  -- Steps 2 and 3: naturality of `α` at `y`, then the hypothesis.
  refine Eq.trans (E'.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => E'.cat.comp t (eqToHom (F.obj_incl n).symm))
    (iso.naturality y)) ?_
  refine Eq.trans (E'.cat.assoc _ _ _) ?_
  refine congrArg (fun t => E'.cat.comp (G.functor.map y) t) ?_
  exact Eq.trans (congrArg (fun t => E'.cat.comp (iso.app (E.incl.obj n)).hom t) hF.symm)
    (Eq.trans (globes n) hG)

/-- **The two-cell of a natural isomorphism that is the identity at the globes** (blueprint
`def:two-cell-of-globes`): under the hypothesis of `TwoCell.cell_of_globes`, the natural isomorphism
`α`, regarded as a two-cell `F ⇒ G`. -/
def TwoCell.ofGlobes {E E' : GlobularExtension} {F G : GlobularFunctor E E'}
    (iso : NatIso F.functor G.functor)
    (globes : ∀ n : Nat, E'.cat.comp (iso.app (E.incl.obj n)).hom (F.cell (E.cat.id _))
      = G.cell (E.cat.id (E.incl.obj n))) : TwoCell F G where
  iso := iso
  cell y := TwoCell.cell_of_globes iso globes y

/-- **Two-cells are determined by their components** (blueprint `lem:two-cell-ext`): two-cells
`α, β : F ⇒ G` with `α_Z = β_Z` for every object `Z` are equal. -/
theorem TwoCell.ext {E E' : GlobularExtension} {F G : GlobularFunctor E E'}
    {α β : TwoCell F G} (h : ∀ Z : E.cat.Obj, α.app Z = β.app Z) : α = β := by
  cases α with
  | mk iso _ =>
    cases β with
    | mk iso' _ =>
      have hiso : iso = iso' := NatIso.ext h
      cases hiso
      rfl

/-- The identity two-cell `id_F : F ⇒ F` (blueprint `def:two-cell-ops`): the identity natural
isomorphism of `F`. -/
def TwoCell.refl {E E' : GlobularExtension} (F : GlobularFunctor E E') : TwoCell F F where
  iso := NatIso.refl F.functor
  cell y := E'.cat.id_comp (F.cell y)

/-- The inverse `α⁻¹ : G ⇒ F` of a two-cell `α : F ⇒ G` (blueprint `def:two-cell-ops`): the inverse
natural isomorphism, with components `α_Z⁻¹`. -/
def TwoCell.symm {E E' : GlobularExtension} {F G : GlobularFunctor E E'} (α : TwoCell F G) :
    TwoCell G F where
  iso := α.iso.symm
  cell y := ((α.iso.app _).eq_inv_comp (F.cell y) (G.cell y) (α.cell y)).symm

/-- The composite `β ∘ α : F ⇒ H` of two-cells `α : F ⇒ G` and `β : G ⇒ H` (blueprint
`def:two-cell-ops`): the composite natural isomorphism, with components `β_Z ∘ α_Z`. -/
def TwoCell.trans {E E' : GlobularExtension} {F G H : GlobularFunctor E E'} (α : TwoCell F G)
    (β : TwoCell G H) : TwoCell F H where
  iso := α.iso.trans β.iso
  cell y := Eq.trans (E'.cat.assoc _ _ _)
    (Eq.trans (congrArg (fun t => E'.cat.comp (β.iso.app _).hom t) (α.cell y)) (β.cell y))

/-- **Uniqueness of two-cells** (blueprint `lem:two-cell-unique`): for a tabular globular extension
`E`, a globular extension `E'` and morphisms `F, G : E → E'`, any two two-cells `α, β : F ⇒ G` are
equal. An object `Z` of `E` is the vertex of a colimit cocone `c` under a table diagram; its image
under `F` is a colimit with legs the image cells `F(c_X)`, and both `α_Z ∘ F(c_X)` and
`β_Z ∘ F(c_X)` equal `G(c_X)`. -/
theorem TwoCell.eq_of_isTabular {E E' : GlobularExtension} (hE : IsTabular E)
    {F G : GlobularFunctor E E'} (α β : TwoCell F G) : α = β := by
  refine TwoCell.ext (fun Z => ?_)
  refine Exists.elim (hE Z) (fun T hT => Exists.elim hT (fun c hc => ?_))
  have hpt := hc.right
  subst hpt
  refine (F.mapCocone_isColimit hc.left).hom_ext (α.app c.pt) (β.app c.pt) (fun X => ?_)
  exact Eq.trans (α.cell (c.leg X)) (β.cell (c.leg X)).symm

end HomotopyHypothesis.Globular
