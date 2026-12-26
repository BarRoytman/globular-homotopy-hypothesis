import HomotopyHypothesis.Globular.Completion

/-!
# Whiskering, joined morphisms, and two-cells at the globes

This file formalizes the rest of the section "Two-cells" (`sec:twocells`) of the blueprint chapter
on globular extensions: whiskering (`def:two-cell-whiskering`), the two-cell of an equation
(`def:two-cell-of-equation`) and the component of a two-cell at a globe (`lem:two-cell-globe`); and
the beginning of the section "Globular extensions up to two-cells" (`sec:ext-up-to`): joined
morphisms (`def:joined`) and their composites (`lem:joined-comp`).

Let `α : F ⇒ G` be a two-cell between morphisms `F, G : E' → E''` of globular extensions. For a
morphism `K : E → E'`, the components `α_{K(x)}` form a two-cell `αK : F ∘ K ⇒ G ∘ K`
(`TwoCell.whiskerRight`); for a morphism `H : E'' → E'''`, the components `H(α_x)` form a two-cell
`Hα : H ∘ F ⇒ H ∘ G` (`TwoCell.whiskerLeft`). Two morphisms `F, G : E → E'` are joined
(`Joined F G`) when there is a two-cell `F ⇒ G`. Being joined is an equivalence relation
(`joinedSetoid`), compatible with composition on both sides: if `F` is joined to `F'` by `α` and `G`
to `G'` by `β`, then `G ∘ F` is joined to `G' ∘ F'` by the composite two-cell `(βF') ∘ (Gα)`
(`Joined.comp`). The category of globular extensions up to two-cells is built from these in
`Globular/ClassCat.lean`.

An equation `F = G` of morphisms gives a two-cell `F ⇒ G` (`TwoCell.ofEq`), whose component at an
object `x` is the transport morphism of `F(x) = G(x)` (`TwoCell.ofEq_app`). At a globe the component
of every two-cell is a transport morphism: for a two-cell `α : U ⇒ U'`, read through
`U(ι(D_n)) = ι(D_n) = U'(ι(D_n))`, the component `α_{ι(D_n)}` is the identity of `ι(D_n)`
(`TwoCell.app_incl`); and the inverse component at an object equal to a globe is the transport
morphism between the two images (`TwoCell.inv_app_of_eq_incl`).

## Background

Recall from `Globular/TwoCell.lean` that a two-cell `α : F ⇒ G` (`TwoCell F G`, `def:two-cell`)
between morphisms `F, G : E → E'` is a natural isomorphism `α.iso` between the underlying functors
such that `α_Z ∘ F(y) = G(y)` for every object `Z` of `E`, every `n` and every `n`-cell `y` at `Z`,
where `F(y)` and `G(y)` are image cells and `α_Z = α.app Z` is the forward morphism of the component
of `α` at `Z`; and that two-cells have identities, inverses and composites (`TwoCell.refl`,
`TwoCell.symm`, `TwoCell.trans`, `def:two-cell-ops`). Recall from `Globular/Cell.lean` that the
image cell `F(y)` of an `n`-cell `y : ι(D_n) → Z` (`F.cell y`, `def:image-cell`) is the morphism
`F(y)` read through the equation `F(ι(D_n)) = ι(D_n)` (`F.obj_incl n`), that is, composed with its
transport morphism `eqToHom`. The composite `G ∘ F` of morphisms of globular extensions is
`GlobularFunctor.comp G F` (`def:ext-cat`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **Whiskering by a morphism applied first** (blueprint `def:two-cell-whiskering` (1)): for
morphisms `F, G : E' → E''` and `K : E → E'` of globular extensions and a two-cell `α : F ⇒ G`, the
two-cell `αK : F ∘ K ⇒ G ∘ K` whose component at an object `x` of `E` is `α_{K(x)}`. Its condition
at a cell `y` of `E` is that of `α` at the image cell `K(y)`, since `(F ∘ K)(y) = F(K(y))`
(`lem:image-cell-composite`). -/
def TwoCell.whiskerRight {E E' E'' : GlobularExtension} {F G : GlobularFunctor E' E''}
    (α : TwoCell F G) (K : GlobularFunctor E E') :
    TwoCell (GlobularFunctor.comp F K) (GlobularFunctor.comp G K) where
  iso := α.iso.whiskerRight K.functor
  cell y := Eq.trans
    (congrArg (fun t => E''.cat.comp (α.iso.app (K.obj _)).hom t) (GlobularFunctor.comp_cell F K y))
    (Eq.trans (α.cell (K.cell y)) (GlobularFunctor.comp_cell G K y).symm)

/-- **Whiskering by a morphism applied afterwards** (blueprint `def:two-cell-whiskering` (2)): for
morphisms `F, G : E → E'` and `H : E' → E''` of globular extensions and a two-cell `α : F ⇒ G`, the
two-cell `Hα : H ∘ F ⇒ H ∘ G` whose component at an object `x` of `E` is `H(α_x)`. Its condition at
a cell `y` is the image under `H` of that of `α`, since the image cell of `α_x ∘ F(y)` under `H` is
`H(α_x) ∘ H(F(y))` (`lem:cell-postcomp`). -/
def TwoCell.whiskerLeft {E E' E'' : GlobularExtension} (H : GlobularFunctor E' E'')
    {F G : GlobularFunctor E E'} (α : TwoCell F G) :
    TwoCell (GlobularFunctor.comp H F) (GlobularFunctor.comp H G) where
  iso := NatIso.whiskerLeft H.functor α.iso
  cell {n Z} y := by
    show E''.cat.comp (H.functor.map (α.iso.app Z).hom) ((GlobularFunctor.comp H F).cell y)
      = (GlobularFunctor.comp H G).cell y
    rw [GlobularFunctor.comp_cell H F y, GlobularFunctor.comp_cell H G y]
    rw [← GlobularFunctor.cell_postcomp H (α.iso.app Z).hom (F.cell y)]
    exact congrArg H.cell (α.cell y)

/-- The component of `αK` at an object `x` is `α_{K(x)}` (blueprint `def:two-cell-whiskering` (1)).
The equation holds by definition. -/
theorem TwoCell.whiskerRight_app {E E' E'' : GlobularExtension} {F G : GlobularFunctor E' E''}
    (α : TwoCell F G) (K : GlobularFunctor E E') (x : E.cat.Obj) :
    (α.whiskerRight K).app x = α.app (K.obj x) := rfl

/-- The component of `Hα` at an object `x` is `H(α_x)` (blueprint `def:two-cell-whiskering` (2)).
The equation holds by definition. -/
theorem TwoCell.whiskerLeft_app {E E' E'' : GlobularExtension} (H : GlobularFunctor E' E'')
    {F G : GlobularFunctor E E'} (α : TwoCell F G) (x : E.cat.Obj) :
    (α.whiskerLeft H).app x = H.functor.map (α.app x) := rfl

/-- **Joined morphisms** (blueprint `def:joined`): two morphisms `F, G : E → E'` of globular
extensions are joined, written `F ~ G` in the blueprint, if there is a two-cell `F ⇒ G`. It is a
proposition: the two-cell is asserted to exist, not chosen. -/
def Joined {E E' : GlobularExtension} (F G : GlobularFunctor E E') : Prop :=
  Nonempty (TwoCell F G)

/-- Being joined is reflexive (proof of blueprint `def:joined`): every morphism is joined to itself,
by the identity two-cell. -/
theorem Joined.refl {E E' : GlobularExtension} (F : GlobularFunctor E E') : Joined F F :=
  ⟨TwoCell.refl F⟩

/-- Being joined is symmetric (proof of blueprint `def:joined`): if `F` is joined to `G`, then `G`
is joined to `F`, by the inverse two-cell. -/
theorem Joined.symm {E E' : GlobularExtension} {F G : GlobularFunctor E E'} (h : Joined F G) :
    Joined G F :=
  Nonempty.elim h (fun α => ⟨α.symm⟩)

/-- Being joined is transitive (proof of blueprint `def:joined`): if `F` is joined to `G` and `G` to
`H`, then `F` is joined to `H`, by the composite two-cell. -/
theorem Joined.trans {E E' : GlobularExtension} {F G H : GlobularFunctor E E'} (h : Joined F G)
    (h' : Joined G H) : Joined F H :=
  Nonempty.elim h (fun α => Nonempty.elim h' (fun β => ⟨α.trans β⟩))

/-- **Joined morphisms compose** (blueprint `lem:joined-comp`): for morphisms `F, F' : E → E'` and
`G, G' : E' → E''` of globular extensions, if `G` is joined to `G'` and `F` to `F'`, then `G ∘ F` is
joined to `G' ∘ F'`. For two-cells `β : G ⇒ G'` and `α : F ⇒ F'`, the composite of the whiskered
two-cells `Gα : G ∘ F ⇒ G ∘ F'` and `βF' : G ∘ F' ⇒ G' ∘ F'` joins them. -/
theorem Joined.comp {E E' E'' : GlobularExtension} {G G' : GlobularFunctor E' E''}
    {F F' : GlobularFunctor E E'} (hG : Joined G G') (hF : Joined F F') :
    Joined (GlobularFunctor.comp G F) (GlobularFunctor.comp G' F') :=
  Nonempty.elim hG (fun β => Nonempty.elim hF (fun α =>
    ⟨(α.whiskerLeft G).trans (β.whiskerRight F')⟩))

/-- **Being joined is an equivalence relation** (blueprint `def:joined`): the relation "joined" on
the morphisms `E → E'`, with the proofs that it is reflexive, symmetric and transitive
(`Joined.refl`, `Joined.symm`, `Joined.trans`). -/
def joinedSetoid (E E' : GlobularExtension) : Setoid (GlobularFunctor E E') where
  r := Joined
  iseqv := ⟨Joined.refl, Joined.symm, Joined.trans⟩

/-- **The two-cell of an equation** (blueprint `def:two-cell-of-equation`): for morphisms
`F, G : E → D` of globular extensions with `F = G`, the identity two-cell of `F`, read as a two-cell
`F ⇒ G` along the equation. -/
def TwoCell.ofEq {E D : GlobularExtension} {F G : GlobularFunctor E D} (h : F = G) :
    TwoCell F G := by
  subst h
  exact TwoCell.refl F

/-- The components of the two-cell of an equation (blueprint `def:two-cell-of-equation`): for
`F = G` and an object `x` of `E`, the component at `x` is the transport morphism `F(x) → G(x)` of
the equation `F(x) = G(x)`. The proof is a case analysis on the equation `F = G`. -/
theorem TwoCell.ofEq_app {E D : GlobularExtension} {F G : GlobularFunctor E D} (h : F = G)
    (x : E.cat.Obj) :
    (TwoCell.ofEq h).app x
      = eqToHom (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor h) x) := by
  subst h
  rfl

/-- **The component of a two-cell at a globe** (blueprint `lem:two-cell-globe` (1)): for morphisms
`U, U' : E → D` of globular extensions, a two-cell `α : U ⇒ U'` and `n ≥ 0`, the component
`α_{ι(D_n)} : U(ι(D_n)) → U'(ι(D_n))` followed by the transport morphism of
`U'(ι(D_n)) = ι(D_n)` is the transport morphism of `U(ι(D_n)) = ι(D_n)`. Read through these
equations, the component is the identity of `ι(D_n)`. This is the condition of `α` at the identity
cell of `ι(D_n)`, whose image cells are the transport morphisms. -/
theorem TwoCell.app_incl {E D : GlobularExtension} {U U' : GlobularFunctor E D}
    (α : TwoCell U U') (n : Nat) :
    D.cat.comp (eqToHom (U'.obj_incl n)) (α.app (E.incl.obj n)) = eqToHom (U.obj_incl n) := by
  have hc := α.cell (E.cat.id (E.incl.obj n))
  have hU : U.cell (E.cat.id (E.incl.obj n)) = eqToHom (U.obj_incl n).symm :=
    Eq.trans (congrArg (fun t => D.cat.comp t (eqToHom (U.obj_incl n).symm))
      (U.functor.map_id _)) (D.cat.id_comp _)
  have hU' : U'.cell (E.cat.id (E.incl.obj n)) = eqToHom (U'.obj_incl n).symm :=
    Eq.trans (congrArg (fun t => D.cat.comp t (eqToHom (U'.obj_incl n).symm))
      (U'.functor.map_id _)) (D.cat.id_comp _)
  rw [hU, hU'] at hc
  refine comp_eqToHom_inj (U.obj_incl n).symm _ _ ?_
  refine Eq.trans (D.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp (eqToHom (U'.obj_incl n)) t) hc) ?_
  exact Eq.trans (eqToHom_comp_symm (U'.obj_incl n)) (eqToHom_comp_symm (U.obj_incl n)).symm

/-- **The inverse component at a globe** (blueprint `lem:two-cell-globe` (2)): for morphisms
`U, U' : X → Y` of globular extensions, a two-cell `α : U ⇒ U'`, `n ≥ 0` and an object `θ` of `X`
with `θ = ι(D_n)`, the inverse of the component `α_θ` is the transport morphism of `U'(θ) = ι(D_n)`
followed by the transport morphism of `ι(D_n) = U(θ)`. -/
theorem TwoCell.inv_app_of_eq_incl {X Y : GlobularExtension} {U U' : GlobularFunctor X Y}
    (α : TwoCell U U') {n : Nat} {θ : X.cat.Obj} (h : θ = X.incl.obj n) :
    (α.iso.app θ).inv = Y.cat.comp (eqToHom ((congrArg U.obj h).trans (U.obj_incl n)).symm)
      (eqToHom ((congrArg U'.obj h).trans (U'.obj_incl n))) := by
  subst h
  refine Iso.inv_eq_of_comp _ _ ?_
  have ha := α.app_incl n
  show Y.cat.comp (Y.cat.comp (eqToHom (U.obj_incl n).symm) (eqToHom (U'.obj_incl n)))
    (α.app (X.incl.obj n)) = Y.cat.id _
  refine Eq.trans (Y.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => Y.cat.comp (eqToHom (U.obj_incl n).symm) t) ha) ?_
  exact eqToHom_symm_comp _

end HomotopyHypothesis.Globular
