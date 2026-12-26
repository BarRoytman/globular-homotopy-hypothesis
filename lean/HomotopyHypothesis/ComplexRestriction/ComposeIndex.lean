import HomotopyHypothesis.ComplexRestriction.RestrictComplexes
import HomotopyHypothesis.ComplexRestriction.GeneratorsUpTo

/-!
# The index sets of the restriction along a composite

This file formalizes Step 4 and the final paragraph of the proof of blueprint
`thm:restriction-compose` (section "Restricting complexes", `sec:restricting-complexes`): the map of
index sets and its compatibility with the cells. The theorem itself is in `Compose.lean`.

Let `G₁ : C → D₁` and `G₂ : D₁ → D₂` be morphisms of globular extensions with generator systems `Γ₁`
and `Γ₂`, and `π` a function from the objects of `D₁` to those of `C` with `G₁(π(d)) = d` for every
object `d`. The composite generator system `Γ₂ ∘_π Γ₁` of `G₂ ∘ G₁` (`GenSystem.comp`,
`def:composite-generators`) has the generators of `Γ₁`, with the cells `G₂(φ_g)`, and those of `Γ₂`,
with the arities `π(a_g)`. Let `Q` present a morphism of models `i : X → Y` of `D₂`, and let `Q₂`
present `G₂^*i`, with a map `e₂` from its index set to the restriction index set `R_{Γ₂}(Q)`
(`def:restriction-index`). The map `compIdx` from `R_{Γ₁}(Q₂)` to `R_{Γ₂ ∘_π Γ₁}(Q)` is defined as
follows.
* An index of `Q₂` goes through `e₂`; then an index of `Q` stays, and a generated index `(g, w)` of
  `Γ₂`, with `w ∈ Y(G₂(a_g))` not of the form `i(x)`, goes to the generated index `(g, w')` of the
  composite system, where `w'` is the element `w` read at `G₂(G₁(π(a_g)))` (`compRead`), again not
  of the form `i(x)` (`compRead_not`); this is `compIdx₁`.
* A generated index `(g, w)` of `Γ₁`, with `w ∈ (G₂^*Y)(G₁(a_g)) = Y(G₂(G₁(a_g)))` not of the form
  `(G₂^*i)(x)`, goes to the generated index `(g, w)` of the composite system; this is `compIdx₂`.

If `e₂` is a bijection, so is `compIdx` (`compIdx_bijective`), because the reading `compRead` is
injective (`compRead_injective`) and every generated index of the composite system comes from one of
the two kinds. The cells agree (`compIdx₁_cell`, `compIdx₂_cell`): reading a cell in `(G₂ ∘ G₁)^*Y`
is reading it in `G₂^*Y` and then in `G₁^*G₂^*Y` (`lem:cell-to-restrict-comp`), and a generator of
`Γ₂` acts on `w'` in the composite system as it acts on `w` in `Γ₂` (`compRead_fill`).

## Background

Reading cells in the restriction along a composite is reading them along each factor
(`Presheaf.cellToRestrict_comp`, `lem:cell-to-restrict-comp`, in `Globular/RestrictCell.lean`). For
an equation of objects `h`, `eqToHom h` is its transport morphism, and `eqToHom h ∘ eqToHom h.symm`
and `eqToHom h.symm ∘ eqToHom h` are identities (`rem:transport`, in `Prerequisites/Iso.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D₁ D₂ : GlobularExtension} {G₁ : GlobularFunctor C D₁} {G₂ : GlobularFunctor D₁ D₂}
  (Γ₁ : GenSystem G₁) (Γ₂ : GenSystem G₂) (π : D₁.cat.Obj → C.cat.Obj)
  (hπ : ∀ d : D₁.cat.Obj, G₁.obj (π d) = d) {X Y : Mod D₂} {i : (modelCat D₂).Hom X Y}
  (Q : RelCellComplex i) (Q₂ : RelCellComplex (restrictModelHom G₂ i))
  (e₂ : Q₂.Idx → restrictIdx Γ₂ Q)

/-- The element `w ∈ Y(G₂(a))` read at `G₂(G₁(π(a)))`: its restriction along the transport morphism
of the equation `G₂(G₁(π(a))) = G₂(a)`, which comes from `G₁(π(a)) = a`. This is "`w` read at
`G₂(G₁(π(a_g)))`" in Step 4 of the proof of blueprint `thm:restriction-compose`. -/
def compRead (a : D₁.cat.Obj) (w : Y.val.obj (G₂.obj a)) : Y.val.obj (G₂.obj (G₁.obj (π a))) :=
  Y.val.restrict (eqToHom (congrArg G₂.obj (hπ a))) w

/-- If `w ∈ Y(G₂(a))` is not of the form `i(x)`, then neither is `w` read at `G₂(G₁(π(a)))`: an
element `x` of `X` there would give one at `G₂(a)`, by the naturality of `i`. Step 4 of the proof of
blueprint `thm:restriction-compose`. -/
theorem compRead_not (a : D₁.cat.Obj) (w : Y.val.obj (G₂.obj a)) (hw : ¬ ∃ x, i.app _ x = w) :
    ¬ ∃ x, i.app _ x = compRead π hπ a w := by
  intro hx
  refine Exists.elim hx (fun x hx' =>
    hw ⟨X.val.restrict (eqToHom (congrArg G₂.obj (hπ a)).symm) x, ?_⟩)
  refine Eq.trans (i.naturality _ x) ?_
  refine Eq.trans (congrArg (Y.val.restrict _) hx') ?_
  refine Eq.trans (Y.val.restrict_comp _ _ w).symm ?_
  exact Eq.trans (congrArg (fun t => Y.val.restrict t w) (eqToHom_comp_symm _))
    (Y.val.restrict_id _ w)

/-- The map of indices on `R_{Γ₂}(Q)`, Step 4 of the proof of blueprint `thm:restriction-compose`:
an index of `Q` stays, and a generated index `(g, w)` of `Γ₂` goes to `(g, w')`, with `w'` the
element `w` read at `G₂(G₁(π(a_g)))`. -/
def compIdx₁ : restrictIdx Γ₂ Q → restrictIdx (Γ₁.comp Γ₂ π hπ) Q
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨g, ⟨w, hw⟩⟩ => Sum.inr ⟨Sum.inr g, ⟨compRead π hπ _ w, compRead_not π hπ _ w hw⟩⟩

/-- The map of indices on the generated indices of `Γ₁` for `G₂^*i`, Step 4 of the proof of
blueprint `thm:restriction-compose`: a generated index `(g, w)` of `Γ₁` goes to the generated index
`(g, w)` of the composite system. -/
def compIdx₂ : (Σ g : Γ₁.Gen, {w : (restrictModel G₂ Y).val.obj (G₁.obj (Γ₁.arity g)) //
      ¬ ∃ x, (restrictModelHom G₂ i).app _ x = w}) → restrictIdx (Γ₁.comp Γ₂ π hπ) Q
  | ⟨g, ⟨w, hw⟩⟩ => Sum.inr ⟨Sum.inl g, ⟨w, hw⟩⟩

/-- The map of indices `R_{Γ₁}(Q₂) → R_{Γ₂ ∘_π Γ₁}(Q)` of Step 4 of the proof of blueprint
`thm:restriction-compose`: an index of `Q₂` goes through `e₂` and `compIdx₁`, and a generated index
of `Γ₁` through `compIdx₂`. -/
def compIdx : restrictIdx Γ₁ Q₂ → restrictIdx (Γ₁.comp Γ₂ π hπ) Q
  | Sum.inl a₂ => compIdx₁ Γ₁ Γ₂ π hπ Q (e₂ a₂)
  | Sum.inr x => compIdx₂ Γ₁ Γ₂ π hπ Q x

/-- Reading at `G₂(G₁(π(a)))` is injective, since the restriction along the inverse transport
morphism undoes it. -/
theorem compRead_injective (a : D₁.cat.Obj) :
    Function.Injective (compRead (G₂ := G₂) (Y := Y) π hπ a) := by
  intro w w' h
  have hinv : ∀ u : Y.val.obj (G₂.obj a),
      Y.val.restrict (eqToHom (congrArg G₂.obj (hπ a)).symm)
        (compRead (G₂ := G₂) (Y := Y) π hπ a u) = u :=
    fun u => Eq.trans (Y.val.restrict_comp _ _ u).symm
      (Eq.trans (congrArg (fun t => Y.val.restrict t u) (eqToHom_comp_symm _))
        (Y.val.restrict_id _ u))
  exact Eq.trans (hinv w).symm (Eq.trans (congrArg _ h) (hinv w'))

/-- The map `compIdx₁` is injective, by `compRead_injective`. -/
theorem compIdx₁_injective : Function.Injective (compIdx₁ Γ₁ Γ₂ π hπ Q) := by
  intro t t' h
  match t, t', h with
  | Sum.inl a, Sum.inl a', h' => exact congrArg Sum.inl (Sum.inl.inj h')
  | Sum.inl _, Sum.inr ⟨_, ⟨_, _⟩⟩, h' => exact absurd h' Sum.inl_ne_inr
  | Sum.inr ⟨_, ⟨_, _⟩⟩, Sum.inl _, h' => exact absurd h' Sum.inr_ne_inl
  | Sum.inr ⟨g, ⟨w, hw⟩⟩, Sum.inr ⟨g', ⟨w', hw'⟩⟩, h' =>
    have h₁ := Sigma.mk.inj (Sum.inr.inj h')
    have hg : g = g' := Sum.inr.inj h₁.left
    subst hg
    have hw₁ : w = w' := compRead_injective (G₂ := G₂) (Y := Y) π hπ _
      (congrArg Subtype.val (eq_of_heq h₁.right))
    subst hw₁
    rfl

/-- The images of `compIdx₁` and `compIdx₂` are disjoint: the first consists of indices of `Q` and
generated indices of generators of `Γ₂`, the second of generated indices of generators of `Γ₁`. -/
theorem compIdx₁_ne_compIdx₂ (t : restrictIdx Γ₂ Q)
    (x : Σ g : Γ₁.Gen, {w : (restrictModel G₂ Y).val.obj (G₁.obj (Γ₁.arity g)) //
      ¬ ∃ x, (restrictModelHom G₂ i).app _ x = w}) :
    compIdx₁ Γ₁ Γ₂ π hπ Q t ≠ compIdx₂ Γ₁ Γ₂ π hπ Q x := by
  match t, x with
  | Sum.inl _, ⟨_, ⟨_, _⟩⟩ => exact Sum.inl_ne_inr
  | Sum.inr ⟨_, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩ =>
    exact fun h => Sum.inr_ne_inl (Sigma.mk.inj (Sum.inr.inj h)).left

/-- If `e₂` is a bijection, so is the map of indices `compIdx` (Step 4 of the proof of blueprint
`thm:restriction-compose`). An index of the composite is an index of `Q`, reached through `e₂`; a
generated index of `Γ₁`, reached by `compIdx₂`; or a generated index `(g, w')` of `Γ₂`, where `w'`
is the reading of the element `w` obtained from `w'` by restriction along the inverse transport
morphism, which is not of the form `i(x)`, and `(g, w')` is reached through `e₂` and `compIdx₁`. -/
theorem compIdx_bijective (he₂ : Function.Injective e₂ ∧ Function.Surjective e₂) :
    Function.Injective (compIdx Γ₁ Γ₂ π hπ Q Q₂ e₂) ∧
      Function.Surjective (compIdx Γ₁ Γ₂ π hπ Q Q₂ e₂) := by
  refine ⟨fun s s' h => ?_, fun t => ?_⟩
  · match s, s', h with
    | Sum.inl a₂, Sum.inl a₂', h' =>
      exact congrArg Sum.inl (he₂.left (compIdx₁_injective Γ₁ Γ₂ π hπ Q h'))
    | Sum.inl a₂, Sum.inr x, h' => exact absurd h' (compIdx₁_ne_compIdx₂ Γ₁ Γ₂ π hπ Q _ x)
    | Sum.inr x, Sum.inl a₂, h' =>
      exact absurd h'.symm (compIdx₁_ne_compIdx₂ Γ₁ Γ₂ π hπ Q _ x)
    | Sum.inr ⟨g, ⟨w, hw⟩⟩, Sum.inr ⟨g', ⟨w', hw'⟩⟩, h' =>
      have h₁ := Sigma.mk.inj (Sum.inr.inj h')
      have hg : g = g' := Sum.inl.inj h₁.left
      subst hg
      have hw₁ : w = w' := congrArg Subtype.val (eq_of_heq h₁.right)
      subst hw₁
      rfl
  · match t with
    | Sum.inl a =>
      exact Exists.elim (he₂.right (Sum.inl a)) (fun a₂ ha₂ =>
        ⟨Sum.inl a₂, congrArg (compIdx₁ Γ₁ Γ₂ π hπ Q) ha₂⟩)
    | Sum.inr ⟨Sum.inl g, ⟨w, hw⟩⟩ => exact ⟨Sum.inr ⟨g, ⟨w, hw⟩⟩, rfl⟩
    | Sum.inr ⟨Sum.inr g, ⟨w', hw'⟩⟩ =>
      let w := Y.val.restrict (eqToHom (congrArg G₂.obj (hπ (Γ₂.arity g))).symm) w'
      have hw'' : compRead (G₂ := G₂) (Y := Y) π hπ _ w = w' :=
        Eq.trans (Y.val.restrict_comp _ _ w').symm
          (Eq.trans (congrArg (fun t => Y.val.restrict t w') (eqToHom_symm_comp _))
            (Y.val.restrict_id _ w'))
      have hw : ¬ ∃ x, i.app _ x = w := fun hx => hw' (Exists.elim hx (fun x hx' =>
        ⟨X.val.restrict (eqToHom (congrArg G₂.obj (hπ (Γ₂.arity g)))) x,
          Eq.trans (i.naturality _ x) (Eq.trans (congrArg _ hx') hw'')⟩))
      exact Exists.elim (he₂.right (Sum.inr ⟨g, ⟨w, hw⟩⟩)) (fun a₂ ha₂ =>
        ⟨Sum.inl a₂, Eq.trans (congrArg (compIdx₁ Γ₁ Γ₂ π hπ Q) ha₂)
          (congrArg Sum.inr (congrArg (Sigma.mk (Sum.inr g)) (Subtype.ext hw'')))⟩)

/-- A generator `g` of `Γ₂` acts on the read element in the composite system as it acts on the
original one in `Γ₂`: `ψ^* w' = φ_g^* w`, where `ψ` is the cell of `g` in the composite system and
`w'` is `w` read at `G₂(G₁(π(a_g)))`. The cell `ψ` is `φ_g` moved along the same transport morphism.
This is a step of the final paragraph of the proof of blueprint `thm:restriction-compose`. -/
theorem compRead_fill (g : Γ₂.Gen) (w : Y.val.obj (G₂.obj (Γ₂.arity g))) :
    Y.val.restrict ((Γ₁.comp Γ₂ π hπ).fill (Sum.inr g)) (compRead (G₂ := G₂) (Y := Y) π hπ _ w)
      = Y.val.restrict (Γ₂.fill g) w := by
  show Y.val.restrict (D₂.cat.comp (eqToHom (congrArg G₂.obj (hπ (Γ₂.arity g))).symm)
      (Γ₂.fill g)) (Y.val.restrict (eqToHom (congrArg G₂.obj (hπ (Γ₂.arity g)))) w) = _
  refine Eq.trans (Y.val.restrict_comp _ _ _) ?_
  refine congrArg (Y.val.restrict (Γ₂.fill g)) ?_
  refine Eq.trans (Y.val.restrict_comp _ _ w).symm ?_
  exact Eq.trans (congrArg (fun t => Y.val.restrict t w) (eqToHom_comp_symm _))
    (Y.val.restrict_id _ w)

/-- The cells of the indices of `R_{Γ₂}(Q)`, sent by `compIdx₁` and read in `(G₂ ∘ G₁)^*Y`, are
their cells in `G₂^*Y` read in `G₁^*G₂^*Y`: by `lem:cell-to-restrict-comp`, and by `compRead_fill`
for the generated cells (final paragraph of the proof of blueprint `thm:restriction-compose`). -/
theorem compIdx₁_cell : ∀ t : restrictIdx Γ₂ Q,
    restrictIdxCell (Γ₁.comp Γ₂ π hπ) Q (compIdx₁ Γ₁ Γ₂ π hπ Q t)
      = ⟨(restrictIdxCell Γ₂ Q t).1,
        (Y.val.restrictAlong G₂.functor).cellToRestrict G₁ (restrictIdxCell Γ₂ Q t).2⟩
  | Sum.inl _ => congrArg (Sigma.mk _) (Presheaf.cellToRestrict_comp G₂ G₁ Y.val _)
  | Sum.inr ⟨g, ⟨w, _⟩⟩ => congrArg (Sigma.mk _)
      (Eq.trans (congrArg (Y.val.cellToRestrict (GlobularFunctor.comp G₂ G₁))
        (compRead_fill Γ₁ Γ₂ π hπ g w)) (Presheaf.cellToRestrict_comp G₂ G₁ Y.val _))

/-- The cells of the generated indices of `Γ₁`, sent by `compIdx₂` and read in `(G₂ ∘ G₁)^*Y`, are
their cells in `G₁^*G₂^*Y`: the cell of a generator `g` of `Γ₁` in the composite system is
`G₂(φ_g)`, which acts on `Y` as `φ_g` acts on `G₂^*Y` (`lem:cell-to-restrict-restrict-cell`, final
paragraph of the proof of blueprint `thm:restriction-compose`). -/
theorem compIdx₂_cell
    (x : Σ g : Γ₁.Gen, {w : (restrictModel G₂ Y).val.obj (G₁.obj (Γ₁.arity g)) //
      ¬ ∃ x, (restrictModelHom G₂ i).app _ x = w}) :
    restrictIdxCell (Γ₁.comp Γ₂ π hπ) Q (compIdx₂ Γ₁ Γ₂ π hπ Q x)
      = restrictIdxCell Γ₁ Q₂ (Sum.inr x) := by
  match x with
  | ⟨g, ⟨w, _⟩⟩ =>
    refine congrArg (Sigma.mk _) ?_
    refine Eq.trans (Presheaf.cellToRestrict_comp G₂ G₁ Y.val _) ?_
    refine congrArg ((Y.val.restrictAlong G₂.functor).cellToRestrict G₁) ?_
    show Y.val.restrict (eqToHom (G₂.obj_incl _)) (Y.val.restrict
        (D₂.cat.comp (G₂.functor.map (Γ₁.fill g)) (eqToHom (G₂.obj_incl _).symm)) w)
      = Y.val.restrict (G₂.functor.map (Γ₁.fill g)) w
    refine Eq.trans (congrArg (Y.val.restrict _) (Y.val.restrict_comp _ _ w)) ?_
    refine Eq.trans (Y.val.restrict_comp _ _ _).symm ?_
    exact Eq.trans (congrArg (fun t => Y.val.restrict t _) (eqToHom_symm_comp _))
      (Y.val.restrict_id _ _)

end HomotopyHypothesis.Model
