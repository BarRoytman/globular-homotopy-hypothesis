import HomotopyHypothesis.Prerequisites.Colimit
import HomotopyHypothesis.Prerequisites.Yoneda
import HomotopyHypothesis.Prerequisites.Free

/-!
# Limits of sets

This file formalizes the section "Limits of sets" of the Prerequisites chapter (blueprint
`sec:limits`). For a functor `F : J → C` into a small category and a presheaf `X` on `C`, a family
`s_j ∈ X(F(j))` is compatible (`Presheaf.IsCompatible`, `def:compatible-family`) when
`X(F(f))(s_j) = s_i` for every morphism `f : i → j` of `J`. The presheaf `X` sends a cocone `c`
under `F` with vertex `P` to a limit (`Presheaf.SendsToLimit`, `def:sends-to-limit`) when every
compatible family is the family of restrictions `(X(c_j)(x))_j` of exactly one element `x ∈ X(P)`.

As the blueprint explains (`rem:sends-to-limit`), this replaces the statement that `X`, as a
functor `Cᵒᵖ → Set`, carries `c` to a limit cone: the library has no category of sets and no cones,
and the condition is stated as existence and uniqueness of `x` for each compatible family, the form
of the universal property of colimits, rather than as bijectivity of a map onto the set of
compatible families, which is never formed. The cocone `c` is arbitrary; it need not be a colimit.

The other results: over a free category, compatibility along the edges suffices
(`lem:compatible-of-edges`); being sent to a limit is invariant under an isomorphism of vertices
compatible with the legs (`lem:sends-to-limit-iso`); the amalgamation of a compatible family
(`def:amalgamation`) restricts to the family (`lem:amalgamation-leg`), and elements at the vertex
are determined by their restrictions (`lem:sends-to-limit-ext`); and representable presheaves send
colimits to limits (`lem:yoneda-sends-to-limit`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe v

/-- **Compatible family** (blueprint `def:compatible-family`). For a functor `F : J → C` and a
presheaf `X` on `C`, a family `s` with `s_j ∈ X(F(j))` for every object `j` of `J` is compatible if
`X(F(f))(s_j) = s_i` for every morphism `f : i → j` of `J`. -/
def Presheaf.IsCompatible {J : Category.{v}} {C : SmallCategory} (X : Presheaf C)
    (F : Functor J C) (s : (j : J.Obj) → X.obj (F.obj j)) : Prop :=
  ∀ {i j : J.Obj} (f : J.Hom i j), X.restrict (F.map f) (s j) = s i

/-- The definition of a compatible family, unfolded: `s` is compatible exactly when
`X(F(f))(s_j) = s_i` for every morphism `f : i → j` of `J`. It holds by definition and has no
blueprint node of its own. -/
theorem Presheaf.isCompatible_def {J : Category.{v}} {C : SmallCategory} (X : Presheaf C)
    (F : Functor J C) (s : (j : J.Obj) → X.obj (F.obj j)) :
    X.IsCompatible F s ↔ ∀ {i j : J.Obj} (f : J.Hom i j), X.restrict (F.map f) (s j) = s i :=
  Iff.rfl

/-- The **family of restrictions** `(X(c_j)(x))_j` of an element `x ∈ X(P)` along a cocone `c`
under `F` with vertex `P` (blueprint `def:compatible-family`). -/
def Presheaf.familyOf {J : Category.{v}} {C : SmallCategory} (X : Presheaf C)
    {F : Functor J C} (c : Cocone F) (x : X.obj c.pt) : (j : J.Obj) → X.obj (F.obj j) :=
  fun j => X.restrict (c.leg j) x

/-- **Restrictions along a cocone are compatible** (blueprint `lem:family-compatible`): for a
cocone `c` under `F` with vertex `P` and `x ∈ X(P)`, the family of restrictions of `x` along `c` is
compatible. -/
theorem Presheaf.familyOf_isCompatible {J : Category.{v}} {C : SmallCategory}
    (X : Presheaf C) {F : Functor J C} (c : Cocone F) (x : X.obj c.pt) :
    X.IsCompatible F (X.familyOf c x) := by
  intro i j f
  show X.restrict (F.map f) (X.restrict (c.leg j) x) = X.restrict (c.leg i) x
  refine Eq.trans (X.restrict_comp (c.leg j) (F.map f) x).symm ?_
  exact congrArg (fun t => X.restrict t x) (c.leg_comp f)

/-- **Over a free category, compatibility along the edges suffices** (blueprint
`lem:compatible-of-edges`). For a graph `G`, a functor `F : Free(G) → C` and a family `s` with
`s_v ∈ X(F(v))` for every vertex `v`, if `X(F(e))(s_b) = s_a` for every edge `e : a → b`, read as
the one-edge path `Path.cons e (Path.nil b)`, then `s` is compatible. The proof is by induction on
paths: the image of a path `e · p` is the image of `p` composed with the image of `e`. -/
theorem Presheaf.isCompatible_of_edge {G : Graph} {C : SmallCategory} (X : Presheaf C)
    (F : Functor G.free C) (s : (j : G.Vert) → X.obj (F.obj j))
    (h : ∀ {a b : G.Vert} (e : G.Edge a b),
      X.restrict (F.map (Path.cons e (Path.nil b))) (s b) = s a) :
    X.IsCompatible F s := by
  intro i j f
  induction f with
  | nil a =>
    exact Eq.trans (congrArg (fun t => X.restrict t (s a)) (F.map_id a)) (X.restrict_id _ (s a))
  | cons e p ih =>
    have hc : F.map (Path.cons e p) = C.comp (F.map p) (F.map (Path.cons e (Path.nil _))) :=
      F.map_comp p (Path.cons e (Path.nil _))
    refine Eq.trans (congrArg (fun t => X.restrict t _) hc) ?_
    refine Eq.trans (X.restrict_comp _ _ _) ?_
    refine Eq.trans (congrArg (X.restrict (F.map (Path.cons e (Path.nil _)))) ih) ?_
    exact h e

/-- **Sending a cocone to a limit** (blueprint `def:sends-to-limit`). The presheaf `X` sends the
cocone `c` under `F` with vertex `P` to a limit if for every compatible family `s` there is exactly
one `x ∈ X(P)` with `X(c_j)(x) = s_j` for every object `j` of `J`: one exists, and every other
element with these restrictions equals it. -/
def Presheaf.SendsToLimit {J : Category.{v}} {C : SmallCategory} (X : Presheaf C)
    {F : Functor J C} (c : Cocone F) : Prop :=
  ∀ s : (j : J.Obj) → X.obj (F.obj j), X.IsCompatible F s →
    ∃ x : X.obj c.pt, (∀ j : J.Obj, X.restrict (c.leg j) x = s j) ∧
      ∀ x' : X.obj c.pt, (∀ j : J.Obj, X.restrict (c.leg j) x' = s j) → x' = x

/-- The definition of sending a cocone to a limit, unfolded. It holds by definition and has no
blueprint node of its own. -/
theorem Presheaf.sendsToLimit_def {J : Category.{v}} {C : SmallCategory} (X : Presheaf C)
    {F : Functor J C} (c : Cocone F) :
    X.SendsToLimit c ↔ ∀ s : (j : J.Obj) → X.obj (F.obj j), X.IsCompatible F s →
      ∃ x : X.obj c.pt, (∀ j : J.Obj, X.restrict (c.leg j) x = s j) ∧
        ∀ x' : X.obj c.pt, (∀ j : J.Obj, X.restrict (c.leg j) x' = s j) → x' = x :=
  Iff.rfl

/-- **Sending a cocone to a limit is invariant under isomorphism** (blueprint
`lem:sends-to-limit-iso`). Let `c` and `c'` be cocones under `F` with vertices `P` and `P'`, and
`e : P ≅ P'` an isomorphism with `e ∘ c_j = c'_j` for every `j`. If `X` sends `c` to a limit, so
does `c'`: the element for `c'` is `X(e⁻¹)(x)` for the element `x` for `c`, since
`e⁻¹ ∘ c'_j = c_j`. -/
theorem Presheaf.SendsToLimit.of_iso {J : Category.{v}} {C : SmallCategory} {X : Presheaf C}
    {F : Functor J C} {c c' : Cocone F} (h : X.SendsToLimit c) (e : Iso (C := C) c.pt c'.pt)
    (he : ∀ j : J.Obj, C.comp e.hom (c.leg j) = c'.leg j) : X.SendsToLimit c' := by
  intro s hs
  have hinv : ∀ j : J.Obj, C.comp e.inv (c'.leg j) = c.leg j := fun j =>
    Eq.trans (congrArg (fun t => C.comp e.inv t) (he j).symm)
      (Eq.trans (C.assoc _ _ _).symm
        (Eq.trans (congrArg (fun t => C.comp t (c.leg j)) e.inv_hom) (C.id_comp (c.leg j))))
  refine Exists.elim (h s hs) (fun x hx => ⟨X.restrict e.inv x, ?_, ?_⟩)
  · intro j
    refine Eq.trans (X.restrict_comp e.inv (c'.leg j) x).symm ?_
    exact Eq.trans (congrArg (fun t => X.restrict t x) (hinv j)) (hx.left j)
  · intro x' hx'
    have h1 : X.restrict e.hom x' = x := by
      refine hx.right _ (fun j => ?_)
      refine Eq.trans (X.restrict_comp e.hom (c.leg j) x').symm ?_
      exact Eq.trans (congrArg (fun t => X.restrict t x') (he j)) (hx' j)
    refine Eq.trans (X.restrict_id _ x').symm ?_
    refine Eq.trans (congrArg (fun t => X.restrict t x') e.hom_inv).symm ?_
    refine Eq.trans (X.restrict_comp e.hom e.inv x') ?_
    exact congrArg (X.restrict e.inv) h1

/-- **Amalgamation** (blueprint `def:amalgamation`). When `X` sends the cocone `c` with vertex `P`
to a limit, the amalgamation of a compatible family `s` is the element `x ∈ X(P)` with
`X(c_j)(x) = s_j` for every `j`. It is extracted from the existence clause by the axiom of choice;
by the uniqueness clause nothing depends on the choice (`rem:amalgamation-choice`). -/
noncomputable def Presheaf.SendsToLimit.amalgam {J : Category.{v}} {C : SmallCategory}
    {X : Presheaf C} {F : Functor J C} {c : Cocone F} (h : X.SendsToLimit c)
    (s : (j : J.Obj) → X.obj (F.obj j)) (hs : X.IsCompatible F s) : X.obj c.pt :=
  (h s hs).choose

/-- **The amalgamation restricts to the family** (blueprint `lem:amalgamation-leg`):
`X(c_j)(amalgam s) = s_j` for every object `j` of `J`. -/
theorem Presheaf.SendsToLimit.amalgam_leg {J : Category.{v}} {C : SmallCategory}
    {X : Presheaf C} {F : Functor J C} {c : Cocone F} (h : X.SendsToLimit c)
    (s : (j : J.Obj) → X.obj (F.obj j)) (hs : X.IsCompatible F s) (j : J.Obj) :
    X.restrict (c.leg j) (h.amalgam s hs) = s j :=
  (h s hs).choose_spec.left j

/-- **Elements at the vertex are determined by their restrictions** (blueprint
`lem:sends-to-limit-ext`). When `X` sends `c` to a limit, two elements `x, x' ∈ X(P)` with
`X(c_j)(x) = X(c_j)(x')` for every `j` are equal: both have the restrictions of `x'`, a compatible
family by `lem:family-compatible`. -/
theorem Presheaf.SendsToLimit.ext {J : Category.{v}} {C : SmallCategory} {X : Presheaf C}
    {F : Functor J C} {c : Cocone F} (h : X.SendsToLimit c) (x x' : X.obj c.pt)
    (hxx : ∀ j : J.Obj, X.restrict (c.leg j) x = X.restrict (c.leg j) x') : x = x' :=
  Exists.elim (h (X.familyOf c x') (X.familyOf_isCompatible c x')) (fun _ hw =>
    Eq.trans (hw.right x hxx) (hw.right x' (fun _ => rfl)).symm)

/-- **Representable presheaves send colimits to limits** (blueprint `lem:yoneda-sends-to-limit`).
For a colimit cocone `c` under `F : J → C` and an object `a` of `C`, the representable presheaf
`yoneda a` sends `c` to a limit. A compatible family in `yoneda a` is the family of legs of a
cocone under `F` with vertex `a`, and the universal property of `c` gives the unique element. -/
theorem yoneda_sendsToLimit {J : Category.{v}} {C : SmallCategory} {F : Functor J C}
    {c : Cocone F} (hc : IsColimit c) (a : C.Obj) : (yoneda a).SendsToLimit c := by
  intro s hs
  refine hc { pt := a, leg := s, leg_comp := fun f => hs f }

end HomotopyHypothesis.CategoryTheory
