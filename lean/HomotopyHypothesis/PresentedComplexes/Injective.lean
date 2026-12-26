import HomotopyHypothesis.PresentedComplexes.Subterms

/-!
# Morphisms that send attached cells to attached cells

This file formalizes the last result of the blueprint section "Subterms and occurrences"
(`sec:presentedcomplexes-subterms`), Theorem `thm:subterms-injective`. Let `Θ` be a globular
completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `Z` a complex over `E`
with presentation `Q`, `Z'` a complex over `E'` with presentation `Q'`, and `p : Z → σ^*Z'` a
morphism of models of `E` such that, for every index `a` of `Q`, the image `p(z_a)` of the attached
cell `z_a`, read as a cell of `Z'`, is an attached cell of `Z'`. Part (a) of the theorem says that
the subterms of `p(z)` are the images `p(y)` of the subterms `y` of `z`
(`PresentedExt.Hom.isSubterm_map_iff`), and that `p(z)` is over a set `H'` of generators of `E'` if
and only if `z` is over `γ^{-1}H'` (`PresentedExt.Hom.isOver_map_iff`). Part (b) says that if
moreover distinct indices of `Q` have distinct images `p(z_a)`, then `p` is injective on the
`k`-cells for every `k ≥ 0` (`PresentedExt.Hom.injective_of_attached`). These three theorems are
the main declarations of the file; `Enlarge.lean` and `Steps.lean` apply them.

The proofs follow the blueprint. The first paragraph of the blueprint proof, which identifies
`p(X[f])` with the generated cell `γ(X)[f']` and its members with the cells `p(f(e))`, is the pair
of lemmas `PresentedExt.Hom.cellOfRestrict_generated` and `Model.lift_repCompare_tableGen`; the first
is `lem:enlarge-generated`, which the blueprint states just before the theorem, and the second has
no blueprint node. Part (a) is split into two theorems, each of which states the hypothesis on `p`
again; the step of the second that identifies the generator of a generated cell `W'[u'] = p(y)` is
`PresentedExt.Hom.eq_generated_of_map_eq`, also used in the chapters "Relative cylinders" and "The
vertical extension". Part (b) is an induction on the cell `z` (`lem:presented-cell-induction`).

## Background

`IsCompletion Θ` says that `Θ` is a globular completion (`Globular/Completion.lean`,
`def:completion`). A presented extension `E : PresentedExt Θ` (`Presented.lean`,
`def:presented-extension`) consists of a globular extension `E.ext`, a base `Θ → E.ext`, for every
table `T` and every `n ≥ 0` a type `E.Gen T n`, the set `Gen_{T,n}` of generators of arity table
`T` and dimension `n`, and for every generator `X` its output `φ_X`, an `(n+1)`-cell of the
representable `D^T_E = tableRep E.ext T`. A morphism of presented extensions
`(σ, γ) : E → E'` (`PresentedExt.Hom`, in `PresentedHom.lean`, `def:presented-hom`) consists of a
morphism of globular extensions `σ.map : E.ext → E'.ext`, written `σ`, and injective maps
`σ.gen = γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` with `φ_{γ(X)} = ζ^σ_T(φ_X)`, where
`ζ^σ_T : D^T_E → σ^*D^T_{E'}` (`repCompare σ T`, in `BaseChange.lean`,
`def:representable-comparison`) is the comparison morphism of `T`. By
`thm:representable-comparison-free` (b) (`isFreeModel_repCompare σ T`), every morphism of models
`f : D^T_E → σ^*W` has exactly one factorization `f' : D^T_{E'} → W` with `σ^*f' ∘ ζ^σ_T = f`;
in Lean `f'` is `(isFreeModel_repCompare σ T).lift W f` (`Restriction/FreeModel.lean`,
`def:free-model-lift`).

A complex over `E` (`CellComplex E.ext`, in `Complexes.lean`, `def:presented-complex`) is a model
`Z.model` of `E` with a presentation `Q = Z.pres` of the morphism from the empty model as a
relative cell complex; its indices form the type `Z.pres.Idx`, and `Z.pres.cellOf a = (k, z_a)` is
the attached cell `z_a` of the index `a` with its dimension `k`. For a model `Y'` of `E'`, the
restriction `σ^*Y'` (`restrictModel σ Y'`, in `Restriction/Restrict.lean`, `def:restrict-model`)
is a model of `E`, and `Presheaf.cellOfRestrict σ Y'` (`Globular/RestrictCell.lean`,
`def:cell-to-restrict`) reads a `k`-cell of `σ^*Y'` as a `k`-cell of `Y'`. The generating cells
of `D^T_E` are the cells `(tableGen E T).app k e` for the `k`-cells `e` of `[T]`
(`Representables.lean`, `def:table-representable`). For a generator `X` and a morphism of models
`f : D^T_E → Y`, the generated cell `X[f] = f(φ_X)` is `E.generated X f` (`Generated.lean`,
`def:generated-cell`), and its members are the images `f(e)` of the generating cells. Finally
`E.IsSubterm y x` says that `y` is a subterm of `x`, and `E.IsOver H x` that `x` is over the set
`H` of generators (`Subterms.lean`, `def:subterm`).

A cell of a model `Y` in the sense of `def:presheaf-cell`, an element of `Cell(Y)`, is a pair
`(k, x)` of a number `k` and a `k`-cell `x`; in Lean it is an element of
`Σ k : Nat, Y.val.Cell k`. For a cell `z = (k, x)` of `Z` the statements write its image
`p(z) = (k, p(x))`, a cell of `Z'`, as `⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val
(p.app _ z.2)⟩`. A set `H'` of generators of `E'` is a family of predicates, one on each type
`E'.Gen T n`, and `γ^{-1}H'` is the family `fun T n X => H' T n (σ.gen X)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- The factorization through the comparison morphism on generating cells; it identifies the
members of a generated cell in the proof of `thm:subterms-injective`. For a morphism of globular
extensions `σ : E → E'`, a table `T`, a model `Y'` of `E'` and a morphism of models
`g : D^T_E → σ^*Y'`, the factorization `g' : D^T_{E'} → Y'` with `σ^*g' ∘ ζ^σ_T = g` sends the
generating cell of each `k`-cell `e` of `[T]` in `D^T_{E'}` to the image under `g` of the
generating cell of `e` in `D^T_E`, read as a `k`-cell of `Y'`. -/
theorem _root_.HomotopyHypothesis.Model.lift_repCompare_tableGen {E E' : GlobularExtension}
    (σ : GlobularFunctor E E') (T : Table) (Y' : Mod E')
    (g : (modelCat E).Hom (tableRep E T) (restrictModel σ Y')) {k : Nat} (e : T.Cells k) :
    ((isFreeModel_repCompare σ T).lift Y' g).app _ ((tableGen E' T).app k e)
      = Presheaf.cellOfRestrict σ Y'.val (g.app _ ((tableGen E T).app k e)) := by
  -- The equation `σ^*g' ∘ ζ^σ_T = g`, evaluated at the generating cell of `e` in `D^T_E`.
  have h1 := (isFreeModel_repCompare σ T).lift_unit Y' g
  have h2 : (restrictModelHom σ ((isFreeModel_repCompare σ T).lift Y' g)).app _
      ((repCompare σ T).app _ ((tableGen E T).app k e)) = g.app _ ((tableGen E T).app k e) :=
    congrArg (fun u => u.app _ ((tableGen E T).app k e)) h1
  -- The comparison morphism fixes generating cells (`thm:representable-comparison-free` (a)), and
  -- reading a cell in `σ^*Y'` commutes with `g'` (`lem:cell-to-restrict-map`).
  rw [repCompare_tableGen] at h2
  have h3 := Presheaf.cellToRestrict_map σ ((isFreeModel_repCompare σ T).lift Y' g)
    ((tableGen E' T).app k e)
  have h4 : Presheaf.cellToRestrict σ Y'.val
      (((isFreeModel_repCompare σ T).lift Y' g).app _ ((tableGen E' T).app k e))
        = g.app _ ((tableGen E T).app k e) := Eq.trans h3.symm h2
  rw [← h4]
  exact (Presheaf.cellOfRestrict_cellToRestrict σ Y'.val _).symm

/-- **Generated cells under a morphism into a restriction** (`lem:enlarge-generated`); the first
paragraph of the proof of `thm:subterms-injective` applies it. For a morphism of presented extensions `(σ, γ) : E → E'`,
models `Y` of `E` and `Y'` of `E'`, a morphism of models `p : Y → σ^*Y'`, a generator
`X ∈ Gen^E_{T,n}` and a morphism of models `f : D^T_E → Y`, the cell `p(X[f])`, read as a cell of
`Y'`, is the generated cell `γ(X)[f']` for the factorization `f' : D^T_{E'} → Y'` of `p ∘ f`
through `ζ^σ_T`. It is `lem:hom-output` applied to `f'`. -/
theorem PresentedExt.Hom.cellOfRestrict_generated {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') {Y : Mod E.ext} {Y' : Mod E'.ext}
    (p : (modelCat E.ext).Hom Y (restrictModel σ.map Y')) {T : Table} {n : Nat}
    (X : E.Gen T n) (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) :
    Presheaf.cellOfRestrict σ.map Y'.val (p.app _ (E.generated X f))
      = E'.generated (σ.gen X)
          ((isFreeModel_repCompare σ.map T).lift Y' ((modelCat E.ext).comp p f)) := by
  have h1 := (isFreeModel_repCompare σ.map T).lift_unit Y' ((modelCat E.ext).comp p f)
  have h2 : p.app _ (E.generated X f)
      = Presheaf.cellToRestrict σ.map Y'.val (E'.generated (σ.gen X)
          ((isFreeModel_repCompare σ.map T).lift Y' ((modelCat E.ext).comp p f))) :=
    Eq.trans (congrArg (fun g => g.app _ (E.output X)) h1).symm
      (PresentedExt.Hom.generated_restrict σ X _)
  rw [h2]
  exact Presheaf.cellOfRestrict_cellToRestrict σ.map Y'.val _

/-- **Subterms of images under a morphism that sends attached cells to attached cells**, first
statement of part (a) (blueprint `thm:subterms-injective`). Let `Θ` be a globular completion,
`(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `Z` a complex over `E` with
presentation `Q`, `Z'` a complex over `E'` with presentation `Q'`, and `p : Z → σ^*Z'` a morphism
of models of `E` such that for every index `a` of `Q` there is an index `a'` of `Q'` with
`cell_{Q'}(a') = p(z_a)`. Let `z` be a cell of `Z`. A cell `y'` of `Z'` is a subterm of `p(z)` if
and only if `y' = p(y)` for some subterm `y` of `z`. -/
theorem PresentedExt.Hom.isSubterm_map_iff (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    (z : Σ k : Nat, Z.model.val.Cell k) (y' : Σ k : Nat, Z'.model.val.Cell k) :
    E'.IsSubterm y' ⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ ↔
      ∃ y : Σ k : Nat, Z.model.val.Cell k,
        E.IsSubterm y z ∧ y' = ⟨y.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ y.2)⟩ := by
  -- Induction on the cell `z` of `Z` (`lem:presented-cell-induction`), for all cells `y'` of `Z'`
  -- at once; the hypotheses at the source and the target are not used.
  revert y'
  refine E.cell_induction hΘ Z (fun z => ∀ y' : Σ k : Nat, Z'.model.val.Cell k,
    E'.IsSubterm y' ⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ ↔
      ∃ y : Σ k : Nat, Z.model.val.Cell k,
        E.IsSubterm y z ∧ y' = ⟨y.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ y.2)⟩)
    ?_ ?_ z
  -- Attached cells: `p(z_a)` is the attached cell `z'_{a'}` of `Z'`, and by `lem:subterm-basic` (b)
  -- in `Z'` and in `Z` both sides of the equivalence say that `y' = p(z_a)`.
  · intro a _ y'
    refine Exists.elim (hp a) (fun a' ha' => ?_)
    rw [← ha', E'.isSubterm_cellOf_iff hΘ Z' a' y', ha']
    constructor
    · intro h
      exact ⟨Z.pres.cellOf a, PresentedExt.IsSubterm.refl _, h⟩
    · intro h
      refine Exists.elim h (fun y hy => ?_)
      have hya : y = Z.pres.cellOf a := (E.isSubterm_cellOf_iff hΘ Z a y).1 hy.1
      subst hya
      exact hy.2
  -- Generated cells `z = X[f]`: `p(z) = γ(X)[f']`, whose members are the cells `f'(e) = p(f(e))`;
  -- `lem:subterm-basic` (c) in `Z'` and in `Z` and the induction hypothesis at the members `f(e)`
  -- give the two directions.
  · intro T n X f ih _ _ y'
    have hgen := σ.cellOfRestrict_generated p X f
    have hmem : ∀ (k : Nat) (e : T.Cells k),
        (⟨k, ((isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)).app _
            ((tableGen E'.ext T).app k e)⟩ : Σ k : Nat, Z'.model.val.Cell k)
          = ⟨k, Presheaf.cellOfRestrict σ.map Z'.model.val
              (p.app _ (f.app _ ((tableGen E.ext T).app k e)))⟩ := fun k e =>
      congrArg (Sigma.mk k) (lift_repCompare_tableGen σ.map T Z'.model _ e)
    show E'.IsSubterm y'
        ⟨n + 1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (E.generated X f))⟩ ↔ _
    rw [hgen, E'.isSubterm_generated_iff hΘ Z' (σ.gen X) _ (CellComplex.not_factors Z' _) y']
    constructor
    · intro h
      cases h with
      | inl h =>
        exact ⟨⟨n + 1, E.generated X f⟩, PresentedExt.IsSubterm.refl _,
          Eq.trans h (congrArg (Sigma.mk (n + 1)) hgen).symm⟩
      | inr h =>
        refine Exists.elim h (fun k hk => Exists.elim hk (fun e he => ?_))
        rw [hmem k e] at he
        refine Exists.elim ((ih k e y').1 he) (fun y hy => ?_)
        exact ⟨y, hy.1.trans (PresentedExt.IsSubterm.member X f (PresentedExt.IsSubterm.refl _) e),
          hy.2⟩
    · intro h
      refine Exists.elim h (fun y hy => ?_)
      cases (E.isSubterm_generated_iff hΘ Z X f (CellComplex.not_factors Z f) y).1 hy.1 with
      | inl h1 =>
        subst h1
        exact Or.inl (Eq.trans hy.2 (congrArg (Sigma.mk (n + 1)) hgen))
      | inr h1 =>
        refine Exists.elim h1 (fun k hk => Exists.elim hk (fun e he => ?_))
        have h2 := (ih k e y').2 ⟨y, he, hy.2⟩
        rw [← hmem k e] at h2
        exact Or.inr ⟨k, e, h2⟩

/-- Generated cells in the image of `p` (a step of the proof of `thm:subterms-injective` (a); no node
of its own). With `(σ, γ)`, `Z`, `Z'`, `p` and `hp` as in `isOver_map_iff`, let `W' ∈ Gen^{E'}_{T,n}`,
`u' : D^T_{E'} → Z'` and `y` a cell of `Z` with `W'[u'] = p(y)`. Then `y = W[u]` with `γ(W) = W'`
and `u'` the factorization of `p ∘ u` through `ζ^σ_T`: by the normal form in `Z`
(`thm:presented-normal-form`) `y` is attached or generated, `p` of an attached cell is attached,
and `p(W[u]) = γ(W)[u']` (`lem:enlarge-generated`), so the normal form in `Z'` concludes. -/
theorem PresentedExt.Hom.eq_generated_of_map_eq (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    {T : Table} {n : Nat} (W' : E'.Gen T n) (u' : (modelCat E'.ext).Hom (tableRep E'.ext T) Z'.model)
    (y : Σ k : Nat, Z.model.val.Cell k)
    (h : (⟨n + 1, E'.generated W' u'⟩ : Σ k : Nat, Z'.model.val.Cell k)
      = ⟨y.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ y.2)⟩) :
    ∃ (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) Z.model),
      y = ⟨n + 1, E.generated W u⟩ ∧ σ.gen W = W' ∧
        (isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p u) = u' := by
  refine Exists.elim ((E.nfMap_bijective hΘ Z).2 y) (fun c hc => ?_)
  subst hc
  cases c with
  | inl a =>
    refine Exists.elim (hp a) (fun a' ha' => ?_)
    have h1 : E'.nfMap Z' (Sum.inr ⟨T, n, W', u'⟩) = E'.nfMap Z' (Sum.inl a') := Eq.trans h ha'.symm
    exact absurd ((E'.nfMap_bijective hΘ Z').1 h1) Sum.inr_ne_inl
  | inr t =>
    cases t with
    | mk T₀ t =>
      cases t with
      | mk n₀ t =>
        cases t with
        | mk W₀ u₀ =>
          have h1 : E'.nfMap Z' (Sum.inr ⟨T, n, W', u'⟩) = E'.nfMap Z' (Sum.inr ⟨T₀, n₀, σ.gen W₀,
              (isFreeModel_repCompare σ.map T₀).lift Z'.model ((modelCat E.ext).comp p u₀)⟩) :=
            Eq.trans h (congrArg (Sigma.mk (n₀ + 1)) (σ.cellOfRestrict_generated p W₀ u₀))
          have h2 := (E'.nfMap_bijective hΘ Z').1 h1
          generalize hX₁ : σ.gen W₀ = X₁ at h2
          generalize hg : (isFreeModel_repCompare σ.map T₀).lift Z'.model
            ((modelCat E.ext).comp p u₀) = g₁ at h2
          cases h2
          exact ⟨W₀, u₀, rfl, hX₁, hg⟩

/-- **Generators of images under a morphism that sends attached cells to attached cells**, second
statement of part (a) (blueprint `thm:subterms-injective`). Let `Θ` be a globular completion,
`(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `Z` a complex over `E` with
presentation `Q`, `Z'` a complex over `E'` with presentation `Q'`, and `p : Z → σ^*Z'` a morphism
of models of `E` such that for every index `a` of `Q` there is an index `a'` of `Q'` with
`cell_{Q'}(a') = p(z_a)`. Let `H'` be a set of generators of `E'` and `z` a cell of `Z`. Then
`p(z)` is over `H'` if and only if `z` is over `γ^{-1}H' = {X : γ(X) ∈ H'}`. -/
theorem PresentedExt.Hom.isOver_map_iff (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    (H' : (T : Table) → (n : Nat) → E'.Gen T n → Prop) (z : Σ k : Nat, Z.model.val.Cell k) :
    E'.IsOver H' ⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ ↔
      E.IsOver (fun T n X => H' T n (σ.gen X)) z := by
  constructor
  -- "Only if": for an occurrence `(X, f)` of `z`, `(γ(X), f')` is an occurrence of `p(z)` (first part).
  · intro h T n X f hX
    have h1 := (σ.isSubterm_map_iff hΘ Z Z' p hp z _).2 ⟨_, hX, rfl⟩
    have h2 := σ.cellOfRestrict_generated p X f
    rw [h2] at h1
    exact h T n (σ.gen X) _ h1
  -- "If": an occurrence `(X', g)` of `p(z)` has `X'[g] = p(y)` for a subterm `y` of `z` (first
  -- statement of (a)), and `y = X₀[f₀]` with `X' = γ(X₀)` (`eq_generated_of_map_eq`).
  · intro h T n X' g hX'
    refine Exists.elim ((σ.isSubterm_map_iff hΘ Z Z' p hp z _).1 hX') (fun y hy => ?_)
    refine Exists.elim (σ.eq_generated_of_map_eq hΘ Z Z' p hp X' g y hy.2) (fun X₀ hX₀ => ?_)
    refine Exists.elim hX₀ (fun f₀ hf₀ => ?_)
    rw [← hf₀.2.1]
    exact h _ _ X₀ f₀ (Eq.subst (motive := fun w => E.IsSubterm w z) hf₀.1 hy.1)

/-- **Injectivity on cells of a morphism that sends attached cells to attached cells**, part (b)
(blueprint `thm:subterms-injective`). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a
morphism of presented extensions over `Θ`, `Z` a complex over `E` with presentation `Q`, `Z'` a
complex over `E'` with presentation `Q'`, and `p : Z → σ^*Z'` a morphism of models of `E` such
that for every index `a` of `Q` there is an index `a'` of `Q'` with `cell_{Q'}(a') = p(z_a)`.
Suppose that `a = b` for all indices `a`, `b` of `Q` with `p(z_a) = p(z_b)`. Then, for every
`k ≥ 0`, the map `x ↦ p(x)` from the `k`-cells of `Z` to the `k`-cells of `Z'` is injective. -/
theorem PresentedExt.Hom.injective_of_attached (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    (hinj : ∀ a b : Z.pres.Idx,
      (⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩ :
          Σ k : Nat, Z'.model.val.Cell k)
        = ⟨(Z.pres.cellOf b).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf b).2)⟩ →
        a = b)
    (k : Nat) :
    Function.Injective (fun z : Z.model.val.Cell k =>
      Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z)) := by
  -- The statement for the cells of all dimensions, by induction on the cell `z` of `Z`
  -- (`lem:presented-cell-induction`) for all cells `z'` at once, as in the blueprint. In both cases
  -- `thm:presented-normal-form` in `Z` splits `z'` into an attached or a generated cell.
  have key : ∀ z z' : Σ k : Nat, Z.model.val.Cell k,
      (⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ :
          Σ k : Nat, Z'.model.val.Cell k)
        = ⟨z'.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z'.2)⟩ → z = z' := by
    intro z
    refine E.cell_induction hΘ Z (fun z => ∀ z' : Σ k : Nat, Z.model.val.Cell k,
      (⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ :
          Σ k : Nat, Z'.model.val.Cell k)
        = ⟨z'.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z'.2)⟩ → z = z') ?_ ?_ z
    -- The cell `z = z_a` is attached. If `z' = z_b`, then `a = b` by the hypothesis of (b). If
    -- `z' = Y[g]`, then `p(z_a)` is an attached cell of `Z'` and the generated cell `γ(Y)[g']`,
    -- which `thm:presented-normal-form` in `Z'` excludes.
    · intro a _ z' h
      refine Exists.elim ((E.nfMap_bijective hΘ Z).2 z') (fun c hc => ?_)
      subst hc
      cases c with
      | inl b =>
        have hab : a = b := hinj a b h
        subst hab
        rfl
      | inr t =>
        cases t with
        | mk T t =>
          cases t with
          | mk n t =>
            cases t with
            | mk Y g =>
              refine Exists.elim (hp a) (fun a' ha' => ?_)
              have h1 : E'.nfMap Z' (Sum.inl a') = E'.nfMap Z' (Sum.inr ⟨T, n, σ.gen Y,
                  (isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p g)⟩) :=
                Eq.trans ha' (Eq.trans h
                  (congrArg (Sigma.mk (n + 1)) (σ.cellOfRestrict_generated p Y g)))
              exact absurd ((E'.nfMap_bijective hΘ Z').1 h1) Sum.inl_ne_inr
    -- The cell `z = X[f]` is generated. The case `z' = z_b` is excluded as above. If `z' = Y[g]`,
    -- the uniqueness in the normal form of `Z'`, applied to `γ(X)[f'] = γ(Y)[g']`, gives equal
    -- arity tables and dimensions, `γ(X) = γ(Y)` and `f' = g'`; then `X = Y` since `γ` is
    -- injective.
    · intro T n X f ih _ _ z' h
      refine Exists.elim ((E.nfMap_bijective hΘ Z).2 z') (fun c hc => ?_)
      subst hc
      cases c with
      | inl b =>
        refine Exists.elim (hp b) (fun b' hb' => ?_)
        have h1 : E'.nfMap Z' (Sum.inr ⟨T, n, σ.gen X,
            (isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)⟩)
              = E'.nfMap Z' (Sum.inl b') :=
          Eq.trans (congrArg (Sigma.mk (n + 1)) (σ.cellOfRestrict_generated p X f)).symm
            (Eq.trans h hb'.symm)
        exact absurd ((E'.nfMap_bijective hΘ Z').1 h1) Sum.inr_ne_inl
      | inr t =>
        cases t with
        | mk T' t =>
          cases t with
          | mk n' t =>
            cases t with
            | mk Y g =>
              have h1 : E'.nfMap Z' (Sum.inr ⟨T, n, σ.gen X,
                  (isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)⟩)
                    = E'.nfMap Z' (Sum.inr ⟨T', n', σ.gen Y,
                  (isFreeModel_repCompare σ.map T').lift Z'.model
                    ((modelCat E.ext).comp p g)⟩) :=
                Eq.trans (congrArg (Sigma.mk (n + 1)) (σ.cellOfRestrict_generated p X f)).symm
                  (Eq.trans h (congrArg (Sigma.mk (n' + 1)) (σ.cellOfRestrict_generated p Y g)))
              have h2 := (E'.nfMap_bijective hΘ Z').1 h1
              generalize hX₁ : σ.gen X = X₁ at h2
              generalize hY₁ : σ.gen Y = Y₁ at h2
              generalize hf₁ : (isFreeModel_repCompare σ.map T).lift Z'.model
                ((modelCat E.ext).comp p f) = f₁ at h2
              generalize hg₁ : (isFreeModel_repCompare σ.map T').lift Z'.model
                ((modelCat E.ext).comp p g) = g₁ at h2
              cases h2
              have hXY : X = Y := σ.gen_injective (Eq.trans hX₁ hY₁.symm)
              subst hXY
              -- `f = g` by `thm:table-representable-families` (c): at each main disk `m_i`,
              -- `p(f(m_i)) = f'(m_i) = g'(m_i) = p(g(m_i))`, and the induction hypothesis at the
              -- member `f(m_i)` gives `f(m_i) = g(m_i)`.
              have hfg : f = g := by
                refine hom_ext_legs (chosenCocone_isColimit E.ext T) f g (fun i => ?_)
                have hm : (⟨T.label (Sum.inl i), Presheaf.cellOfRestrict σ.map Z'.model.val
                      (p.app _ (f.app _ ((tableGen E.ext T).app _ (T.disk i))))⟩ :
                        Σ k : Nat, Z'.model.val.Cell k)
                    = ⟨T.label (Sum.inl i), Presheaf.cellOfRestrict σ.map Z'.model.val
                      (p.app _ (g.app _ ((tableGen E.ext T).app _ (T.disk i))))⟩ := by
                  have hf₂ := lift_repCompare_tableGen σ.map T Z'.model
                    ((modelCat E.ext).comp p f) (T.disk i)
                  have hg₂ := lift_repCompare_tableGen σ.map T Z'.model
                    ((modelCat E.ext).comp p g) (T.disk i)
                  rw [hf₁] at hf₂
                  rw [hg₁] at hg₂
                  exact congrArg (Sigma.mk (T.label (Sum.inl i))) (Eq.trans hf₂.symm hg₂)
                have hm' := ih _ (T.disk i)
                  ⟨T.label (Sum.inl i), g.app _ ((tableGen E.ext T).app _ (T.disk i))⟩ hm
                have hm'' : f.app _ ((tableGen E.ext T).app _ (T.disk i))
                    = g.app _ ((tableGen E.ext T).app _ (T.disk i)) :=
                  eq_of_heq (Sigma.mk.inj hm').right
                rw [tableGen_disk] at hm''
                exact hm''
              subst hfg
              rfl
  -- The statement in a fixed dimension `k`.
  intro z₁ z₂ h
  have h1 := key ⟨k, z₁⟩ ⟨k, z₂⟩ (congrArg (Sigma.mk k) h)
  exact eq_of_heq (Sigma.mk.inj h1).right

end HomotopyHypothesis.Globular
