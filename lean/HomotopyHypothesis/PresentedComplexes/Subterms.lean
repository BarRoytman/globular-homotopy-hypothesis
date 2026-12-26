import HomotopyHypothesis.PresentedComplexes.CellNormalForm
import HomotopyHypothesis.PresentedComplexes.SumCompare

/-!
# Subterms and occurrences

Let `Θ` be a globular extension and `E` a presented extension over `Θ`. This file defines the
subterm relation on the cells of a model `Y` of `E`, the least relation such that every cell is a
subterm of itself and the members `f(e)` of a generated cell `X[f]` that is a subterm of `x` are
subterms of `x`; and it defines when a cell is over a set `H` of generators: when `X ∈ H` for every
occurrence `(X, f)` of the cell, a pair such that `X[f]` is a subterm of it. Over a globular
completion it then proves how subterms are determined by the normal form: for a complex relative
to a model `B` with base map `i`, an attached cell is its only subterm, and the subterms of `X[f]`,
with `f` not factoring through `i`, are `X[f]` and the subterms of its members; for complexes, a
subterm other than the cell has smaller rank, the subterms of the image of a cell under a morphism
of models are images of its subterms or subterms of images of its attached subterms, and every
cell has finitely many subterms.

The file formalizes the first part of the blueprint section "Subterms and occurrences"
(`sec:presentedcomplexes-subterms`): `def:subterm` (`PresentedExt.IsSubterm`,
`PresentedExt.IsOver`), `def:attached-subterm` (`PresentedExt.IsAttachedSubterm`),
`lem:subterm-basic` (`PresentedExt.IsSubterm.trans`, `PresentedExt.isSubterm_cellOf_iff`,
`PresentedExt.isSubterm_generated_iff`), `cor:subterm-over` (`PresentedExt.IsOver.of_isSubterm`,
`PresentedExt.isOver_cellOf`, `PresentedExt.isOver_generated_iff`), `lem:subterm-rank`
(`PresentedExt.rank_le_of_isSubterm`, `PresentedExt.rank_lt_of_isSubterm_ne`), `lem:subterms-image`
(`PresentedExt.isSubterm_image`, `PresentedExt.isOccurrence_image`) and `lem:subterms-finite`
(`PresentedExt.isFinite_subterms`). The rest of the section is in `Injective.lean`.

The proofs are those of the blueprint. The encodings are recorded in `rem:subterm-encoding`: the
subterm relation is an inductive predicate, so that its leastness is induction on the derivation of
a subterm; a set of generators is a family of predicates `H T n` on the sets `Gen_{T,n}`; and
occurrences have no definition of their own, the predicate `IsOver` quantifying over the pairs
`(X, f)` directly. The letter `X` names generators, so the base model of a complex is `B`.

## Background

A cell of a model `Y` of all dimensions is an element of `Σ k : Nat, Y.val.Cell k`; a generated
cell `X[f] = f(φ_X)` with `X ∈ Gen_{T,n}` (`E.generated X f`, `Generated.lean`,
`def:generated-cell`) is read as `⟨n + 1, E.generated X f⟩`, and a member `f(e)`, for a `k`-cell
`e` of `[T]`, as `⟨k, f.app _ ((tableGen E.ext T).app k e)⟩`, where `D^T = tableRep E.ext T` and
`tableGen E.ext T : [T] → D^T` gives its generating cells (`def:table-representable`).

A complex `Z` over `E` relative to a model `B` (`RelComplex E.ext B`, `Complexes.lean`,
`def:presented-complex`) is a model `Z.model` with a base map `Z.base : B → Z.model` and a
presentation `Z.pres` of it as a relative cell complex, with indices `Z.pres.Idx` and attached
cells `z_a = Z.pres.cellOf a`; a complex (`CellComplex E.ext`) is the case of the empty model. A
morphism `f` factors through `i` (`FactorsThrough i f`, `FactorBase.lean`, `def:factors-through`)
if `f = i ∘ v` for some `v`. Over a globular completion (`hΘ : IsCompletion Θ`, `def:completion`)
every cell of `Z` is exactly one old cell `i(b)`, attached cell, or generated cell `X[f]` with `f`
not factoring through `i` (`thm:relative-normal-form`, `RelNormalForm.lean`); the two consequences
used here are `generated_ne_cellOf` and `eq_of_generated_eq` (`RelRank.lean`). For a complex, the
rank `ρ` of its presentation relative to the base (`E.relRank hΘ Z.pres`, `def:relative-rank`)
decreases from `X[f]` to its members, and `PresentedExt.cell_induction` is induction on cells
(`lem:presented-cell-induction`). A set `V` is finite (`IsFinite V`, `Prerequisites/Free.lean`,
`def:finite-set`) when every family of natural numbers indexed by `V` has an upper bound.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **Subterms** (blueprint `def:subterm` (1)). Let `Θ` be a globular extension, `E` a presented
extension over `Θ` and `Y` a model of `E`. The subterm relation on the cells of `Y` of all
dimensions is the least relation such that (i) every cell `x` is a subterm of `x`, and (ii) if
`X[f]` is a subterm of `x`, for a table `T`, a number `n`, a generator `X ∈ Gen_{T,n}` and a
morphism of models `f : D^T → Y`, then every member `f(e)` of `X[f]` is a subterm of `x`.
`E.IsSubterm y x` says that `y` is a subterm of `x`; as an inductive predicate it is the least
relation closed under its two rules (`rem:subterm-encoding`). -/
inductive PresentedExt.IsSubterm (E : PresentedExt Θ) {Y : Mod E.ext} :
    (Σ k : Nat, Y.val.Cell k) → (Σ k : Nat, Y.val.Cell k) → Prop
  /-- Property (i): every cell is a subterm of itself. -/
  | refl (x : Σ k : Nat, Y.val.Cell k) : IsSubterm E x x
  /-- Property (ii): the member `f(e)` of a generated cell `X[f]` that is a subterm of `x` is a
  subterm of `x`. -/
  | member {T : Table} {n : Nat} (X : E.Gen T n)
      (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) {x : Σ k : Nat, Y.val.Cell k}
      (h : IsSubterm E ⟨n + 1, E.generated X f⟩ x) {k : Nat} (e : T.Cells k) :
      IsSubterm E ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ x

/-- **Cells over a set of generators** (blueprint `def:subterm` (2), (3)). Let `Θ` be a globular
extension, `E` a presented extension over `Θ`, `Y` a model of `E` and `H` a set of generators of
`E`. A cell `x` of `Y` is over `H` if `X ∈ H` for every occurrence `(X, f)` of `x`, that is, for
every table `T`, number `n`, generator `X ∈ Gen_{T,n}` and morphism of models `f : D^T → Y` such
that `X[f]` is a subterm of `x`. The set `H` is given as the family of predicates `H T n` on the
sets `Gen_{T,n}`, with `H T n X` meaning `X ∈ H` (`rem:subterm-encoding`). -/
def PresentedExt.IsOver (E : PresentedExt Θ) {Y : Mod E.ext}
    (H : (T : Table) → (n : Nat) → E.Gen T n → Prop) (x : Σ k : Nat, Y.val.Cell k) : Prop :=
  ∀ (T : Table) (n : Nat) (X : E.Gen T n) (f : (modelCat E.ext).Hom (tableRep E.ext T) Y),
    E.IsSubterm ⟨n + 1, E.generated X f⟩ x → H T n X

/-- Unfolding equation of `PresentedExt.IsOver`, for rewriting. -/
theorem PresentedExt.isOver_def (E : PresentedExt Θ) {Y : Mod E.ext}
    (H : (T : Table) → (n : Nat) → E.Gen T n → Prop) (x : Σ k : Nat, Y.val.Cell k) :
    E.IsOver H x ↔ ∀ (T : Table) (n : Nat) (X : E.Gen T n)
      (f : (modelCat E.ext).Hom (tableRep E.ext T) Y),
      E.IsSubterm ⟨n + 1, E.generated X f⟩ x → H T n X := Iff.rfl

/-- **Attached subterms** (blueprint `def:attached-subterm`). Let `Θ` be a globular extension, `E` a
presented extension over `Θ`, `B` a model of `E` and `Z` a complex over `E` relative to `B` with
presentation `Q`. An index `a` of `Q` is an attached subterm of a cell `x` of `Z` if the attached
cell `z_a` of `a` is a subterm of `x`. -/
abbrev PresentedExt.IsAttachedSubterm (E : PresentedExt Θ) {B : Mod E.ext} (Z : RelComplex E.ext B)
    (a : Z.pres.Idx) (x : Σ k : Nat, Z.model.val.Cell k) : Prop :=
  E.IsSubterm (Z.pres.cellOf a) x

/-! ### Elementary properties -/

/-- **Subterms are transitive** (blueprint `lem:subterm-basic` (a)). Let `Θ` be a globular
extension, `E` a presented extension over `Θ`, `Y` a model of `E` and `x`, `y`, `z` cells of `Y`. If
`x` is a subterm of `y` and `y` is a subterm of `z`, then `x` is a subterm of `z`. The proof is by
induction on the derivation of the first subterm. -/
theorem PresentedExt.IsSubterm.trans {E : PresentedExt Θ} {Y : Mod E.ext}
    {x y z : Σ k : Nat, Y.val.Cell k} (hxy : E.IsSubterm x y) (hyz : E.IsSubterm y z) :
    E.IsSubterm x z := by
  induction hxy with
  | refl => exact hyz
  | member X f _ e ih => exact PresentedExt.IsSubterm.member X f (ih hyz) e

/-- **Subterms of a cell over `H`** (blueprint `cor:subterm-over` (a)). Let `Θ` be a globular
extension, `E` a presented extension over `Θ`, `Y` a model of `E`, `H` a set of generators of `E`
and `x`, `y` cells of `Y` such that `y` is a subterm of `x`. If `x` is over `H`, then `y` is over
`H`: an occurrence of `y` is an occurrence of `x` by transitivity. -/
theorem PresentedExt.IsOver.of_isSubterm {E : PresentedExt Θ} {Y : Mod E.ext}
    {H : (T : Table) → (n : Nat) → E.Gen T n → Prop} {x y : Σ k : Nat, Y.val.Cell k}
    (hx : E.IsOver H x) (h : E.IsSubterm y x) : E.IsOver H y :=
  fun T n X f hX => hx T n X f (hX.trans h)

/-- **Subterms of an attached cell** (blueprint `lem:subterm-basic` (b)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `B` a model of `E`, `Z` a complex over `E`
relative to `B` with presentation `Q` and `a ∈ A_Q` an index. A cell `y` of `Z` is a subterm of the
attached cell `z_a` if and only if `y = z_a`. -/
theorem PresentedExt.isSubterm_cellOf_iff (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {B : Mod E.ext} (Z : RelComplex E.ext B) (a : Z.pres.Idx) (y : Σ k : Nat, Z.model.val.Cell k) :
    E.IsSubterm y (Z.pres.cellOf a) ↔ y = Z.pres.cellOf a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- "Only if": induction on the derivation of "`y` is a subterm of `z_a`". In the case of
    -- property (ii) the induction hypothesis gives `X[f] = z_a`, which the normal form relative to
    -- the base excludes (`generated_ne_cellOf`). This is the only use of the normal form.
    generalize hz : Z.pres.cellOf a = z at h ⊢
    induction h with
    | refl => rfl
    | member X f _ e ih =>
      exact absurd (Eq.trans (ih hz) hz.symm) (E.generated_ne_cellOf hΘ Z.pres X f a)
  · subst h
    exact PresentedExt.IsSubterm.refl _

/-- **Attached cells are over every set of generators** (blueprint `cor:subterm-over` (b)). Let `Θ`
be a globular completion, `E` a presented extension over `Θ`, `B` a model of `E`, `Z` a complex over
`E` relative to `B` with presentation `Q`, `a ∈ A_Q` an index and `H` a set of generators of `E`.
The attached cell `z_a` is over `H`: it has no occurrence, since an occurrence `(X, f)` would give
`X[f] = z_a`, against the normal form relative to the base. -/
theorem PresentedExt.isOver_cellOf (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {B : Mod E.ext} (Z : RelComplex E.ext B) (a : Z.pres.Idx)
    (H : (T : Table) → (n : Nat) → E.Gen T n → Prop) :
    E.IsOver H (Z.pres.cellOf a) := by
  intro T n X f hX
  have h := (E.isSubterm_cellOf_iff hΘ Z a _).1 hX
  exact absurd h (E.generated_ne_cellOf hΘ Z.pres X f a)

/-- **Subterms of a generated cell** (blueprint `lem:subterm-basic` (c)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `B` a model of `E`, `Z` a complex over `E` relative
to `B` with base map `i : B → Z`, `T` a table, `n` a natural number, `X ∈ Gen_{T,n}` a generator and
`f : D^T → Z` a morphism of models that does not factor through `i` (`hf`). A cell `y` of `Z` is a
subterm of `X[f]` if and only if `y = X[f]`, or there are a number `k` and a `k`-cell `e` of `[T]`
such that `y` is a subterm of the member `f(e)`. For a complex, `B` is empty and `hf` is
`CellComplex.not_factors`. -/
theorem PresentedExt.isSubterm_generated_iff (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {B : Mod E.ext} (Z : RelComplex E.ext B) {T : Table} {n : Nat} (X : E.Gen T n)
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model) (hf : ¬ FactorsThrough Z.base f)
    (y : Σ k : Nat, Z.model.val.Cell k) :
    E.IsSubterm y ⟨n + 1, E.generated X f⟩ ↔
      y = ⟨n + 1, E.generated X f⟩ ∨
        ∃ (k : Nat) (e : T.Cells k), E.IsSubterm y ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  -- "Only if": induction on the derivation of "`y` is a subterm of `X[f]`", stated for every cell
  -- `z` equal to `X[f]`.
  have hgen : ∀ z : Σ k : Nat, Z.model.val.Cell k, E.IsSubterm y z →
      z = ⟨n + 1, E.generated X f⟩ → y = ⟨n + 1, E.generated X f⟩ ∨
        ∃ (k : Nat) (e : T.Cells k), E.IsSubterm y ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
    intro z hyz hz
    induction hyz with
    | refl x => exact Or.inl hz
    | member X' f' _ e' ih =>
      cases ih hz with
      | inl heq =>
        -- First case: `X'[f'] = X[f]`. The uniqueness in the normal form relative to the base
        -- gives `X' = X` and `f' = f`, since `f` does not factor through `i`, so `y = f(e')` is a
        -- member of `X[f]` and a subterm of itself.
        cases E.eq_of_generated_eq hΘ Z.pres X f hf X' f' heq
        exact Or.inr ⟨_, e', PresentedExt.IsSubterm.refl _⟩
      | inr hm =>
        -- Second case: `X'[f']` is a subterm of a member `f(e)`, and then so is its member `y`
        -- by property (ii).
        exact Exists.elim hm (fun k hk => Exists.elim hk (fun e he =>
          Or.inr ⟨k, e, PresentedExt.IsSubterm.member X' f' he e'⟩))
  refine ⟨fun h => hgen _ h rfl, fun h => ?_⟩
  · -- "If": `X[f]` is a subterm of itself, and a subterm of a member `f(e)` is a subterm of
    -- `X[f]` by property (ii) and transitivity.
    cases h with
    | inl heq =>
      subst heq
      exact PresentedExt.IsSubterm.refl _
    | inr hm =>
      exact Exists.elim hm (fun k hk => Exists.elim hk (fun e he =>
        he.trans (PresentedExt.IsSubterm.member X f (PresentedExt.IsSubterm.refl _) e)))

/-- **Generated cells over a set of generators** (blueprint `cor:subterm-over` (c)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `B` a model of `E`, `Z` a complex over `E`
relative to `B` with base map `i : B → Z`, `H` a set of generators of `E`, `T` a table, `n` a
natural number, `X ∈ Gen_{T,n}` a generator and `f : D^T → Z` a morphism of models that does not
factor through `i` (`hf`). The cell `X[f]` is over `H` if and only if `X ∈ H` and, for every number
`k` and every `k`-cell `e` of `[T]`, the member `f(e)` is over `H`. -/
theorem PresentedExt.isOver_generated_iff (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {B : Mod E.ext} (Z : RelComplex E.ext B) (H : (T : Table) → (n : Nat) → E.Gen T n → Prop)
    {T : Table} {n : Nat} (X : E.Gen T n) (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : ¬ FactorsThrough Z.base f) :
    E.IsOver H ⟨n + 1, E.generated X f⟩ ↔
      H T n X ∧ ∀ (k : Nat) (e : T.Cells k), E.IsOver H ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  refine ⟨fun h => ⟨h T n X f (PresentedExt.IsSubterm.refl _), fun k e =>
    h.of_isSubterm (PresentedExt.IsSubterm.member X f (PresentedExt.IsSubterm.refl _) e)⟩,
    fun h => ?_⟩
  intro T' n' X' f' hX'
  cases (E.isSubterm_generated_iff hΘ Z X f hf _).1 hX' with
  | inl heq =>
    cases E.eq_of_generated_eq hΘ Z.pres X f hf X' f' heq
    exact h.1
  | inr hm =>
    exact Exists.elim hm (fun k hk => Exists.elim hk (fun e he => h.2 k e T' n' X' f' he))

/-- **Subterms have smaller rank**, first inequality (blueprint `lem:subterm-rank`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `Z` a complex over `E` with presentation
`Q` and `ρ` the rank of `Q` relative to the base (`def:relative-rank`), and `x`, `y` cells of `Z`
such that `y` is a subterm of `x`. Then `ρ(y) ≤ ρ(x)`. The proof is by induction on the derivation
of the subterm, using only that members have smaller rank. -/
theorem PresentedExt.rank_le_of_isSubterm (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) {x y : Σ k : Nat, Z.model.val.Cell k} (h : E.IsSubterm y x) :
    E.relRank hΘ Z.pres y ≤ E.relRank hΘ Z.pres x := by
  induction h with
  | refl => exact Nat.le_refl _
  | member X f _ e ih =>
    exact Nat.le_trans (Nat.le_of_lt
      (((E.relRank_spec hΘ Z.pres).2.2 _ _ X f (CellComplex.not_factors Z f)).1 _ e)) ih

/-- **Subterms have smaller rank**, second inequality (blueprint `lem:subterm-rank`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `Z` a complex over `E` with presentation
`Q` and `ρ` the rank of `Q` relative to the base, and `x`, `y` cells of `Z` such that `y` is a
subterm of `x` and `y ≠ x`. Then `ρ(y) < ρ(x)`. -/
theorem PresentedExt.rank_lt_of_isSubterm_ne (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) {x y : Σ k : Nat, Z.model.val.Cell k} (h : E.IsSubterm y x)
    (hne : y ≠ x) : E.relRank hΘ Z.pres y < E.relRank hΘ Z.pres x := by
  induction h with
  | refl => exact absurd rfl hne
  | member X f h' e _ =>
    exact Nat.lt_of_lt_of_le
      (((E.relRank_spec hΘ Z.pres).2.2 _ _ X f (CellComplex.not_factors Z f)).1 _ e)
      (E.rank_le_of_isSubterm hΘ Z h')

/-! ### Images and finiteness -/

/-- **Subterms of images** (blueprint `lem:subterms-image` (a)). Let `Θ` be a globular completion,
`E` a presented extension over `Θ`, `Z'` and `Z` complexes over `E`, where `Z'` has the presentation
`Q'` with attached cells `z'_a`, `p : Z' → Z` a morphism of models and `z` a cell of `Z'`. If `y` is
a subterm of `p(z)`, then `y = p(y')` for some subterm `y'` of `z`, or `y` is a subterm of
`p(z'_a)` for some attached subterm `a` of `z`. Here `p(z)` is the cell `⟨z.1, p.app _ z.2⟩`,
the image of `z = (k, x)` in the same dimension `k`. -/
theorem PresentedExt.isSubterm_image (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z' Z : CellComplex E.ext) (p : (modelCat E.ext).Hom Z'.model Z.model)
    (z : Σ k : Nat, Z'.model.val.Cell k) (y : Σ k : Nat, Z.model.val.Cell k)
    (h : E.IsSubterm y ⟨z.1, p.app _ z.2⟩) :
    (∃ y' : Σ k : Nat, Z'.model.val.Cell k, E.IsSubterm y' z ∧ y = ⟨y'.1, p.app _ y'.2⟩) ∨
      ∃ a : Z'.pres.Idx, E.IsSubterm (Z'.pres.cellOf a) z ∧
        E.IsSubterm y ⟨(Z'.pres.cellOf a).1, p.app _ (Z'.pres.cellOf a).2⟩ := by
  -- Induction on the cell `z` of `Z'`, for all subterms `y` of `p(z)` at once; the hypotheses at
  -- the source and the target are not used. Attached cells: `z = z'_a` gives the second case.
  revert y
  refine E.cell_induction hΘ Z'
    (fun z => ∀ y : Σ k : Nat, Z.model.val.Cell k, E.IsSubterm y ⟨z.1, p.app _ z.2⟩ →
      (∃ y' : Σ k : Nat, Z'.model.val.Cell k, E.IsSubterm y' z ∧ y = ⟨y'.1, p.app _ y'.2⟩) ∨
        ∃ a : Z'.pres.Idx, E.IsSubterm (Z'.pres.cellOf a) z ∧
          E.IsSubterm y ⟨(Z'.pres.cellOf a).1, p.app _ (Z'.pres.cellOf a).2⟩)
    (fun a _ y h => Or.inr ⟨a, PresentedExt.IsSubterm.refl _, h⟩)
    (fun T n W f hmem _ _ y h => ?_) z
  -- Generated cells, `z = W[f]`: `p(W[f]) = W[p ∘ f]` holds by definition, and its subterms are
  -- itself, the first case with `y' = z`, or subterms of a member `p(f(e))`.
  have h' : E.IsSubterm y ⟨n + 1, E.generated W ((modelCat E.ext).comp p f)⟩ := h
  cases (E.isSubterm_generated_iff hΘ Z W ((modelCat E.ext).comp p f)
      (CellComplex.not_factors Z _) y).1 h' with
  | inl heq => exact Or.inl ⟨⟨n + 1, E.generated W f⟩, PresentedExt.IsSubterm.refl _, heq⟩
  | inr hm =>
    refine Exists.elim hm (fun k hk => Exists.elim hk (fun e he => ?_))
    -- The induction hypothesis at the member `f(e)`, which is a subterm of `W[f]`; the subterms it
    -- provides are subterms of `z` by transitivity.
    have hfe : E.IsSubterm ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ ⟨n + 1, E.generated W f⟩ :=
      PresentedExt.IsSubterm.member W f (PresentedExt.IsSubterm.refl _) e
    cases hmem k e y he with
    | inl h1 =>
      exact Exists.elim h1 (fun y' hy' => Or.inl ⟨y', hy'.1.trans hfe, hy'.2⟩)
    | inr h2 =>
      exact Exists.elim h2 (fun a ha => Or.inr ⟨a, ha.1.trans hfe, ha.2⟩)

/-- **Occurrences of images** (blueprint `lem:subterms-image` (b)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `Z'` and `Z` complexes over `E`, where `Z'` has the
presentation `Q'` with attached cells `z'_a`, `p : Z' → Z` a morphism of models, `z` a cell of `Z'`,
`T` a table, `n` a natural number, `X ∈ Gen_{T,n}` a generator and `g : D^T → Z` a morphism of
models such that `(X, g)` is an occurrence of `p(z)`. Then there is a morphism of models
`f : D^T → Z'` such that `(X, f)` is an occurrence of `z` and `g = p ∘ f`, or `(X, g)` is an
occurrence of `p(z'_a)` for some attached subterm `a` of `z`. The proof derives this from part (a),
`PresentedExt.isSubterm_image`, as in the blueprint. -/
theorem PresentedExt.isOccurrence_image (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z' Z : CellComplex E.ext) (p : (modelCat E.ext).Hom Z'.model Z.model)
    (z : Σ k : Nat, Z'.model.val.Cell k) {T : Table} {n : Nat} (X : E.Gen T n)
    (g : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (h : E.IsSubterm ⟨n + 1, E.generated X g⟩ ⟨z.1, p.app _ z.2⟩) :
    (∃ f : (modelCat E.ext).Hom (tableRep E.ext T) Z'.model,
        E.IsSubterm ⟨n + 1, E.generated X f⟩ z ∧ g = (modelCat E.ext).comp p f) ∨
      ∃ a : Z'.pres.Idx, E.IsSubterm (Z'.pres.cellOf a) z ∧
        E.IsSubterm ⟨n + 1, E.generated X g⟩
          ⟨(Z'.pres.cellOf a).1, p.app _ (Z'.pres.cellOf a).2⟩ := by
  cases E.isSubterm_image hΘ Z' Z p z _ h with
  | inr h2 => exact Or.inr h2
  | inl h1 =>
    -- First case of part (a): `X[g] = p(y')` for a subterm `y'` of `z`. Write `y'` in normal form
    -- in `Z'`.
    refine Exists.elim h1 (fun y' hy' => ?_)
    refine Exists.elim ((E.nfMap_bijective hΘ Z').2 y') (fun c hc => ?_)
    subst hc
    cases c with
    | inl a =>
      -- `y' = z'_a` is attached: `a` is an attached subterm of `z`, and `X[g] = p(z'_a)` is a
      -- subterm of itself.
      exact Or.inr ⟨a, hy'.1, Eq.subst
        (motive := fun w => E.IsSubterm ⟨n + 1, E.generated X g⟩ w) hy'.2
        (PresentedExt.IsSubterm.refl _)⟩
    | inr t =>
      -- `y' = X'[f']` is generated: `X[g] = p(X'[f']) = X'[p ∘ f']`, and the uniqueness in the
      -- normal form in `Z` gives `X' = X` and `g = p ∘ f'`.
      cases t with
      | mk T' t =>
        cases t with
        | mk n' t =>
          cases t with
          | mk X' f' =>
            have hinj := (E.nfMap_bijective hΘ Z).1 (a₁ := Sum.inr ⟨T, n, X, g⟩)
              (a₂ := Sum.inr ⟨T', n', X', (modelCat E.ext).comp p f'⟩) hy'.2
            cases hinj
            exact Or.inl ⟨f', hy'.1, rfl⟩

/-- **A cell has finitely many subterms** (blueprint `lem:subterms-finite`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `Z` a complex over `E` and `x` a cell of `Z`. The
set of the subterms of `x`, the subtype of the cells `y` of `Z` such that `y` is a subterm of `x`,
is finite in the sense of `def:finite-set`. The proof is by induction on the cell `x`. -/
theorem PresentedExt.isFinite_subterms (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (Z : CellComplex E.ext) (x : Σ k : Nat, Z.model.val.Cell k) :
    IsFinite {y : Σ k : Nat, Z.model.val.Cell k // E.IsSubterm y x} := by
  refine E.cell_induction hΘ Z (fun x => IsFinite {y : Σ k : Nat, Z.model.val.Cell k // E.IsSubterm y x})
    (fun a _ => ?_) (fun T n X f hmem _ _ => ?_) x
  · -- Attached cells: `z_a` is its only subterm, and a one-element set is finite.
    exact isFinite_subtype_mono (isFinite_subtype_eq (Z.pres.cellOf a))
      (fun y hy => (E.isSubterm_cellOf_iff hΘ Z a y).1 hy)
  · -- Generated cells: the subterms of `X[f]` are `X[f]` and the subterms of the members `f(e)`,
    -- a union over the finite set of the cells of `[T]` of sets finite by the induction
    -- hypothesis; the hypotheses at the source and the target are not used.
    have hmembers : IsFinite {y : Σ k : Nat, Z.model.val.Cell k //
        ∃ v : (Σ k : Nat, T.Cells k),
          E.IsSubterm y ⟨v.1, f.app _ ((tableGen E.ext T).app v.1 v.2)⟩} :=
      isFinite_subtype_exists (Table.isFinite_cells T) _ (fun v => hmem v.1 v.2)
    have hunion := isFinite_subtype_or (isFinite_subtype_eq
      (⟨n + 1, E.generated X f⟩ : Σ k : Nat, Z.model.val.Cell k)) hmembers
    refine isFinite_subtype_mono hunion (fun y hy => ?_)
    cases (E.isSubterm_generated_iff hΘ Z X f (CellComplex.not_factors Z f) y).1 hy with
    | inl heq => exact Or.inl heq
    | inr hm =>
      exact Exists.elim hm (fun k hk => Exists.elim hk (fun e he => Or.inr ⟨⟨k, e⟩, he⟩))

end HomotopyHypothesis.Globular
