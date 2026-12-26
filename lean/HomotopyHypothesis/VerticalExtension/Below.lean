import HomotopyHypothesis.VerticalExtension.Ancestry
import HomotopyHypothesis.AraCoherator.Generators
import HomotopyHypothesis.PresentedComplexes.Subterms
import HomotopyHypothesis.RelativeCylinder.PairDatum

/-!
# Formal morphisms and cells below an ancestor

Let `Θ` be a globular extension, `E` and `𝓜` presented extensions over `Θ`, and `ι : 𝓐 → E` a morphism of
presented extensions out of a presented extension `𝓐` over `Θ`; the blueprint writes this morphism `υ`. Cells over the
formal coherences are taken along `ι`. This file opens the section `sec:verticalext-below` of the blueprint: it
defines formal morphisms and cells below an ancestor, and proves their elementary properties.

A morphism of models `p : Z' → Y` out of a complex `Z'` over `E` is *formal* if it sends every
attached cell of `Z'` to a cell over the formal coherences (`IsFormalHom`); a complex has *formal
faces* if every proper face of every attached cell is over the formal coherences
(`HasFormalFaces`), and *formal faces up to dimension `m`* if this holds for the attached cells of
dimension at most `m` (`HasFormalFacesUpTo`); a cylinder datum is *formal* if its bottom and top are
formal and its components are over the formal coherences (`IsFormalDatum`). These are
`def:formal-morphism` and `def:formal-faces-up-to`.

Given a level function `ρ` on the generators of `𝓜` (the argument `lv`), an ancestry `α` of `E`
over `𝓜` (the argument `A`), a generator `g` of `𝓜` and a natural number `h`, a cell `z` is *below
`(g, h)`* if, for every occurrence `(W, f)` of `z`, the generator `W` is a formal coherence, or has
an ancestor of level less than `ρ(g)`, or has the ancestor `g` and a generation less than `h` with
`f` formal (`Ancestry.IsBelow`, `def:below`). The file proves `lem:below-basic`,
`lem:formal-generated` and `lem:formal-morphisms`.

The proofs are the blueprint's. Three lemmas have no blueprint node: `HasFormalFaces.upTo` and
`hasFormalFaces_of_upTo`, the two implications between formal faces and formal faces up to every
dimension recorded in `rem:formal-faces-up-to`, and `IsFormalHom.comp_tableRep`, the case of
`lem:formal-morphisms` (b) in which the source of the composite is a representable complex, which is
the form the proof of `lem:formal-morphisms` (a) uses.

The declarations used in the rest of the chapter are the four predicates `IsFormalHom`,
`HasFormalFaces`, `IsFormalDatum` and `Ancestry.IsBelow`, and the two image lemmas
`isOverFormal_app` and `Ancestry.isBelow_app`.

## Background

A cell of a model `Y` of all dimensions is an element of `Σ k, Y.val.Cell k`, a pair of a dimension `k` and a
`k`-cell. Recall from `AraCoherator/Generators.lean` (`def:formal-coherences-of-extension`) that the *formal
coherences* of `E` along `ι` are the generators `ι.gen X` for the generators `X` of `𝓐` (`AraCoherator.FormalGen ι`),
and that a cell is *over the formal coherences* (`AraCoherator.IsOverFormal ι`) if the generator of each of its
occurrences is a formal coherence. Recall from `PresentedComplexes/Subterms.lean` (`def:subterm`) that the subterms of
a cell `x` (`E.IsSubterm y x`: `y` is a subterm of `x`) form the least set that contains `x` and contains the members
`f(e)` of every generated cell `W[f] = E.generated W f` in it, and that an *occurrence* of `x` is a pair `(W, f)` of a
generator `W ∈ Gen_{T,n}` and a morphism of models `f : D^T → Y` such that `W[f]` is a subterm of `x`.

A *complex* `Z` over `E` (`CellComplex`, `PresentedComplexes/Complexes.lean`,
`def:presented-complex`) is a model `Z.model` with a presentation `Z.pres` of the morphism from
the empty model as a relative cell complex; the attached cell `z_a` of an index `a`, with its
dimension, is `Z.pres.cellOf a`. The *representable complex* of a table `T` (`tableRepComplex`,
`def:representable-complex`) is the representable `D^T` with a presentation chosen once; its
attached cells are the generating cells of the cells of `[T]` (`tableRepCell_spec`,
`lem:representable-complex-cells`). A *pair of complexes* `(Z, A)` (`ComplexPair E.ext (emptyModel E.ext)`,
`PresentedComplexes/Pairs.lean`, `def:complex-pair`, the pairs relative to the empty model) is a complex `Z` (the
field `cx`) with a closed set `A` of its indices (the predicate `sub`); a *cylinder datum* `(f₀, f₁, x)` for it in `Y`
(`PairCylDatum`, `RelativeCylinder/PairDatum.lean`, `def:pair-cylinder-datum`) consists of the
bottom `f₀ = d.bot` and the top `f₁ = d.top`, two morphisms of models `Z → Y` that agree on the
attached cells of indices in `A`, and of a `(k + 1)`-cell `x_a = d.comp a ha` of `Y` for every
index `a ∉ A` with `z_a` a `k`-cell. For a `k`-cell `x`, `i < k` and a label `ε ∈ {σ, τ}`, the
face `cellFace X hi ε x` (`Coherator/FacesAndElements.lean`, `def:iterated-face`) is the iterated face
`ε_{i,k}^* x` in dimension `i`.

An *ancestry* `α` of `E` over `𝓜` (`Ancestry`, `VerticalExtension/Ancestry.lean`, `def:ancestry`)
assigns to every generator `W` of `E` its ancestor `α.ancestor W`, a generator of `𝓜` with its
arity table and dimension or none, and its generation `α.generation W`, a natural number. A
*globular completion* (`IsCompletion`, `Globular/Completion.lean`, `def:completion`) is a
bi-initial globular extension; it is assumed only by the image lemmas, through the occurrences of
images of `lem:subterms-image` (b) (`PresentedExt.isOccurrence_image`). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

open AraCoherator

/-- **Formal morphisms** (blueprint `def:formal-morphism` (1)). Let `𝓐` and `E` be presented extensions over
`Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `Z'` a complex over `E` with attached cells `z'_a`, `Y` a model
of `E` and `p : Z' → Y` a morphism of models. The morphism `p` is formal if the cell `p(z'_a)` is over the formal
coherences along `ι` for every index `a` of `Z'`. -/
def IsFormalHom {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z' : CellComplex E.ext)
    {Y : Mod E.ext} (p : (modelCat E.ext).Hom Z'.model Y) : Prop :=
  ∀ a : Z'.pres.Idx, IsOverFormal ι ⟨(Z'.pres.cellOf a).1, p.app _ (Z'.pres.cellOf a).2⟩

/-- **Complexes with formal faces** (blueprint `def:formal-morphism` (2)). Let `𝓐` and `E` be presented
extensions over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions and `Z` a complex over `E` with attached cells
`z_a`. The complex `Z` has formal faces if, for every index `a` with `z_a` a `k`-cell, every `i < k` and every label
`ε ∈ {σ, τ}`, the face `ε_{i,k}^* z_a` is over the formal coherences along `ι`. -/
def HasFormalFaces {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex E.ext) : Prop :=
  ∀ (a : Z.pres.Idx) (i : Nat) (hi : i < (Z.pres.cellOf a).1) (ε : Globe.Face),
    IsOverFormal ι ⟨i, cellFace Z.model.val hi ε (Z.pres.cellOf a).2⟩

/-- **Formal faces up to a dimension** (blueprint `def:formal-faces-up-to`). Let `𝓐` and `E` be presented
extensions over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `Z` a complex over `E` with attached cells `z_a`,
and `m` a natural number. The complex `Z` has formal faces up to dimension `m` if, for every index `a` with `z_a` a
`k`-cell and `k ≤ m`, every `i < k` and every label `ε ∈ {σ, τ}`, the face `ε_{i,k}^* z_a` is over the formal
coherences along `ι`. The bounded notion lets `lem:formal-structure` (a) be proved by induction on `m`
(`rem:formal-faces-up-to`). -/
def HasFormalFacesUpTo {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex E.ext)
    (m : Nat) : Prop :=
  ∀ (a : Z.pres.Idx), (Z.pres.cellOf a).1 ≤ m → ∀ (i : Nat) (hi : i < (Z.pres.cellOf a).1) (ε : Globe.Face),
    IsOverFormal ι ⟨i, cellFace Z.model.val hi ε (Z.pres.cellOf a).2⟩

/-- A complex with formal faces has formal faces up to every dimension `m`; one of the two
implications of `rem:formal-faces-up-to`. -/
theorem HasFormalFaces.upTo {𝓐 E : PresentedExt Θ} {ι : PresentedExt.Hom 𝓐 E} {Z : CellComplex E.ext}
    (h : HasFormalFaces ι Z) (m : Nat) : HasFormalFacesUpTo ι Z m :=
  fun a _ i hi ε => h a i hi ε

/-- A complex with formal faces up to every dimension has formal faces; the other implication of
`rem:formal-faces-up-to`, used to conclude the induction on `m` in `lem:formal-structure` (a). -/
theorem hasFormalFaces_of_upTo {𝓐 E : PresentedExt Θ} {ι : PresentedExt.Hom 𝓐 E} {Z : CellComplex E.ext}
    (h : ∀ m : Nat, HasFormalFacesUpTo ι Z m) : HasFormalFaces ι Z :=
  fun a i hi ε => h (Z.pres.cellOf a).1 a (Nat.le_refl _) i hi ε

/-- **Formal cylinder data** (blueprint `def:formal-morphism` (3)). Let `𝓐` and `E` be presented extensions
over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `(Z, A)` a pair of complexes over `E`, `Y` a model of `E`
and `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`. The datum `d` is formal if the bottom `f₀` and the top
`f₁` are formal morphisms out of `Z` and the component `x_a` is over the formal coherences along `ι` for every index
`a ∉ A`. -/
def IsFormalDatum {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) {Q : ComplexPair E.ext (emptyModel E.ext)}
    {Y : Mod E.ext} (d : PairCylDatum Q Y) : Prop :=
  IsFormalHom ι Q.cx d.bot ∧ IsFormalHom ι Q.cx d.top ∧
    ∀ (a : Q.cx.pres.Idx) (ha : ¬ Q.sub a), IsOverFormal ι ⟨_, d.comp a ha⟩

/-- **Formal morphisms preserve cells over the formal coherences** (blueprint `lem:formal-morphisms` (a), first
claim). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ`, `E` a presented extension over `Θ`,
`ι : 𝓐 → E` a morphism of presented extensions, `Z'` and `Z` complexes over `E` and `p : Z' → Z` a formal morphism of
models. For every `k`-cell `z` of `Z'` over the formal coherences along `ι`, the cell `p(z)` is over the formal
coherences along `ι`. -/
theorem isOverFormal_app (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    {Z' Z : CellComplex E.ext} (p : (modelCat E.ext).Hom Z'.model Z.model) (hp : IsFormalHom ι Z' p) {k : Nat}
    (z : Z'.model.val.Cell k) (hz : IsOverFormal ι ⟨k, z⟩) : IsOverFormal ι ⟨k, p.app _ z⟩ := by
  intro T n X g hocc
  -- The occurrence `(X, g)` of `p(z)` comes from an occurrence `(X, f)` of `z`, or is an
  -- occurrence of `p(z'_a)` for an attached subterm `z'_a` of `z` (`lem:subterms-image` (b)).
  cases E.isOccurrence_image hΘ Z' Z p ⟨k, z⟩ X g hocc with
  | inl h =>
    -- First case: `X` is a formal coherence because `z` is over the formal coherences.
    obtain ⟨f, hf, _⟩ := h
    exact hz T n X f hf
  | inr h =>
    -- Second case: `X` is a formal coherence because `p` is formal.
    obtain ⟨a, _, ha⟩ := h
    exact hp a T n X g ha

/-- **Composites of formal morphisms are formal** (blueprint `lem:formal-morphisms` (b)). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ`, `E` a presented extension over `Θ`, `ι : 𝓐 → E` a morphism of
presented extensions, `Z''`, `Z'` and `Z` complexes over `E`, and `q : Z'' → Z'` and `p : Z' → Z` formal morphisms of
models. Then `p ∘ q` is formal. -/
theorem IsFormalHom.comp (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    {Z'' Z' Z : CellComplex E.ext} {p : (modelCat E.ext).Hom Z'.model Z.model}
    {q : (modelCat E.ext).Hom Z''.model Z'.model} (hp : IsFormalHom ι Z' p) (hq : IsFormalHom ι Z'' q) :
    IsFormalHom ι Z'' ((modelCat E.ext).comp p q) :=
  fun a => isOverFormal_app hΘ ι p hp _ (hq a)

/-- The case of `IsFormalHom.comp` in which the first morphism `f : D^T → Z'` is a formal morphism
out of the representable complex of `T`. It is the form in which `Ancestry.isBelow_app` uses
`lem:formal-morphisms` (b), for the morphism `f` of an occurrence `(W, f)`. -/
theorem IsFormalHom.comp_tableRep (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    {Z' Z : CellComplex E.ext} {p : (modelCat E.ext).Hom Z'.model Z.model} {T : Table}
    {f : (modelCat E.ext).Hom (tableRep E.ext T) Z'.model} (hp : IsFormalHom ι Z' p)
    (hf : IsFormalHom ι (tableRepComplex E.ext T) f) :
    IsFormalHom ι (tableRepComplex E.ext T) ((modelCat E.ext).comp p f) :=
  IsFormalHom.comp hΘ ι (Z'' := tableRepComplex E.ext T) hp hf

/-- **A generated cell over the formal coherences has a formal morphism** (blueprint `lem:formal-generated`).
Let `𝓐` and `E` be presented extensions over `Θ`, `ι : 𝓐 → E` a morphism of presented extensions, `T` a table, `n` a
natural number, `W ∈ Gen_{T,n}` a generator, `Y` a model of `E` and `f : D^T → Y` a morphism of models. If the
generated cell `W[f]` is over the formal coherences along `ι`, then `f` is a formal morphism out of the representable
complex of `T`. -/
theorem isFormalHom_of_isOverFormal_generated {𝓐 E : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    {T : Table} {n : Nat} (W : E.Gen T n) {Y : Mod E.ext} (f : (modelCat E.ext).Hom (tableRep E.ext T) Y)
    (h : IsOverFormal ι ⟨n + 1, E.generated W f⟩) : IsFormalHom ι (tableRepComplex E.ext T) f := by
  intro a
  -- The attached cell of `a` is the generating cell of a cell `e` of `[T]`
  -- (`lem:representable-complex-cells`); its image `f(e)` is a member of `W[f]`, hence a subterm.
  have ha := ((tableRepCell_spec E.ext T).2.2 a).1
  have hm : E.IsSubterm ⟨(tableRepCell E.ext T a).1, f.app _ ((tableGen E.ext T).app _ (tableRepCell E.ext T a).2)⟩
      ⟨n + 1, E.generated W f⟩ :=
    PresentedExt.IsSubterm.member W f (PresentedExt.IsSubterm.refl _) _
  have hover := PresentedExt.IsOver.of_isSubterm h hm
  rw [ha]
  exact hover

end VerticalExt

namespace VerticalExt

/-- **Cells below an ancestor** (blueprint `def:below`). Let `𝓐`, `E` and `𝓜` be presented extensions over `Θ`,
`ρ` a level function on the generators of `𝓜` (the argument `lv`), `α` an ancestry of `E` over `𝓜` (the argument `A`),
`ι : 𝓐 → E` a morphism of presented extensions, `g` a generator of `𝓜`, `h` a natural number and `Y` a model of `E`. A
cell `z` of `Y` is below `(g, h)` if every occurrence `(W, f)` of `z`, with `W ∈ Gen_{T,n}` and `f : D^T → Y`,
satisfies one of three conditions: (i) `W` is a formal coherence along `ι`; (ii) the ancestor of `W` is a generator
`g'` of `𝓜` with `ρ(g') < ρ(g)`; (iii) the ancestor of `W` is `g`, the generation of `W` is less than `h`, and `f` is
a formal morphism out of the representable complex of `T`. The ancestor `A.ancestor W` is `none` or
`some ⟨T', n', g'⟩` for a generator `g'` of `𝓜` with its arity table `T'` and its dimension `n'`, so the equation "the
ancestor of `W` is `g`" in (iii) is an equation of such triples (`rem:below`). -/
def Ancestry.IsBelow {𝓐 𝓜 E : PresentedExt Θ} (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) (ι : PresentedExt.Hom 𝓐 E) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) {Y : Mod E.ext} (z : Σ k : Nat, Y.val.Cell k) : Prop :=
  ∀ (T : Table) (n : Nat) (W : E.Gen T n) (f : (modelCat E.ext).Hom (tableRep E.ext T) Y),
    E.IsSubterm ⟨n + 1, E.generated W f⟩ z →
      AraCoherator.FormalGen ι T n W ∨
        (∃ (T' : Table) (n' : Nat) (g' : 𝓜.Gen T' n'), A.ancestor W = some ⟨T', n', g'⟩ ∧ lv g' < lv g) ∨
        (A.ancestor W = some ⟨T₀, n₀, g⟩ ∧ A.generation W < h ∧
          VerticalExt.IsFormalHom ι (tableRepComplex E.ext T) f)

variable {𝓐 𝓜 E : PresentedExt Θ} {lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat} {A : Ancestry 𝓜 E}
  {ι : PresentedExt.Hom 𝓐 E}

/-- **Cells over the formal coherences are below every ancestor** (blueprint `lem:below-basic` (a)). Let `𝓐`,
`E` and `𝓜` be presented extensions over `Θ`, `ρ` a level function on `𝓜`, `α` an ancestry of `E` over `𝓜`,
`ι : 𝓐 → E` a morphism of presented extensions, `g` a generator of `𝓜`, `h` a natural number and `Y` a model of `E`.
Every cell of `Y` over the formal coherences along `ι` is below `(g, h)`. -/
theorem Ancestry.isBelow_of_isOverFormal {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (h : Nat) {Y : Mod E.ext}
    (z : Σ k : Nat, Y.val.Cell k) (hz : AraCoherator.IsOverFormal ι z) : A.IsBelow lv ι g h z :=
  fun T n W f hocc => Or.inl (hz T n W f hocc)

/-- **Monotonicity in the generation bound** (blueprint `lem:below-basic` (b)). Let `𝓐`, `E` and `𝓜` be
presented extensions over `Θ`, `ρ` a level function on `𝓜`, `α` an ancestry of `E` over `𝓜`, `ι : 𝓐 → E` a morphism of
presented extensions, `g` a generator of `𝓜`, `h ≤ h'` natural numbers and `Y` a model of `E`. Every cell of `Y` below
`(g, h)` is below `(g, h')`. -/
theorem Ancestry.IsBelow.mono {T₀ : Table} {n₀ : Nat} {g : 𝓜.Gen T₀ n₀} {h h' : Nat} {Y : Mod E.ext}
    {z : Σ k : Nat, Y.val.Cell k} (hz : A.IsBelow lv ι g h z) (hh : h ≤ h') : A.IsBelow lv ι g h' z := by
  intro T n W f hocc
  cases hz T n W f hocc with
  | inl h₁ => exact Or.inl h₁
  | inr h₂ =>
    cases h₂ with
    | inl h₃ => exact Or.inr (Or.inl h₃)
    | inr h₄ => exact Or.inr (Or.inr ⟨h₄.1, Nat.lt_of_lt_of_le h₄.2.1 hh, h₄.2.2⟩)

/-- **Subterms of cells below an ancestor** (blueprint `lem:below-basic` (c)). Let `𝓐`, `E` and `𝓜` be
presented extensions over `Θ`, `ρ` a level function on `𝓜`, `α` an ancestry of `E` over `𝓜`, `ι : 𝓐 → E` a morphism of
presented extensions, `g` a generator of `𝓜`, `h` a natural number, `Y` a model of `E`, and `y` and `z` cells of `Y`
with `y` a subterm of `z`. If `z` is below `(g, h)`, then `y` is below `(g, h)`. An occurrence of `y` is an occurrence
of `z` by transitivity of subterms (`lem:subterm-basic` (a)). -/
theorem Ancestry.IsBelow.of_isSubterm {T₀ : Table} {n₀ : Nat} {g : 𝓜.Gen T₀ n₀} {h : Nat} {Y : Mod E.ext}
    {y z : Σ k : Nat, Y.val.Cell k} (hz : A.IsBelow lv ι g h z) (hy : E.IsSubterm y z) : A.IsBelow lv ι g h y :=
  fun T n W f hocc => hz T n W f (hocc.trans hy)

/-- **Formal morphisms preserve cells below an ancestor** (blueprint `lem:formal-morphisms` (a), second claim).
Let `Θ` be a globular completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `ρ` a level function on `𝓜`, `α` an
ancestry of `E` over `𝓜`, `ι : 𝓐 → E` a morphism of presented extensions, `Z'` and `Z` complexes over `E`,
`p : Z' → Z` a formal morphism of models, `g` a generator of `𝓜` and `h` a natural number. For every `k`-cell `z` of
`Z'` below `(g, h)`, the cell `p(z)` is below `(g, h)`. -/
theorem Ancestry.isBelow_app (hΘ : IsCompletion Θ) {Z' Z : CellComplex E.ext}
    (p : (modelCat E.ext).Hom Z'.model Z.model) (hp : VerticalExt.IsFormalHom ι Z' p) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) {k : Nat} (z : Z'.model.val.Cell k) (hz : A.IsBelow lv ι g h ⟨k, z⟩) :
    A.IsBelow lv ι g h ⟨k, p.app _ z⟩ := by
  intro T n W g' hocc
  -- The occurrence `(W, g')` of `p(z)` comes from an occurrence `(W, f)` of `z` with `g' = p ∘ f`,
  -- or is an occurrence of `p(z'_a)` for an attached subterm `z'_a` of `z` (`lem:subterms-image` (b)).
  cases E.isOccurrence_image hΘ Z' Z p ⟨k, z⟩ W g' hocc with
  | inl h₁ =>
    -- First case: conditions (i) and (ii) concern only `W`; condition (iii) passes to `p ∘ f`,
    -- which is formal by `lem:formal-morphisms` (b).
    obtain ⟨f, hf, hg'⟩ := h₁
    subst hg'
    cases hz T n W f hf with
    | inl h₂ => exact Or.inl h₂
    | inr h₂ =>
      cases h₂ with
      | inl h₃ => exact Or.inr (Or.inl h₃)
      | inr h₄ =>
        exact Or.inr (Or.inr ⟨h₄.1, h₄.2.1, VerticalExt.IsFormalHom.comp_tableRep hΘ ι hp h₄.2.2⟩)
  | inr h₁ =>
    -- Second case: `W` is a formal coherence because `p` is formal, which is condition (i).
    obtain ⟨a, _, ha⟩ := h₁
    exact Or.inl (hp a T n W g' ha)

end VerticalExt

end HomotopyHypothesis.Globular
