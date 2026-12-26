import HomotopyHypothesis.VerticalExtension.Below
import HomotopyHypothesis.RelativeCylinder.PartialEndsMatching
import HomotopyHypothesis.RelativeCylinder.PartialEndsCells
import HomotopyHypothesis.RelativeCylinder.PersistenceFillers
import HomotopyHypothesis.VerticalTable.Expansion
import HomotopyHypothesis.PresentedComplexes.Injective

/-!
# Occurrences along a matching, the bounds, and bounds along a morphism

This file formalizes the second half of the section "Cells below an ancestor"
(`sec:verticalext-below`): occurrences along a matching (`lem:matching-occurrences`), the three
bounds that the construction of the vertical extension keeps (`def:bounds`), and bounds along a
morphism of presented extensions (`lem:below-along`).

Throughout, `Θ` is a globular extension and `E`, `E'` and `𝓜` are presented extensions over `Θ`. The morphism
of presented extensions `υ : 𝓐 → E` out of a presented extension `𝓐`, along which formal coherences are taken, is the
variable `ι`. As in the chapter, a morphism of presented extensions `σ : E → E'` is written with one letter: the image
`σ.gen W` of a generator `W` is `σW`, and the composite `σ ∘ υ` is `PresentedExt.Hom.comp σ ι`. A level function `ρ`
on `𝓜` is the argument `lv`, a natural number for every generator of `𝓜` of every arity table and dimension, and
ancestries `α` and `α'` are the arguments `A` and `A'`. For `p : Z → σ^*Z'`, the cell `p(z)` read as a cell of `Z'`
(`def:cell-to-restrict`) is `Presheaf.cellOfRestrict σ.map _ (p.app _ z)`. A cell is often given with its dimension,
as an element of `Σ k, Y.val.Cell k`.

The two parts of `lem:matching-occurrences` are `occurrence_of_matching`, used in `Reads.lean` and
`ReadsLater.lean`, and `definedAtOccurrences_of_matching`. The proof of part (a) is the
blueprint's. Its Step 1 is `PresentedExt.Hom.isSubterm_map_iff` (`thm:subterms-injective` (a)), and
its Steps 2, 3 and 4 are `FillerSet.matching_generated_eq`, `FillerSet.mem_iff_of_matching`
(`lem:matching-subcomplexes`) and `FillerSet.preimageMarking_matching` of
`RelativeCylinder/PersistenceValues.lean`, respectively.

The three parts of `def:bounds` are `Ancestry.BoundedFaces`, `VerticalExt.HasFormalFillers`
(which involves no ancestry) and `Ancestry.BoundedFillers`. They are used in `BelowOps.lean`,
`BelowClosure.lean`, `BelowValues.lean`, `BelowConjugate.lean`, `BoundsStart.lean`, `Bounds.lean`
and `Descent.lean`.

The two parts of `lem:below-along` are `VerticalExt.isOverFormal_map_iff` and
`Ancestry.isBelow_map_iff`, both used in `BoundsStart.lean` and `Bounds.lean`. Three steps of the
blueprint proof are separate lemmas without blueprint nodes: `formalGen_comp_iff`, the injectivity
step of the proof of (a); `VerticalExt.isFormalHom_tableRep_iff`, the equivalence of
`rem:formal-representable`, which is used also in `FormalStraightening.lean` and `Bounds.lean`; and
`VerticalExt.isFormalHom_lift_iff`, the formality step in Step 2 of the proof of (b). In the
proof of (b), the implication from `p(z)` to `z` uses only that the image `(σW, f')` of an
occurrence `(W, f)` of `z` is an occurrence of `p(z)`; Step 1, the description of all occurrences
of `p(z)`, is used for the converse.

## Background

A pair `(W, f)` of a generator `W ∈ Gen_{T,n}` of `E` and a morphism of models `f : D^T → Y` is an *occurrence* of a
cell `z` of `Y` if the generated cell `W[f] = f(φ_W)` is a subterm of `z` (`def:subterm`), written
`E.IsSubterm ⟨n + 1, E.generated W f⟩ z`. The cell `z` is *over* a set `H` of generators (`PresentedExt.IsOver`) if
`W ∈ H` for every occurrence `(W, f)` of `z`. The *formal coherences* of `E` are the generators `υX₀`, for `X₀` a
generator of `𝓐` (`AraCoherator.FormalGen`); a cell is *over the formal coherences* (`AraCoherator.IsOverFormal`,
`def:formal-coherences-of-extension`) if it is over this set.

A morphism of models out of a complex is *formal* (`VerticalExt.IsFormalHom`,
`def:formal-morphism` (1), `Below.lean`) if it sends every attached cell to a cell over the formal
coherences. For a morphism out of `D^T`, formality refers to the representable complex of `T`
(`tableRepComplex E.ext T`), whose attached cells are the generating cells of the cells of `[T]`
(`lem:representable-complex-cells`).

An *ancestry* `α` of `E` over `𝓜` (`VerticalExt.Ancestry`, `def:ancestry`) assigns to every
generator `W` of `E` an ancestor, a generator of `𝓜` or none, and a generation, a natural number.
In Lean the ancestor is `some ⟨T₀, n₀, g⟩`, the generator `g` of `𝓜` with its arity table `T₀` and
dimension `n₀`, or `none`. For a generator `g` of `𝓜` and a natural number `h`, a cell `z` is
*below `(g, h)`* (`Ancestry.IsBelow`, `def:below`, `Below.lean`) if every occurrence `(W, f)` of `z`
satisfies one of three conditions: (i) `W` is a formal coherence; (ii) the ancestor of `W` is a
generator `g'` of `𝓜` with `ρ(g') < ρ(g)`; (iii) the ancestor of `W` is `g`, the generation of `W`
is less than `h`, and `f` is formal.

A pair of complexes `(Z, A)` (`ComplexPair E.ext (emptyModel E.ext)`, `def:complex-pair`, the pairs
relative to the empty model) is a complex `Z = Q.cx` with a closed set `A = Q.sub` of indices; `Q.Mem x` says that the cell `x` lies in the submodel `Z_A`. A
*matching* of `(Z, A)` with `(Z', A')` along `η : Z → σ^*Z'` (`ComplexPair.Matching`,
`def:pair-matching`) is a bijection `e` of the index sets such that `η(z_a) = z'_{e(a)}`, and
`a ∈ A` if and only if `e(a) ∈ A'`, for every index `a`. If `W[u]` lies outside `Z_A`, the
preimage `u^{-1}Z_A` is a marking of `T` (`E.preimageMarking hΘ Q W u hout`).

A filler set `Φ` on `E` for composition operations `O` assigns to some marked generators `(W, S)` an `(n + 2)`-cell
`Φ(W, S)` of the chosen relative cylinder `J_{T,S}` (`relCyl O S`); `Φ.val W S` is `some x` when `Φ` is defined at
`(W, S)` with the value `x`. It is *defined at the occurrences* of a cell `z` of `Z`
(`FillerSet.DefinedAtOccurrences`, `def:defined-at-occurrences`) if it is defined at `(W, u^{-1}Z_A)` for every
occurrence `(W, u)` of `z` with `W[u]` outside `Z_A`. A filler set `Φ'` on `E'` *extends* `Φ` along `σ`
(`FillerSet.Extends`, `def:filler-set-read` (2)) if `Φ'` is defined at `(σW, S)` with the value `ζ̄^σ_S(Φ(W, S))`
whenever `Φ` is defined at `(W, S)`. The operations of `E` along `υ` are `𝒪^υ = AraCoherator.extensionOps χ ι`
(`def:extension-ops`). For a morphism of models `g : D^T_E → σ^*Y'`, the morphism
`(isFreeModel_repCompare σ.map T).lift Y' g` is the unique `g' : D^T_{E'} → Y'` with `σ^*g' ∘ ζ^σ_T = g`
(`thm:representable-comparison-free` (b)). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

/-! ### Occurrences along a matching -/

/-- **Occurrences along a matching**, part (a) (blueprint `lem:matching-occurrences` (a)). Let `Θ`
be a globular completion, `σ : E → E'` a morphism of presented extensions over `Θ`, `(Z, A)` a pair
of complexes over `E`, `(Z', A')` a pair of complexes over `E'`, `η : Z → σ^*Z'` a morphism of
models of `E`, and `(e, η)` a matching of `(Z, A)` with `(Z', A')` along `η`. Let `z` be a `k`-cell
of `Z`, `T'` a table, `n' ≥ 0`, `W' ∈ Gen^{E'}_{T',n'}` and `f' : D^{T'}_{E'} → Z'` a morphism of
models such that `(W', f')` is an occurrence of `η(z)`, read as a cell of `Z'`, and `W'[f']` lies
outside `Z'_{A'}`. Then there are a generator `W ∈ Gen^E_{T',n'}` and a morphism of models
`f : D^{T'}_E → Z` such that `(W, f)` is an occurrence of `z`, the cell `W[f]` lies outside `Z_A`,
`σW = W'`, and `f'^{-1}Z'_{A'} = f^{-1}Z_A` as markings of `T'`. -/
theorem occurrence_of_matching (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ} (σ : PresentedExt.Hom E E')
    {Q : ComplexPair E.ext (emptyModel E.ext)} {Q' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom Q.cx.model (restrictModel σ.map Q'.cx.model)}
    (Mt : ComplexPair.Matching σ.map Q Q' η) {k : Nat} (z : Q.cx.model.val.Cell k) {T' : Table} {n' : Nat}
    (W' : E'.Gen T' n') (f' : (modelCat E'.ext).Hom (tableRep E'.ext T') Q'.cx.model)
    (hocc : E'.IsSubterm ⟨n' + 1, E'.generated W' f'⟩ ⟨k, Presheaf.cellOfRestrict σ.map _ (η.app _ z)⟩)
    (hout : ¬ Q'.Mem (E'.generated W' f')) :
    ∃ (W : E.Gen T' n') (f : (modelCat E.ext).Hom (tableRep E.ext T') Q.cx.model)
      (_ : E.IsSubterm ⟨n' + 1, E.generated W f⟩ ⟨k, z⟩) (hout₀ : ¬ Q.Mem (E.generated W f)),
      σ.gen W = W' ∧ E'.preimageMarking hΘ Q' W' f' hout = E.preimageMarking hΘ Q W f hout₀ := by
  -- Step 1 of the blueprint proof: `W'[f']` is `η(y)` for a subterm `y` of `z`
  -- (`thm:subterms-injective` (a)).
  refine Exists.elim ((σ.isSubterm_map_iff hΘ Q.cx Q'.cx η (FillerSet.matching_attached Mt) ⟨k, z⟩ _).1 hocc)
    (fun y hy => ?_)
  -- Step 2: `y` is a generated cell `W[u]` with `σW = W'` and `f'` the factorization of `η ∘ u`
  -- through `ζ^σ_{T'}`.
  refine Exists.elim (FillerSet.matching_generated_eq hΘ Mt W' f' y hy.2) (fun W hW => ?_)
  refine Exists.elim hW (fun u hu => ?_)
  have hy1 := hy.1
  rw [hu.1] at hy1
  have hgen := hu.2.1
  have hlift := hu.2.2
  subst hgen
  subst hlift
  -- Step 3: `W[u]` lies outside `Z_A` because its image lies outside `Z'_{A'}`
  -- (`lem:matching-subcomplexes`); Step 4, the equation of preimage markings, is
  -- `FillerSet.preimageMarking_matching`.
  have hout₀ : ¬ Q.Mem (E.generated W u) := by
    intro hm
    have hm' := (FillerSet.mem_iff_of_matching hΘ σ Mt (E.generated W u)).mp hm
    rw [σ.cellOfRestrict_generated η W u] at hm'
    exact hout hm'
  exact ⟨W, u, hy1, hout₀, rfl, FillerSet.preimageMarking_matching hΘ Mt W u hout₀ hout⟩

/-- **Occurrences along a matching**, part (b) (blueprint `lem:matching-occurrences` (b)). Let `Θ`
be a globular completion, `σ : E → E'` a morphism of presented extensions over `Θ`, `O` and `O'`
composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for `O`, and
`Φ'` a filler set on `E'` for `O'` that extends `Φ` along `σ`. Let `(Z, A)` be a pair of complexes
over `E`, `(Z', A')` a pair of complexes over `E'`, `η : Z → σ^*Z'` a morphism of models of `E`,
`(e, η)` a matching of `(Z, A)` with `(Z', A')` along `η`, and `z` a `k`-cell of `Z`. If `Φ` is
defined at the occurrences of `z` relative to `(Z, A)`, then `Φ'` is defined at the occurrences of
`η(z)`, read as a cell of `Z'`, relative to `(Z', A')`. The hypothesis `hO : O.image σ.map = O'` is
the equation `σ_♯O = O'`. -/
theorem definedAtOccurrences_of_matching (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ} (σ : PresentedExt.Hom E E')
    {O : CompositionOps E.ext} {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : FillerSet.Extends σ hO Φ Φ') {Q : ComplexPair E.ext (emptyModel E.ext)} {Q' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom Q.cx.model (restrictModel σ.map Q'.cx.model)}
    (Mt : ComplexPair.Matching σ.map Q Q' η) {k : Nat} (z : Q.cx.model.val.Cell k)
    (h : FillerSet.DefinedAtOccurrences hΘ Φ Q z) :
    FillerSet.DefinedAtOccurrences hΘ Φ' Q' (Presheaf.cellOfRestrict σ.map _ (η.app _ z)) := by
  intro T n W' u' hsub hout'
  obtain ⟨W, u, hocc₀, hout₀, hW, hpre⟩ := occurrence_of_matching hΘ σ Mt z W' u' hsub hout'
  subst hW
  rw [hpre]
  obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome (h W u hocc₀ hout₀)
  exact CategoryTheory.isSome_of_eq_some (hext W _ x hx)

/-! ### The bounds -/

variable {𝓜 E : PresentedExt Θ}

/-- **Bounded faces** (blueprint `def:bounds` (1)). Let `Θ` be a globular extension, `𝓐`, `E` and `𝓜` presented
extensions over `Θ`, `ρ` a level function on `𝓜`, `α` an ancestry of `E` over `𝓜` and `υ : 𝓐 → E` a morphism of
presented extensions. The ancestry `α` has bounded faces if, for every table `T`, every `n ≥ 0` and every generator
`W ∈ Gen_{T,n}` whose ancestor is a generator `g` of `𝓜`, every natural number `k < n + 1` and every label
`ε ∈ {σ, τ}`, the face `ε_{k,n+1}^*φ_W` of the output of `W`, a cell of `D^T`, is below `(g, generation(W))` for `ρ`,
`α` and `υ`. -/
def Ancestry.BoundedFaces (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E)
    {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) : Prop :=
  ∀ {T : Table} {n : Nat} (W : E.Gen T n) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀),
    A.ancestor W = some ⟨T₀, n₀, g⟩ → ∀ (k : Nat) (hk : k < n + 1) (ε : Globe.Face),
      A.IsBelow lv ι g (A.generation W) ⟨k, cellFace (tableRep E.ext T).val hk ε (E.output W)⟩

/-- **Formal fillers** (blueprint `def:bounds` (2)). Let `Θ` be a globular extension, `𝓐` and `E` presented
extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a morphism of presented extensions and `Φ` a
filler set on `E` for the operations `𝒪^υ`. The filler set `Φ` has formal fillers if, for every table `T`, every
`n ≥ 0`, every generator `X₀ ∈ Gen^𝓐_{T,n}` and every marking `S` of `T` such that `Φ` is defined at `(υX₀, S)`, the
`(n + 2)`-cell `Φ(υX₀, S)` of `J_{T,S}` is over the formal coherences. -/
def HasFormalFillers
    {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) : Prop :=
  ∀ {T : Table} {n : Nat} (X₀ : 𝓐.Gen T n) (S : T.Marking)
    (x : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell (n + 2)),
    Φ.val (ι.gen X₀) S = some x → AraCoherator.IsOverFormal ι ⟨n + 2, x⟩

/-- **Bounded fillers** (blueprint `def:bounds` (3)). Let `Θ` be a globular extension, `𝓐`, `E` and `𝓜`
presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `ρ` a level function on `𝓜`, `α` an ancestry of
`E` over `𝓜`, `υ : 𝓐 → E` a morphism of presented extensions and `Φ` a filler set on `E` for the operations `𝒪^υ`. The
filler set `Φ` has bounded fillers if, for every table `T`, every `n ≥ 0`, every generator `W ∈ Gen_{T,n}` whose
ancestor is a generator `g` of `𝓜` and every marking `S` of `T` such that `Φ` is defined at `(W, S)`, the
`(n + 2)`-cell `Φ(W, S)` of `J_{T,S}` is below `(g, generation(W) + 2)` for `ρ`, `α` and `υ`. -/
def Ancestry.BoundedFillers (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) : Prop :=
  ∀ {T : Table} {n : Nat} (W : E.Gen T n) (S : T.Marking)
    (x : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell (n + 2)) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀), Φ.val W S = some x → A.ancestor W = some ⟨T₀, n₀, g⟩ →
      A.IsBelow lv ι g (A.generation W + 2) ⟨n + 2, x⟩

/-! ### Bounds along a morphism of presented extensions -/

/-- A generator `σW` of `E'` is a formal coherence along `σ ∘ υ` if and only if `W` is a formal
coherence along `υ`, because the map of generators of `σ` is injective. It is the injectivity step
of the proof of `lem:below-along` (a). -/
theorem formalGen_comp_iff {𝓐 E E' : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E)
    (σ : PresentedExt.Hom E E') (T : Table) (n : Nat) (W : E.Gen T n) :
    AraCoherator.FormalGen (PresentedExt.Hom.comp σ ι) T n (σ.gen W) ↔ AraCoherator.FormalGen ι T n W :=
  ⟨fun ⟨X₀, hX₀⟩ => ⟨X₀, σ.gen_injective hX₀⟩, fun ⟨X₀, hX₀⟩ => ⟨X₀, congrArg σ.gen hX₀⟩⟩

/-- **Bounds along a morphism of presented extensions**, part (a) (blueprint `lem:below-along` (a)). Let `Θ` be
a globular completion, `𝓐`, `E` and `E'` presented extensions over `Θ`, `υ : 𝓐 → E` and `σ : E → E'` morphisms of
presented extensions, `Z` a complex over `E` with presentation `Q` and attached cells `z_a`, `Z'` a complex over `E'`
with presentation `Q'` and attached cells `z'_{a'}`, and `p : Z → σ^*Z'` a morphism of models of `E` such that for
every index `a` of `Q` there is an index `a'` of `Q'` with `z'_{a'} = p(z_a)`. Let `z` be a cell of `Z`. Then `p(z)`,
read as a cell of `Z'`, is over the formal coherences along `σ ∘ υ` if and only if `z` is over the formal coherences
along `υ`. The equation of the hypothesis `hp` is an equation of pairs of a dimension and a cell. -/
theorem isOverFormal_map_iff (hΘ : IsCompletion Θ)
    {𝓐 E E' : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E')
    (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    (z : Σ k : Nat, Z.model.val.Cell k) :
    AraCoherator.IsOverFormal (PresentedExt.Hom.comp σ ι)
        ⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ ↔ AraCoherator.IsOverFormal ι z := by
  refine Iff.trans (σ.isOver_map_iff hΘ Z Z' p hp _ z) ⟨fun h => ?_, fun h => ?_⟩
  · exact PresentedExt.IsOver.mono h (fun T n W hW => (formalGen_comp_iff ι σ T n W).1 hW)
  · exact PresentedExt.IsOver.mono h (fun T n W hW => (formalGen_comp_iff ι σ T n W).2 hW)

/-- A morphism of models `f : D^T → Y` is formal along `υ`, for the representable complex of `T`,
if and only if, for every cell `e` of `[T]`, the image under `f` of the generating cell of `e` is
over the formal coherences. It is the equivalence of `rem:formal-representable`; its proof uses
that the attached cells of the representable complex are the generating cells
(`lem:representable-complex-cells`). -/
theorem isFormalHom_tableRep_iff {𝓐 E : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) {T : Table} {Y : Mod E.ext}
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Y) :
    VerticalExt.IsFormalHom ι (tableRepComplex E.ext T) f ↔
      ∀ (k : Nat) (e : T.Cells k), AraCoherator.IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  constructor
  · intro hf k e
    have h1 := hf (tableRepIdx E.ext T ⟨k, e⟩)
    rw [cellOf_tableRepIdx T e] at h1
    exact h1
  · intro hf a
    rw [((tableRepCell_spec E.ext T).2.2 a).1]
    exact hf _ _

/-- Under the hypotheses of `lem:below-along`, let `f : D^T_E → Z` be a morphism of models and
`f' : D^T_{E'} → Z'` the morphism with `σ^*f' ∘ ζ^σ_T = p ∘ f`. Then `f'` is formal along `σ ∘ υ`
if and only if `f` is formal along `υ`. It is the formality step in Step 2 of the proof of
`lem:below-along` (b): the value of `f'` at the generating cell of a cell `e` of `[T]` is `p(f(e))`,
and part (a) applies to the cells `f(e)`. -/
theorem isFormalHom_lift_iff (hΘ : IsCompletion Θ)
    {𝓐 E E' : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E')
    (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    {T : Table} (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model) :
    VerticalExt.IsFormalHom (PresentedExt.Hom.comp σ ι) (tableRepComplex E'.ext T)
        ((isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)) ↔
      VerticalExt.IsFormalHom ι (tableRepComplex E.ext T) f := by
  -- The value of `f'` at the generating cell of `e` is `p(f(e))` (`thm:representable-comparison-free`
  -- (a)), and `lem:below-along` (a) applies at it.
  have hval : ∀ (k : Nat) (e : T.Cells k),
      ((isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)).app _
          ((tableGen E'.ext T).app k e)
        = Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (f.app _ ((tableGen E.ext T).app k e))) :=
    fun k e => lift_repCompare_tableGen σ.map T Z'.model ((modelCat E.ext).comp p f) e
  have hcell : ∀ (k : Nat) (e : T.Cells k),
      AraCoherator.IsOverFormal (PresentedExt.Hom.comp σ ι)
          ⟨k, ((isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)).app _
            ((tableGen E'.ext T).app k e)⟩ ↔
        AraCoherator.IsOverFormal ι ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
    intro k e
    rw [hval k e]
    exact VerticalExt.isOverFormal_map_iff hΘ ι σ Z Z' p hp ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩
  rw [VerticalExt.isFormalHom_tableRep_iff, VerticalExt.isFormalHom_tableRep_iff]
  exact ⟨fun h k e => (hcell k e).1 (h k e), fun h k e => (hcell k e).2 (h k e)⟩

/-- **Bounds along a morphism of presented extensions**, part (b) (blueprint `lem:below-along` (b)). Let `Θ` be
a globular completion, `𝓐` a presented extension over `Θ`, `E`, `E'` and `𝓜` presented extensions over `Θ`,
`υ : 𝓐 → E` and `σ : E → E'` morphisms of presented extensions, `ρ` a level function on `𝓜`, `α` an ancestry of `E`
over `𝓜` and `α'` an ancestry of `E'` over `𝓜` such that, for every generator `W` of `E`,
`ancestor_{α'}(σW) = ancestor_α(W)` and `generation_{α'}(σW) = generation_α(W)`. Let `Z` be a complex over `E` with
presentation `Q` and attached cells `z_a`, `Z'` a complex over `E'` with presentation `Q'` and attached cells
`z'_{a'}`, and `p : Z → σ^*Z'` a morphism of models of `E` such that for every index `a` of `Q` there is an index `a'`
of `Q'` with `z'_{a'} = p(z_a)`. Let `z` be a cell of `Z`, `g` a generator of `𝓜` and `h` a natural number. Then
`p(z)`, read as a cell of `Z'`, is below `(g, h)` for `ρ`, `α'` and `σ ∘ υ` if and only if `z` is below `(g, h)` for
`ρ`, `α` and `υ`. -/
theorem Ancestry.isBelow_map_iff (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    {𝓐 E E' : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E')
    (A : Ancestry 𝓜 E) (A' : Ancestry 𝓜 E')
    (hAA' : ∀ {T : Table} {n : Nat} (W : E.Gen T n),
      A'.ancestor (σ.gen W) = A.ancestor W ∧ A'.generation (σ.gen W) = A.generation W)
    (Z : CellComplex E.ext) (Z' : CellComplex E'.ext)
    (p : (modelCat E.ext).Hom Z.model (restrictModel σ.map Z'.model))
    (hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ (Z.pres.cellOf a).2)⟩)
    (z : Σ k : Nat, Z.model.val.Cell k) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (h : Nat) :
    A'.IsBelow lv (PresentedExt.Hom.comp σ ι) g h
        ⟨z.1, Presheaf.cellOfRestrict σ.map Z'.model.val (p.app _ z.2)⟩ ↔ A.IsBelow lv ι g h z := by
  constructor
  -- From `p(z)` to `z`: for an occurrence `(W, f)` of `z`, the pair `(σW, f')`, with `f'` the
  -- factorization of `p ∘ f` through `ζ^σ_T`, is an occurrence of `p(z)` (`thm:subterms-injective`
  -- (a) and `lem:hom-output`). Each of the conditions (i), (ii) and (iii) of `def:below` for
  -- `(σW, f')` gives the same condition for `(W, f)`, by `formalGen_comp_iff`, the hypothesis on the
  -- ancestries, and `isFormalHom_lift_iff`.
  · intro hb T n W f hocc
    have h1 := (σ.isSubterm_map_iff hΘ Z Z' p hp z _).2 ⟨_, hocc, rfl⟩
    rw [σ.cellOfRestrict_generated p W f] at h1
    cases hb T n (σ.gen W) _ h1 with
    | inl h2 => exact Or.inl ((formalGen_comp_iff ι σ T n W).1 h2)
    | inr h2 =>
      cases h2 with
      | inl h3 =>
        refine Exists.elim h3 (fun T' h4 => Exists.elim h4 (fun n' h5 => Exists.elim h5 (fun g' h6 => ?_)))
        exact Or.inr (Or.inl ⟨T', n', g', Eq.trans (hAA' W).1.symm h6.1, h6.2⟩)
      | inr h3 =>
        have hanc : A.ancestor W = some ⟨T₀, n₀, g⟩ := Eq.trans (hAA' W).1.symm h3.1
        have hgen : A.generation W < h := by
          rw [← (hAA' W).2]
          exact h3.2.1
        have hf : VerticalExt.IsFormalHom ι (tableRepComplex E.ext T) f :=
          (VerticalExt.isFormalHom_lift_iff hΘ ι σ Z Z' p hp f).1 h3.2.2
        exact Or.inr (Or.inr ⟨hanc, hgen, hf⟩)
  -- From `z` to `p(z)`, Step 1 of the blueprint proof: for an occurrence `(W', f')` of `p(z)`, the
  -- cell `W'[f']` is `p(y)` for a subterm `y` of `z` (`thm:subterms-injective` (a)), and `y = W[f]`
  -- with `W' = σW` and `f'` the factorization of `p ∘ f` (`eq_generated_of_map_eq`, the step of the
  -- proof of `thm:subterms-injective` (a)). Step 2: the condition of `def:below` that `(W, f)`
  -- satisfies gives the same condition for `(σW, f')`.
  · intro hb T n W' f' hocc
    refine Exists.elim ((σ.isSubterm_map_iff hΘ Z Z' p hp z _).1 hocc) (fun y hy => ?_)
    refine Exists.elim (σ.eq_generated_of_map_eq hΘ Z Z' p hp W' f' y hy.2) (fun W hW => ?_)
    refine Exists.elim hW (fun f hf => ?_)
    have hsub : E.IsSubterm ⟨n + 1, E.generated W f⟩ z :=
      Eq.subst (motive := fun w => E.IsSubterm w z) hf.1 hy.1
    have hW₁ := hf.2.1
    have hf₁ := hf.2.2
    subst hW₁
    subst hf₁
    cases hb T n W f hsub with
    | inl h3 => exact Or.inl ((formalGen_comp_iff ι σ T n W).2 h3)
    | inr h3 =>
      cases h3 with
      | inl h4 =>
        refine Exists.elim h4
          (fun T' h5 => Exists.elim h5 (fun n' h6 => Exists.elim h6 (fun g' h7 => ?_)))
        exact Or.inr (Or.inl ⟨T', n', g', Eq.trans (hAA' W).1 h7.1, h7.2⟩)
      | inr h4 =>
        have hanc : A'.ancestor (σ.gen W) = some ⟨T₀, n₀, g⟩ := Eq.trans (hAA' W).1 h4.1
        have hgen : A'.generation (σ.gen W) < h := by
          rw [(hAA' W).2]
          exact h4.2.1
        have hf : VerticalExt.IsFormalHom (PresentedExt.Hom.comp σ ι) (tableRepComplex E'.ext T)
            ((isFreeModel_repCompare σ.map T).lift Z'.model ((modelCat E.ext).comp p f)) :=
          (VerticalExt.isFormalHom_lift_iff hΘ ι σ Z Z' p hp f).2 h4.2.2
        exact Or.inr (Or.inr ⟨hanc, hgen, hf⟩)

end VerticalExt

end HomotopyHypothesis.Globular
