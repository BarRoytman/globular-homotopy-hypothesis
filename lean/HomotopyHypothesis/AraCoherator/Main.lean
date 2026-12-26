import HomotopyHypothesis.AraCoherator.DoubleReversal
import HomotopyHypothesis.AraCoherator.InducedOps

/-!
# Ara coherators

This is the front file of the chapter "Ara coherators" (blueprint chapter
`ch:aracoherators`). For a globular extension `Θ`, the chapter defines admissible pairs, admissible
contractions and Ara coherators over `Θ`: presented extensions over `Θ` whose generators have the
dimension property and in which every admissible pair of every representable has a filler. It
constructs the standard Ara coherator `𝓕` over `Θ`, obtained from `Θ` by adjoining in countably
many stages a filler for every admissible pair. It obtains composition operations (defined in the
chapter "Coherators") from admissible contractions and from global contractions, carries them along
morphisms of globular extensions, and defines the formal operations of `𝓕`. It defines the truncation
morphisms of representables and the chosen fillers of parallel pairs of cells over the formal
coherences, proves that every Ara coherator over a globular completion is a coherator, and proves
the universal property of `𝓕` with respect to admissible contractions. Through
`DoubleReversal.lean` and `InducedOps.lean` the file imports the whole chapter.

The file restates ten results of the chapter: that the admissible pairs of `𝓕` are filled by
generators (`thm:std-ara-fills`); that `𝓕` is an Ara coherator (`thm:std-ara-is-ara`); that every
Ara coherator is a coherator (`thm:ara-is-coherator` (b)); the injectivity of the truncation
morphism and the lifting along it of cells over a set of generators with the dimension property
(`thm:truncation-models` (a) and (b)); the chosen fillers along a morphism of presented extensions
(`lem:chosen-filler-persist` (b)); the existence and the uniqueness halves of the universal
property of `𝓕` (`thm:std-ara-universal`); and the images of the formal operations along induced
morphisms (`thm:induced-ops` (b) and (c)).

Each restatement lies in the namespace `HomotopyHypothesis.AraCoherator` and is proved by its
working form, the declaration with the same last name component in the namespace
`HomotopyHypothesis.Globular.AraCoherator`, in `HomotopyHypothesis.Globular.PresentedExt` for the
two parts of `thm:truncation-models`, and `PresentedExt.IsAraCoherator.isCoherator` for
`isCoherator`. Each restatement has the same hypotheses and the same conclusion as its working
form. Where a formal proof departs from the blueprint proof, the module docstring of the file of its
working form says so.

The sections of the chapter are formalized in the following files. "Ara coherators and the standard
Ara coherator" (`sec:aracoherators-construction`) is Admissible.lean and Stages.lean; the images of
cells of representables, the adjunction of fillers of pairs of representables and the chosen colimit
of a chain, which it uses, are in the chapter "Complexes over a presented extension"
(PresentedComplexes/RepCellImage.lean and PresentedComplexes/AdjoinPairs.lean). "Formal coherences"
(`sec:aracoherators-generators`) is Generators.lean, together with the bound on the dimensions of
subterms in Admissible.lean (`lem:subterms-low-dimension`). "Admissible contractions and the
composition operations they generate" (`sec:aracoherators-operations`) is AdmissibleContraction.lean
and GeneratedOps.lean. "Operations along a morphism of globular extensions"
(`sec:aracoherators-images`) is Images.lean and ImageComposites.lean. "The formal operations and the
operations of an extension" (`sec:aracoherators-formalops`) is FormalOps.lean and
ImageOccurrences.lean. "Truncation in representables" (`sec:aracoherators-truncation`) is
Truncation.lean and TruncatedPairs.lean. "Chosen fillers, and Ara coherators are coherators"
(`sec:aracoherators-chosen`) is ChosenFillers.lean, ChosenPersist.lean and DoubleReversal.lean. "The
universal property of the standard Ara coherator and the operations of a global contraction"
(`sec:aracoherators-universal`) is Induced.lean, InducedUnique.lean and InducedOps.lean.

The principal definitions of the chapter are `IsAdmissiblePair`, `AdmissiblePair`,
`HasAdmissibleFillers`, `PresentedExt.IsAraCoherator`, `AdmissibleContraction` and
`AdmissibleContraction.compositionOps` in the namespace `HomotopyHypothesis.Globular`, and, in
`HomotopyHypothesis.Globular.AraCoherator`, the standard Ara coherator `standard`, the formal
coherences `formalCoherence`, the formal contraction `formalContraction`, the formal operations
`formalOps`, the operations `extensionOps` of an extension, the chosen fillers `chosenFiller`, the
double reversal fillers `doubleReversalFiller` and the induced morphisms `induced`.

## Background

Throughout, `Θ` and `C` are globular extensions, and a morphism of globular extensions `E → E'` is
an element of `GlobularFunctor E E'` (`def:globular-functor`). A globular completion
(`IsCompletion`, `def:completion`) is a globular extension with a morphism to every globular
extension, any two of which are related by exactly one two-cell. A coherator (`IsCoherator`,
`def:coherator`) is a cellular globular extension in which every parallel pair has a filler, and a
global contraction `κ` of `C` (`GlobalContraction C`, `def:global-contraction`) assigns a filler
`κ(p)` to every parallel pair `p` of `C`. Two `m`-cells are parallel (`Parallel E m`,
`def:parallel-pair`) if `m = 0`, or if they have the same source and the same target.

A presented extension `E` over `Θ` (`PresentedExt Θ`, `def:presented-extension`) is a globular
extension `E.ext` with a base `λ : Θ → E.ext`, sets `Gen_{T,n}` (`E.Gen T n`) of generators of
arity table `T` and dimension `n`, and for every generator `X ∈ Gen_{T,n}` an output `φ_X`
(`E.output X`), an `(n+1)`-cell of `D^T_E`; the outputs present the base. A morphism of presented
extensions `(σ, γ) : E → E'` (`PresentedExt.Hom E E'`, `def:presented-hom`) is a morphism of
globular extensions `σ` (the field `map`) with `σ ∘ λ = λ'`, together with injective maps
`γ : Gen^E_{T,n} → Gen^{E'}_{T,n}` (the field `gen`) with `φ_{γ(X)} = σ(φ_X)`; the composite of
`(σ, γ)` with `(τ, δ) : E' → E''` is `PresentedExt.Hom.comp (τ, δ) (σ, γ)`.

The representable `D^U_E` of a table `U` (`tableRep E U`, `def:table-representable`) is the
representable model on the vertex `|U|_E` of the chosen cocone of `U`; its `m`-cells are the
`m`-cells of `E` at `|U|_E`, with source and target `s` and `t`. A pair `(y, y')` of `m`-cells of
`D^U_E` is admissible (`IsAdmissiblePair E U y y'`, `def:admissible-pair`) if `y` and `y'` are
parallel and `dim U ≤ m + 1`, where `dim U` (`def:table-dim`) is the largest long label of `U`. For
a morphism of globular extensions `σ : E → E'` and a cell `z` of `D^U_E`, the image `σ(z)`
(`Model.repCompareCell σ U z`, `def:repcell-image`) is a cell of `D^U_{E'}`. A set `H` of generators
has the dimension property (`E.HasDimensionProperty H`, `def:generator-dimension-property`) if
`dim T ≤ n + 1` for every `X ∈ H` of arity table `T` and dimension `n`, and a cell is over `H`
(`E.IsOver H`, `def:subterm`) if every generator of every occurrence of it is in `H`. An Ara
coherator over `Θ` (`PresentedExt.IsAraCoherator`, `def:ara-coherator`) is a presented extension
over `Θ` whose generators all have the dimension property and whose globular extension has
admissible fillers (`HasAdmissibleFillers`, `def:has-admissible-fillers`).

The standard Ara coherator `𝓕` over `Θ` (`standard Θ`, `def:std-ara-coherator`) is the colimit of
the stages `𝓕_k` (`def:std-ara-stages`): `𝓕_0` is `Θ` with no generators, and `𝓕_{k+1}` adjoins to
`𝓕_k` one generator of arity table `U` and dimension `m` for every admissible pair of `m`-cells of
every `D^U_{𝓕_k}`. The truncation morphism `ϱ̂_q : D^{U_{≤q}}_E → D^U_E` (`Model.truncRep E U q`,
`def:truncation-morphism`) is the morphism of models that sends the generating cell of every cell
`e` of `[U_{≤q}]` to the generating cell of `ϱ_q(e)`, where `U_{≤q}` is the source truncation of
`U` at `q` (`def:table-truncate`).

An admissible contraction `χ` of `C` (`AdmissibleContraction C`, `def:admissible-contraction`)
assigns to every admissible pair `(y, y')` of `m`-cells of every `D^U_C` a filler `χ_U(y, y')`. A
global contraction `κ` of `C` has the admissible contraction `χ_κ` (`κ.admissibleContraction`,
`def:gc-admissible-contraction`). Composition operations `O` on a globular extension
(`CompositionOps`, `def:composition-operations`) consist of whiskering, reversal and identity
operations; their image `σ_♯O` along `σ` (`O.image σ`, `def:ops-image`) has the operations `σ(w)`.
An admissible contraction `χ` generates the composition operations `O(χ)` (`χ.compositionOps`,
`def:ops-of-contraction`), and a global contraction `κ` has the composition operations
`O_κ = O(χ_κ)` (`κ.compositionOps`, `def:gc-composition-ops`). When `Θ` is a globular completion, the formal
operations `O_𝓕 = O(χ_𝓕)` (`formalOps hΘ`, `def:formal-ops`) are generated by the formal
contraction `χ_𝓕` of `𝓕`, whose value at an admissible pair of `D^U_𝓕` is the output of a generator
filling it (`def:formal-contraction`). For a morphism of presented extensions `(υ, γ) : 𝒜 → E`, the
operations of `E` along `(υ, γ)` are `O^υ = υ_♯O(χ)` (`extensionOps χ (υ, γ)`, `def:extension-ops`),
and a cell is over the formal coherences (`IsOverFormal (υ, γ)`,
`def:formal-coherences-of-extension`) if it is over the image of `γ`. The chosen filler
`fill_U(c, c')` (`chosenFiller χ (υ, γ) U c c'`, `def:chosen-filler`) of two `m`-cells of `D^U_E`
is `ϱ̂_{m+1}(υ(χ_V(c₀, c₀')))` for a chosen admissible pair `(c₀, c₀')` of `D^V_𝒜`,
`V = U_{≤m+1}`, with `ϱ̂_{m+1}(υ(c₀)) = c` and `ϱ̂_{m+1}(υ(c₀')) = c'`, and `1_c` if there is none.
For a morphism `β : Θ → C`, a morphism `τ : 𝓕 → C` is induced by `χ` over `β`
(`IsInducedBy β χ τ`, `def:induced-by`) if `τ ∘ λ = β` and `τ(φ_X) = χ_U(τ(s(φ_X)), τ(t(φ_X)))`
for every generator `X` of `𝓕` of arity table `U`; `induced β χ` is the induced morphism
`ind_{β,χ}` (`def:induced-morphism`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.AraCoherator

open CategoryTheory Globular Model Globular.AraCoherator

variable {Θ C : GlobularExtension}

/-- **Admissible pairs of the standard Ara coherator are filled by generators** (blueprint
`thm:std-ara-fills`). Let `Θ` be a globular completion, `𝓕` the standard Ara coherator over `Θ`,
`U` a table, `m ≥ 0` and `(y, y')` an admissible pair of `m`-cells of `D^U_𝓕`. Then some generator
`X ∈ Gen^𝓕_{U,m}` satisfies `s(φ_X) = y` and `t(φ_X) = y'`. -/
theorem exists_fills (hΘ : IsCompletion Θ) (U : Table) {m : Nat}
    (y y' : (tableRep (standard Θ).ext U).val.Cell m)
    (h : IsAdmissiblePair (standard Θ).ext U y y') :
    ∃ X : (standard Θ).Gen U m,
      (tableRep (standard Θ).ext U).val.src ((standard Θ).output X) = y ∧
        (tableRep (standard Θ).ext U).val.tgt ((standard Θ).output X) = y' :=
  Globular.AraCoherator.exists_fills hΘ U y y' h

/-- **The standard Ara coherator is an Ara coherator** (blueprint `thm:std-ara-is-ara`). Let
`Θ` be a globular completion. The standard Ara coherator `𝓕` over `Θ` is an Ara coherator. -/
theorem isAraCoherator (hΘ : IsCompletion Θ) : (standard Θ).IsAraCoherator :=
  Globular.AraCoherator.isAraCoherator hΘ

/-- **Ara coherators are coherators** (blueprint `thm:ara-is-coherator` (b)). Let `Θ` be a
globular completion and `𝒜` an Ara coherator over `Θ`. Then the globular extension of `𝒜` is a
coherator: it is cellular, and every parallel pair of it has a filler. -/
theorem isCoherator (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (h : 𝓐.IsAraCoherator) :
    IsCoherator 𝓐.ext :=
  h.isCoherator hΘ

/-- **Truncation in representables**, injectivity (blueprint `thm:truncation-models` (a)). Let
`Θ` be a globular completion, `E` a presented extension over `Θ`, `U` a table, and `q` and `k`
natural numbers. Then the map `ĉ ↦ ϱ̂_q(ĉ)` from the `k`-cells of `D^{U_{≤q}}_E` to the `k`-cells
of `D^U_E` is injective. -/
theorem truncRep_injective (hΘ : IsCompletion Θ) (E : PresentedExt Θ) (U : Table) (q k : Nat) :
    Function.Injective (fun c : (tableRep E.ext (U.truncate q)).val.Cell k =>
      (truncRep E.ext U q).app _ c) :=
  E.truncRep_injective hΘ U q k

/-- **Truncation in representables**, lifting (blueprint `thm:truncation-models` (b)). Let `Θ` be
a globular completion, `E` a presented extension over `Θ`, `H` a set of generators of `E` with the
dimension property, `U` a table, `k < q` natural numbers, and `c` a `k`-cell of `D^U_E` over `H`.
Then there is a `k`-cell `ĉ` of `D^{U_{≤q}}_E` over `H` with `ϱ̂_q(ĉ) = c`. By the injectivity of
`ϱ̂_q` (`truncRep_injective`), this cell is unique. -/
theorem exists_truncRep_preimage (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {H : (T : Table) → (n : Nat) → E.Gen T n → Prop} (hH : E.HasDimensionProperty H) (U : Table)
    {q k : Nat} (hk : k < q) (c : (tableRep E.ext U).val.Cell k) (hc : E.IsOver H ⟨k, c⟩) :
    ∃ ĉ : (tableRep E.ext (U.truncate q)).val.Cell k,
      (truncRep E.ext U q).app _ ĉ = c ∧ E.IsOver H ⟨k, ĉ⟩ :=
  E.exists_truncRep_preimage hΘ hH U hk c hc

/-- **Chosen fillers along morphisms of extensions** (blueprint `lem:chosen-filler-persist`
(b)). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have
the dimension property, `χ` an admissible contraction of `𝒜`, `E` and `E'` presented extensions over
`Θ`, and `(υ, γ) : 𝒜 → E` and `(σ, γ') : E → E'` morphisms of presented extensions. Let `U` be a
table, `m ≥ 0`, and `c`, `c'` parallel `m`-cells of `D^U_E`, both over `im γ`. Then
`σ(fill_U(c, c')) = fill_U(σ(c), σ(c'))`,
where the chosen filler on the left is formed along `(υ, γ)` and the one on the right along the
composite `(σ ∘ υ, γ' ∘ γ) : 𝒜 → E'`, both with `χ`. In the Lean statement `ι` is `(υ, γ)`, the
morphism `σ` is `(σ, γ')` with underlying morphism of globular extensions `σ.map`, and
`PresentedExt.Hom.comp σ ι` is the composite. -/
theorem chosenFiller_persist (hΘ : IsCompletion Θ) {𝓐 E E' : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') (U : Table) {m : Nat}
    (c c' : (tableRep E.ext U).val.Cell m) (hp : Parallel E.ext m c c')
    (hc : IsOverFormal ι ⟨m, c⟩) (hc' : IsOverFormal ι ⟨m, c'⟩) :
    repCompareCell σ.map U (chosenFiller χ ι U c c')
      = chosenFiller χ (PresentedExt.Hom.comp σ ι) U (repCompareCell σ.map U c)
          (repCompareCell σ.map U c') :=
  Globular.AraCoherator.chosenFiller_persist hΘ hA χ ι σ U c c' hp hc hc'

/-- **The universal property of the standard Ara coherator**, existence (blueprint
`thm:std-ara-universal`). Let `Θ` and `C` be globular extensions, `𝓕` the standard Ara coherator
over `Θ`, `β : Θ → C` a morphism of globular extensions and `χ` an admissible contraction of `C`.
Then the morphism `ind_{β,χ} : 𝓕 → C` is induced by `χ` over `β`. No globular completion is
assumed. -/
theorem isInducedBy_induced (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C) :
    IsInducedBy β χ (induced β χ) :=
  Globular.AraCoherator.isInducedBy_induced β χ

/-- **The universal property of the standard Ara coherator**, uniqueness (blueprint
`thm:std-ara-universal`). Let `Θ` and `C` be globular extensions, `𝓕` the standard Ara coherator
over `Θ`, `β : Θ → C` a morphism of globular extensions, `χ` an admissible contraction of `C`, and
`τ : 𝓕 → C` a morphism of globular extensions induced by `χ` over `β`. Then `τ = ind_{β,χ}`. -/
theorem eq_induced (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C)
    {τ : GlobularFunctor (standard Θ).ext C} (hτ : IsInducedBy β χ τ) : τ = induced β χ :=
  Globular.AraCoherator.eq_induced β χ hτ

/-- **The induced morphism carries the formal operations** (blueprint `thm:induced-ops`
(b)). Let `Θ` be a globular completion, `𝓕` the standard Ara coherator over `Θ`, `C` a globular
extension, `β : Θ → C` a morphism of globular extensions and `χ` an admissible contraction of `C`.
Then the image of the formal operations along the induced morphism is the composition operations
generated by `χ`: `(ind_{β,χ})_♯ O_𝓕 = O(χ)`. -/
theorem image_formalOps_induced (hΘ : IsCompletion Θ) (β : GlobularFunctor Θ C)
    (χ : AdmissibleContraction C) : (formalOps hΘ).image (induced β χ) = χ.compositionOps :=
  Globular.AraCoherator.image_formalOps_induced hΘ β χ

/-- **The induced morphism carries the formal operations**, for a global contraction
(blueprint `thm:induced-ops` (c)). Let `Θ` be a globular completion, `𝓕` the standard Ara coherator
over `Θ`, `C` a globular extension, `β : Θ → C` a morphism of globular extensions and `κ` a global
contraction of `C`, with admissible contraction `χ_κ`. Then `(ind_{β,χ_κ})_♯ O_𝓕 = O_κ`. -/
theorem image_formalOps_induced_contraction (hΘ : IsCompletion Θ) (β : GlobularFunctor Θ C)
    (κ : GlobalContraction C) :
    (formalOps hΘ).image (induced β κ.admissibleContraction) = κ.compositionOps :=
  Globular.AraCoherator.image_formalOps_induced_contraction hΘ β κ

end HomotopyHypothesis.AraCoherator
