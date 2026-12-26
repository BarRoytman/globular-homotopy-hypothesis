import HomotopyHypothesis.AraCoherator.ChosenFillers
import HomotopyHypothesis.Coherator.Coherator
import HomotopyHypothesis.Cellular.Objects

/-!
# Chosen fillers along morphisms, and Ara coherators are coherators

This file formalizes the second part of the section "Chosen fillers, and Ara coherators are
coherators" (blueprint `sec:aracoherators-chosen`): `lem:chosen-filler-persist` and
`thm:ara-is-coherator`. Throughout, `Θ` is a globular
completion, `𝒜` a presented extension over `Θ` and `χ` an admissible contraction of `𝒜`.

Let `(υ, γ) : 𝒜 → E` and `(σ, γ') : E → E'` be morphisms of presented extensions over `Θ`, `U` a
table and `m ≥ 0`. By `lem:chosen-filler-persist`, the image `σ(c)` of an `m`-cell `c` of `D^U_E`
over `im γ` is over `im (γ' ∘ γ)` (`isOverFormal_repCompareCell`, part (a)), and, when the
generators of `𝒜` have the dimension property, for parallel `m`-cells `c, c'` of `D^U_E` over
`im γ`
  `σ(fill_U(c, c')) = fill_U(σ(c), σ(c'))`,
where the chosen filler on the left is formed along `(υ, γ)` and the one on the right along the
composite `(σ ∘ υ, γ' ∘ γ)`, both with `χ` (`chosenFiller_persist`, part (b)). By
`thm:ara-is-coherator`, when the generators of
`𝒜` have the dimension property, the chosen filler of a parallel pair of `m`-cells of `D^U_𝒜`,
formed along the identity of `𝒜`, fills the pair (`chosenFiller_isFiller`, part (a)), and every
Ara coherator is a coherator (`PresentedExt.IsAraCoherator.isCoherator`, part (b)).

The proofs follow the blueprint. Two steps of the proof of `lem:chosen-filler-persist` are lemmas
of their own without blueprint nodes. Step 1 of the proof of (b) is `truncRep_repCompareCell`,
`σ(ϱ̂_q(z)) = ϱ̂_q(σ(z))`, proved for every `q` rather than only for `q = m + 1`. The lemma
`exists_cellOf_repCompare` is the hypothesis of `thm:subterms-injective` that the proof of (a)
verifies: the comparison morphism `ζ^σ_U` sends each attached cell of the representable complex of
`U` over `E` to an attached cell of the representable complex of `U` over `E'`. In the proof of
`thm:ara-is-coherator` (a), the fact that every cell of a model of `𝒜` is over the set of all
generators of `𝒜`, which is the image of the identity, is the lemma `isOverFormal_id`. In part (b),
an admissible contraction of an Ara coherator exists by `lem:admissible-contraction-exists`;
cellularity is `lem:presented-cellular` (3), and tabularity comes from
`IsTabular.of_isRelativeCellular` (`cor:tabular-of-rel-cellular`), applied to the base of `𝒜`, and
`IsCompletion.isTabular` (`thm:completion-tabular`); fillers at all objects come from fillers at the
representables by `lem:fillers-of-representables` (`hasFillers_iff_representables`, in
`PresentedComplexes/SumCompare.lean`).

Since chosen fillers depend on the morphism out of `𝒜`, two chosen fillers along different
composites into the same presented extension are compared by first proving the composites equal
(`rem:chosen-filler-persist`). The remark records the two Lean-only lemmas for this:
`PresentedExt.Hom.ext`, by which two morphisms of presented extensions with the same morphism of
globular extensions and the same maps of generators are equal, and `chosenFiller_congr`, by which
chosen fillers along equal morphisms are equal.

## Background

The predicate `IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A
presented extension `E : PresentedExt Θ` (`def:presented-extension`) is a globular extension
`E.ext` under `Θ` with sets of generators `Gen^E_{T,n}` and their outputs. A morphism
`σ : PresentedExt.Hom E E'` (`def:presented-hom`) is a pair `(σ, γ)` of a morphism of globular
extensions `σ.map` and injective maps of generators `σ.gen`; `PresentedExt.Hom.comp τ σ` is the
composite `τ ∘ σ` and `PresentedExt.Hom.id E` the identity. The representable `D^U_E = y(|U|_E)` of
the table `U` is `tableRep E U` (`def:table-representable`), whose `m`-cells are the `m`-cells of
`E` at `|U|_E`; for a morphism of globular extensions `σ`, `repCompareCell σ U z` is the image
`σ(z)` of a cell `z` of `D^U_E`, the value `ζ^σ_U(z)` of the comparison morphism `repCompare σ U`
read as a cell of `D^U_{E'}` by `Presheaf.cellOfRestrict` (`def:repcell-image`). The source
truncation `U_{≤q}` is `U.truncate q`, and the truncation morphism is `truncRep E U q`,
`ϱ̂_q : D^{U_{≤q}}_E → D^U_E` (`def:truncation-morphism`). The representable complex of `U` is
`tableRepComplex E U` (`def:representable-complex`): the model `D^U_E` with a presentation
attaching the generating cells, whose indices are `pres.Idx` and whose attached cells are
`pres.cellOf`. The predicate `IsOverFormal ι ⟨m, c⟩` (`def:formal-coherences-of-extension`) says
that the `m`-cell `c` is over `im γ`; `FormalGen ι` is the set `im γ`. The chosen filler
`fill_U(c, c')` along `ι` is `chosenFiller χ ι U c c'` (`def:chosen-filler`,
`ChosenFillers.lean`). The predicate `Parallel E m y y'` (`def:parallel-pair`) holds when `m = 0`,
and otherwise when `y` and `y'` have the same source and the same target; a parallel pair
`⟨m, Z, y, y', h⟩` is filled by an `(m+1)`-cell `x` at `Z` (`IsFiller`, `def:filler`) when
`s(x) = y` and `t(x) = y'`, and `Filler` bundles such a cell. The predicate `HasFillers E`
(`def:has-fillers`) says that every parallel pair of `E` has a filler, `IsTabular E`
(`def:tabular`) that every object of `E` is the vertex of a globular sum of some table, and
`IsCoherator E` (`def:coherator`) that `E` is cellular and has fillers. An Ara coherator
(`PresentedExt.IsAraCoherator`, `def:ara-coherator`) is a presented extension whose generators have
the dimension property (`HasDimensionProperty`, `def:generator-dimension-property`) and whose
globular extension has admissible fillers (`def:has-admissible-fillers`). The chosen cocone
`c^E_U` of `U` (`def:chosen-cocone`), with vertex `|U|_E`, is `chosenCocone E U`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Globular

variable {Θ : GlobularExtension}

/-- Two morphisms of presented extensions `(σ, γ), (σ', γ') : E → E'` with `σ = σ'` and
`γ(X) = γ'(X)` for every generator `X` of `E` are equal. It has no blueprint node; the remark
`rem:chosen-filler-persist` records it. -/
theorem PresentedExt.Hom.ext {E E' : PresentedExt Θ} {σ σ' : PresentedExt.Hom E E'}
    (hmap : σ.map = σ'.map) (hgen : ∀ (T : Table) (n : Nat) (X : E.Gen T n), σ.gen X = σ'.gen X) :
    σ = σ' := by
  cases σ with
  | mk map bc gen gi og =>
    cases σ' with
    | mk map' bc' gen' gi' og' =>
      cases hmap
      have hg : @gen = @gen' :=
        funext (fun T => funext (fun n => funext (fun X => hgen T n X)))
      cases hg
      rfl

end Globular

namespace Model

variable {E E' : GlobularExtension}

/-- Images commute with truncation: for a morphism of globular extensions `σ : E → E'`, a table `U`,
`q ≥ 0` and a cell `z` of `D^{U_{≤q}}_E`, `σ(ϱ̂_q(z)) = ϱ̂_q(σ(z))`, with the truncation morphism of
`E` on the left and that of `E'` on the right. This is Step 1 of the proof of
`lem:chosen-filler-persist` (b), stated there for `q = m + 1`; it has no blueprint node of its own.
-/
theorem truncRep_repCompareCell (σ : GlobularFunctor E E') (U : Table) (q : Nat) {k : Nat}
    (z : (tableRep E (U.truncate q)).val.Cell k) :
    repCompareCell σ U ((truncRep E U q).app _ z)
      = (truncRep E' U q).app _ (repCompareCell σ (U.truncate q) z) := by
  -- The image `σ_! ϱ̂_q` is `ϱ̂_q` over `E'`: both send the main disk at each position `e` to the
  -- generating cell of the term of the truncation family at `e` (`lem:representable-image` (a),
  -- `lem:truncation-morphism-cells` (b), `thm:representable-comparison-free` (a)), and the chosen
  -- cocone is a colimit (`thm:table-representable-families` (c)).
  have hu : repImage σ (truncRep E U q) = truncRep E' U q := by
    refine hom_ext_legs (chosenCocone_isColimit E' (U.truncate q)) _ _ (fun e => ?_)
    show (repImage σ (truncRep E U q)).app _ (tableDisk E' (U.truncate q) e)
      = (truncRep E' U q).app _ (tableDisk E' (U.truncate q) e)
    rw [← tableGen_disk, repImage_tableGen σ (truncRep E U q) ((U.truncate q).disk e), tableGen_disk,
      tableGen_disk, truncRep_tableDisk, truncRep_tableDisk]
    exact repCompareCell_tableGen σ U (U.truncCell q e)
  -- The defining equation of the image: `σ(ϱ̂_q(z)) = (σ_! ϱ̂_q)(σ(z))`.
  refine Eq.trans (repCompareCell_app σ (truncRep E U q) z) ?_
  rw [hu]

/-- For a morphism of globular extensions `σ : E → E'` and a table `U`, the comparison morphism
`ζ^σ_U` sends each attached cell of the representable complex of `U` over `E` to an attached cell of
the representable complex of `U` over `E'`: for every index `a` there is an index `a'` whose
attached cell is `ζ^σ_U` of the attached cell of `a`, read in `D^U_{E'}`. The attached cells are the
generating cells (`lem:representable-complex-cells`, `cor:representable-complex-index`), and `σ`
sends the generating cell of each cell of `[U]` over `E` to its generating cell over `E'`
(`thm:representable-comparison-free` (a)). This is the hypothesis of `thm:subterms-injective` in the
proof of `lem:chosen-filler-persist` (a); it has no blueprint node of its own. -/
theorem exists_cellOf_repCompare (σ : GlobularFunctor E E') (U : Table)
    (a : (tableRepComplex E U).pres.Idx) :
    ∃ a' : (tableRepComplex E' U).pres.Idx, (tableRepComplex E' U).pres.cellOf a'
      = ⟨((tableRepComplex E U).pres.cellOf a).1, Presheaf.cellOfRestrict σ (tableRepComplex E' U).model.val
          ((repCompare σ U).app _ ((tableRepComplex E U).pres.cellOf a).2)⟩ := by
  rw [((tableRepCell_spec E U).2.2 a).1]
  refine ⟨tableRepIdx E' U (tableRepCell E U a), ?_⟩
  rw [cellOf_tableRepIdx]
  exact congrArg (fun t => (⟨(tableRepCell E U a).1, t⟩ : Σ n : Nat, (tableRep E' U).val.Cell n))
    (repCompareCell_tableGen σ U (tableRepCell E U a).2).symm

end Model

namespace Globular

variable {Θ : GlobularExtension}

namespace AraCoherator

/-- Chosen fillers along equal morphisms `𝒜 → E` of presented extensions are equal. It has
no blueprint node; the remark `rem:chosen-filler-persist` records it. -/
theorem chosenFiller_congr {𝓐 E : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext)
    {ι ι' : PresentedExt.Hom 𝓐 E} (h : ι = ι') (U : Table) {m : Nat}
    (c c' : (tableRep E.ext U).val.Cell m) :
    chosenFiller χ ι U c c' = chosenFiller χ ι' U c c' := by
  subst h
  rfl

/-- **Chosen fillers along morphisms of extensions**, part (a) (blueprint
`lem:chosen-filler-persist` (a)). Let `Θ` be a globular completion, `𝒜`, `E` and `E'` presented
extensions over `Θ`, `(υ, γ) : 𝒜 → E` (written `ι`) and `(σ, γ') : E → E'` morphisms of presented
extensions, `U` a table, `m ≥ 0`, and `c` an `m`-cell of `D^U_E` over `im γ`. Then `σ(c)` is over
`im (γ' ∘ γ)`, the formal coherences of `E'` along the composite `(σ ∘ υ, γ' ∘ γ)`. -/
theorem isOverFormal_repCompareCell (hΘ : IsCompletion Θ) {𝓐 E E' : PresentedExt Θ}
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') (U : Table) {m : Nat}
    (c : (tableRep E.ext U).val.Cell m) (hc : IsOverFormal ι ⟨m, c⟩) :
    IsOverFormal (PresentedExt.Hom.comp σ ι) ⟨m, repCompareCell σ.map U c⟩ :=
  -- `thm:subterms-injective` (a) for `ζ^σ_U` and `H' = im (γ' ∘ γ)`; the set `γ'^{-1} H'` contains
  -- `im γ`, since `γ'(γ(X₀)) ∈ H'`.
  (σ.isOver_map_iff hΘ (tableRepComplex E.ext U) (tableRepComplex E'.ext U) (repCompare σ.map U)
    (exists_cellOf_repCompare σ.map U) (FormalGen (PresentedExt.Hom.comp σ ι)) ⟨m, c⟩).2
    (fun T n X f hX => Exists.elim (hc T n X f hX)
      (fun X₀ hX₀ => ⟨X₀, congrArg σ.gen hX₀⟩))

/-- **Chosen fillers along morphisms of extensions**, part (b) (blueprint
`lem:chosen-filler-persist` (b)). Let `Θ` be a globular completion, `𝒜` a presented extension over
`Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` and `E'`
presented extensions over `Θ`, `(υ, γ) : 𝒜 → E` (written `ι`) and `(σ, γ') : E → E'` morphisms of
presented extensions, `U` a table, `m ≥ 0`, and `c, c'` parallel `m`-cells of `D^U_E`, both over
`im γ`. Then `σ(fill_U(c, c')) = fill_U(σ(c), σ(c'))`, where the chosen filler on the left is formed
along `(υ, γ)` and the one on the right along the composite `(σ ∘ υ, γ' ∘ γ)`, both with `χ`. -/
theorem chosenFiller_persist (hΘ : IsCompletion Θ) {𝓐 E E' : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (ι : PresentedExt.Hom 𝓐 E) (σ : PresentedExt.Hom E E') (U : Table) {m : Nat}
    (c c' : (tableRep E.ext U).val.Cell m) (hp : Parallel E.ext m c c')
    (hc : IsOverFormal ι ⟨m, c⟩) (hc' : IsOverFormal ι ⟨m, c'⟩) :
    repCompareCell σ.map U (chosenFiller χ ι U c c')
      = chosenFiller χ (PresentedExt.Hom.comp σ ι) U (repCompareCell σ.map U c)
          (repCompareCell σ.map U c') := by
  -- Steps 1 and 2 of the blueprint proof, for every cell `z` of `D^V_𝒜` with `V = U_{≤m+1}`:
  -- `σ(ϱ̂_{m+1}(υ(z))) = ϱ̂_{m+1}((σ ∘ υ)(z))`, from `truncRep_repCompareCell` and
  -- `(σ ∘ υ)(z) = σ(υ(z))` (`lem:repcell-image-compose` (b)).
  have key : ∀ {k : Nat} (z : (tableRep 𝓐.ext (U.truncate (m + 1))).val.Cell k),
      repCompareCell σ.map U ((truncRep E.ext U (m + 1)).app _ (repCompareCell ι.map _ z))
        = (truncRep E'.ext U (m + 1)).app _ (repCompareCell (PresentedExt.Hom.comp σ ι).map _ z) :=
    fun {_} z => Eq.trans (truncRep_repCompareCell σ.map U (m + 1) _)
      (congrArg (fun t => (truncRep E'.ext U (m + 1)).app _ t) (repCompareCell_comp ι.map σ.map _ z).symm)
  -- Step 3: an admissible lift `(c₀, c'₀)` of `(c, c')` (`lem:truncated-formal-pairs`), which is
  -- also a lift of `(σ(c), σ(c'))` along the composite; `lem:chosen-filler-lifts` reads both
  -- chosen fillers at it.
  refine Exists.elim (exists_admissible_lift hΘ hA ι U c c' hp hc hc')
    (fun c₀ hc₀ => Exists.elim hc₀ (fun c₀' hl => ?_))
  cases hl with
  | intro h₀ hl' =>
    cases hl' with
    | intro e e' =>
      subst e
      subst e'
      rw [chosenFiller_of hΘ χ ι U c₀ c₀' h₀, key c₀, key c₀',
        chosenFiller_of hΘ χ (PresentedExt.Hom.comp σ ι) U c₀ c₀' h₀]
      exact key _

/-! ### Ara coherators are coherators -/

/-- Every cell of every model of `𝒜` is over the formal coherences of `𝒜` along its identity
morphism, since every generator `X` of `𝒜` is `id(X)`. It is the first step of the proof of
`thm:ara-is-coherator` (a) and has no blueprint node of its own. -/
theorem isOverFormal_id {𝓐 : PresentedExt Θ} {Y : Mod 𝓐.ext} (x : Σ k : Nat, Y.val.Cell k) :
    IsOverFormal (PresentedExt.Hom.id 𝓐) x :=
  fun _ _ X _ _ => ⟨X, rfl⟩

/-- **Ara coherators are coherators**, part (a) (blueprint `thm:ara-is-coherator` (a)). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `U` a table, `m ≥ 0`, and `c, c'` parallel `m`-cells
of `D^U_𝒜`. The chosen filler `fill_U(c, c')`, formed with `χ` along the identity morphism of `𝒜`,
fills the parallel pair `(c, c')` of `𝒜` at `|U|_𝒜`: its source is `c` and its target is `c'`. -/
theorem chosenFiller_isFiller (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
    (U : Table) {m : Nat} (c c' : (tableRep 𝓐.ext U).val.Cell m) (hp : Parallel 𝓐.ext m c c') :
    IsFiller 𝓐.ext ⟨m, _, c, c', hp⟩ (chosenFiller χ (PresentedExt.Hom.id 𝓐) U c c') :=
  ⟨chosenFiller_src hΘ hA χ _ U c c' hp (isOverFormal_id _) (isOverFormal_id _),
    chosenFiller_tgt hΘ hA χ _ U c c' hp (isOverFormal_id _) (isOverFormal_id _)⟩

end AraCoherator

/-- **Ara coherators are coherators**, part (b) (blueprint `thm:ara-is-coherator` (b)). Let `Θ` be a
globular completion and `𝒜` an Ara coherator over `Θ`. Then the globular extension of `𝒜` is a
coherator: it is cellular, and every parallel pair of it has a filler. -/
theorem PresentedExt.IsAraCoherator.isCoherator (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ}
    (h : 𝓐.IsAraCoherator) : IsCoherator 𝓐.ext :=
  -- An admissible contraction `χ` of `𝒜` exists (`lem:admissible-contraction-exists`). Cellular by
  -- `lem:presented-cellular` (3); tabular by `cor:tabular-of-rel-cellular` along the relative
  -- cellular base (`lem:presented-cellular` (1)) from `thm:completion-tabular`; fillers by
  -- `lem:fillers-of-representables` and part (a).
  Nonempty.elim ((nonempty_admissibleContraction_iff 𝓐.ext).2 h.2) (fun χ =>
    ⟨𝓐.isCellular hΘ,
      (hasFillers_iff_representables
        (IsTabular.of_isRelativeCellular 𝓐.isRelativeCellular hΘ.isTabular)).2
        (fun U _ c c' hp => ⟨⟨_, AraCoherator.chosenFiller_isFiller hΘ h.1 χ U c c' hp⟩⟩)⟩)

end Globular

end HomotopyHypothesis
