import HomotopyHypothesis.VerticalTable.VerticalCompare
import HomotopyHypothesis.VerticalTable.FillerThrough

/-!
# Fillers through the vertical table

This is the front file of the chapter "Fillers through the vertical table" (blueprint chapter
`ch:verticaltable`). Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented
extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular
extensions `υ`, and `Φ` a filler set on `E` for the operations `O^υ`. For a generator
`X ∈ Gen_{T,n}` of `E` and a marking `S` of `T`, the chapter forms the filler `F_Φ(X, S; w)` of
`(X, S)` through an `(n+2)`-cell `w` of the representable `D^{U_S}` of the vertical table `U_S`. It
proves that this cell is a filler of `(X, S)` relative to `Φ` when `w` fills the vertical pair of
`(X, S)`, under hypotheses on `Φ` that later chapters supply (`prop:filler-through`). Through
`VerticalCompare.lean` and `FillerThrough.lean` this file imports the whole chapter.

The file restates five results of the chapter: the bound on the dimension of the vertical table
(`lem:vertical-table-dim`); that the vertical pair is parallel (`lem:vertical-pair` (b)); that the
straightening homotopy is compatible (`prop:straightening`); the bottom and the top of the
completing homotopy (`lem:completing-homotopy` (a)); and that the filler through a cell filling the
vertical pair is a filler (`prop:filler-through`). Each restatement lies in the namespace
`HomotopyHypothesis.VerticalTableFillers` and is proved by its working form, the declaration with
the same last name component in `HomotopyHypothesis.Globular.Table.Marking` for the first result
and in `HomotopyHypothesis.Globular.FillerSet` for the other four. Each restatement has the same
hypotheses and the same conclusion as its working form. The blueprint `\lean{}` tag of each of the
five results names its restatement. The tag of `lem:vertical-table-dim` names nothing else. The tags
of `lem:vertical-pair`, `prop:straightening` and `prop:filler-through` also name the working form,
and that of `lem:vertical-pair` names `FillerSet.verticalPair_snd` for part (a). The tag of
`lem:completing-homotopy` names the restatement for part (a) and the declarations of parts (b) and
(c), which are not restated.

The proofs follow the blueprint; the module docstrings of their files record the points particular
to the formalization. The induction of the proof of `prop:straightening` (StraighteningCompatible.lean)
runs over closed sets of indices `I'_m` for every `m ≥ 0`, so that the middle cells at the lowest marks
are treated in the step from `ℓ(S)` to `ℓ(S) + 1`. Part (a) of `lem:completing-homotopy`
(Completing.lean) states that the completing homotopy `Υ` is a homotopy from `λ ∘ θ_U` to `θ` fixing
`B_S` (`Model.IsHomotopyFixing`, `def:homotopy-fixing-marking`), a condition that unfolds to the two
equations `Υ ∘ β^{B_S} = λ ∘ θ_U` and `Υ ∘ θ^{B_S} = θ`. The proof
of `prop:filler-through` (FillerThrough.lean) forms the corner `P` of the square from `Ψ(θ(φ_X))`, the
cell that the introduction of the blueprint chapter writes `λ(θ_U(φ_X))` (`lem:vertical-homotopy` (b)),
and computes the side `c` by `lem:conjugate-natural`.

The sections of the chapter are formalized in the following files. "The vertical table"
(`sec:verticaltable-table`) is Table.lean, Disks.lean and
VerticalDiskFaces.lean. "The top and the folding map"
(`sec:verticaltable-folding`) is FormalCells.lean, Top.lean, TopMap.lean, ReturnPaths.lean,
MidLowest.lean, FoldingCells.lean, FoldingEntries.lean and Folding.lean. "The unfolding map and the vertical homotopy"
(`sec:verticaltable-vertical`) is MiddleCells.lean, MiddleCellsFormal.lean, Datum.lean and
VerticalHomotopy.lean; the definitions and lemmas on the partial ends are in the chapter "Relative
cylinders" (RelativeCylinder/PartialEnds.lean and PartialEndsCells.lean). "Squares of cells"
(`sec:verticaltable-squares`) is CancellationSources.lean, Cancellation.lean and Squares.lean. "Elementary expansions and the
straightening homotopy" (`sec:verticaltable-straightening`) is ValuesClosed.lean, Expansion.lean,
StraighteningHomotopy.lean, Straightening.lean, StraighteningIndexSets.lean and
StraighteningCompatible.lean. "The completing homotopy" (`sec:verticaltable-completing`) is
Completing.lean. "The vertical pair and the filler through the vertical table"
(`sec:verticaltable-filler`) is VerticalPair.lean, VerticalCompareCells.lean, VerticalCompare.lean,
FillerThroughSides.lean and FillerThrough.lean.

The principal definitions of the chapter are the vertical table `Table.Marking.verticalTable`, the
vertical disks `Table.Marking.verticalDisk`, the bottom `VerticalTable.bottom`, the top
`VerticalTable.top`, the return paths `VerticalTable.returnPath`, the folding map
`VerticalTable.fold`, the vertical datum `VerticalTable.datum`, the unfolding map
`VerticalTable.unfold`, the vertical homotopy `VerticalTable.verticalHomotopy`, the pair of partial
ends `Model.RelCylinder.partialEndsPair`, the cancellation cells
`VerticalTable.cancellationCell`, the fourth side of a square `CompositionOps.fourthSide` with its
cancellation cell `VerticalTable.squareCancellationCell`, the straightening homotopy
`FillerSet.straighteningHomotopy`, the completing homotopy `FillerSet.completingHomotopy`, the
vertical pair `FillerSet.verticalPair` with `FillerSet.FillsVerticalPair`, and the filler through a
cell of the vertical table `FillerSet.fillerThrough`. Apart from
`Model.RelCylinder.partialEndsPair`, they lie in the namespace `HomotopyHypothesis.Globular`.

## Background

The following notions of other files appear in the statements below. The hypothesis
`hΘ : IsCompletion Θ` says that `Θ` is a globular completion (Globular/Completion.lean,
`def:completion`). A presented extension `E` over `Θ` (`PresentedExt Θ`, in
PresentedComplexes/Presented.lean, `def:presented-extension`) has a globular extension `E.ext` and
sets `Gen_{T,n}` (`E.Gen T n`) of generators; a generator `X ∈ Gen_{T,n}` has an output `φ_X`
(`E.output X`), an `(n+1)`-cell of the representable `D^T = tableRep E.ext T`. The globular
extension `E.ext` is cellular (`lem:presented-cellular` (3)), and `E.isCellular hΘ` is the proof of
this fact. The hypothesis `hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)` says that the
generators of a presented extension `𝒜` over `Θ` have the dimension property
(`def:generator-dimension-property`), and `χ : AdmissibleContraction 𝓐.ext` is an admissible
contraction of `𝒜` (`def:admissible-contraction`). An element `ι` of `PresentedExt.Hom 𝓐 E` is a
morphism of presented extensions from `𝒜` to `E` (`def:presented-hom`); its morphism of globular
extensions `ι.map` is the blueprint's `υ`, and the composition operations
`O^υ = AraCoherator.extensionOps χ ι` are the images along `υ` of the operations `O(χ)` generated by
`χ` (AraCoherator/FormalOps.lean, `def:extension-ops`).

A marking `S` of a table `T` (`T.Marking`, in Tables/Markings.lean, `def:table-marking`) is a
sub-presheaf `S.cells` of `[T]` that misses some cell; its marks are the cells outside it, and
`ℓ(S)` is the least dimension of a mark. The marking has a higher mark (`S.HasHigherMark`, in
VerticalTable/Table.lean, `def:higher-mark`) if some mark has dimension greater than `ℓ(S)`. Then
the enlarged set `B_S`, the union of `S` and its lowest marks (the marks of dimension `ℓ(S)`), is a
marking. This is the enlarged marking `S.enlargedMarking h` (`def:marking-enlarged-marking`), which
takes the proof `h` that `S` has a higher mark as an argument. The submodel `⟨⟨S⟩⟩` of `D^T`
generated by the cells of `S` is `tableSubmodel E.ext T S.cells`
(PresentedComplexes/Membership.lean, `def:table-generated-submodel`), and `.mem _ y` says that a
cell `y` lies in it. For `hi : i < k` and a `k`-cell `z`, `cellFace _ hi ε z` is the iterated face
`s_i(z)` for the label `ε = σ` and `t_i(z)` for `ε = τ` (`def:iterated-face`). Two `(n+1)`-cells
satisfy `Parallel E.ext (n + 1)` when they have the same source and the same target
(`def:parallel-pair`). For composition operations `O`, a marking `S'` and morphisms of models
`f, g : D^T → Y`, a morphism `H : J_{S'} → Y` is a homotopy from `f` to `g` fixing `S'`
(`Model.IsHomotopyFixing O S' f g H`, RelativeCylinder/MarkingCylinderExists.lean,
`def:homotopy-fixing-marking`) if `H ∘ β^{S'} = f` and `H ∘ θ^{S'} = g`. In the category `modelCat E.ext` of models, `comp g f` is the composite
`g ∘ f`.

The chosen relative cylinder `J_S = relCyl O^υ S` (RelativeCylinder/MarkingCylinderExists.lean,
`def:chosen-relative-cylinder`) has the datum `(β, θ, μ)`, with bottom `β = datum.bot` and top
`θ = datum.top`, morphisms of models `D^T → J_S`. Its datum read as a cylinder datum for the pair of
complexes with complex `D^T` and subcomplex `⟨⟨S⟩⟩` is `δ_{J_S} = (relCyl O^υ S).pairDatum`
(RelativeCylinder/CanonicalCells.lean). A filler set `Φ` on `E` for `O^υ` (`FillerSet`,
RelativeCylinder/FillerSets.lean, `def:filler-set`) assigns to some marked generators `(X, S)`, with
`X ∈ Gen_{T,n}`, an `(n+2)`-cell `Φ(X, S)` of `J_S`; the value `Φ.val X S` is `none` where `Φ` is
not defined, so `(Φ.val X S).isSome` says that `Φ` is defined at `(X, S)`. The canonical conjugate
`ξ_S(φ_X) = canonicalConj hΘ Φ S (E.output X)` (`def:canonical-cells` (2)) is the conjugate of
`β(φ_X)` along `φ_X` by the values of `δ_{J_S}` relative to `Φ`. A cell `x` of `J_S` is a filler of
`(X, S)` relative to `Φ` (`IsFiller`, RelativeCylinder/Fillers.lean, `def:filler-relative`) if
`δ_{J_S}` is compatible relative to `Φ` at every proper face of `φ_X` outside `⟨⟨S⟩⟩` and at its
faces, and `x : ξ_S(φ_X) ⇒ θ(φ_X)`. The filler set is consistent (`IsConsistent`,
`def:consistent-filler-set`) if `Φ(X, S)` is a filler of `(X, S)` relative to `Φ` wherever it is
defined.

Let `(Z, A)` be a pair of complexes, with subcomplex `Z_A` on the closed set of indices `A`
(`def:complex-pair`). A cylinder datum `d = (f₀, f₁, x)` for `(Z, A)` in a model `Y`
(`def:pair-cylinder-datum`) consists of a bottom and a top `f₀, f₁ : Z → Y` and of a cell `x_a` of
`Y` for every index `a ∉ A`. Its values `d̂(z)` relative to `Φ` (`def:pair-values`) form a partial
family of cells of `Y`, undefined on `Z_A`. The datum is compatible relative to `Φ` at a cell `z`
and its faces (`IsCompatibleAtFaces`, RelativeCylinder/Values.lean, `def:pair-compatible` (1)) if
the following holds at `z`, when `z` lies outside `Z_A`, and at every proper face of `z` outside
`Z_A`: at such a cell `y`, the value `d̂(y)` is defined and runs from the conjugate of `f₀(y)` along
`y` by the values to `f₁(y)`. It is compatible (`IsCompatible`, `def:pair-compatible` (2)) if this
holds at every attached cell of `Z` outside `Z_A`. The filler set `Φ` is defined at the faces of
`(Z, A)` (`DefinedAtFaces`, RelativeCylinder/PairCylinderStages.lean, `def:defined-at-faces`) if it
is defined at `(W, u^{-1}Z_A)` for every generated cell `W[u]` outside `Z_A` that is a subterm of a
proper face of an attached cell of `Z` outside `Z_A`. It is defined at the occurrences of a cell `z`
(`DefinedAtOccurrences`, RelativeCylinder/ValuesDefined.lean, `def:defined-at-occurrences`) if it is
defined at `(W, u^{-1}Z_A)` for every generated cell `W[u]` outside `Z_A` that is a subterm of `z`.
The pair of partial ends `(J_S, E^L_S)` is `(relCyl O^υ S).partialEndsPair (E.isCellular hΘ)`
(RelativeCylinder/PartialEnds.lean, `def:partial-ends`). Its closed set `E^L_S` consists of the
indices of the attached cells `β(e)`, for the cells `e` of `[T]`, and `θ(u)`, for the lowest marks
`u`. A cell `z` of `J_S` lies in the partial ends, the subcomplex on `E^L_S`, if `.Mem z` holds.

The vertical table `U_S` is `S.verticalTable` (VerticalTable/Table.lean, `def:vertical-table`), and
`dim U` is the dimension of a table `U` (`Table.dim`, `def:table-dim`). The top of the vertical
table is the morphism of models `θ_U = top hΘ hA χ ι S : D^T → D^{U_S}` (VerticalTable/TopMap.lean,
`def:vertical-top`), the folding map is `λ = fold O^υ S : D^{U_S} → J_S`
(VerticalTable/Folding.lean, `def:folding-map`), and the unfolding map `Γ : J_S → D^{U_S}` is the
lift of the vertical datum (VerticalTable/Datum.lean, `def:vertical-datum`). The vertical homotopy
is `Ψ = λ ∘ Γ`. The straightening homotopy `Ω = straighteningHomotopy hΘ hA χ ι Φ S`
(VerticalTable/StraighteningHomotopy.lean, `def:straightening`) is a cylinder datum for the pair
`(J_S, E^L_S)` in `J_S` with bottom `Ψ` and top the identity of `J_S`. When `Φ` is consistent and
defined at the faces of `(J_S, E^L_S)` and `S` has a higher mark, the completing homotopy
`Υ = completingHomotopy hΘ hA χ ι Φ hΦ S hdef h : J_{B_S} → J_S` (VerticalTable/Completing.lean,
`def:completing-homotopy`) is the lift out of `J_{B_S}` of the datum pulled back from `Ω` along `θ`;
it takes the proofs of these three hypotheses as arguments. With `ξ = ξ_S(φ_X)`, the vertical pair
of `(X, S)` (`verticalPair hΘ hA χ ι Φ X S`, VerticalTable/VerticalPair.lean, `def:vertical-pair`) is the
pair `(Γ(ξ), Γ(θ(φ_X)))` of `(n+1)`-cells of `D^{U_S}`, its two cells being written `.1` and `.2`,
and an `(n+2)`-cell `w` of `D^{U_S}` fills it (`FillsVerticalPair hΘ hA χ ι Φ X S w`) if
`w : Γ(ξ) ⇒ Γ(θ(φ_X))`. The filler of `(X, S)` through `w` is the `(n+2)`-cell
`F_Φ(X, S; w) = fillerThrough hΘ hA χ ι Φ X S w` of `J_S` (VerticalTable/FillerThroughSides.lean,
`def:filler-through`), defined without hypotheses on `Φ` and `w`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.VerticalTableFillers

open CategoryTheory Globular Model VerticalTable FillerSet

/-- **The dimension of the vertical table** (blueprint `lem:vertical-table-dim`). Let `S` be a
marking of a table `T`. Then the vertical table `U_S` of `S` satisfies `dim U_S ≤ dim T + 1`. -/
theorem dim_verticalTable_le {T : Table} (S : T.Marking) : S.verticalTable.dim ≤ T.dim + 1 :=
  S.dim_verticalTable_le

/-- **The vertical pair is parallel** (blueprint `lem:vertical-pair` (b)). Let `Θ` be a
globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, and `Φ` a filler set on
`E` for `O^υ`. Let `T` be a table, `n ≥ 0`, `X ∈ Gen_{T,n}` and `S` a marking of `T`. Let
`(β, θ, μ)` be the datum of `J_S`, `ξ = ξ_S(φ_X)` the canonical conjugate and `Γ` the unfolding map.
Suppose that, for every `i ≤ n`, the datum `δ_{J_S}` is compatible relative to `Φ` at each of the
cells `s_i(φ_X)` and `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its faces. Then the two cells of
the vertical pair of `(X, S)` relative to `Φ` are parallel:

  `s(Γ(ξ)) = s(Γ(θ(φ_X)))`  and  `t(Γ(ξ)) = t(Γ(θ(φ_X)))`.

In the hypothesis `hc`, the bound `i ≤ n` is written `i < n + 1`, and `ε` runs over the labels of
the source and of the target. -/
theorem verticalPair_parallel {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} {n : Nat} (X : E.Gen T n)
    (S : T.Marking)
    (hc : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) →
        IsCompatibleAtFaces hΘ Φ (relCyl (AraCoherator.extensionOps χ ι) S).pairDatum
          (cellFace _ hi ε (E.output X))) :
    Parallel E.ext (n + 1) (verticalPair hΘ hA χ ι Φ X S).1 (verticalPair hΘ hA χ ι Φ X S).2 :=
  FillerSet.verticalPair_parallel hΘ hA χ ι Φ X S hc

/-- **The straightening homotopy is compatible** (blueprint `prop:straightening`). Let `Θ` be
a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, with morphism of globular extensions `υ`, and `Φ` a consistent
filler set on `E` for `O^υ`. Let `T` be a table and `S` a marking of `T` such that `Φ` is defined at
the faces of the pair of partial ends `(J_S, E^L_S)`. Then the straightening homotopy `Ω` of `S` is
compatible relative to `Φ`. -/
theorem isCompatible_straighteningHomotopy {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {𝓐 E : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ) {T : Table}
    (S : T.Marking)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))) :
    IsCompatible hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) :=
  FillerSet.isCompatible_straighteningHomotopy hΘ hA χ ι Φ hΦ S hdef

/-- **The completing homotopy is a homotopy fixing the enlarged marking** (blueprint
`lem:completing-homotopy` (a), whose tag names this restatement; the working form is
`FillerSet.completingHomotopy_bot_top`). Let `Θ` be a globular completion, `𝒜` a presented extension
over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝒜`, `E` a
presented extension over `Θ`, `ι : 𝒜 → E` a morphism of presented extensions, with morphism of
globular extensions `υ`, and `Φ` a consistent filler set on `E` for `O^υ`. Let `T` be a table and `S`
a marking of `T` with a higher mark such that `Φ` is defined at the faces of `(J_S, E^L_S)`, and let
`B_S` be its enlarged marking. Then the completing homotopy `Υ : J_{B_S} → J_S` is a homotopy from
`λ ∘ θ_U` to the top `θ` of `J_S` fixing `B_S` (`def:homotopy-fixing-marking`):
`Υ ∘ β^{B_S} = λ ∘ θ_U` and `Υ ∘ θ^{B_S} = θ`, where `(β^{B_S}, θ^{B_S}, μ^{B_S})` is the datum of
`J_{B_S}`. -/
theorem completingHomotopy_bot_top {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ) {T : Table}
    (S : T.Marking)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)))
    (h : S.HasHigherMark) :
    Model.IsHomotopyFixing (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)
      ((modelCat E.ext).comp (fold (AraCoherator.extensionOps χ ι) S) (top hΘ hA χ ι S))
      (relCyl (AraCoherator.extensionOps χ ι) S).datum.top
      (completingHomotopy hΘ hA χ ι Φ hΦ S hdef h) :=
  FillerSet.completingHomotopy_bot_top hΘ hA χ ι Φ hΦ S hdef h

/-- **The filler through the vertical table is a filler** (blueprint `prop:filler-through`).
Let `Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the
dimension property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`,
`ι : 𝒜 → E` a morphism of presented extensions, with morphism of globular extensions `υ`, and `Φ` a
consistent filler set on `E` for `O^υ`. Let `T` be a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking
of `T`, `(β, θ, μ)` the datum of `J_S`, `ξ = ξ_S(φ_X)` the canonical conjugate, and `w` an
`(n+2)`-cell of `D^{U_S}`. Suppose that the following hold.

(i) The filler set `Φ` is defined at the faces of the pair of partial ends `(J_S, E^L_S)`
(the hypothesis `hdef`).

(ii) For every `i ≤ n`, the datum `δ_{J_S}` is compatible relative to `Φ` at each of the cells
`s_i(φ_X)` and `t_i(φ_X)` that lies outside `⟨⟨S⟩⟩`, and at its faces (`hc`).

(iii) If `ξ` does not lie in the partial ends, then `Φ` is defined at the occurrences of `ξ`
relative to `(J_S, E^L_S)` (`hξ`).

(iv) If `S` has a higher mark, then `Φ` is defined at `(X, B_S)` for the enlarged marking `B_S`
(`hB`).

(v) The cell `w` fills the vertical pair of `(X, S)` relative to `Φ` (`hw`).

Then the filler `F_Φ(X, S; w)` of `(X, S)` through `w` is a filler of `(X, S)` relative to `Φ`; in
particular `F_Φ(X, S; w) : ξ ⇒ θ(φ_X)`. The enlarged marking is formed from a proof `h` that `S` has
a higher mark, so the hypothesis `hB` quantifies over such proofs. -/
theorem isFiller_fillerThrough {Θ : GlobularExtension} (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hΦ : IsConsistent hΘ Φ) {T : Table}
    {n : Nat} (X : E.Gen T n) (S : T.Marking)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)))
    (hc : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) →
        IsCompatibleAtFaces hΘ Φ (relCyl (AraCoherator.extensionOps χ ι) S).pairDatum
          (cellFace _ hi ε (E.output X)))
    (hξ : ¬ ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
        (canonicalConj hΘ Φ S (E.output X)) →
      DefinedAtOccurrences hΘ Φ
        ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
        (canonicalConj hΘ Φ S (E.output X)))
    (hB : ∀ h : S.HasHigherMark, (Φ.val X (S.enlargedMarking h)).isSome)
    (w : (tableRep E.ext S.verticalTable).val.Cell (n + 2)) (hw : FillsVerticalPair hΘ hA χ ι Φ X S w) :
    IsFiller hΘ Φ X S (fillerThrough hΘ hA χ ι Φ X S w) :=
  FillerSet.isFiller_fillerThrough hΘ hA χ ι Φ hΦ X S hdef hc hξ hB w hw

end HomotopyHypothesis.VerticalTableFillers
