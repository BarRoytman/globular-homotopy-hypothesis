import HomotopyHypothesis.Globular.Globe
import HomotopyHypothesis.Globular.Table
import HomotopyHypothesis.Globular.Extension
import HomotopyHypothesis.Globular.Cell
import HomotopyHypothesis.Globular.Indiscrete
import HomotopyHypothesis.Globular.PresheafCell
import HomotopyHypothesis.Globular.PresheafCellSub
import HomotopyHypothesis.Globular.GlobeFace
import HomotopyHypothesis.Globular.PairBoundary
import HomotopyHypothesis.Globular.RestrictCell
import HomotopyHypothesis.Globular.TableCocone
import HomotopyHypothesis.Globular.GlobularSumOn
import HomotopyHypothesis.Globular.TwoCell
import HomotopyHypothesis.Globular.TableSet
import HomotopyHypothesis.Globular.ThetaZero
import HomotopyHypothesis.Globular.TableCell
import HomotopyHypothesis.Globular.GlobeCases
import HomotopyHypothesis.Globular.TableLabels
import HomotopyHypothesis.Globular.TableDisks
import HomotopyHypothesis.Globular.TableFamilies
import HomotopyHypothesis.Globular.TableSlots
import HomotopyHypothesis.Globular.TableSlotsEqual
import HomotopyHypothesis.Globular.Comparison
import HomotopyHypothesis.Globular.Completion
import HomotopyHypothesis.Globular.CompletionCells
import HomotopyHypothesis.Globular.Whisker
import HomotopyHypothesis.Globular.ClassCat
import HomotopyHypothesis.Globular.ClassIso
import HomotopyHypothesis.Globular.Rigid
import HomotopyHypothesis.Globular.Correct
import HomotopyHypothesis.Globular.Reindex
import HomotopyHypothesis.Globular.ReindexReflect
import HomotopyHypothesis.Globular.CellTriple
import HomotopyHypothesis.Globular.FillerCast
import HomotopyHypothesis.Globular.ExtColimObjects
import HomotopyHypothesis.Globular.ExtColimCommonStage
import HomotopyHypothesis.Globular.ExtColimCategory
import HomotopyHypothesis.Globular.ExtColimUniversal
import HomotopyHypothesis.Globular.ExtColimNormal
import HomotopyHypothesis.Globular.ExtColimTables
import HomotopyHypothesis.Globular.ExtColimit
import HomotopyHypothesis.Globular.ExtColimChain

/-!
# Globular extensions

This is the front file of the blueprint chapter "Globular extensions" (`ch:globular`). It imports
every file of the chapter and restates the chapter's headline results.

## Principal definitions

The definitions live in the files imported above.

* Globes and tables: the category of globes `Globe.category`; tables `Table` and their diagrams
  `Table.functor`; the labels of a table read at every natural number (`Table.longAt`,
  `Table.shortAt`), the table with given labels `Table.ofLabels`, and the dimension of a table
  `Table.dim`; the morphism of globes `σ^=_{m,a}`, a source face or an identity
  (`Globe.sourceOrId`).
* Globular extensions: globular extensions `GlobularExtension` and their morphisms
  `GlobularFunctor`, forming the category `extCat`; cells, parallel pairs and fillers; extensions
  with fillers `HasFillers` and objects receiving a globe `ReceivesGlobe`; the indiscrete
  extensions `indiscreteExt`, with the morphism into one given by a function on objects
  `toIndiscrete`; objects named by tables `IsTableColimit` and tabular extensions `IsTabular`;
  globular sum structures on an object `GlobularSumOn`, a table together with the legs of a colimit
  cocone under its diagram with that object as vertex; the extension `thetaZero`; globular
  completions `IsCompletion`; equivalences `GlobularEquiv`.
* Cells of presheaves: the cells, parallel pairs and boundary data of a presheaf on a globular
  extension (`Presheaf.Cell`, `Presheaf.PairOf`, `Presheaf.Bdry`); the boundary datum of an element
  at a parallel pair `Presheaf.pairBdry`; the boundary data lying in a sub-presheaf
  `Presheaf.Bdry.MemIn`, read there by `Presheaf.Bdry.corestrict`; the cells and boundary data of a
  presheaf restricted along a morphism of globular extensions, read as those of the presheaf
  (`Presheaf.cellToRestrict`, `Presheaf.cellOfRestrict`, `Presheaf.bdryToRestrict`).
* Two-cells: two-cells `TwoCell`; whiskered two-cells (`TwoCell.whiskerLeft`,
  `TwoCell.whiskerRight`); the two-cell of an equation of morphisms `TwoCell.ofEq`; joined
  morphisms `Joined`; the category of globular extensions up to two-cells `extClassCat`, its
  morphisms `ExtClass`, the class `GlobularFunctor.cls` of a morphism, the quotient functor
  `clsFunctor`, and the chains and cocones of classes (`ChainFrom.cls`, `ChainFrom.CoconeAt.cls`);
  the adjusted unit of an equivalence `TwoCell.adjUnit`; the morphism transported along a natural
  isomorphism that is the identity at the globes `GlobularFunctor.ofNatIso`.
* Re-indexing and fillers: the re-indexing of a globular extension along a function on objects
  `reindexExt`, with its comparison `reindexGlobular`, and the image factorization of a morphism
  (`imageExt`, `imageIncl`, `imageComparison`); cells packaged with their dimension and object
  `CellT`; fillers moved along two-cells, composites and equations (`Filler.backAlong`,
  `Filler.ofComp`, `Filler.cast`).
* Colimits of globular extensions: for a diagram of globular extensions over a directed set, the
  condition that the underlying functors of a cocone form a colimit of the underlying categories
  (`IsUnderlyingColimit`), with its form for a cocone under a chain of globular extensions
  (`ChainFrom.CoconeAt.IsUnderlyingColimit`).
* The globular set of a table: the cells of the vertex of a cocone under a table diagram named by
  the cells of the table `tableCell`; the faces of a cell of a globular set `gsFace`; the main disks
  of a table `Table.disk`, the families over a table `Table.IsFamily` and the morphism of globular
  sets named by a family `Table.familyHom`; the slot of a cell of the globular set of a table
  `Table.cellSlot`.

## Headline results

Six results are restated below with one-line proofs, and the blueprint `\lean` tags point at these
restatements: `thm:theta-zero-completion`, `thm:completion-tabular`,
`thm:completions-equivalent`, `lem:two-cell-unique`, `thm:completion-table-cells` and
`cor:completion-globes-full`.

The results on globular extensions up to two-cells, on rigidity and correction, and on re-indexing
are stated in their own files under top-level names, to which the blueprint `\lean` tags point:
`exists_iso_cls_iff` and `nonempty_globularEquiv_iff` (`prop:iso-up-to-equiv`),
`isCompletion_iff_isInitial` (`prop:completion-initial`), `eq_of_joined_of_comp_eq`
(`lem:rigidity`), `exists_comp_eq_twoCell` and `exists_comp_eq_of_joined` (`lem:correction`), and
`reindex_iso_of_rightInverse` (`lem:reindex-iso`).

The results on colimits of diagrams of globular extensions (`sec:ext-colimits`) are also stated in
their own files under top-level names, to which the blueprint `\lean` tags point. Every diagram `E`
of globular extensions over a directed set has a colimit cocone in the category of globular
extensions (`exists_isColimit_extCat`, `thm:ext-colimit-exists`). A cocone under `E` is a colimit
cocone if and only if its underlying functors form a colimit of the underlying categories
(`isColimit_iff_isUnderlyingColimit`, `thm:ext-colimit-underlying`). Both are in
`Globular/ExtColimit.lean`. Let `E_0 → E_1 → ⋯` be a chain of globular extensions with steps `F_n`.
The chain has a colimit cocone in the category of globular extensions, and a cocone `λ` under it
with vertex `L` is a colimit cocone if and only if the following holds: for every small category
`D` and all functors `μ_n : E_n → D` with `μ_{n+1} ∘ F_n = μ_n` for every `n`, exactly one functor
`u : L → D` has `u ∘ λ_n = μ_n` for every `n`, where `F_n` and `λ_n` stand for their underlying
functors (`exists_chain_colimit_extCat`, `thm:chain-ext-colimit`, in `Globular/ExtColimChain.lean`).
This is the union lemma stated in `rem:union-lemma`, in the chapter "Composites of relative cellular
morphisms". None of the three is restated here, since a restatement in the same namespace would
need a second name. The construction behind them, the colimit category `L_∞` of the underlying
categories with its legs (namespace `ExtColim`, `Globular/ExtColimObjects.lean` to
`Globular/ExtColimit.lean`), is local to `sec:ext-colimits`: later results use only these theorems
(`rem:ext-colim-local`).

The universal property of the globular set `[T]` of a table `T` (parts (a) and (b) of
`lem:table-family-hom`, and `cor:table-hom-family`) and the criterion for two cells of `[T]` to be
equal (`thm:table-cells-equal`) are restated at the end of this file in the namespace
`HomotopyHypothesis.TableCells`, and the blueprint `\lean` tags point at these restatements. Their
working forms carry the same names in the namespace `HomotopyHypothesis.Globular`
(`Globular/TableFamilies.lean` and `Globular/TableSlotsEqual.lean`); for instance
`TableCells.cellSlot_eq_iff` is proved by `Globular.Table.cellSlot_eq_iff`. Part (c) of
`lem:table-family-hom` is tagged by its working form `Globular.Table.isFamily_hom`, and the tag of
`thm:table-cells-equal` also names `Globular.Table.cellSlot_injective`, its "if" direction stated as
the injectivity of the slot.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

/-- **`Θ₀` is a globular completion** (blueprint `thm:theta-zero-completion`). -/
theorem isCompletion_thetaZero : IsCompletion thetaZero := thetaZero_isCompletion

/-- **Every globular completion is tabular** (blueprint `thm:completion-tabular`): if `Θ` is a
globular completion, every object of `Θ` is a globular sum of some table. -/
theorem isTabular_of_isCompletion {Θ : GlobularExtension} (h : IsCompletion Θ) : IsTabular Θ :=
  h.isTabular

/-- **Any two globular completions are equivalent** (blueprint `thm:completions-equivalent`): for
globular completions `Θ` and `Θ'` there is an equivalence of globular extensions from `Θ` to `Θ'`.
-/
theorem nonempty_globularEquiv_of_isCompletion {Θ Θ' : GlobularExtension} (h : IsCompletion Θ)
    (h' : IsCompletion Θ') : Nonempty (GlobularEquiv Θ Θ') :=
  h.nonempty_equiv h'

/-- **Two-cells out of a tabular extension are unique** (blueprint `lem:two-cell-unique`): for a
tabular globular extension `E`, a globular extension `E'` and morphisms `F, G : E → E'`, any two
two-cells `α, β : F ⇒ G` are equal. -/
theorem twoCell_eq_of_isTabular {E E' : GlobularExtension} (hE : IsTabular E)
    {F G : GlobularFunctor E E'} (α β : TwoCell F G) : α = β :=
  TwoCell.eq_of_isTabular hE α β

open CategoryTheory in
/-- **The cells of a globular sum in a completion** (blueprint `thm:completion-table-cells`): for a
globular completion `Θ`, a table `T`, a colimit cocone `c` under the diagram `ι ∘ Δ_T` of `T` in
`Θ` with vertex `Z`, and every `n`, the map `[T]_n → Cell^n_Θ(Z)`, `[X, y] ↦ c_X ∘ ι(y)`
(`tableCell c`), is a bijection. It is stated as injective and surjective. -/
theorem tableCell_bijective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    {T : Table} {c : Cocone (Functor.comp Θ.incl T.functor)} (hc : IsColimit c) (n : Nat) :
    Function.Injective (tableCell c (n := n)) ∧ Function.Surjective (tableCell c (n := n)) :=
  ⟨tableCell_injective_of_isCompletion hΘ hc, tableCell_surjective_of_isCompletion hΘ hc⟩

/-- **In a globular completion the functor from the globes is fully faithful** (blueprint
`cor:completion-globes-full`): for a globular completion `Θ` and all `k, n`, the map `y ↦ ι(y)` from
the morphisms `D_k → D_n` of the category of globes to the morphisms `ι(D_k) → ι(D_n)` of `Θ` is a
bijection. It is stated as injective and surjective. -/
theorem incl_map_bijective_of_isCompletion {Θ : GlobularExtension} (hΘ : IsCompletion Θ)
    (k n : Nat) :
    Function.Injective (fun y : Globe.Hom k n => Θ.incl.map y) ∧
      Function.Surjective (fun y : Globe.Hom k n => Θ.incl.map y) :=
  ⟨incl_map_injective_of_isCompletion hΘ, incl_map_surjective_of_isCompletion hΘ⟩

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.TableCells

open CategoryTheory
open HomotopyHypothesis.Globular

/-- **When two cells of a table are equal** (blueprint `thm:table-cells-equal`). Let `T` be a
table, `n` a natural number, and `x` and `x'` two `n`-cells of `[T]`. Then `x = x'` if and only
if `slot(x) = slot(x')`. -/
theorem cellSlot_eq_iff (T : Table) {n : Nat} (x x' : T.Cells n) :
    x = x' ↔ T.cellSlot x = T.cellSlot x' :=
  T.cellSlot_eq_iff x x'

/-- **Morphisms out of the globular set of a table are determined by the main disks** (blueprint
`lem:table-family-hom` (b)). Let `T` be a table of width `k`, `W` a globular set, and
`φ, ψ : [T] → W` morphisms of globular sets with `φ(m_i) = ψ(m_i)` for every position `i ≤ k`.
Then `φ = ψ`. The expression `φ.app _ (T.disk i)` is `φ(m_i)`, the component of `φ` in
dimension `a_i` applied to `m_i`. -/
theorem hom_ext_disk (T : Table) {W : Presheaf Globe.category} (φ ψ : PresheafHom T.cellSet W)
    (h : ∀ i : Fin (T.width + 1), φ.app _ (T.disk i) = ψ.app _ (T.disk i)) : φ = ψ :=
  T.hom_ext_disk φ ψ h

/-- **Every morphism out of the globular set of a table is named by a family** (blueprint
`cor:table-hom-family`). Let `T` be a table of width `k`, `W` a globular set and
`φ : [T] → W` a morphism of globular sets. Then `φ = ⌈x⌉` for the family
`x = (φ(m_0), …, φ(m_k))` over `T` in `W`. The argument `T.isFamily_hom φ` is the proof that this
tuple is a family, part (c) of `lem:table-family-hom`. -/
theorem eq_familyHom (T : Table) {W : Presheaf Globe.category} (φ : PresheafHom T.cellSet W) :
    φ = T.familyHom W (fun i => φ.app _ (T.disk i)) (T.isFamily_hom φ) :=
  T.eq_familyHom φ

/-- **The morphism of globular sets named by a family sends the main disks to the family**
(blueprint `lem:table-family-hom` (a)). Let `T` be a table of width `k`, `W` a globular set and
`x` a family over `T` in `W`. Then `⌈x⌉(m_i) = x_i` for every position `i ≤ k`. The argument `hx`
is the proof that `x` satisfies the gluing equations. -/
theorem familyHom_disk (T : Table) (W : Presheaf Globe.category)
    (x : (i : Fin (T.width + 1)) → W.obj (T.label (Sum.inl i))) (hx : T.IsFamily W x)
    (i : Fin (T.width + 1)) : (T.familyHom W x hx).app _ (T.disk i) = x i :=
  T.familyHom_disk W x hx i

end HomotopyHypothesis.TableCells
