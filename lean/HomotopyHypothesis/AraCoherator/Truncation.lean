import HomotopyHypothesis.Tables.TruncationLow
import HomotopyHypothesis.AraCoherator.Admissible
import HomotopyHypothesis.PresentedComplexes.RepCellImage
import HomotopyHypothesis.PresentedComplexes.Injective
import HomotopyHypothesis.PresentedComplexes.Membership
import HomotopyHypothesis.PresentedComplexes.Preimage
import HomotopyHypothesis.Models.SubmodelMaps

/-!
# Truncation in representables

Let `E` be a globular extension, `U` a table, `q` a natural number, `U_{≤q}` the source truncation
of `U` at `q` and `ϱ_q : [U_{≤q}] → [U]` its truncation map. This file formalizes the first two
subsections of the blueprint section "Truncation in representables"
(`sec:aracoherators-truncation`). It defines the truncation morphism `ϱ̂_q : D^{U_{≤q}}_E → D^U_E`,
the morphism of models named by the generating cells of the truncation family of `U` at `q`
(`def:truncation-morphism`), and computes its values on generating cells and on main disks
(`lem:truncation-morphism-cells`). It proves that `ϱ̂_q` sends the attached cells of
the representable complex of `U_{≤q}` to attached cells of the representable complex of `U`,
injectively when `E` is cellular (`lem:truncation-attached`).

The main theorem is `thm:truncation-models`. Let `Θ` be a globular completion and `E` a presented
extension over `Θ`. Then `ϱ̂_q` is injective on `k`-cells for every `k ≥ 0`; for every set `H` of
generators with the dimension property and every `k < q`, each `k`-cell of `D^U_E` over `H` is the
image of a `k`-cell of `D^{U_{≤q}}_E` over `H`; and two `k`-cells with parallel images are parallel.
Finally, `ϱ̂_q` sends cells over an arbitrary set of generators to cells over that set
(`lem:truncation-over`). The last subsection of the blueprint section, on truncated cells over the
formal coherences, is formalized in `AraCoherator/TruncatedPairs.lean`.

The proofs follow the blueprint. Two encodings shape the statements. A cell of all dimensions of a
presheaf `Y` is a dependent pair `⟨n, y⟩` of a natural number `n` and an `n`-cell `y` of `Y`
(`def:presheaf-cell`). The results on complexes that the proofs apply (`thm:subterms-injective`)
concern a morphism of models `p : Z → σ^*Z'` along a morphism `σ` of presented extensions, and read
`p(z)` back as a cell of `Z'`; here `σ` is the identity of `E`, so that reading back is the identity
map, but it remains visible in the statements of the lemmas on attached cells. Part (b) of
`thm:truncation-models` states existence only; uniqueness follows from part (a)
(`rem:truncation-models-unique`). Its proof uses the sub-presheaf `[U]_{<q}` of the cells of `[U]` of
dimension less than `q` (`Table.cellsBelow`, in `Tables/Truncation.lean`, `def:table-cells-below`).

The declarations used in later files are `Model.truncRep`, `Model.truncRep_tableDisk`,
`PresentedExt.truncRep_injective`, `PresentedExt.exists_truncRep_preimage`,
`PresentedExt.parallel_of_truncRep` and `PresentedExt.isOver_truncRep`. The lemmas on attached cells
serve the proofs of this file.

## Background

The source truncation `U_{≤q}` (`Table.truncate`, in `Tables/Truncation.lean`, `def:table-truncate`)
of a table `U` with long labels `a_0, …, a_k` is the table of width `h` on the kept positions
`p_0 < ⋯ < p_h` of `U` at `q` (`def:table-kept-positions`), with long labels `min(a_{p_e}, q)`. The
truncation family of `U` at `q` (`Table.truncCell`, in `Tables/TruncationMap.lean`,
`def:table-trunc-family`) is the family `(x_0, …, x_h)` over `U_{≤q}` in `[U]` with `x_e = m_{p_e}`
if `a_{p_e} ≤ q` and `x_e = s_q(m_{p_e})` if `a_{p_e} > q`, where `m_i` is the main disk of `[U]` at
`i` and `s_q(m_i)` its source in dimension `q`. The truncation map `ϱ_q` (`Table.truncMap`) is the
morphism of globular sets named by this family; it is injective in every dimension and onto in every
dimension below `q` (`thm:table-trunc-map`).

The representable `D^T_E` of a table `T` over `E` (`tableRep`, in
`PresentedComplexes/Representables.lean`, `def:table-representable`) is the representable model on
the vertex `|T|_E` of the chosen cocone `c^E_T`; its `n`-cells are the `n`-cells of `E` at `|T|_E`,
the set `(tableRep E T).val.Cell n`. The generating cell of a cell `e` of `[T]` is `(c^E_T)_♯(e)`
(`tableGen`), and the main disk of `D^T_E` at a position `i` is the leg of `c^E_T` at the long
vertex `L_i` (`tableDisk`). The representable complex of `T` (`tableRepComplex`, in
`PresentedComplexes/Complexes.lean`, `def:representable-complex`) is `D^T_E` with a presentation
`Q_T` from the empty model, chosen once. Its indices (`pres.Idx`) correspond to the cells of `[T]`
of all dimensions through a bijection `π_T` (`tableRepCell`), and the attached cell
`cell_{Q_T}(a) = (n, z_a)` (`pres.cellOf a`) of an index `a` with `π_T(a) = (n, e)` is
`(n, (c^E_T)_♯(e))` (`lem:representable-complex-cells`).

A globular completion (`IsCompletion`, in `Globular/Completion.lean`, `def:completion`) is a
bi-initial globular extension, and a globular extension is cellular (`IsCellular`, in
`Cellular/Tower.lean`, `def:cellular`) if it is cellular over some globular extension. A presented
extension `E` over `Θ` (`PresentedExt Θ`, in `PresentedComplexes/Presented.lean`,
`def:presented-extension`) is a globular extension `E.ext` with a base `Θ → E.ext` and sets
`Gen_{T,n}` (`E.Gen T n`) of generators of arity table `T` and dimension `n`, whose outputs present
the base. A set `H` of generators is a family of predicates `H T n` on the sets `Gen_{T,n}`
(`rem:subterm-encoding`). A cell `x` of a model of `E.ext` is over `H` (`PresentedExt.IsOver`, in
`PresentedComplexes/Subterms.lean`, `def:subterm`) if `X ∈ H` for every generated cell `X[f]` that
is a subterm of `x`. The set `H` has the dimension property (`PresentedExt.HasDimensionProperty`, in
`AraCoherator/Admissible.lean`, `def:generator-dimension-property`) if `dim T ≤ n + 1` for every
generator `X ∈ H` of arity table `T` and dimension `n`.

For a morphism of globular extensions `σ` and a presheaf `Y` on its target,
`Presheaf.cellOfRestrict σ Y` (in `Globular/RestrictCell.lean`, `def:cell-to-restrict`) reads an
`n`-cell of the restriction `σ^*Y` as an `n`-cell of `Y`. For the identity `GlobularFunctor.id E` of
`E`, the restriction is `Y` itself by definition and reading back is the identity map
(`Globular.cellOfRestrict_id`, in `PresentedComplexes/PresentedHom.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Model

/-- **The truncation morphism** (blueprint `def:truncation-morphism`). Let `E` be a globular
extension, `U` a table and `q` a natural number, let `h` be the width of `U_{≤q}`, let
`(x_0, …, x_h)` be the truncation family of `U` at `q`, and write `c = c^E_U`. The truncation
morphism is the morphism of models
`ϱ̂_q = ⟨c_♯(x_0), …, c_♯(x_h)⟩ : D^{U_{≤q}}_E → D^U_E`
named, through the chosen cocone of `U_{≤q}`, by the generating cells of the terms of the
truncation family (`def:family-morphism`). The tuple of generating cells is a family by
`lem:table-family-natural` (a) (`Table.isFamily_map`). -/
noncomputable def truncRep (E : GlobularExtension) (U : Table) (q : Nat) :
    (modelCat E).Hom (tableRep E (U.truncate q)) (tableRep E U) :=
  familyMap (chosenCocone_isColimit E (U.truncate q)) (tableRep E U)
    (fun e => (tableGen E U).app _ (U.truncCell q e))
    ((U.truncate q).isFamily_map (tableGen E U) (U.isFamily_truncCell q))

/-- **Values of the truncation morphism**, part (a) (blueprint `lem:truncation-morphism-cells`).
Let `E` be a globular extension, `U` a table and `q` a natural number. For every `n ≥ 0` and every
`n`-cell `e` of `[U_{≤q}]`,
`ϱ̂_q((c^E_{U_{≤q}})_♯(e)) = (c^E_U)_♯(ϱ_q(e))`:
the truncation morphism sends the generating cell of `e` to the generating cell of `ϱ_q(e)`. -/
theorem truncRep_tableGen (E : GlobularExtension) (U : Table) (q : Nat) {n : Nat}
    (e : (U.truncate q).Cells n) :
    (truncRep E U q).app _ ((tableGen E (U.truncate q)).app n e)
      = (tableGen E U).app n ((U.truncMap q).app n e) :=
  Eq.trans (familyMap_tableCell _ _ _ _ e)
    (PresheafHom.congr_app ((U.truncate q).comp_familyHom (tableGen E U) (U.truncCell q)
      (U.isFamily_truncCell q)).symm n e)

/-- **Values of the truncation morphism**, part (b) (blueprint `lem:truncation-morphism-cells`).
Let `E` be a globular extension, `U` a table, `q` a natural number, `h` the width of `U_{≤q}` and
`(x_0, …, x_h)` the truncation family of `U` at `q`. For every `e ≤ h`, the truncation morphism
`ϱ̂_q` sends the main disk of `D^{U_{≤q}}_E` at `e` to the generating cell `(c^E_U)_♯(x_e)`. An
element `e` of `Fin (h + 1)` is a natural number `e ≤ h`. -/
theorem truncRep_tableDisk (E : GlobularExtension) (U : Table) (q : Nat)
    (e : Fin ((U.truncate q).width + 1)) :
    (truncRep E U q).app _ (tableDisk E (U.truncate q) e) = (tableGen E U).app _ (U.truncCell q e) :=
  familyMap_leg _ _ _ _ e

end Model

namespace Globular

variable {Θ : GlobularExtension}

/-! ### Attached cells and truncation -/

/-- **The truncation morphism on attached cells**, part (a) (blueprint `lem:truncation-attached`).
Let `E` be a cellular globular extension and `U` a table. Let `(n, e)` and `(n', e')` be cells of
`[U]` of all dimensions such that `(n, (c^E_U)_♯(e)) = (n', (c^E_U)_♯(e'))` as cells of `D^U_E` of
all dimensions. Then `(n, e) = (n', e')`. -/
theorem tableGen_sigma_injective {E : GlobularExtension} (hE : IsCellular E) (U : Table) {n n' : Nat}
    (e : U.Cells n) (e' : U.Cells n')
    (h : (⟨n, (tableGen E U).app n e⟩ : Σ k : Nat, (tableRep E U).val.Cell k)
      = ⟨n', (tableGen E U).app n' e'⟩) :
    (⟨n, e⟩ : Σ k : Nat, U.Cells k) = ⟨n', e'⟩ := by
  -- The two sides are the attached cells at the indices `π_U^{-1}(n, e)` and `π_U^{-1}(n', e')`
  -- (`cor:representable-complex-index` (3)), so these indices are equal
  -- (`lem:complex-attached-cells`); applying `π_U` gives the claim
  -- (`cor:representable-complex-index` (1)).
  have h1 : (tableRepComplex E U).pres.cellOf (tableRepIdx E U ⟨n, e⟩)
      = (tableRepComplex E U).pres.cellOf (tableRepIdx E U ⟨n', e'⟩) :=
    Eq.trans (cellOf_tableRepIdx U e) (Eq.trans h (cellOf_tableRepIdx U e').symm)
  have h2 := RelComplex.cellOf_injective hE _ h1
  exact Eq.trans (tableRepCell_idx U ⟨n, e⟩).symm
    (Eq.trans (congrArg (tableRepCell E U) h2) (tableRepCell_idx U ⟨n', e'⟩))

/-- Part (a) of `lem:truncation-morphism-cells` for cells of all dimensions, in the form used by the
lemmas on attached cells. For every cell `(n, e)` of `[U_{≤q}]` of all dimensions, the image under
`ϱ̂_q` of the generating cell of `e`, read back along the identity of `E`, is
`(n, (c^E_U)_♯(ϱ_q(e)))`. The equation is stated between functions on the cells of `[U_{≤q}]` of
all dimensions. -/
theorem truncRep_sigma_eq (E : GlobularExtension) (U : Table) (q : Nat) :
    (fun x : Σ k : Nat, (U.truncate q).Cells k =>
      (⟨x.1, Presheaf.cellOfRestrict (GlobularFunctor.id E) (tableRep E U).val
        ((truncRep E U q).app _ ((tableGen E (U.truncate q)).app x.1 x.2))⟩ :
          Σ k : Nat, (tableRep E U).val.Cell k))
      = fun x => ⟨x.1, (tableGen E U).app x.1 ((U.truncMap q).app x.1 x.2)⟩ :=
  funext (fun x => congrArg (fun t => (⟨x.1, t⟩ : Σ k : Nat, (tableRep E U).val.Cell k))
    (Eq.trans (Globular.cellOfRestrict_id E _ _) (truncRep_tableGen E U q x.2)))

/-- **The truncation morphism on attached cells**, part (b) (blueprint `lem:truncation-attached`).
Let `E` be a globular extension, `U` a table and `q` a natural number, and give `D^{U_{≤q}}_E` and
`D^U_E` their representable complexes, with presentations `Q_{U_{≤q}}` and `Q_U` and attached cells
`z_a` and `z'_{a'}`. For every index `a` of `Q_{U_{≤q}}` there is an index `a'` of `Q_U` with
`z'_{a'} = ϱ̂_q(z_a)`. This is the hypothesis of `thm:subterms-injective` on the morphism
`p = ϱ̂_q`, for the identity of `E`; as there, `ϱ̂_q(z_a)` is read back along the identity of
`E`. -/
theorem truncRep_attached (E : GlobularExtension) (U : Table) (q : Nat)
    (a : (tableRepComplex E (U.truncate q)).pres.Idx) :
    ∃ a' : (tableRepComplex E U).pres.Idx, (tableRepComplex E U).pres.cellOf a'
      = ⟨((tableRepComplex E (U.truncate q)).pres.cellOf a).1,
          Presheaf.cellOfRestrict (GlobularFunctor.id E) (tableRepComplex E U).model.val
            ((truncRep E U q).app _ ((tableRepComplex E (U.truncate q)).pres.cellOf a).2)⟩ := by
  -- With `π_{U_{≤q}}(a) = (n, e)`, the cell `z_a` is the generating cell of `e`
  -- (`lem:representable-complex-cells`), its image is the generating cell of `ϱ_q(e)`, and that is
  -- the attached cell at `π_U^{-1}(n, ϱ_q(e))` (`cor:representable-complex-index` (3)).
  rw [((tableRepCell_spec E (U.truncate q)).2.2 a).1]
  refine ⟨tableRepIdx E U ⟨_, (U.truncMap q).app _ (tableRepCell E (U.truncate q) a).2⟩, ?_⟩
  exact Eq.trans (cellOf_tableRepIdx U ((U.truncMap q).app _ (tableRepCell E (U.truncate q) a).2))
    (congrFun (truncRep_sigma_eq E U q) (tableRepCell E (U.truncate q) a)).symm

/-- **The truncation morphism on attached cells**, part (c) (blueprint `lem:truncation-attached`).
Let `E` be a cellular globular extension, `U` a table and `q` a natural number, and give
`D^{U_{≤q}}_E` and `D^U_E` their representable complexes. For all indices `a`, `b` of the
representable complex of `U_{≤q}` with `ϱ̂_q(z_a) = ϱ̂_q(z_b)` as cells of `D^U_E` of all
dimensions, `a = b`. The images are read back along the identity of `E`, as in
`truncRep_attached`; the statement is the injectivity hypothesis of `thm:subterms-injective` (b). -/
theorem truncRep_attached_injective {E : GlobularExtension} (hE : IsCellular E) (U : Table) (q : Nat)
    (a b : (tableRepComplex E (U.truncate q)).pres.Idx)
    (h : (⟨((tableRepComplex E (U.truncate q)).pres.cellOf a).1,
          Presheaf.cellOfRestrict (GlobularFunctor.id E) (tableRepComplex E U).model.val
            ((truncRep E U q).app _ ((tableRepComplex E (U.truncate q)).pres.cellOf a).2)⟩ :
          Σ k : Nat, (tableRepComplex E U).model.val.Cell k)
      = ⟨((tableRepComplex E (U.truncate q)).pres.cellOf b).1,
          Presheaf.cellOfRestrict (GlobularFunctor.id E) (tableRepComplex E U).model.val
            ((truncRep E U q).app _ ((tableRepComplex E (U.truncate q)).pres.cellOf b).2)⟩) :
    a = b := by
  -- With `π_{U_{≤q}}(a) = (n, e)` and `π_{U_{≤q}}(b) = (n', e')`, the hypothesis says that the
  -- generating cells of `ϱ_q(e)` and `ϱ_q(e')` are equal as cells of all dimensions; part (a)
  -- gives `n = n'` and `ϱ_q(e) = ϱ_q(e')`.
  rw [((tableRepCell_spec E (U.truncate q)).2.2 a).1, ((tableRepCell_spec E (U.truncate q)).2.2 b).1] at h
  have h1 := Eq.trans (congrFun (truncRep_sigma_eq E U q) (tableRepCell E (U.truncate q) a)).symm
    (Eq.trans h (congrFun (truncRep_sigma_eq E U q) (tableRepCell E (U.truncate q) b)))
  have h2 := tableGen_sigma_injective hE U _ _ h1
  -- The map `π_{U_{≤q}}` is injective (`lem:representable-complex-cells`) and `ϱ_q` is injective in
  -- every dimension (`thm:table-trunc-map` (a)), so `π_{U_{≤q}}(a) = π_{U_{≤q}}(b)` and `a = b`.
  refine (tableRepCell_spec E (U.truncate q)).1 ?_
  revert h2
  generalize tableRepCell E (U.truncate q) a = x
  generalize tableRepCell E (U.truncate q) b = y
  intro h2
  cases x with
  | mk n e =>
    cases y with
    | mk n' e' =>
      have h3 := Sigma.mk.inj h2
      cases h3 with
      | intro hn he =>
        subst hn
        exact congrArg (Sigma.mk n) (U.truncMap_injective q n (eq_of_heq he))

/-! ### Truncation in representables (thm:truncation-models) -/

/-- **Truncation in representables**, part (a) (blueprint `thm:truncation-models`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `U` a table and `q` a natural number, and
let `ϱ̂_q : D^{U_{≤q}}_E → D^U_E` be the truncation morphism of `E`. For every `k ≥ 0`, the map
`ĉ ↦ ϱ̂_q(ĉ)` from the `k`-cells of `D^{U_{≤q}}_E` to the `k`-cells of `D^U_E` is injective. -/
theorem PresentedExt.truncRep_injective (hΘ : IsCompletion Θ) (E : PresentedExt Θ) (U : Table)
    (q k : Nat) :
    Function.Injective (fun c : (tableRep E.ext (U.truncate q)).val.Cell k =>
      (truncRep E.ext U q).app _ c) := by
  -- `thm:subterms-injective` (b) for the identity of `E` and `p = ϱ̂_q`: `E` is cellular
  -- (`lem:presented-cellular` (3)), and the hypotheses on attached cells are
  -- `lem:truncation-attached` (b) and (c).
  have hI := (PresentedExt.Hom.id E).injective_of_attached hΘ (tableRepComplex E.ext (U.truncate q))
    (tableRepComplex E.ext U) (truncRep E.ext U q) (truncRep_attached E.ext U q)
    (truncRep_attached_injective (E.isCellular hΘ) U q) k
  intro c c' hcc
  exact hI (congrArg (Presheaf.cellOfRestrict (GlobularFunctor.id E.ext) (tableRep E.ext U).val) hcc)

/-- **Truncation in representables**, part (b) (blueprint `thm:truncation-models`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `H` a set of generators of `E` with the
dimension property, `U` a table, `k < q` natural numbers, and `c` a `k`-cell of `D^U_E` over `H`.
Then there is a `k`-cell `ĉ` of `D^{U_{≤q}}_E` over `H` with `ϱ̂_q(ĉ) = c`, for the truncation
morphism `ϱ̂_q` of `E`. The cell `ĉ` is unique by part (a) (`rem:truncation-models-unique`). -/
theorem PresentedExt.exists_truncRep_preimage (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {H : (T : Table) → (n : Nat) → E.Gen T n → Prop} (hH : E.HasDimensionProperty H) (U : Table)
    {q k : Nat} (hk : k < q) (c : (tableRep E.ext U).val.Cell k) (hc : E.IsOver H ⟨k, c⟩) :
    ∃ ĉ : (tableRep E.ext (U.truncate q)).val.Cell k,
      (truncRep E.ext U q).app _ ĉ = c ∧ E.IsOver H ⟨k, ĉ⟩ := by
  -- Step 1: `c` lies in the submodel `⟨⟨[U]_{<q}⟩⟩` (`lem:membership-sufficient` (2)). An attached
  -- subterm `a` of `c` has dimension at most `k` (`lem:subterms-low-dimension`, which uses the
  -- dimension property of `H`); that is the dimension of `π_U(a)`
  -- (`lem:representable-complex-cells`), so `π_U(a)` lies in `[U]_{<q}` since `k < q`.
  have hmem : (tableSubmodel E.ext U (U.cellsBelow q)).mem _ c := by
    refine E.mem_submodelOn_of_attachedSubterms hΘ (tableRepComplex E.ext U)
      (tableSubmodelIdx E.ext U (U.cellsBelow q)) ⟨k, c⟩ (fun a ha => ?_)
    have hdim := E.dim_le_of_isSubterm hH hc ha
    have hspec := ((tableRepCell_spec E.ext U).2.2 a).1
    have hfst : ((tableRepComplex E.ext U).pres.cellOf a).1 = (tableRepCell E.ext U a).1 :=
      congrArg (fun t => t.1) hspec
    show Nat.lt (tableRepCell E.ext U a).1 q
    rw [← hfst]
    exact Nat.lt_of_le_of_lt hdim hk
  -- Step 2: the image of `ϱ̂_q` is a submodel (part (a) and `lem:submodel-image`) containing the
  -- generating cell of every cell of `[U]_{<q}` (`thm:table-trunc-map` (b) and
  -- `lem:truncation-morphism-cells` (a)), so it contains `⟨⟨[U]_{<q}⟩⟩`
  -- (`lem:table-generated-submodel` (b)).
  have hle : (tableSubmodel E.ext U (U.cellsBelow q)).Le (SubPresheaf.range (truncRep E.ext U q)) :=
    tableSubmodel_le E.ext U (U.cellsBelow q)
      (isClosedUnderAmalgamation_range (truncRep E.ext U q) (fun m => E.truncRep_injective hΘ U q m))
      (fun n e he => Exists.elim (U.truncMap_surjective_of_lt q he e)
        (fun e₀ he₀ => ⟨(tableGen E.ext (U.truncate q)).app n e₀,
          Eq.trans (truncRep_tableGen E.ext U q e₀) (congrArg ((tableGen E.ext U).app n) he₀)⟩))
  refine Exists.elim (hle _ c hmem) (fun ĉ hĉ => ⟨ĉ, hĉ, ?_⟩)
  -- Step 3: `ĉ` is over `H`, by `thm:subterms-injective` (a) for the identity of `E`, whose map of
  -- generators is the identity; reading back along the identity is the identity map.
  have hc' : E.IsOver H (⟨k, Presheaf.cellOfRestrict (GlobularFunctor.id E.ext) (tableRep E.ext U).val
      ((truncRep E.ext U q).app _ ĉ)⟩ : Σ k : Nat, (tableRep E.ext U).val.Cell k) :=
    Eq.subst (motive := fun t => E.IsOver H (⟨k, t⟩ : Σ k : Nat, (tableRep E.ext U).val.Cell k))
      (Eq.trans hĉ.symm (Globular.cellOfRestrict_id E.ext _ _).symm) hc
  exact ((PresentedExt.Hom.id E).isOver_map_iff hΘ (tableRepComplex E.ext (U.truncate q))
    (tableRepComplex E.ext U) (truncRep E.ext U q) (truncRep_attached E.ext U q) H ⟨k, ĉ⟩).1 hc'

/-- **Truncation keeps cells over a set of generators** (blueprint `lem:truncation-over`). Let `Θ`
be a globular completion, `E` a presented extension over `Θ`, `H` a set of generators of `E`, `U` a
table, `q` a natural number, `k ≥ 0` and `ĉ` a `k`-cell of `D^{U_{≤q}}_E` over `H`. Then the
`k`-cell `ϱ̂_q(ĉ)` of `D^U_E` is over `H`, for the truncation morphism `ϱ̂_q` of `E`. -/
theorem PresentedExt.isOver_truncRep (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    (H : (T : Table) → (n : Nat) → E.Gen T n → Prop) (U : Table) (q : Nat) {k : Nat}
    (ĉ : (tableRep E.ext (U.truncate q)).val.Cell k) (hĉ : E.IsOver H ⟨k, ĉ⟩) :
    E.IsOver H ⟨k, (truncRep E.ext U q).app _ ĉ⟩ := by
  -- `thm:subterms-injective` (a) for the identity of `E` and `p = ϱ̂_q`, whose hypothesis is
  -- `lem:truncation-attached` (b); then reading back along the identity is the identity map.
  have h := ((PresentedExt.Hom.id E).isOver_map_iff hΘ (tableRepComplex E.ext (U.truncate q))
    (tableRepComplex E.ext U) (truncRep E.ext U q) (truncRep_attached E.ext U q) H ⟨k, ĉ⟩).2 hĉ
  exact Eq.subst (motive := fun t => E.IsOver H (⟨k, t⟩ : Σ k : Nat, (tableRep E.ext U).val.Cell k))
    (Globular.cellOfRestrict_id E.ext _ _) h

/-- **Truncation in representables**, part (c) (blueprint `thm:truncation-models`). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `U` a table, `q` a natural number,
`k ≥ 0`, and `ĉ`, `ĉ'` two `k`-cells of `D^{U_{≤q}}_E` such that `ϱ̂_q(ĉ)` and `ϱ̂_q(ĉ')` are
parallel, for the truncation morphism `ϱ̂_q` of `E`. Then `ĉ` and `ĉ'` are parallel. Here
`Parallel E.ext k` is parallelism of `k`-cells of `E.ext` at one object (`def:parallel-pair`),
which always holds for `k = 0` and means equal sources and equal targets for `k = n + 1`. -/
theorem PresentedExt.parallel_of_truncRep (hΘ : IsCompletion Θ) (E : PresentedExt Θ) (U : Table)
    (q : Nat) {k : Nat} (ĉ ĉ' : (tableRep E.ext (U.truncate q)).val.Cell k)
    (h : Parallel E.ext k ((truncRep E.ext U q).app _ ĉ) ((truncRep E.ext U q).app _ ĉ')) :
    Parallel E.ext k ĉ ĉ' := by
  -- Case split on `k`. Two `0`-cells are always parallel. For `k = n + 1`, the morphism `ϱ̂_q`
  -- commutes with sources and targets (`lem:presheaf-map-src-tgt`) and is injective on `n`-cells
  -- by part (a).
  cases k with
  | zero => exact True.intro
  | succ k =>
    have hinj := E.truncRep_injective hΘ U q k
    have hs : (tableRep E.ext (U.truncate q)).val.src ĉ = (tableRep E.ext (U.truncate q)).val.src ĉ' := by
      refine hinj ?_
      show (truncRep E.ext U q).app _ ((tableRep E.ext (U.truncate q)).val.src ĉ)
        = (truncRep E.ext U q).app _ ((tableRep E.ext (U.truncate q)).val.src ĉ')
      exact Eq.trans (Presheaf.map_src (truncRep E.ext U q) ĉ)
        (Eq.trans h.left (Presheaf.map_src (truncRep E.ext U q) ĉ').symm)
    have ht : (tableRep E.ext (U.truncate q)).val.tgt ĉ = (tableRep E.ext (U.truncate q)).val.tgt ĉ' := by
      refine hinj ?_
      show (truncRep E.ext U q).app _ ((tableRep E.ext (U.truncate q)).val.tgt ĉ)
        = (truncRep E.ext U q).app _ ((tableRep E.ext (U.truncate q)).val.tgt ĉ')
      exact Eq.trans (Presheaf.map_tgt (truncRep E.ext U q) ĉ)
        (Eq.trans h.right (Presheaf.map_tgt (truncRep E.ext U q) ĉ').symm)
    exact ⟨hs, ht⟩

/-- The truncation morphism keeps parallel pairs. Let `E` be a globular extension, `U` a table, `q`
a natural number, `k ≥ 0`, and `ĉ`, `ĉ'` parallel `k`-cells of `D^{U_{≤q}}_E`. Then `ϱ̂_q(ĉ)` and
`ϱ̂_q(ĉ')` are parallel. This is `lem:presheaf-map-parallel` for the morphism of models `ϱ̂_q`; the
proof is by cases on `k`. It has no blueprint node of its own. -/
theorem parallel_truncRep (E : GlobularExtension) (U : Table) (q : Nat) :
    ∀ {k : Nat} {ĉ ĉ' : (tableRep E (U.truncate q)).val.Cell k}, Parallel E k ĉ ĉ' →
      Parallel E k ((truncRep E U q).app _ ĉ) ((truncRep E U q).app _ ĉ')
  | 0, _, _, _ => True.intro
  | _ + 1, ĉ, ĉ', h =>
    ⟨Eq.trans (Presheaf.map_src (truncRep E U q) ĉ).symm
        (Eq.trans (congrArg ((truncRep E U q).app _) h.left) (Presheaf.map_src (truncRep E U q) ĉ')),
      Eq.trans (Presheaf.map_tgt (truncRep E U q) ĉ).symm
        (Eq.trans (congrArg ((truncRep E U q).app _) h.right) (Presheaf.map_tgt (truncRep E U q) ĉ'))⟩

end Globular

end HomotopyHypothesis
