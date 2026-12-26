import HomotopyHypothesis.RelativeCylinder.PersistenceRepresentable

/-!
# Canonical cells and fillers along a morphism of presented extensions

Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O`
and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a filler set on `E` for
`O`, and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`. For a marking `S` of a
table `T`, let `δ_{J^E_S}` and `δ_{J^{E'}_S}` be the data of the chosen relative cylinders `J^E_S`
and `J^{E'}_S`, read as cylinder data for the pairs `(D^T_E, indices(S))` and
`(D^T_{E'}, indices(S))`, and let `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S` be the comparison of relative
cylinders. This file proves the two lemmas of the second part of the section "Values, cylinders and
fillers along a morphism of presented extensions" (`sec:relcylinders-persistence`).

The first is `lem:persist-canonical`. Its part (a), `canonicalCell_compare`, says that `ζ̄^σ_S`
sends the canonical cell `μ^S_ψ` relative to `Φ`, when it is defined, to the canonical cell at
`σ(ψ)` relative to `Φ'`. Its part (b), `canonicalConj_compare`, says that `ζ̄^σ_S` sends the
canonical conjugate `ξ_S(ψ)` to `ξ_S(σ(ψ))` when `δ_{J^E_S}` is compatible at every proper face of
`ψ` and its faces. Its part (c), `isCompatibleAtFaces_compare`, says that compatibility of
`δ_{J^E_S}` at `ψ` and its faces gives compatibility of `δ_{J^{E'}_S}` at `σ(ψ)` and its faces. The
second is `lem:persist-fillers`: `ζ̄^σ_S` sends a filler of `(X, S)` relative to `Φ` to a filler of
`(γ(X), S)` relative to `Φ'` (`IsFiller.compare`), and the reading `σ_!Φ` of a consistent filler set
is consistent (`isConsistent_read`).

The proofs rest on two constructions of the blueprint proof of `lem:persist-canonical`: the matching
of the representable pairs along `ζ^σ_T` of its Step 1 (`tableSubmodelMatching`), and the equation
`ζ̄^σ_S_* δ_{J^E_S} = (ζ^σ_T)^* δ_{J^{E'}_S}` of its Step 2 (`pairDatum_map_relCylCompare`), which
says that the image of `δ_{J^E_S}` under the comparison is the restriction of `δ_{J^{E'}_S}` along
that matching. The blueprint proof records three points of the formal proof.

First, the attached-cell condition of the matching is proved through the presentation `σ_!Q_T` of
`D^T_{E'}` as a free model on `D^T_E` (`thm:free-complex` (a) and the computation in the proof of
`lem:enlarge-representable` (a)), not from `thm:representable-comparison-free` (a) directly.

Second, part (c) of `lem:persist-canonical` is not derived from parts (a) and (b). Instead,
`lem:values-natural` (b) makes `ζ̄^σ_S_* δ_{J^E_S}` compatible at `ψ` and its faces, and
`isCompatibleAtFaces_of_matching`, the step of the proof of `lem:persist-values` (b) at one cell
(Step 3 of the blueprint proof of `lem:persist-canonical`), carries this to `δ_{J^{E'}_S}` at
`σ(ψ)`.

Third, part (b) applies `lem:matching-conjugates` (a) (`conjByValues_restrictAlong`) to the matching
of the representable pairs. Its condition (ii), the compatibility of `δ_{J^{E'}_S}` at the proper
faces of `σ(ψ)` outside `⟨⟨S⟩⟩`, is obtained from `isCompatibleAtFaces_of_matching`. The two proofs
first replace `O'` by `σ_♯O` (`subst hO`), since `lem:matching-conjugates` is stated for a filler set
for `σ_♯O`.

The proofs of `lem:persist-fillers` follow the blueprint.

The results are `canonicalCell_compare`, `canonicalConj_compare`, `isCompatibleAtFaces_compare`,
`IsFiller.compare` and `isConsistent_read`. The declarations that serve their proofs are in
PersistenceRepresentable.lean (the two constructions), PersistenceConjugates.lean
(`lem:matching-conjugates`) and PersistenceCompatible.lean (`isCompatibleAtFaces_of_matching`).

## Background

The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A
morphism of presented extensions `σ : PresentedExt.Hom E E'`
(`PresentedComplexes/PresentedHom.lean`, `def:presented-hom`) consists of a morphism of globular
extensions `σ.map`, written `σ` below, and an injective map of generators `σ.gen = γ` with
`φ_{γ(X)} = σ(φ_X)` (`σ.output_gen`). The image `σ_♯O` of composition operations is `O.image σ.map`
(`def:ops-image`). The restriction `σ^*Y` of a model `Y` of `E'` is `restrictModel σ.map Y`, and
`σ^*f` is `restrictModelHom σ.map f` (`def:restrict-model`). A `k`-cell `y` of `Y` is read as a
`k`-cell of `σ^*Y` by `Presheaf.cellToRestrict`, and a `k`-cell of `σ^*Y` as one of `Y` by
`Presheaf.cellOfRestrict` (`Globular/RestrictCell.lean`, `def:cell-to-restrict`); the two readings
are inverse (`lem:cell-to-restrict-inv`). The representable `D^T_E` is `tableRep E.ext T`, the
comparison morphism `ζ^σ_T : D^T_E → σ^*D^T_{E'}` is `repCompare σ.map T`
(`def:representable-comparison`), and the image `σ(ψ)` of a cell `ψ` of `D^T_E`, the cell `ζ^σ_T(ψ)`
read in `D^T_{E'}`, is `repCompareCell σ.map T ψ` (`PresentedComplexes/RepCellImage.lean`,
`def:repcell-image`).

A pair of complexes `P = (Z, A)` (`ComplexPair E.ext (emptyModel E.ext)`, `def:complex-pair`: a
pair relative to the empty model) is a complex `P.cx`, with model
`Z = P.cx.model` and presentation `P.cx.pres`, and a closed set `A = P.sub` of indices; `P.Mem z`
says that the cell `z` lies in the subcomplex `Z_A`. For a sub-presheaf `V` of `[T]`, the pair
`(D^T, indices(V))` is `tableSubmodelPair E T V` and its subcomplex `⟨⟨V⟩⟩` is `tableSubmodel E T V`
(`def:table-generated-submodel`); for a marking `S` the sub-presheaf is `S.cells`. A matching
`M : ComplexPair.Matching σ P P' η` along `η : Z → σ^*Z'` (`Persistence.lean`, `def:pair-matching`)
is a bijection `e = M.idx` of indices with `η(z_a) = z'_{e(a)}` read in `Z'` and `a ∈ A` if and only
if `e(a) ∈ A'`. For a cylinder datum `d' = (f'_0, f'_1, x')` for `(Z', A')` in `Y` (`PairCylDatum`,
`def:pair-cylinder-datum`), its restriction `η^*d' = d'.restrictAlong M` along the matching
(`def:matching-restriction`) is the datum `(σ^*f'_0 ∘ η, σ^*f'_1 ∘ η, (x'_{e(a)})_{a ∉ A})` for
`(Z, A)` in `σ^*Y`, and the image `g_*d` of a datum `d` under a morphism of models `g` is `d.map g`.

The value `d̂(z) = value hΘ Φ d z` (`Values.lean`, `def:pair-values`) is an optional cell, `none`
where it is undefined; `conjByValues` forms conjugates by the values, and
`d.IsCompatibleAt O V y hy` and `IsCompatibleAtFaces hΘ Φ d z` are compatibility at one cell and at
a cell and its faces (`def:pair-compatible`). The datum of a relative cylinder `R` read as a datum
for the pair `(D^T, indices(S))` is `R.pairDatum`; for `R = J_S = relCyl O S` it is `δ_{J^E_S}`, the
canonical cell `μ^S_ψ` is `canonicalCell hΘ Φ S ψ` and the canonical conjugate `ξ_S(ψ)` is
`canonicalConj hΘ Φ S ψ` (`CanonicalCells.lean`, `def:canonical-cells`). The comparison `ζ̄^σ_S` is
`relCylCompare O σ.map hO S` (`BaseChange.lean`, `def:relative-cylinder-comparison`), for a proof
`hO` of `σ_♯O = O'`; its values lie in `σ^*J^{E'}_S` and the statements read them in `J^{E'}_S` by
`Presheaf.cellOfRestrict`. A filler set `Φ` (`FillerSets.lean`, `def:filler-set`) has the value
`Φ.val X S`, `some x` when `Φ` is defined at `(X, S)` with `Φ(X, S) = x`; `Extends σ hO Φ Φ'` says
that `Φ'` extends `Φ` along `(σ, γ)`, and `read Φ σ hO` is `σ_!Φ` (`def:filler-set-read`). The
predicates `IsFiller` and `IsConsistent` define fillers relative to a filler set and consistent
filler sets (`Fillers.lean`, `def:filler-relative`, `def:consistent-filler-set`). For `i < k`, a
label `ε` and a `k`-cell `z`, the cell `cellFace _ hi ε z` is the face `s_i(z)` for the label
`Globe.Face.sigma` and `t_i(z)` for the label `Globe.Face.tau`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### Canonical cells and fillers -/

/-- **Canonical cells along a morphism of presented extensions**, part (a) (blueprint
`lem:persist-canonical`). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of
presented extensions over `Θ`, `O` and `O'` composition operations on `E` and on `E'` with
`σ_♯O = O'`, `Φ` a filler set on `E` for `O`, and `Φ'` a filler set on `E'` for `O'` that extends
`Φ` along `(σ, γ)`. Let `S` be a marking of a table `T`, `ψ` a `k`-cell of `D^T_E` and `m` a
`(k+1)`-cell of `J^E_S`. If the canonical cell `μ^S_ψ` relative to `Φ` is defined and equals `m`,
then the canonical cell of `J^{E'}_S` at `σ(ψ)` relative to `Φ'` is defined and equals
`ζ̄^σ_S(m)`, read in `J^{E'}_S`. -/
theorem canonicalCell_compare (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {T : Table} (S : T.Marking) {k : Nat}
    (ψ : (tableRep E.ext T).val.Cell k) {m : (relCyl O S).cx.model.val.Cell (k + 1)}
    (h : canonicalCell hΘ Φ S ψ = some m) :
    canonicalCell hΘ Φ' S (repCompareCell σ.map T ψ)
      = some (Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ m)) := by
  -- Step 1: `ζ̄^σ_S_* δ_{J^E_S}` has the value `ζ̄^σ_S(m)` at `ψ` (`lem:values-natural` (a)).
  have h₁ : value hΘ Φ ((relCyl O S).pairDatum.map (relCylCompare O σ.map hO S)) ψ
      = some ((relCylCompare O σ.map hO S).app _ m) :=
    value_map hΘ Φ (relCyl O S).pairDatum (relCylCompare O σ.map hO S) h
  -- Step 2: `ζ̄^σ_S_* δ_{J^E_S}` is the restriction of `δ_{J^{E'}_S}` along the matching of the representable pairs.
  rw [pairDatum_map_relCylCompare σ hO S] at h₁
  -- Step 3: values along the matching (`lem:persist-values` (a)).
  exact value_restrictAlong hΘ σ hO hext (tableSubmodelMatching σ T S.cells) (relCyl O' S).pairDatum h₁

/-- **Canonical cells along a morphism of presented extensions**, part (b) (blueprint
`lem:persist-canonical`). Let `Θ`, `(σ, γ) : E → E'`, `O`, `O'`, `Φ` and `Φ'` be as in
`canonicalCell_compare`, let `S` be a marking of a table `T` and `ψ` a `k`-cell of `D^T_E`. Suppose
that, for every `i < k`, the datum `δ_{J^E_S}` is compatible relative to `Φ` at `s_i(ψ)` and its
faces and at `t_i(ψ)` and its faces. Then

  `ζ̄^σ_S(ξ_S(ψ)) = ξ_S(σ(ψ))`,

the left side formed in `J^E_S` with the values of `δ_{J^E_S}` relative to `Φ` and read in
`J^{E'}_S`, the right side formed in `J^{E'}_S` with the values of `δ_{J^{E'}_S}` relative to
`Φ'`. -/
theorem canonicalConj_compare (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {T : Table} (S : T.Marking) {k : Nat}
    (ψ : (tableRep E.ext T).val.Cell k)
    (hc : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      IsCompatibleAtFaces hΘ Φ (relCyl O S).pairDatum (cellFace _ hi ε ψ)) :
    Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ (canonicalConj hΘ Φ S ψ))
      = canonicalConj hΘ Φ' S (repCompareCell σ.map T ψ) := by
  subst hO
  -- The restriction of `δ_{J^{E'}_S}` along the matching is compatible at the proper faces of `ψ` and their
  -- faces, by `lem:values-natural` (b) and the equation of `pairDatum_map_relCylCompare`.
  have hdeq := pairDatum_map_relCylCompare (O := O) σ rfl S
  have hcd : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), IsCompatibleAtFaces hΘ Φ
      ((relCyl (O.image σ.map) S).pairDatum.restrictAlong (tableSubmodelMatching σ T S.cells)) (cellFace _ hi ε ψ) := by
    intro i hi ε
    have h := isCompatibleAtFaces_map hΘ Φ (relCyl O S).pairDatum (relCylCompare O σ.map rfl S) (hc i hi ε)
    rw [hdeq] at h
    exact h
  -- Step 1: `ζ̄^σ_S` carries the conjugate to the conjugate of the image along `ψ` by the values of
  -- the image datum `ζ̄^σ_S_* δ_{J^E_S}` (`lem:conjugate-natural`), which at the proper faces of `ψ`
  -- outside `⟨⟨S⟩⟩` are the images of the values (`lem:values-natural` (a)).
  have hmap := map_conjugateUpTo (relCylCompare O σ.map rfl S) (O := O)
    (W := globCells (tableRep E.ext T).val)
    (A := globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
      (tableSubmodelPair E.ext T S.cells).sub))
    (f₀ := fun _ v => (relCyl O S).pairDatum.bot.app _ v)
    (f₁ := fun _ v => (relCyl O S).pairDatum.top.app _ v)
    (fun _ _ hv => (relCyl O S).pairDatum.agree_mem hv)
    (h := fun _ v _ => (value hΘ Φ (relCyl O S).pairDatum v).getD
      (O.identity _ ((relCyl O S).pairDatum.bot.app _ v)))
    (Nat.le_refl k) (Nat.le_refl k) ψ
    (fun j hj ε hv => Exists.elim ((hc j hj ε).1 hv) (fun _ hw => hw.2))
    ((relCyl O S).pairDatum.bot.app _ ψ) (fun _ hi ε => (cellFace_map _ hi ε ψ).symm)
    (h' := fun _ _ v _ => (value hΘ Φ ((relCyl O S).pairDatum.map (relCylCompare O σ.map rfl S)) v).getD
      (O.identity _ (((relCyl O S).pairDatum.map (relCylCompare O σ.map rfl S)).bot.app _ v)))
    (fun i hi ε hv => Exists.elim ((hc i hi ε).1 hv) (fun w hw =>
      Eq.trans (congrArg (fun t => Option.getD t _)
          (value_map hΘ Φ (relCyl O S).pairDatum (relCylCompare O σ.map rfl S) hw.1))
        (congrArg (fun t => (relCylCompare O σ.map rfl S).app _ (Option.getD t _)) hw.1).symm))
    k (Nat.le_refl k)
  -- Step 2: the image datum is the restriction of `δ_{J^{E'}_S}` along the matching, and the conjugate
  -- moves along the matching by part (a) of `lem:matching-conjugates`. Its condition (i) at the proper
  -- faces of `ψ` comes from part (a) of `lem:persist-values`, and its condition (ii) from Step 3 of the
  -- blueprint proof (`isCompatibleAtFaces_of_matching`).
  have hC := conjByValues_restrictAlong hΘ (tableSubmodelMatching σ T S.cells)
    (relCyl (O.image σ.map) S).pairDatum ψ
    (fun i hi ε hn => Exists.elim ((hcd i hi ε).1 hn) (fun t ht =>
      ⟨t, ht.1, value_restrictAlong hΘ σ rfl hext (tableSubmodelMatching σ T S.cells) _ ht.1⟩))
    (fun i hi ε _ hn' => (isCompatibleAtFaces_of_matching hΘ σ hext
      (tableSubmodelMatching σ T S.cells) (relCyl (O.image σ.map) S).pairDatum _ (hcd i hi ε)).1 hn')
  refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map _) (Eq.trans hmap ?_)) hC
  exact congrArg (fun D => conjByValues hΘ Φ D (Nat.le_refl k) ψ (D.bot.app _ ψ) k (Nat.le_refl k)) hdeq

/-- **Canonical cells along a morphism of presented extensions**, part (c) (blueprint
`lem:persist-canonical`). Let `Θ`, `(σ, γ) : E → E'`, `O`, `O'`, `Φ` and `Φ'` be as in
`canonicalCell_compare`, let `S` be a marking of a table `T` and `ψ` a cell of `D^T_E`. If
`δ_{J^E_S}` is compatible relative to `Φ` at `ψ` and its faces, then `δ_{J^{E'}_S}` is compatible
relative to `Φ'` at `σ(ψ)` and its faces.

The proof does not use parts (a) and (b): `ζ̄^σ_S_* δ_{J^E_S}` is compatible at `ψ` and its faces by
`lem:values-natural` (b), and `isCompatibleAtFaces_of_matching` carries this along the matching of
the representable pairs. -/
theorem isCompatibleAtFaces_compare (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {T : Table} (S : T.Marking) {k : Nat}
    (ψ : (tableRep E.ext T).val.Cell k)
    (hc : IsCompatibleAtFaces hΘ Φ (relCyl O S).pairDatum ψ) :
    IsCompatibleAtFaces hΘ Φ' (relCyl O' S).pairDatum (repCompareCell σ.map T ψ) := by
  subst hO
  have h₁ := isCompatibleAtFaces_map hΘ Φ (relCyl O S).pairDatum (relCylCompare O σ.map rfl S) hc
  rw [pairDatum_map_relCylCompare (O := O) σ rfl S] at h₁
  exact isCompatibleAtFaces_of_matching hΘ σ hext (tableSubmodelMatching σ T S.cells)
    (relCyl (O.image σ.map) S).pairDatum ψ h₁

/-- **Fillers along a morphism of presented extensions**, part (a) (blueprint
`lem:persist-fillers`). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented
extensions over `Θ`, `O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, `Φ` a
filler set on `E` for `O`, and `Φ'` a filler set on `E'` for `O'` that extends `Φ` along `(σ, γ)`.
Let `T` be a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking of `T` and `x` an `(n+2)`-cell of
`J^E_S`. If `x` is a filler of `(X, S)` relative to `Φ`, then the cell `ζ̄^σ_S(x)`, read in
`J^{E'}_S`, is a filler of `(γ(X), S)` relative to `Φ'`. -/
theorem IsFiller.compare (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    {Φ' : FillerSet E' O'} (hext : Extends σ hO Φ Φ') {T : Table} {n : Nat} {X : E.Gen T n}
    {S : T.Marking} {x : (relCyl O S).cx.model.val.Cell (n + 2)} (h : IsFiller hΘ Φ X S x) :
    IsFiller hΘ Φ' (σ.gen X) S
      (Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ x)) := by
  -- The output of `γ(X)` is `σ(φ_X)` (`def:presented-hom`).
  have hout : E'.output (σ.gen X) = repCompareCell σ.map T (E.output X) := σ.output_gen X
  refine ⟨?_, ?_, ?_⟩
  -- Condition (i): a face of `σ(φ_X)` outside `⟨⟨S⟩⟩` is `σ(y)` for the face `y` of `φ_X` with the
  -- same dimension and label (`lem:repcell-image-faces` (a)), and `y` lies outside `⟨⟨S⟩⟩`
  -- (`lem:matching-subcomplexes`); then part (c) of `lem:persist-canonical`.
  · intro i hi ε hnot
    rw [hout] at hnot ⊢
    have hface := repCompareCell_cellFace σ.map T hi ε (E.output X)
    rw [← hface] at hnot
    have hnot' : ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) :=
      fun hm => hnot ((mem_iff_of_matching hΘ σ (tableSubmodelMatching σ T S.cells) _).mp hm)
    exact Eq.mp (congrArg (fun t => IsCompatibleAtFaces hΘ Φ' (relCyl O' S).pairDatum t) hface)
      (isCompatibleAtFaces_compare hΘ σ hO hext S _ (h.1 i hi ε hnot'))
  -- Condition (ii), the source: `δ_{J^E_S}` is compatible at every proper face of `φ_X` and its faces, by
  -- condition (i) outside `⟨⟨S⟩⟩` and vacuously inside it, so part (b) of `lem:persist-canonical`
  -- applies.
  · rw [hout]
    have hcAll : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
        IsCompatibleAtFaces hΘ Φ (relCyl O S).pairDatum (cellFace _ hi ε (E.output X)) :=
      fun i hi ε => Classical.byCases
        (p := (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)))
        (fun hm => isCompatibleAtFaces_of_mem hΘ Φ _ hm) (fun hm => h.1 i hi ε hm)
    refine Eq.trans (cellOfRestrict_src σ.map _ _).symm ?_
    refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map _)
      (cellFace_map (relCylCompare O σ.map hO S) (Nat.lt_succ_self (n + 1)) Globe.Face.sigma x).symm) ?_
    refine Eq.trans (congrArg (fun t => Presheaf.cellOfRestrict σ.map _
      ((relCylCompare O σ.map hO S).app _ t)) h.2.1) ?_
    exact canonicalConj_compare hΘ σ hO hext S (E.output X) hcAll
  -- Condition (ii), the target: `ζ̄^σ_S(θ(φ_X)) = θ'(σ(φ_X))` (`def:relative-cylinder-comparison`).
  · rw [hout]
    refine Eq.trans (cellOfRestrict_tgt σ.map _ _).symm ?_
    refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map _)
      (cellFace_map (relCylCompare O σ.map hO S) (Nat.lt_succ_self (n + 1)) Globe.Face.tau x).symm) ?_
    refine Eq.trans (congrArg (fun t => Presheaf.cellOfRestrict σ.map _
      ((relCylCompare O σ.map hO S).app _ t)) h.2.2) ?_
    have htop := congrArg (fun f : (modelCat E.ext).Hom _ _ => f.app _ (E.output X))
      (relCylCompare_carries O σ.map hO S).2.1
    refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map _)
      (Eq.trans htop (restrictModelHom_app_cell σ (relCyl O' S).datum.top _))) ?_
    exact Presheaf.cellOfRestrict_cellToRestrict σ.map _ _

open Classical in
/-- **Fillers along a morphism of presented extensions**, part (b) (blueprint
`lem:persist-fillers`). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented
extensions over `Θ`, `O` and `O'` composition operations on `E` and on `E'` with `σ_♯O = O'`, and
`Φ` a filler set on `E` for `O`. If `Φ` is consistent, then the reading `σ_!Φ` of `Φ` along `(σ, γ)`
is consistent. -/
theorem isConsistent_read (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {O' : CompositionOps E'.ext} (hO : O.image σ.map = O') {Φ : FillerSet E O}
    (hΦ : IsConsistent hΘ Φ) : IsConsistent hΘ (read Φ σ hO) := by
  intro T n X' S x' hx'
  -- Case split on whether `X'` is `γ(X)` for a generator `X` of `E`.
  refine Classical.byCases (p := ∃ X, σ.gen X = X') (fun h => ?_) (fun h => ?_)
  -- Case `X' = γ(X)`: the generator chosen by the reading is `X`, because `γ` is injective, so
  -- `x' = ζ̄^σ_S(Φ(X, S))`; part (a) with `Φ' = σ_!Φ` (`lem:filler-set-read-extends`) applies.
  · refine Exists.elim h (fun X hX => ?_)
    subst hX
    have hex : ∃ X₀, σ.gen X₀ = σ.gen X := ⟨X, rfl⟩
    have hc : Classical.choose hex = X := σ.gen_injective (Classical.choose_spec hex)
    have hread : (read Φ σ hO).val (σ.gen X) S
        = Option.map (fun x => Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ x))
            (Φ.val X S) := by
      refine Eq.trans (dite_eq_left hex) ?_
      rw [hc]
    cases hΦX : Φ.val X S with
    | none =>
      rw [hread, hΦX] at hx'
      exact absurd hx'.symm (Option.some_ne_none x')
    | some y =>
      rw [hread, hΦX] at hx'
      have hxy : Presheaf.cellOfRestrict σ.map _ ((relCylCompare O σ.map hO S).app _ y) = x' :=
        Option.some.inj hx'
      subst hxy
      exact IsFiller.compare hΘ σ hO (read_extends Φ σ hO) (hΦ X S y hΦX)
  -- Otherwise `σ_!Φ` is undefined at `(X', S)`, which the hypothesis excludes.
  · have hnone : (read Φ σ hO).val X' S = none := dite_eq_right h
    rw [hnone] at hx'
    exact absurd hx'.symm (Option.some_ne_none x')

end HomotopyHypothesis.Globular.FillerSet