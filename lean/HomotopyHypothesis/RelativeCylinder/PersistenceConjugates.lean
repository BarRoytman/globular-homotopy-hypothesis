import HomotopyHypothesis.RelativeCylinder.PersistenceValues

/-!
# Conjugates and compatibility along a matching at one cell

Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `O`
composition operations on `E`, `Φ` a filler set on `E` for `O` and `Φ'` a filler set on `E'` for
`σ_♯O`. Let `(e, η)` be a matching of a pair of complexes `(Z, A)` over `E` with a pair of complexes
`(Z', A')` over `E'` along `η : Z → σ^*Z'`, `Y` a model of `E'`, `d'` a cylinder datum for `(Z', A')`
in `Y` and `η^*d'` its restriction along the matching. This file formalizes `lem:matching-conjugates`
(section `sec:relcylinders-persistence`), which compares `η^*d'` with `d'` at one cell `y` of `Z`. Its
conditions at a proper face `u` of `y` outside `Z_A` are (i) the value of `η^*d'` at `u` is defined,
and the value of `d'` at `η(u)` is defined and equals it read in `Y`, and (ii) `d'` is compatible at
`η(u)` when `η(u)` lies outside `Z'_{A'}`.

Part (a) is `conjByValues_restrictAlong`: the conjugate of the bottom of `η^*d'` at `y` along `y` by
the values of `η^*d'`, read in `Y`, is the conjugate of the bottom of `d'` at `η(y)` along `η(y)` by
the values of `d'`. Its proof compares the operations (`lem:conjugate-image` (a), along `η(y)`),
transports along `matchingMap η` (`lem:conjugate-transport`) and replaces the values
(`lem:conjugate-congr`), as the blueprint proof does. Part (b) is `isCompatibleAt_restrictAlong_iff`:
when `y` lies outside `Z_A` and condition (i) holds also at `y`, the datum `η^*d'` is compatible at
`y` if and only if `d'` is compatible at `η(y)`. It is derived from part (a): compatibility at a
cell whose value is `v` is two equations on `s(v)` and `t(v)` (`isCompatibleAt_iff_of_value_eq`), and
reading the cells of `σ^*Y` in `Y` is injective and commutes with sources and targets.

The file also holds the compatibility at one cell of the proof of `lem:persist-values`
(`isCompatibleAt_of_matching`, with the property `ValueCarried` that the conclusion of
`lem:persist-values` (a) holds at a cell). It is proved by induction on the dimension, and each step
applies part (b). The notation is that of PersistenceMatching.lean. -/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-- Compatibility at a cell where the value is defined, unfolded (`def:family-compatible-at`; no
node of its own). Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O`
composition operations on `E`, `Φ` a filler set on `E` for `O`, `(Z, A)` a pair over `E` relative to
a model `B`, `Y` a model of `E`, `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`, and `y` a
`k`-cell of `Z` outside `Z_A` at which the value of `d` relative to `Φ` is defined and equals `v`.
The values of `d` are compatible with `d` at `y` if and only if the source of `v` is the conjugate of
`f₀(y)` along `y` by the values of `d` and the target of `v` is `f₁(y)`. -/
theorem isCompatibleAt_iff_of_value_eq (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    {y : P.cx.model.val.Cell k} (hy : ¬ P.Mem y) {v : Y.val.Cell (k + 1)}
    (hv : value hΘ Φ d y = some v) :
    d.IsCompatibleAt O (value hΘ Φ d) y hy ↔
      (Y.val.src v = conjByValues hΘ Φ d (Nat.le_refl k) y (d.bot.app _ y) k (Nat.le_refl k) ∧
        Y.val.tgt v = d.top.app _ y) := by
  have hg : (value hΘ Φ d y).getD (O.identity Y (d.bot.app _ y)) = v :=
    congrArg (fun t => Option.getD t (O.identity Y (d.bot.app _ y))) hv
  constructor
  · intro h
    refine Exists.elim h (fun _ hw => ?_)
    exact ⟨Eq.trans (congrArg Y.val.src hg).symm hw.2.1, Eq.trans (congrArg Y.val.tgt hg).symm hw.2.2⟩
  · intro h
    exact ⟨v, hv, Eq.trans (congrArg Y.val.src hg) h.1, Eq.trans (congrArg Y.val.tgt hg) h.2⟩

/-- **Conjugates and compatibility along a matching at one cell**, part (a) (blueprint
`lem:matching-conjugates`). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of
presented extensions over `Θ`, `O` composition operations on `E`, `Φ` a filler set on `E` for `O` and
`Φ'` a filler set on `E'` for `σ_♯O`. Let `(e, η)` be a matching of `(Z, A)` with `(Z', A')` along
`η : Z → σ^*Z'`, `Y` a model of `E'`, `d' = (f'₀, f'₁, x')` a cylinder datum for `(Z', A')` in `Y`,
and `y` a `k`-cell of `Z`. Suppose that every proper face `u` of `y` outside `Z_A` satisfies
(i) the value of `η^*d'` relative to `Φ` at `u` is defined, and the value of `d'` relative to `Φ'` at
`η(u)` is defined and equals it, read in `Y` (hypothesis `hv`);
(ii) if `η(u)` lies outside `Z'_{A'}`, then `d'` is compatible relative to `Φ'` at `η(u)`
(hypothesis `hc`).
Then the conjugate of the bottom of `η^*d'` at `y` along `y` by the values of `η^*d'`, formed in
`σ^*Y` with `O` and read in `Y`, is the conjugate of `f'₀(η(y))` along `η(y)` by the values of `d'`,
formed in `Y` with `σ_♯O`.

The cell `η(u)` read in `Z'` is `Presheaf.cellOfRestrict σ.map _ (η.app _ u)`, and the proper faces
of `y` are the cells `cellFace _ hi ε y` for `i < k` and a label `ε`. -/
theorem conjByValues_restrictAlong (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'}
    {Φ : FillerSet E O} {Φ' : FillerSet E' (O.image σ.map)}
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y) {k : Nat}
    (y : P.cx.model.val.Cell k)
    (hv : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
      ∃ t, value hΘ Φ (d'.restrictAlong M) (cellFace P.cx.model.val hi ε y) = some t ∧
        value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ (cellFace P.cx.model.val hi ε y)))
          = some (Presheaf.cellOfRestrict σ.map Y.val t))
    (hc : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
      ∀ hu' : ¬ P'.Mem (Presheaf.cellOfRestrict σ.map _ (η.app _ (cellFace P.cx.model.val hi ε y))),
        d'.IsCompatibleAt (O.image σ.map) (value hΘ Φ' d') _ hu') :
    Presheaf.cellOfRestrict σ.map Y.val (conjByValues hΘ Φ (d'.restrictAlong M) (Nat.le_refl k) y
        ((d'.restrictAlong M).bot.app _ y) k (Nat.le_refl k))
      = conjByValues hΘ Φ' d' (Nat.le_refl k) (Presheaf.cellOfRestrict σ.map _ (η.app _ y))
          (d'.bot.app _ (Presheaf.cellOfRestrict σ.map _ (η.app _ y))) k (Nat.le_refl k) := by
  have hp : ∀ (i : Nat) (w : (globCells P.cx.model.val).obj i),
      (globSub (P.cx.pres.submodelOn P.sub)).mem i w
        ↔ (globSub (P'.cx.pres.submodelOn P'.sub)).mem i ((matchingMap η).app i w) :=
    fun _ w => mem_iff_of_matching hΘ σ M w
  -- The map `u ↦ η(u)` preserves and reflects the subcomplexes (`lem:matching-subcomplexes`).
  -- Step 1, the operations: `lem:conjugate-image` (a) along `η(y)`. Its compatibility hypothesis at
  -- a proper face of `η(y)` outside `Z'_{A'}`, the image of a proper face of `y`, is condition (ii).
  have hc' : ∀ (j : Nat) (hj : j < k) (ε : Globe.Face)
      (hu' : ¬ (globSub (P'.cx.pres.submodelOn P'.sub)).mem j
        (gsFace (globCells P'.cx.model.val) (Nat.lt_of_lt_of_le hj (Nat.le_refl k)) ε
          ((matchingMap η).app k y))),
      Model.IsCompatibleAt (O.image σ.map) (globCells P'.cx.model.val)
        (globSub (P'.cx.pres.submodelOn P'.sub)) (fun _ v => d'.bot.app _ v)
        (fun _ v => d'.top.app _ v)
        (fun _ v _ => (value hΘ Φ' d' v).getD ((O.image σ.map).identity Y (d'.bot.app _ v))) _ hu' := by
    intro j hj ε hu'
    have heq := matching_cellFace η hj ε y
    have hw' : ¬ P'.Mem ((matchingMap η).app j (cellFace P.cx.model.val hj ε y)) :=
      fun hm => hu' (Eq.mp (congrArg (fun t => P'.Mem t) heq) hm)
    have hw : ¬ P.Mem (cellFace P.cx.model.val hj ε y) := fun hm => hw' ((hp j _).mp hm)
    exact Exists.elim (PairCylDatum.isCompatibleAt_of_eq _ d' _ heq.symm hu' hw' (hc j hj ε hw hw'))
      (fun _ hx => hx.2)
  have himg := conjugateUpTo_image O σ.map Y (W := globCells P'.cx.model.val)
    (A := globSub (P'.cx.pres.submodelOn P'.sub)) (f₀ := fun _ v => d'.bot.app _ v)
    (f₁ := fun _ v => d'.top.app _ v) (fun _ _ hm => d'.agree_mem hm)
    (h := fun _ v _ => (value hΘ Φ' d' v).getD ((O.image σ.map).identity Y (d'.bot.app _ v)))
    (Nat.le_refl k) (Nat.le_refl k) ((matchingMap η).app k y) hc'
    (d'.bot.app _ ((matchingMap η).app k y))
    (fun _ hi ε => (cellFace_map d'.bot hi ε _).symm) k (Nat.le_refl k)
  -- Step 2, the transport along `u ↦ η(u)` (`lem:conjugate-transport`).
  have htr := conjugateUpTo_transport (O := O) (A := globSub (P'.cx.pres.submodelOn P'.sub))
    (A' := globSub (P.cx.pres.submodelOn P.sub)) (matchingMap η) hp (restrictModel σ.map Y)
    (Nat.le_refl k) y (Presheaf.cellToRestrict σ.map Y.val (d'.bot.app _ ((matchingMap η).app k y)))
    (fun _ _ v _ => Presheaf.cellToRestrict σ.map Y.val ((value hΘ Φ' d' v).getD
      ((O.image σ.map).identity Y (d'.bot.app _ v)))) k (Nat.le_refl k)
  -- Step 3, the values: at the proper faces of `y` outside `Z_A` the family of Step 2 takes the values
  -- of `η^*d'`, by condition (i) (`lem:conjugate-congr`).
  have hcg := conjugateUpTo_congr (O := O) (A := globSub (P.cx.pres.submodelOn P.sub))
    (restrictModel σ.map Y) (Nat.le_refl k) y
    (Presheaf.cellToRestrict σ.map Y.val (d'.bot.app _ ((matchingMap η).app k y)))
    (h := fun _ _ v _ => (value hΘ Φ (d'.restrictAlong M) v).getD
      (O.identity _ ((d'.restrictAlong M).bot.app _ v)))
    (h' := fun i _ v _ => Presheaf.cellToRestrict σ.map Y.val
      ((value hΘ Φ' d' ((matchingMap η).app i v)).getD
        ((O.image σ.map).identity Y (d'.bot.app _ ((matchingMap η).app i v)))))
    (fun i hi ε hu => Exists.elim (hv i hi ε hu) (fun t ht =>
      Eq.trans (congrArg (fun r => Option.getD r _) ht.1)
        (Eq.trans (Presheaf.cellToRestrict_cellOfRestrict σ.map Y.val t).symm
          (congrArg (fun r => Presheaf.cellToRestrict σ.map Y.val (Option.getD r _)) ht.2.symm))))
    k (Nat.le_refl k)
  -- Finally, the bottom of `η^*d'` at `y` is `f'₀(η(y))` read in `σ^*Y` (`restrictModelHom_app_eq`).
  refine Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map Y.val) ?_) himg.symm
  refine Eq.trans ?_ htr
  refine Eq.trans ?_ hcg
  exact congrArg (fun t => conjugateUpTo O (globCells P.cx.model.val)
    (globSub (P.cx.pres.submodelOn P.sub)) (restrictModel σ.map Y) (Nat.le_refl k) y t
    (fun _ _ v _ => (value hΘ Φ (d'.restrictAlong M) v).getD
      (O.identity _ ((d'.restrictAlong M).bot.app _ v))) k (Nat.le_refl k))
    (restrictModelHom_app_eq σ.map d'.bot (η.app _ y))

/-- **Conjugates and compatibility along a matching at one cell**, part (b) (blueprint
`lem:matching-conjugates`). Let `Θ`, `(σ, γ)`, `O`, `Φ`, `Φ'`, the matching `(e, η)` of `(Z, A)` with
`(Z', A')`, `Y` and `d'` be as in `conjByValues_restrictAlong`. Let `y` be a `k`-cell of `Z` outside
`Z_A` with `η(y)` outside `Z'_{A'}`, such that conditions (i) and (ii) of part (a) hold at the proper
faces of `y` outside `Z_A` (hypotheses `hv`, `hc`) and condition (i) holds at `y` (hypothesis
`hvy`). Then the values of `η^*d'` relative to `Φ` are compatible with `η^*d'` at `y` if and only if
the values of `d'` relative to `Φ'` are compatible with `d'` at `η(y)`.

The proof `hy'` that `η(y)` lies outside `Z'_{A'}` follows from `hy` by `lem:matching-subcomplexes`;
it is an argument because compatibility at `η(y)` takes it. -/
theorem isCompatibleAt_restrictAlong_iff (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'}
    {Φ : FillerSet E O} {Φ' : FillerSet E' (O.image σ.map)}
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y) {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y)
    (hy' : ¬ P'.Mem (Presheaf.cellOfRestrict σ.map _ (η.app _ y)))
    (hv : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
      ∃ t, value hΘ Φ (d'.restrictAlong M) (cellFace P.cx.model.val hi ε y) = some t ∧
        value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ (cellFace P.cx.model.val hi ε y)))
          = some (Presheaf.cellOfRestrict σ.map Y.val t))
    (hc : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
      ∀ hu' : ¬ P'.Mem (Presheaf.cellOfRestrict σ.map _ (η.app _ (cellFace P.cx.model.val hi ε y))),
        d'.IsCompatibleAt (O.image σ.map) (value hΘ Φ' d') _ hu')
    (hvy : ∃ t, value hΘ Φ (d'.restrictAlong M) y = some t ∧
      value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ y))
        = some (Presheaf.cellOfRestrict σ.map Y.val t)) :
    (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) y hy ↔
      d'.IsCompatibleAt (O.image σ.map) (value hΘ Φ' d') (Presheaf.cellOfRestrict σ.map _ (η.app _ y))
        hy' := by
  -- Let `v` be the value of `η^*d'` at `y`; the value of `d'` at `η(y)` is `v` read in `Y`.
  refine Exists.elim hvy (fun v hv0 => ?_)
  -- Part (a) identifies the conjugates, and the top of `η^*d'` at `y` is `f'₁(η(y))` read in `σ^*Y`.
  have ha := conjByValues_restrictAlong hΘ M d' y hv hc
  have htop : (d'.restrictAlong M).top.app _ y = Presheaf.cellToRestrict σ.map Y.val
      (d'.top.app _ (Presheaf.cellOfRestrict σ.map _ (η.app _ y))) :=
    restrictModelHom_app_eq σ.map d'.top (η.app _ y)
  -- Reading cells of `σ^*Y` in `Y` commutes with sources and targets (`lem:cell-to-restrict-face`).
  have hs := cellOfRestrict_src σ.map Y.val v
  have ht := cellOfRestrict_tgt σ.map Y.val v
  -- Both sides are two equations on the value (`def:family-compatible-at`).
  rw [isCompatibleAt_iff_of_value_eq hΘ Φ _ hy hv0.1, isCompatibleAt_iff_of_value_eq hΘ Φ' d' hy' hv0.2]
  constructor
  · intro h
    refine ⟨Eq.trans hs.symm (Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map Y.val) h.1) ha), ?_⟩
    refine Eq.trans ht.symm (Eq.trans (congrArg (Presheaf.cellOfRestrict σ.map Y.val) (Eq.trans h.2 htop)) ?_)
    exact Presheaf.cellOfRestrict_cellToRestrict σ.map Y.val _
  -- Conversely, reading cells of `σ^*Y` in `Y` is injective (`lem:cell-to-restrict-inv`).
  · intro h
    constructor
    · refine Eq.trans (Presheaf.cellToRestrict_cellOfRestrict σ.map Y.val _).symm ?_
      refine Eq.trans (congrArg (Presheaf.cellToRestrict σ.map Y.val) (Eq.trans hs (Eq.trans h.1 ha.symm))) ?_
      exact Presheaf.cellToRestrict_cellOfRestrict σ.map Y.val _
    · refine Eq.trans (Presheaf.cellToRestrict_cellOfRestrict σ.map Y.val _).symm ?_
      exact Eq.trans (congrArg (Presheaf.cellToRestrict σ.map Y.val) (Eq.trans ht h.2)) htop.symm

/-- The property of a cell `w` of `Z` that the conclusion of `lem:persist-values` (a) holds at `w`:
if the value of `η^*d'` relative to `Φ` at `w` is defined and equals `t`, then the value of `d'`
relative to `Φ'` at `η(w)` is defined and equals `t` read in `Y`. It is the property proved by
induction on cells in `value_restrictAlong`. -/
def ValueCarried (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'} {O' : CompositionOps E'.ext}
    (Φ : FillerSet E O) (Φ' : FillerSet E' O') {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y) {k : Nat}
    (w : P.cx.model.val.Cell k) : Prop :=
  ∀ t, value hΘ Φ (d'.restrictAlong M) w = some t →
    value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ w)) = some (Presheaf.cellOfRestrict σ.map _ t)

/-- Compatibility passes along a matching at one cell (the compatibility at one cell of the proof
of `lem:persist-values`; no node of its own). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a
morphism of presented extensions over `Θ`, `O` composition operations on `E`, `Φ` a filler set on
`E` for `O` and `Φ'` a filler set on `E'` for `σ_♯O`. Let `(e, η)` be a matching of `(Z, A)` with
`(Z', A')` along `η : Z → σ^*Z'`, `Y` a model of `E'` and `d'` a cylinder datum for `(Z', A')` in
`Y`. Let `N ≥ 0`, `k < N` and `y` a `k`-cell of `Z` outside `Z_A` with `η(y)` outside `Z'_{A'}`.
Suppose that the values of `η^*d'` relative to `Φ` are compatible with `η^*d'` at `y` and at every
proper face of `y` outside `Z_A`, and that the conclusion of `lem:persist-values` (a) holds at `y`
and at each of these faces (`ValueCarried`). Then the values of `d'` relative to `Φ'` are compatible
with `d'` at `η(y)`.

The proof is by induction on `N`. At `y` it applies `lem:matching-conjugates` (b), whose condition
(ii) at the proper faces of `y` is the induction hypothesis. -/
theorem isCompatibleAt_of_matching (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'}
    {Φ : FillerSet E O} {Φ' : FillerSet E' (O.image σ.map)}
    {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {Y : Mod E'.ext} (d' : PairCylDatum P' Y) (N : Nat) :
    ∀ {k : Nat}, k < N → ∀ (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y)
      (hy' : ¬ P'.Mem ((matchingMap η).app k y)),
      (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) y hy →
      ValueCarried hΘ Φ Φ' M d' y →
      (∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (hw : ¬ P.Mem (cellFace P.cx.model.val hi ε y)),
        (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) _ hw ∧
          ValueCarried hΘ Φ Φ' M d' (cellFace P.cx.model.val hi ε y)) →
      d'.IsCompatibleAt (O.image σ.map) (value hΘ Φ' d') ((matchingMap η).app k y) hy' := by
  induction N with
  | zero => exact fun hk => absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    intro k hk y hy hy' hc hv hf
    -- Hypothesis (i) of the lemma at `y` and at its proper faces outside `Z_A`: the values of `η^*d'`
    -- there are defined, since `η^*d'` is compatible there, and they are carried.
    have hvf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
        ∃ t, value hΘ Φ (d'.restrictAlong M) (cellFace P.cx.model.val hi ε y) = some t ∧
          value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ (cellFace P.cx.model.val hi ε y)))
            = some (Presheaf.cellOfRestrict σ.map Y.val t) :=
      fun i hi ε hw => Exists.elim (hf i hi ε hw).1 (fun t ht => ⟨t, ht.1, (hf i hi ε hw).2 t ht.1⟩)
    have hvy : ∃ t, value hΘ Φ (d'.restrictAlong M) y = some t ∧
        value hΘ Φ' d' (Presheaf.cellOfRestrict σ.map _ (η.app _ y))
          = some (Presheaf.cellOfRestrict σ.map Y.val t) :=
      Exists.elim hc (fun t ht => ⟨t, ht.1, hv t ht.1⟩)
    refine (isCompatibleAt_restrictAlong_iff hΘ M d' y hy hy' hvf (fun i hi ε hu hu' => ?_) hvy).mp hc
    -- Hypothesis (ii) at a proper face `u` of `y` outside `Z_A`: the induction hypothesis at `u`.
    have hff : ∀ (i' : Nat) (hi' : i' < i) (ε' : Globe.Face)
        (hw : ¬ P.Mem (cellFace P.cx.model.val hi' ε' (cellFace P.cx.model.val hi ε y))),
        (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) _ hw ∧
          ValueCarried hΘ Φ Φ' M d' (cellFace P.cx.model.val hi' ε' (cellFace P.cx.model.val hi ε y)) := by
      intro i' hi' ε'
      exact Eq.subst (motive := fun t => ∀ hw : ¬ P.Mem t,
          (d'.restrictAlong M).IsCompatibleAt O (value hΘ Φ (d'.restrictAlong M)) t hw ∧
            ValueCarried hΘ Φ Φ' M d' t)
        (cellFace_cellFace P.cx.model.val hi' hi ε' ε y).symm (hf i' (Nat.lt_trans hi' hi) ε')
    exact ih (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hk)) _ hu hu' (hf i hi ε hu).1 (hf i hi ε hu).2 hff

end Globular.FillerSet

end HomotopyHypothesis
