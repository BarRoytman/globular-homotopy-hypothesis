import HomotopyHypothesis.RelativeCylinder.Fillers

/-!
# Values relative to larger filler sets

This file proves the second part of the blueprint section `sec:relcylinders-values`. Throughout,
`E` is a presented extension over a globular completion `Θ`, `O` composition operations on its
globular extension, `B` a model of `E`, `d` a cylinder datum for a pair `(Z, A)` over `E` relative
to `B` in a model `Y`, and `Φ ≤ Φ'` filler sets on `E` for `O`. The results are `value_mono` and
`isCompatibleAtFaces_mono` (`lem:values-mono`: values and compatibility relative to `Φ` persist
relative to `Φ'`), and `IsFiller.mono` and `isConsistent_of_le` (`cor:filler-mono`).

The proofs are those of the blueprint. Step 1 of the proof of `lem:values-mono`, the case of one
cell, is a lemma of its own (`isCompatibleAt_value_mono_of`, and `isCompatibleAt_value_mono` for
`Φ ≤ Φ'`); it applies `cor:family-compatible-transport` with the identity of `Z`. The induction of
part (a) runs on the cells of `Z` over the base (`lem:relative-cell-induction`); at an old cell,
which lies in `Z_A`, there is no value.

## Background

The notions below are in `PairDatum.lean`, `Values.lean` and `Fillers.lean`. For a pair
`P = (Z, A)` relative to `B` (`ComplexPair E.ext B`), `Z` is `P.cx.model`, `P.sub a` says that
`a ∈ A`, and `P.Mem z` that the cell `z` lies in `Z_A`, which contains the old cells. A cylinder
datum `d = (f₀, f₁, x)` (`PairCylDatum`, `def:pair-cylinder-datum`) has bottom `d.bot` and top
`d.top`. A partial family `V` (optional `(k+1)`-cells of `Y` at the `k`-cells of `Z`) is compatible
with `d` at `y ∉ Z_A` (`PairCylDatum.IsCompatibleAt`, `def:family-compatible-at`) if `V(y)` is
defined and `V(y) : (f₀(y))^{Ṽ} ⇒ f₁(y)`, where `Ṽ` extends `V` by identity cells `1_{f₀(v)}`. For
a filler set `Φ`, `Φ ≤ Φ'` (`FillerSet.Le`) if `Φ'` agrees with `Φ` wherever `Φ` is defined. The
values `d̂(z)` relative to `Φ` (`value`, `def:pair-values`) form a partial family. The datum is
compatible at `z` and its faces (`IsCompatibleAtFaces`, `def:pair-compatible`) if the values are
compatible with `d` at `z`, when `z ∉ Z_A`, and at each proper face of `z` outside `Z_A`. A filler
of `(X, S)` relative to `Φ` (`IsFiller`, `def:filler-relative`) is an `(n+2)`-cell
`x : ξ_S(φ_X) ⇒ θ(φ_X)` of `J_{T,S}` such that the datum `δ_{J_S}` is compatible at each proper face
of `φ_X` outside `⟨⟨S⟩⟩` and its faces. A filler set is consistent (`IsConsistent`,
`def:consistent-filler-set`) if each of its values is a filler.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- One cell relative to a second filler set (Step 1 of the proof of blueprint `lem:values-mono`).
Let `Φ`, `Φ'` be filler sets and `y` a `k`-cell of `Z` outside `Z_A`. Suppose that the values of `d`
relative to `Φ` are compatible with `d` at `y` and defined at every proper face of `y` outside
`Z_A`, and that every value relative to `Φ` at `y` (`hm₀`) or at a proper face of `y` (`hmf`) is
also the value relative to `Φ'` there. Then the values of `d` relative to `Φ'` are compatible with
`d` at `y`. The order `Φ ≤ Φ'` is not needed. -/
theorem isCompatibleAt_value_mono_of (hΘ : IsCompletion Θ) {Φ Φ' : FillerSet E O}
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y) (h : d.IsCompatibleAt O (value hΘ Φ d) y hy)
    (hf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
      ∃ v, value hΘ Φ d (cellFace P.cx.model.val hi ε y) = some v)
    (hm₀ : ∀ w, value hΘ Φ d y = some w → value hΘ Φ' d y = some w)
    (hmf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face) (w : Y.val.Cell (i + 1)),
      value hΘ Φ d (cellFace P.cx.model.val hi ε y) = some w →
        value hΘ Φ' d (cellFace P.cx.model.val hi ε y) = some w) :
    d.IsCompatibleAt O (value hΘ Φ' d) y hy := by
  refine Exists.elim h (fun v hv => ?_)
  -- The two families of values agree at `y` and at the proper faces of `y` outside `Z_A`, so
  -- compatibility at `y` is the same for both (`cor:family-compatible-transport` with the identity of
  -- `Z`).
  refine (PairCylDatum.isCompatibleAt_along_iff O d d ((modelCat E.ext).id _) (fun _ _ => Iff.rfl)
    rfl rfl y hy (Eq.trans hv.1 (hm₀ v hv.1).symm) (fun i hi ε hn => ?_)).mp h
  exact Exists.elim (hf i hi ε hn) (fun w hw => Eq.trans hw (hmf i hi ε w hw).symm)

/-- **Values relative to a larger filler set** (blueprint `lem:values-mono` (a)). Let `Φ ≤ Φ'` be
filler sets, `z` a `k`-cell of `Z` and `v` a `(k+1)`-cell of `Y`. If the value of `d` at `z`
relative to `Φ` is defined and equals `v`, then the value relative to `Φ'` is also `v`. -/
theorem value_mono (hΘ : IsCompletion Θ) {Φ Φ' : FillerSet E O} (hle : Le Φ Φ')
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    {z : P.cx.model.val.Cell k} {v : Y.val.Cell (k + 1)} (h : value hΘ Φ d z = some v) :
    value hΘ Φ' d z = some v := by
  -- Induction on the cells of `Z` over the base (`lem:relative-cell-induction`), using only the
  -- members.
  refine (E.rel_cell_induction hΘ P.cx.pres
    (fun s => ∀ v, value hΘ Φ d s.2 = some v → value hΘ Φ' d s.2 = some v) ?_ ?_ ?_ ⟨k, z⟩) v h
  -- At an old cell `i(b)`: it lies in `Z_A`, so there is no value (`lem:pair-values-unfold` (a)).
  · intro _ b v hv
    have hn := value_of_mem hΘ Φ d (P.cx.pres.base_mem_submodelOn P.sub b)
    exact absurd (Eq.trans hn.symm hv) (fun h => Option.some_ne_none v h.symm)
  -- At `z_a`: no value if `a ∈ A`, else the value `x_a` for both (`lem:pair-values-unfold`).
  · intro a _ v hv
    by_cases ha : P.sub a
    · have hn := value_of_mem hΘ Φ d (P.cx.pres.cellOf_mem_submodelOn ha)
      exact absurd (Eq.trans hn.symm hv) (fun h => Option.some_ne_none v h.symm)
    · exact Eq.trans (value_cellOf hΘ Φ' d a ha) (Eq.trans (value_cellOf hΘ Φ d a ha).symm hv)
  -- At `W[u] ∉ Z_A`: `Φ(W, u^{-1}(Z_A)) = x`, the values relative to `Φ` are compatible with `d`
  -- at the cells `u(e)` for the marks `e`, and `v = Cyl(u)(x)` (`lem:pair-values-unfold` (c)).
  · intro T n W u _ hmem _ _ v hv
    by_cases hout : P.Mem (E.generated W u)
    · have hn := value_of_mem hΘ Φ d hout
      exact absurd (Eq.trans hn.symm hv) (fun h => Option.some_ne_none v h.symm)
    · refine Exists.elim ((value_generated hΘ Φ d W u hout v).mp hv) (fun x hx => ?_)
      refine Exists.elim hx (fun hxv hx' => Exists.elim hx' (fun hV hvx => ?_))
      have hface : ∀ {k' : Nat} (e : T.Cells k') {i : Nat} (hi : i < k') (ε : Globe.Face),
          cellFace P.cx.model.val hi ε (u.app _ ((tableGen E.ext T).app k' e))
            = u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e)) := fun e i hi ε =>
        Eq.trans (cellFace_map u hi ε _).symm
          (congrArg (u.app _) ((tableGen E.ext T).naturality (Globe.face i _ hi ε) e).symm)
      -- Step 1 and the induction hypothesis at the members `u(e)` and their faces.
      have hV' : ∀ {k' : Nat} (e : T.Cells k')
          (he : (E.preimageMarking hΘ P W u hout).IsMark e),
          d.IsCompatibleAt O (value hΘ Φ' d) (u.app _ ((tableGen E.ext T).app k' e)) he := by
        intro k' e he
        refine isCompatibleAt_value_mono_of hΘ d _ he (hV e he) (fun i hi ε hn => ?_)
          (fun w hw => hmem _ e w hw) (fun i hi ε w hw => ?_)
        · have hn' : ¬ P.Mem (u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e))) := by
            intro hm
            exact hn (Eq.mpr (congrArg P.Mem (hface e hi ε)) hm)
          show ∃ w, value hΘ Φ d (cellFace P.cx.model.val hi ε (u.app _ ((tableGen E.ext T).app _ e)))
            = some w
          rw [hface e hi ε]
          exact Exists.elim (hV _ hn') (fun w hw => ⟨w, hw.1⟩)
        · have hw' : value hΘ Φ d (u.app _ ((tableGen E.ext T).app i (gsFace T.cellSet hi ε e)))
              = some w := by
            have hw₀ : value hΘ Φ d (cellFace P.cx.model.val hi ε
                (u.app _ ((tableGen E.ext T).app _ e))) = some w := hw
            rw [hface e hi ε] at hw₀
            exact hw₀
          show value hΘ Φ' d (cellFace P.cx.model.val hi ε (u.app _ ((tableGen E.ext T).app _ e)))
            = some w
          rw [hface e hi ε]
          exact hmem _ _ w hw'
      -- Since `Φ ≤ Φ'`, also `Φ'(W, u^{-1}(Z_A)) = x`. The pulled-back data agree by the induction
      -- hypothesis at the members, so the two morphisms `Cyl(u)` are equal.
      refine (value_generated hΘ Φ' d W u hout v).mpr ⟨x, hle W _ x hxv, @hV', ?_⟩
      refine Eq.trans hvx (congrArg (fun t => (relCyl O _).lift t |>.app _ x) ?_)
      refine MarkingCylDatum.ext rfl rfl (fun e he => ?_)
      refine Exists.elim (hV e he) (fun w hw => ?_)
      exact Eq.trans (congrArg (fun t => Option.getD t _) hw.1)
        (congrArg (fun t => Option.getD t _) (hmem _ e w hw.1)).symm

/-- Step 1 of the proof of blueprint `lem:values-mono` for `Φ ≤ Φ'`, the agreement of the values
being supplied by `value_mono`. -/
theorem isCompatibleAt_value_mono (hΘ : IsCompletion Θ) {Φ Φ' : FillerSet E O} (hle : Le Φ Φ')
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    (y : P.cx.model.val.Cell k) (hy : ¬ P.Mem y) (h : d.IsCompatibleAt O (value hΘ Φ d) y hy)
    (hf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face), ¬ P.Mem (cellFace P.cx.model.val hi ε y) →
      ∃ v, value hΘ Φ d (cellFace P.cx.model.val hi ε y) = some v) :
    d.IsCompatibleAt O (value hΘ Φ' d) y hy :=
  isCompatibleAt_value_mono_of hΘ d y hy h hf (fun _ hw => value_mono hΘ hle d hw)
    (fun _ _ _ _ hw => value_mono hΘ hle d hw)

/-- **Compatibility relative to a larger filler set** (blueprint `lem:values-mono` (b)). Let
`Φ ≤ Φ'` be filler sets and `z` a cell of `Z`. If `d` is compatible at `z` and its faces relative to
`Φ`, then it is compatible at `z` and its faces relative to `Φ'`. -/
theorem isCompatibleAtFaces_mono (hΘ : IsCompletion Θ) {Φ Φ' : FillerSet E O} (hle : Le Φ Φ')
    {B : Mod E.ext} {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat}
    {z : P.cx.model.val.Cell k} (h : IsCompatibleAtFaces hΘ Φ d z) :
    IsCompatibleAtFaces hΘ Φ' d z := by
  have hfz : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      ¬ P.Mem (cellFace P.cx.model.val hi ε z) →
        ∃ v, value hΘ Φ d (cellFace P.cx.model.val hi ε z) = some v :=
    fun i hi ε hn => Exists.elim (h.2 i hi ε hn) (fun v hv => ⟨v, hv.1⟩)
  -- Step 1 at `z` and at its proper faces; faces of faces of `z` are faces of `z` (`hfz`).
  constructor
  · intro hz
    exact isCompatibleAt_value_mono hΘ hle d z hz (h.1 hz) hfz
  · intro i hi ε hy
    refine isCompatibleAt_value_mono hΘ hle d _ hy (h.2 i hi ε hy) (fun j hj ε' hn => ?_)
    have heq := cellFace_cellFace P.cx.model.val hj hi ε' ε z
    rw [heq] at hn
    rw [heq]
    exact hfz j (Nat.lt_trans hj hi) ε' hn

/-- **Fillers relative to a larger filler set** (blueprint `cor:filler-mono` (a)). Let `Φ ≤ Φ'` be
filler sets, `T` a table, `n ≥ 0`, `X ∈ Gen_{T,n}`, `S` a marking of `T` and `x` an `(n+2)`-cell of
`J_{T,S}`. If `x` is a filler of `(X, S)` relative to `Φ`, then it is one relative to `Φ'`. -/
theorem IsFiller.mono (hΘ : IsCompletion Θ) {Φ Φ' : FillerSet E O} (hle : Le Φ Φ') {T : Table}
    {n : Nat} {X : E.Gen T n} {S : T.Marking} {x : (relCyl O S).cx.model.val.Cell (n + 2)}
    (h : IsFiller hΘ Φ X S x) : IsFiller hΘ Φ' X S x := by
  -- The canonical conjugates `ξ_S(φ_X)` agree (`lem:conjugate-congr`): at the proper faces of `φ_X`
  -- outside `⟨⟨S⟩⟩` the canonical cells relative to `Φ` are defined and persist (`value_mono`).
  have hconj : canonicalConj hΘ Φ S (E.output X) = canonicalConj hΘ Φ' S (E.output X) := by
    show conjByValues hΘ Φ (relCyl O S).pairDatum (Nat.le_refl (n + 1)) (E.output X) _ (n + 1)
        (Nat.le_refl (n + 1))
      = conjByValues hΘ Φ' (relCyl O S).pairDatum (Nat.le_refl (n + 1)) (E.output X) _ (n + 1)
        (Nat.le_refl (n + 1))
    refine conjugateUpTo_congr (O := O) (W := globCells (tableRep E.ext T).val)
      (A := globSub ((tableSubmodelPair E.ext T S.cells).cx.pres.submodelOn
        (tableSubmodelPair E.ext T S.cells).sub)) _ (Nat.le_refl (n + 1)) (E.output X) _
      (fun k hk ε hv => ?_) _ _
    refine Exists.elim ((h.1 k hk ε hv).1 hv) (fun v hval => ?_)
    have h' := value_mono hΘ hle (relCyl O S).pairDatum hval.1
    exact Eq.trans (congrArg (fun t => Option.getD t _) hval.1)
      (congrArg (fun t => Option.getD t _) h').symm
  exact ⟨fun i hi ε hn => isCompatibleAtFaces_mono hΘ hle _ (h.1 i hi ε hn),
    Eq.trans h.2.1 hconj, h.2.2⟩

/-- **Consistency of a larger filler set** (blueprint `cor:filler-mono` (b)). Let `Φ ≤ Φ'` be filler
sets with `Φ` consistent, such that `Φ'(X, S)` is a filler of `(X, S)` relative to `Φ'` for every
marked generator `(X, S)` at which `Φ'` is defined and `Φ` is not. Then `Φ'` is consistent. -/
theorem isConsistent_of_le (hΘ : IsCompletion Θ) {Φ Φ' : FillerSet E O} (hle : Le Φ Φ')
    (hΦ : IsConsistent hΘ Φ)
    (hnew : ∀ {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)
      (x : (relCyl O S).cx.model.val.Cell (n + 2)), Φ'.val X S = some x → Φ.val X S = none →
        IsFiller hΘ Φ' X S x) :
    IsConsistent hΘ Φ' := by
  intro T n X S x hx
  -- Cases on `Φ(X, S)`. If it is defined, it equals `Φ'(X, S)` and is a filler relative to `Φ`.
  cases hΦX : Φ.val X S with
  | none => exact hnew X S x hx hΦX
  | some y =>
    have hy : Φ'.val X S = some y := hle X S y hΦX
    have hxy : x = y := Option.some.inj (Eq.trans hx.symm hy)
    subst hxy
    exact IsFiller.mono hΘ hle (hΦ X S x hΦX)

end HomotopyHypothesis.Globular.FillerSet
