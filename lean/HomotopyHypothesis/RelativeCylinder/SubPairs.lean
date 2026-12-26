import HomotopyHypothesis.RelativeCylinder.SubPairRestrict

/-!
# Values that agree on a closed set

Let `(Z, A)` be a pair relative to a model `B` over a presented extension `E` over a globular
completion, and `Φ` a filler set on `E` for composition operations `O`; values and compatibility are
taken relative to `Φ`. This file proves the last two lemmas of the subsection "Morphisms of pairs and sub-pairs" of
`sec:relcylinders-values`. Data with the same bottom and top and the same components at the indices
of a closed set `G` have the same values on `Z_G` (`value_congr`, `lem:pair-datum-congr`);
`Model.RelComplex.isClosedSet_insert` and `isCompatibleAtFaces_congr` are parts (a) and (b) of
`lem:pair-datum-extend`. The lemma `value_congr` is derived from `lem:pair-datum-restrict` (a): for
`H = G ∪ A`, which is closed and contains `A`, the restrictions of the two data to the sub-pair on
`H` are equal, and a cell of `Z_G` is the image under `j_H` of a cell of `Z_H`. The notation is that
of SubPairRestrict.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

/-- **Adding one attached cell to a closed set** (blueprint `lem:pair-datum-extend` (a)). Let `E` be
a cellular globular extension, `B` a model of `E`, `Z` a complex over `E` relative to `B` with
presentation `Q` and attached cells `z_b`, `G` a closed set of indices of `Q`, and `a` an index of `Q`
such that, if `z_a` has dimension `m + 1` for some `m ≥ 0`, the source and the target of `z_a` lie
in the submodel `Z_G` on `G`. Then `G ∪ {a}` is closed. -/
theorem Model.RelComplex.isClosedSet_insert {E : GlobularExtension} (hE : IsCellular E)
    {B : Mod E} (Z : RelComplex E B) {G : Z.pres.Idx → Prop} (hG : Z.pres.IsClosedSet G) (a : Z.pres.Idx)
    (ha : ∀ (m : Nat) (y : Z.model.val.Cell (m + 1)), Z.pres.cellOf a = ⟨m + 1, y⟩ →
      (Z.pres.submodelOn G).mem _ (Z.model.val.src y) ∧
        (Z.pres.submodelOn G).mem _ (Z.model.val.tgt y)) :
    Z.pres.IsClosedSet (fun b => G b ∨ b = a) := by
  -- By thm:closed-iff-support (2), it suffices that the supports of the source and the target of
  -- `z_s` lie in `G ∪ {a}` for every `s ∈ G ∪ {a}` of positive dimension.
  refine (Z.pres.isClosedSet_iff_support_faces hE _).mpr (fun s hs m y hy => ?_)
  cases hs with
  | inl hsG =>
    -- For `s ∈ G` they lie in `G`, by the same theorem applied to the closed set `G`.
    have h := (Z.pres.isClosedSet_iff_support_faces hE G).mp hG s hsG m y hy
    exact ⟨fun b hb => Or.inl (h.1 b hb), fun b hb => Or.inl (h.2 b hb)⟩
  | inr hsa =>
    -- For `s = a` the source and the target lie in `Z_G` by `ha`, so their supports lie in `G`
    -- (thm:supports (3)).
    subst hsa
    have h := ha m y hy
    have hsrc := ((Z.pres.support_spec hE (Z.model.val.src y)).2.2 G hG).mp h.1
    have htgt := ((Z.pres.support_spec hE (Z.model.val.tgt y)).2.2 G hG).mp h.2
    exact ⟨fun b hb => Or.inl (hsrc b hb), fun b hb => Or.inl (htgt b hb)⟩

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Values on a closed set depend only on the data there** (blueprint `lem:pair-datum-congr`). Let
`Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on its
globular extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E`
relative to `B` with presentation `Q`, `Y` a model of `E`, and `d = (f₀, f₁, x)`,
`d' = (f₀', f₁', x')` cylinder data for
`(Z, A)` in `Y` with `f₀ = f₀'` and `f₁ = f₁'`. Let `G` be a closed set of indices of `Q` with
`x_a = x'_a` for every `a ∈ G` with `a ∉ A`. For every cell `z` of `Z` lying in `Z_G`, the value of
`d` at `z` relative to `Φ` is defined if and only if that of `d'` is, and then the two are equal. No
relation between `G` and `A` is assumed. -/
theorem value_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} {d d' : PairCylDatum P Y} (hb : d.bot = d'.bot) (ht : d.top = d'.top)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G)
    (hc : ∀ (a : P.cx.pres.Idx) (ha : ¬ P.sub a), G a → d.comp a ha = d'.comp a ha) {k : Nat}
    {z : P.cx.model.val.Cell k} (hz : (P.cx.pres.submodelOn G).mem _ z) :
    value hΘ Φ d z = value hΘ Φ d' z := by
  -- Step 1: the set `H = G ∪ A` is closed (`lem:closed-union-truncation` (1); a union of two sets is
  -- written as the union of the family indexed by the truth values) and contains `A`.
  let H : P.cx.pres.Idx → Prop := fun a => ∃ j : Bool, cond j (G a) (P.sub a)
  have hH : P.cx.pres.IsClosedSet H :=
    P.cx.pres.isClosedSet_iUnion (fun j a => cond j (G a) (P.sub a)) (fun j => by
      cases j with
      | false => exact P.closed
      | true => exact hG)
  have hle : ∀ a, P.sub a → H a := fun a ha => ⟨false, ha⟩
  -- Step 2: the restrictions `d|_H` and `d'|_H` are equal. They have the same bottom and top, and an
  -- index `t` of the sub-pair outside `A|_H` has `k_H(t) ∈ H` (`lem:complex-subcomplex-indices` (1))
  -- and `k_H(t) ∉ A`, so `k_H(t) ∈ G`, where the components of `d` and `d'` agree.
  have hres : d.restrict (E.isCellular hΘ) H hH = d'.restrict (E.isCellular hΘ) H hH :=
    PairCylDatum.ext (congrArg (fun f => (modelCat E.ext).comp f _) hb)
      (congrArg (fun f => (modelCat E.ext).comp f _) ht) (fun t htA =>
        Exists.elim (ComplexPair.subcomplexIdx_mem (E.isCellular hΘ) ⟨P.cx, H, hH⟩ t) (fun j hj => by
          cases j with
          | false => exact absurd hj htA
          | true => exact hc _ htA hj))
  -- Step 3: `z` lies in `Z_G ⊆ Z_H` (`lem:submodel-on-least` (2)), so `z = j_H(y)` for the cell `y`
  -- of `Z_H` given by `z`; `lem:pair-datum-restrict` (a) for `d` and for `d'` at `y` concludes.
  have hzH : (P.cx.pres.submodelOn H).mem _ z :=
    P.cx.pres.submodelOn_mono (fun a ha => ⟨true, ha⟩) _ z hz
  let y : (P.subPair (E.isCellular hΘ) H hH).cx.model.val.Cell k := ⟨z, hzH⟩
  exact Eq.trans (value_restrict hΘ Φ d H hH hle y).symm
    (Eq.trans (congrArg (fun e => value hΘ Φ e y) hres) (value_restrict hΘ Φ d' H hH hle y))

/-- **Extending over one attached cell** (blueprint `lem:pair-datum-extend` (b)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `O` composition operations on its globular
extension, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to
`B` with presentation `Q` and attached cells `z_b`, `Y` a model of `E`, and `d = (f₀, f₁, x)`, `d' = (f₀', f₁', x')`
cylinder data for `(Z, A)` in `Y` with `f₀ = f₀'` and `f₁ = f₁'`. Let `G` be a closed set of indices
of `Q` with `x_b = x'_b` for every `b ∈ G` with `b ∉ A`, and `a` an index of `Q` such that, if `z_a`
has dimension `m + 1` for some `m ≥ 0`, the source and the target of `z_a` lie in `Z_G`, and such
that `x_a = x'_a` if `a ∉ A`. Then `d` is compatible at `z_a` and its faces relative to `Φ` if and
only if `d'` is. -/
theorem isCompatibleAtFaces_congr (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} {d d' : PairCylDatum P Y} (hb : d.bot = d'.bot) (ht : d.top = d'.top)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G)
    (hc : ∀ (b : P.cx.pres.Idx) (hb : ¬ P.sub b), G b → d.comp b hb = d'.comp b hb)
    (a : P.cx.pres.Idx)
    (ha : ∀ (m : Nat) (y : P.cx.model.val.Cell (m + 1)), P.cx.pres.cellOf a = ⟨m + 1, y⟩ →
      (P.cx.pres.submodelOn G).mem _ (P.cx.model.val.src y) ∧
        (P.cx.pres.submodelOn G).mem _ (P.cx.model.val.tgt y))
    (hcomp : ∀ ha' : ¬ P.sub a, d.comp a ha' = d'.comp a ha') :
    IsCompatibleAtFaces hΘ Φ d (P.cx.pres.cellOf a).2 ↔
      IsCompatibleAtFaces hΘ Φ d' (P.cx.pres.cellOf a).2 := by
  -- Step 1: the two data have the same bottom and top, so compatibility reads the same for both.
  cases d with
  | mk b t c ab ag =>
  cases d' with
  | mk b' t' c' ab' ag' =>
  cases hb
  cases ht
  -- Step 2: the proper faces of `z_a` lie in `Z_G`, being faces of its source or its target (`ha`).
  have hfG : ∀ (s : Σ k : Nat, P.cx.model.val.Cell k), P.cx.pres.cellOf a = s →
      ∀ (i : Nat) (hi : i < s.1) (ε : Globe.Face),
        (P.cx.pres.submodelOn G).mem _ (cellFace P.cx.model.val hi ε s.2) := by
    intro s hs i hi ε
    cases s with
    | mk k y =>
      cases k with
      | zero => exact absurd hi (Nat.not_lt_zero i)
      | succ m =>
        have hst := ha m y hs
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl him =>
          rw [← cellFace_cellFace P.cx.model.val him (Nat.lt_succ_self m) ε Globe.Face.sigma y]
          exact (P.cx.pres.submodelOn G).restrict_mem _ hst.1
        | inr him =>
          subst him
          cases ε with
          | sigma => exact hst.1
          | tau => exact hst.2
  -- Step 3: the values at the cells of `Z_G` agree (`value_congr`); these cells include the proper
  -- faces of `z_a` and their faces.
  have hv : ∀ {j : Nat} (w : P.cx.model.val.Cell j), (P.cx.pres.submodelOn G).mem _ w →
      value hΘ Φ ⟨b, t, c, ab, ag⟩ w = value hΘ Φ ⟨b, t, c', ab', ag'⟩ w :=
    fun _ hw => value_congr hΘ Φ (d := ⟨b, t, c, ab, ag⟩) (d' := ⟨b, t, c', ab', ag'⟩) rfl rfl G hG hc hw
  have hff : ∀ (i : Nat) (hi : i < (P.cx.pres.cellOf a).1) (ε : Globe.Face) (j : Nat) (hj : j < i)
      (ε' : Globe.Face), (P.cx.pres.submodelOn G).mem _
        (cellFace P.cx.model.val hj ε' (cellFace P.cx.model.val hi ε (P.cx.pres.cellOf a).2)) :=
    fun i hi ε _ _ _ => (P.cx.pres.submodelOn G).restrict_mem _ (hfG _ rfl i hi ε)
  -- Step 4: if `z_a` lies outside `Z_A`, then `a ∉ A` and both values at `z_a` are `x_a = x'_a`
  -- (lem:pair-values-unfold (b)).
  have hv₀ : ¬ P.Mem (P.cx.pres.cellOf a).2 →
      value hΘ Φ ⟨b, t, c, ab, ag⟩ (P.cx.pres.cellOf a).2
        = value hΘ Φ ⟨b, t, c', ab', ag'⟩ (P.cx.pres.cellOf a).2 := by
    intro hz
    have hna : ¬ P.sub a := fun hs => hz (P.cx.pres.cellOf_mem_submodelOn hs)
    refine Eq.trans (value_cellOf hΘ Φ _ a hna) (Eq.trans ?_ (value_cellOf hΘ Φ _ a hna).symm)
    exact congrArg some (hcomp hna)
  -- Step 5: compatibility at `z_a` and at each proper face reads only the bottom, the top and the
  -- values at the cell and at its proper faces (cor:family-compatible-transport with the identity of
  -- `Z`).
  have hcg : ∀ {m : Nat} (y : P.cx.model.val.Cell m) (hy : ¬ P.Mem y),
      value hΘ Φ ⟨b, t, c, ab, ag⟩ y = value hΘ Φ ⟨b, t, c', ab', ag'⟩ y →
      (∀ (i : Nat) (hi : i < m) (ε : Globe.Face),
        (P.cx.pres.submodelOn G).mem _ (cellFace P.cx.model.val hi ε y)) →
      ((⟨b, t, c, ab, ag⟩ : PairCylDatum P Y).IsCompatibleAt O (value hΘ Φ ⟨b, t, c, ab, ag⟩) y hy ↔
        (⟨b, t, c', ab', ag'⟩ : PairCylDatum P Y).IsCompatibleAt O
          (value hΘ Φ ⟨b, t, c', ab', ag'⟩) y hy) :=
    fun y hy h₀ hf => PairCylDatum.isCompatibleAt_along_iff O _ _ ((modelCat E.ext).id _)
      (fun _ _ => Iff.rfl) rfl rfl y hy h₀ (fun i hi ε _ => hv _ (hf i hi ε))
  constructor
  · intro h
    exact ⟨fun hz => (hcg _ hz (hv₀ hz) (hfG _ rfl)).mp (h.1 hz),
      fun i hi ε hy => (hcg _ hy (hv _ (hfG _ rfl i hi ε)) (hff i hi ε)).mp (h.2 i hi ε hy)⟩
  · intro h
    exact ⟨fun hz => (hcg _ hz (hv₀ hz) (hfG _ rfl)).mpr (h.1 hz),
      fun i hi ε hy => (hcg _ hy (hv _ (hfG _ rfl i hi ε)) (hff i hi ε)).mpr (h.2 i hi ε hy)⟩

end Globular.FillerSet

end HomotopyHypothesis
