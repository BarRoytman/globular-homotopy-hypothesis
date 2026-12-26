import HomotopyHypothesis.RelativeCylinder.Values

/-!
# Values at old, attached and generated cells

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
`E`, `Φ` a filler set on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`
with base map `i : B → Z`, `Y` a model of `E` and `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in
`Y`. This file proves the three equations by which the values `d̂` of `d` relative to `Φ` are
computed (blueprint `lem:pair-values-unfold`): `d̂(z)` is undefined for `z` in `Z_A`, in particular
at every old cell (`value_of_mem`), `d̂(z_a) = x_a` for every index `a ∉ A` (`value_cellOf`), and at
a generated cell `X[u]` outside `Z_A` the value is `Cyl(u)(Φ(X, u⁻¹(Z_A)))` exactly when `Φ` is
defined at `(X, u⁻¹(Z_A))` and the values are compatible with `d` at the cells `u(e)`, `e` a mark
(`value_generated`). These three lemmas are the ones used in later files.

The formalization defines the values by a structural recursion on a natural number `N` that
bounds the rank relative to the base, rather than by recursion on the rank (`rem:pair-values`): the
value at `z` is the one computed with the bound `ρ(z) + 1`. Step 1 of the blueprint proof is
therefore a lemma about bounds, `valueAux_eq`: for every cell `z` and all bounds `N, N' > ρ(z)`, the
values at `z` computed with `N` and with `N'` agree. Its proof rests on `valueStep_congr_V`: one
clause of the recursion at `z` reads the partial family only at cells of rank less than `ρ(z)`.
That lemma is proved with `cor:family-compatible-transport` for the identity of `Z`
(`PairCylDatum.isCompatibleAt_along_iff`), and with `lem:relative-rank-faces` at the members `u(e)`
outside `Z_A`, which lie outside the base. The recursion reads the normal form relative to the base
of a cell, chosen by the axiom of choice; in parts (b) and (c) the injectivity of the value map
(`thm:relative-normal-form` (a)) identifies the chosen normal form with the given one, and
`valueStep_congr_c` passes from the one to the other. In part (c) the morphism `u` does not factor
through `i`, because `X[u]` lies outside `Z_A` (`ComplexPair.not_factors_of_generated_not_mem`).

## Background

The hypothesis `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`).
A pair `P : ComplexPair E.ext B` (`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is `(Z, A)`:
`P.cx` is the complex `Z` relative to `B`, with base map `P.cx.base = i` and presentation
`P.cx.pres`, `P.sub` the closed set `A`, `P.cx.pres.cellOf a` the pair `(k, z_a)` of the dimension
and the attached cell of an index `a`, and `P.Mem z` says that `z` lies in `Z_A`, which contains
`i(B)`. The rank relative to the base `E.relRank hΘ P.cx.pres ⟨k, z⟩ = ρ(z)`
(`PresentedComplexes/RelRank.lean`, `def:relative-rank`) is fixed by choice with the properties
`PresentedExt.relRank_spec`: it vanishes exactly at the old cells `i(b)`, and the source and the
target of an attached cell `z_a`, and the members `f(e)`, the source and the target of a generated
cell `X[f]` with `f` not factoring through `i`, have smaller rank than the cell. The value map
`E.relNfMap P.cx.pres` (`def:relative-normal-form-map`) sends a cell `b` of `B` to `i(b)`, `a` to
`z_a` and `(T, n, X, f)` to `X[f] = E.generated X f` (`def:generated-cell`), and
`E.relNfOf hΘ P.cx.pres z` (`def:relative-cell-normal-form`) is a normal form of `z`, chosen. For
`i < k`, a label `ε` and a `k`-cell `z`, `cellFace Z.model.val h ε z`
(`Coherator/FacesAndElements.lean`, `def:iterated-face`) is the face `ε_{i,k}^* z`: `s_i(z)` for
`ε = σ`, `t_i(z)` for `ε = τ`.

A cylinder datum `d : PairCylDatum P Y` (`PairDatum.lean`, `def:pair-cylinder-datum`) has
`d.bot = f₀`, `d.top = f₁` and `d.comp a ha = x_a` for `a ∉ A`. A partial family `V` assigns to
every `k`-cell of `Z` an optional `(k+1)`-cell of `Y`, `none` where `V` is undefined. The
proposition `d.IsCompatibleAt O V y hy` (`PairDatum.lean`, `def:family-compatible-at`) says that
`V` is defined at the cell `y` outside `Z_A` and `V(y) : (f₀(y))^{Ṽ} ⇒ f₁(y)`, where the extension
`Ṽ` of `V` by identity cells puts the identity cell of `f₀(v)` at every cell `v` at which `V` is
undefined. For `u : D^{T'} → Z`, `u.app _ ((tableGen E.ext T').app k e)` is `u(e)`, the image of the
generating cell of a cell `e` of `[T']`. For a marking `S'` of `T'` with the cells of `u⁻¹(Z_A)`
(hypothesis `hS'`) and a partial family `V` compatible with `d` at `u(e)` for every mark `e` of
`S'` (hypothesis `hV`), `d.pullMor O u S' hS' V hV` (`PairDatum.lean`, `def:datum-pullback` (2)) is
`Cyl(u) : J_{T',S'} → Y`, the lift of the pulled-back datum `u^*d` out of the chosen relative
cylinder `relCyl O S'` (`def:chosen-relative-cylinder`).

A filler set `Φ : FillerSet E O` (`FillerSets.lean`, `def:filler-set`) has `Φ.val X S = some x`
when `Φ` is defined at the marked generator `(X, S)` with value the `(n+2)`-cell `x` of `J_{T,S}`,
and `none` otherwise. The code writes the generated cell `X[u]` as `E.generated W u`; for such a
cell outside `Z_A` (hypothesis `hout`), `E.preimageMarking hΘ P W u hout`
(`PresentedComplexes/Preimage.lean`, `def:preimage-marking`) is the marking `u⁻¹(Z_A)` of `T`,
whose marks are the cells `e` with `u(e)` outside `Z_A`. In `Values.lean`, `value hΘ Φ d z` is
`d̂(z)` (`def:pair-values`), `none` where undefined; `valueAux hΘ Φ d N z` is the value computed
with the bound `N`, `none` for `N = 0` and on `Z_A`; and `valueStep hΘ Φ d V z hz c hc`, the step
from the bound `N` to `N + 1`, applies the clause of `def:pair-values` given by the normal form `c`
of `z` relative to the base, reading the partial family `V`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace FillerSet

variable {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-! ### Congruences -/

/-- One step of the recursion of the values at a cell `z` takes the same value at two equal normal
forms `c = c'` of `z`, whatever the proofs `hc` and `hc'` that they name `z`. It replaces the
chosen normal form by the given one in parts (b) and (c) of `lem:pair-values-unfold`. -/
theorem valueStep_congr_c (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    (V : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))) {k : Nat}
    (z : P.cx.model.val.Cell k) (hz : ¬ P.Mem z)
    (c c' : Sum (Σ k : Nat, B.val.Cell k) (Sum P.cx.pres.Idx (E.RelGenIdx P.cx.base)))
    (hc : E.relNfMap P.cx.pres c = ⟨k, z⟩) (hc' : E.relNfMap P.cx.pres c' = ⟨k, z⟩) (h : c = c') :
    valueStep hΘ Φ d V z hz c hc = valueStep hΘ Φ d V z hz c' hc' := by
  subst h
  rfl

open Classical in
/-- One step of the recursion of the values at a cell `z` outside `Z_A`, with a normal form `c` of
`z`, reads the partial family only at cells of rank less than `ρ(z)`: for partial families `V` and
`V'` that agree at every such cell, the step gives the same result with `V` as with `V'`. This is
the inductive step of Step 1 of the proof of `lem:pair-values-unfold`. -/
theorem valueStep_congr_V (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y)
    {V V' : {k : Nat} → P.cx.model.val.Cell k → Option (Y.val.Cell (k + 1))} {k : Nat}
    (z : P.cx.model.val.Cell k) (hz : ¬ P.Mem z)
    (hV : ∀ {i : Nat} (x : P.cx.model.val.Cell i),
      E.relRank hΘ P.cx.pres ⟨i, x⟩ < E.relRank hΘ P.cx.pres ⟨k, z⟩ → V x = V' x)
    (c : Sum (Σ k : Nat, B.val.Cell k) (Sum P.cx.pres.Idx (E.RelGenIdx P.cx.base)))
    (hc : E.relNfMap P.cx.pres c = ⟨k, z⟩) :
    valueStep hΘ Φ d V z hz c hc = valueStep hΘ Φ d V' z hz c hc := by
  -- An old cell and an attached cell: the clause does not read the family.
  cases c with
  | inl b => rfl
  | inr c =>
    cases c with
    | inl a => rfl
    | inr g =>
      cases g with
      | mk T g =>
        cases g with
        | mk n g =>
          cases g with
          | mk W u =>
            -- A generated cell `W[u]`, `u` not factoring through `i`: the members `u(e)` have
            -- rank less than `ρ(z)` (property (3) of the rank), and the proper faces of a member
            -- outside `Z_A`, hence outside the base, have smaller rank still
            -- (`lem:relative-rank-faces` (b)), so `V` and `V'` are compatible at the same members.
            have hrank : E.relRank hΘ P.cx.pres ⟨n + 1, E.generated W u.val⟩
                = E.relRank hΘ P.cx.pres ⟨k, z⟩ :=
              congrArg (E.relRank hΘ P.cx.pres) hc
            have hmem : ∀ {i : Nat} (e : T.Cells i),
                E.relRank hΘ P.cx.pres ⟨i, u.val.app _ ((tableGen E.ext T).app i e)⟩
                  < E.relRank hΘ P.cx.pres ⟨k, z⟩ :=
              fun e => Eq.subst (motive := fun r => _ < r) hrank
                (((E.relRank_spec hΘ P.cx.pres).2.2 T n W u.val u.property).1 _ e)
            have hiff : ∀ {i : Nat} (e : T.Cells i)
                (he : ¬ P.Mem (u.val.app _ ((tableGen E.ext T).app i e))),
                d.IsCompatibleAt O V _ he ↔ d.IsCompatibleAt O V' _ he := fun e he =>
              PairCylDatum.isCompatibleAt_along_iff O d d ((modelCat E.ext).id _) (fun _ _ => Iff.rfl)
                rfl rfl _ he (hV _ (hmem e))
                (fun i' hi' ε _ => hV _ (Nat.lt_trans (E.relRank_cellFace_lt hΘ P.cx.pres _
                  (P.not_mem_range_of_not_mem he) hi' ε) (hmem e)))
            show (Φ.val W _).bind _ = (Φ.val W _).bind _
            cases Φ.val W _ with
            | none => rfl
            | some x =>
              show (if hV₁ : _ then _ else none) = (if hV₂ : _ then _ else none)
              by_cases h₁ : ∀ {k' : Nat} (e : T.Cells k')
                  (he : (E.preimageMarking hΘ P W u.val
                    (P.not_mem_of_eq (s := ⟨n + 1, E.generated W u.val⟩) hc hz)).IsMark e),
                  d.IsCompatibleAt O V (u.val.app _ ((tableGen E.ext T).app k' e)) he
              · have h₂ : ∀ {k' : Nat} (e : T.Cells k')
                    (he : (E.preimageMarking hΘ P W u.val
                      (P.not_mem_of_eq (s := ⟨n + 1, E.generated W u.val⟩) hc hz)).IsMark e),
                    d.IsCompatibleAt O V' (u.val.app _ ((tableGen E.ext T).app k' e)) he :=
                  fun e he => (hiff e he).mp (h₁ e he)
                -- Compatible at every member: the pulled-back data have the same middle cells.
                refine Eq.trans (dite_eq_left @h₁) (Eq.trans ?_ (dite_eq_left @h₂).symm)
                have hpull : d.pull O u.val _ (fun _ _ => Iff.rfl) V h₁
                    = d.pull O u.val _ (fun _ _ => Iff.rfl) V' h₂ :=
                  MarkingCylDatum.ext rfl rfl (fun e _ =>
                    congrArg (fun t => Option.getD t _) (hV _ (hmem e)))
                have hmor : d.pullMor O u.val _ (fun _ _ => Iff.rfl) V h₁
                    = d.pullMor O u.val _ (fun _ _ => Iff.rfl) V' h₂ :=
                  congrArg (relCyl O _).lift hpull
                exact congrArg (fun t => some (cast (congrArg
                  (fun s : Σ k : Nat, P.cx.model.val.Cell k => Y.val.Cell (s.1 + 1)) hc)
                  (t.app _ x))) hmor
              · have h₂ : ¬ ∀ {k' : Nat} (e : T.Cells k')
                    (he : (E.preimageMarking hΘ P W u.val
                      (P.not_mem_of_eq (s := ⟨n + 1, E.generated W u.val⟩) hc hz)).IsMark e),
                    d.IsCompatibleAt O V' (u.val.app _ ((tableGen E.ext T).app k' e)) he :=
                  fun h₂ => h₁ (fun e he => (hiff e he).mpr (h₂ e he))
                refine Eq.trans (dite_eq_right @h₁) (Eq.symm ?_)
                exact dite_eq_right h₂

/-! ### The fuel lemma -/

/-- The defining equation of the values computed with the bound `f + 1`: none at a cell of `Z_A`,
and one step of the recursion, reading the values computed with the bound `f`, at a cell outside
it. -/
theorem valueAux_succ (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (f : Nat) {k : Nat} (z : P.cx.model.val.Cell k) :
    valueAux hΘ Φ d (f + 1) z
      = (open Classical in if hz : P.Mem z then none
          else valueStep hΘ Φ d (fun z' => valueAux hΘ Φ d f z') z hz
            (E.relNfOf hΘ P.cx.pres ⟨k, z⟩) (E.relNfMap_relNfOf hΘ P.cx.pres ⟨k, z⟩)) := rfl

/-- Step 1 of the proof of `lem:pair-values-unfold`: for every cell `z` of `Z` and all bounds `f`
and `f'` greater than `ρ(z)`, the values at `z` computed with the bound `f` and with the bound `f'`
agree (`rem:pair-values`). The proof is an induction on `f`, through `valueStep_congr_V`. -/
theorem valueAux_eq (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) :
    ∀ (f f' : Nat) {k : Nat} (z : P.cx.model.val.Cell k), E.relRank hΘ P.cx.pres ⟨k, z⟩ < f →
      E.relRank hΘ P.cx.pres ⟨k, z⟩ < f' → valueAux hΘ Φ d f z = valueAux hΘ Φ d f' z := by
  intro f
  induction f with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro f' k z hf hf'
    cases f' with
    | zero => exact absurd hf' (Nat.not_lt_zero _)
    | succ f' =>
      rw [valueAux_succ, valueAux_succ]
      by_cases hz : P.Mem z
      · rw [dite_eq_left hz, dite_eq_left hz]
      · rw [dite_eq_right hz, dite_eq_right hz]
        refine valueStep_congr_V hΘ Φ d z hz (fun x hx => ?_) _ _
        exact ih f' x (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ hf))
          (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ hf'))

/-- At every cell `x` with `ρ(x) < ρ(z)`, the value computed with the bound `ρ(z)` is the value
`d̂(x)`. It is the last sentence of Step 1 of the proof of `lem:pair-values-unfold`: the values that
the recursion reads at `z` are the values of `d`. -/
theorem valueAux_rank_eq_value (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat} (z : P.cx.model.val.Cell k) {i : Nat}
    (x : P.cx.model.val.Cell i)
    (hx : E.relRank hΘ P.cx.pres ⟨i, x⟩ < E.relRank hΘ P.cx.pres ⟨k, z⟩) :
    valueAux hΘ Φ d (E.relRank hΘ P.cx.pres ⟨k, z⟩) x = value hΘ Φ d x :=
  valueAux_eq hΘ Φ d _ _ x hx (Nat.lt_succ_self _)

/-! ### Values on the subcomplex, at attached and at generated cells -/

/-- **No values on the subcomplex** (blueprint `lem:pair-values-unfold` (a)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a filler set
on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`, `Y` a model of `E` and
`d` a cylinder datum for `(Z, A)` in `Y`. For every cell `z` of `Z` that lies in `Z_A`, the value
`d̂(z)` is undefined; in particular `d̂` is undefined at every old cell. -/
theorem value_of_mem (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {k : Nat} {z : P.cx.model.val.Cell k} (hz : P.Mem z) :
    value hΘ Φ d z = none :=
  dite_eq_left hz

/-- **Values at attached cells** (blueprint `lem:pair-values-unfold` (b)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a filler set
on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B` with attached cells
`z_a`, `Y` a model of `E` and `d = (f₀, f₁, x)` a cylinder datum for `(Z, A)` in `Y`. For every index
`a ∉ A`, the value `d̂(z_a)` is defined and equals the component `x_a`. -/
theorem value_cellOf (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) (a : P.cx.pres.Idx) (ha : ¬ P.sub a) :
    value hΘ Φ d (P.cx.pres.cellOf a).2 = some (d.comp a ha) := by
  -- `a` is an attached subterm of `z_a` and `a ∉ A`, so `z_a` lies outside `Z_A`
  -- (`thm:membership` (1)); by injectivity of the value map relative to the base
  -- (`thm:relative-normal-form` (a)) the normal form of `z_a` is `a`.
  have hz : ¬ P.Mem (P.cx.pres.cellOf a).2 := fun hm =>
    ha ((E.mem_iff_attachedSubterms hΘ P (P.cx.pres.cellOf a)).mp hm a
      (PresentedExt.IsSubterm.refl _))
  have hc : E.relNfOf hΘ P.cx.pres ⟨(P.cx.pres.cellOf a).1, (P.cx.pres.cellOf a).2⟩
      = Sum.inr (Sum.inl a) :=
    E.relNfOf_relNfMap hΘ P.cx.pres (Sum.inr (Sum.inl a))
  refine Eq.trans (valueAux_succ hΘ Φ d _ _) ?_
  refine Eq.trans (dite_eq_right hz) ?_
  refine Eq.trans (valueStep_congr_c hΘ Φ d _ _ hz _ (Sum.inr (Sum.inl a)) _ rfl hc) ?_
  exact dite_eq_right ha

open Classical in
/-- **Values at generated cells** (blueprint `lem:pair-values-unfold` (c)). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `O` composition operations on `E`, `Φ` a filler set
on `E` for `O`, `B` a model of `E`, `(Z, A)` a pair over `E` relative to `B`, `Y` a model of `E` and
`d` a cylinder datum for `(Z, A)` in `Y`. Let `T` be a table, `n ≥ 0`, `W ∈ Gen_{T,n}` a generator
(the blueprint's `X`) and `u : D^T → Z` a morphism of models such that `W[u]` lies outside `Z_A`, let
`S' = u⁻¹(Z_A)`, and let `v` be an `(n+2)`-cell of `Y`. Then `d̂(W[u])` is defined and equals `v`
if and only if `Φ` is defined at `(W, S')`, with value `x` say, the values of `d` are compatible
with `d` at `u(e)` for every mark `e` of `S'`, and `v = Cyl(u)(x)`, for the lift `Cyl(u)` of the
datum pulled back along `u` with the values of `d`. The argument `fun _ _ => Iff.rfl` given to
`pullMor` is the hypothesis that `S'` has the cells of `u⁻¹(Z_A)`, which holds by the definition of
`S'`. -/
theorem value_generated (hΘ : IsCompletion Θ) (Φ : FillerSet E O) {B : Mod E.ext}
    {P : ComplexPair E.ext B} {Y : Mod E.ext} (d : PairCylDatum P Y) {T : Table} {n : Nat} (W : E.Gen T n)
    (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model) (hout : ¬ P.Mem (E.generated W u))
    (v : Y.val.Cell (n + 2)) :
    value hΘ Φ d (E.generated W u) = some v ↔
      ∃ (x : (relCyl O (E.preimageMarking hΘ P W u hout)).cx.model.val.Cell (n + 2))
        (_ : Φ.val W (E.preimageMarking hΘ P W u hout) = some x)
        (hV : ∀ {k : Nat} (e : T.Cells k) (he : (E.preimageMarking hΘ P W u hout).IsMark e),
          d.IsCompatibleAt O (value hΘ Φ d) (u.app _ ((tableGen E.ext T).app k e)) he),
        v = (d.pullMor O u _ (fun _ _ => Iff.rfl) (value hΘ Φ d) hV).app _ x := by
  -- The morphism `u` does not factor through `i`, since `W[u]` lies outside `Z_A`; so the normal
  -- form of `W[u]` relative to the base is `(T, n, W, u)`, and by Step 1 the step at `W[u]` reads
  -- the values of `d`.
  have hu : ¬ FactorsThrough P.cx.base u := P.not_factors_of_generated_not_mem W u hout
  have hc : E.relNfOf hΘ P.cx.pres ⟨n + 1, E.generated W u⟩
      = Sum.inr (Sum.inr ⟨T, n, W, ⟨u, hu⟩⟩) :=
    E.relNfOf_relNfMap hΘ P.cx.pres (Sum.inr (Sum.inr ⟨T, n, W, ⟨u, hu⟩⟩))
  have hstep : value hΘ Φ d (E.generated W u)
      = valueStep hΘ Φ d (fun z' => value hΘ Φ d z') (E.generated W u) hout
          (Sum.inr (Sum.inr ⟨T, n, W, ⟨u, hu⟩⟩)) rfl := by
    refine Eq.trans (valueAux_succ hΘ Φ d _ _) ?_
    refine Eq.trans (dite_eq_right hout) ?_
    refine Eq.trans (valueStep_congr_c hΘ Φ d _ _ hout _ (Sum.inr (Sum.inr ⟨T, n, W, ⟨u, hu⟩⟩)) _
      rfl hc) ?_
    exact valueStep_congr_V hΘ Φ d _ hout (fun x hx => valueAux_rank_eq_value hΘ Φ d _ x hx) _ _
  rw [hstep]
  -- Cases: `Φ` undefined at `(W, S')`; defined and the values compatible at every `u(e)`;
  -- defined and not compatible at some `u(e)`.
  show Option.bind (Φ.val W (E.preimageMarking hΘ P W u hout)) _ = some v ↔ _
  cases hΦ : Φ.val W (E.preimageMarking hΘ P W u hout) with
  | none =>
    constructor
    · intro h
      exact absurd h.symm (Option.some_ne_none v)
    · intro h
      refine Exists.elim h (fun x hx => Exists.elim hx (fun hx' _ => ?_))
      exact absurd hx' (fun h' => Option.some_ne_none x h'.symm)
  | some x =>
    show (open Classical in if hV : _ then _ else none) = some v ↔ _
    by_cases hV : ∀ {k : Nat} (e : T.Cells k) (he : (E.preimageMarking hΘ P W u hout).IsMark e),
        d.IsCompatibleAt O (value hΘ Φ d) (u.app _ ((tableGen E.ext T).app k e)) he
    · refine Iff.trans ⟨fun h => Eq.trans (dite_eq_left @hV).symm h,
        fun h => Eq.trans (dite_eq_left @hV) h⟩ ?_
      constructor
      · intro h
        exact ⟨x, rfl, @hV, (Option.some.inj h).symm⟩
      · intro h
        refine Exists.elim h (fun x' hx' => Exists.elim hx' (fun hxx' hrest => ?_))
        have hxe : x = x' := Option.some.inj hxx'
        subst hxe
        refine Exists.elim hrest (fun _ hv => ?_)
        exact congrArg some hv.symm
    · refine Iff.trans ⟨fun h => Eq.trans (dite_eq_right @hV).symm h,
        fun h => Eq.trans (dite_eq_right @hV) h⟩ ?_
      constructor
      · intro h
        exact absurd h.symm (Option.some_ne_none v)
      · intro h
        refine Exists.elim h (fun _ hx' => Exists.elim hx' (fun _ hrest => ?_))
        exact Exists.elim hrest (fun hV' _ => absurd @hV' hV)

end FillerSet

end HomotopyHypothesis.Globular
