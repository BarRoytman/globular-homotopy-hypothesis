import HomotopyHypothesis.PresentedComplexes.FactorBase
import HomotopyHypothesis.PresentedComplexes.NormalForm

/-!
# The normal form of the cells of a relative cell complex over a presented extension

This file formalizes the subsection "The normal form" of the section "Generated cells and the
normal form" (`sec:presentedcomplexes-normalform`) of the blueprint chapter "Complexes over a
presented extension". Throughout, `Θ` is a globular completion, `E` a presented extension over
`Θ`, and `Q` a presentation of a morphism of models `i : X → Y` of `E` as a relative cell complex,
over an arbitrary model `X`. The base of `Y` is the image `im i`. This is the one normal form of
the library: the normal form of the cells of a complex (`thm:presented-normal-form`,
`CellNormalForm.lean`) is its case `X = ∅`.

The file defines the set `G(i)` (`PresentedExt.RelGenIdx`) of the quadruples `(T, n, W, u)` of a
generator `W ∈ Gen_{T,n}` and a morphism of models `u : D^T → Y` that does not factor through `i`,
and the value map relative to the base `val_Q : Cell(X) ⊔ A_Q ⊔ G(i) → Cell(Y)`
(`PresentedExt.relNfMap`); both form `def:relative-normal-form-map`. It proves
`thm:relative-normal-form`: `val_Q` is injective and surjective (`relNfMap_bijective`, part (a)), and
some rank `ρ` on the cells of `Y` vanishes exactly on the cells `i(x)`, decreases from an attached
cell of positive dimension to its source and target, and decreases from a generated cell `W[u]`,
`u` not factoring through `i`, to its members `u(e)`, its source and its target (`exists_relRank`,
part (b)). Both are restated in `Main.lean`, whose restatements the blueprint tags.

Both parts are read off `thm:normal-form` and `thm:normal-form-rank` for a presentation `R` of the
base `λ` (`IsCompletion.normalCellMap_bijective`, `IsCompletion.exists_rank`), through the bridge
`lem:generated-bridge` (`PresentedExt.exists_generated_eq_restrict`, `NormalForm.lean`). The
auxiliary theorems `exists_relBridge` (Steps 1 and 2 of the blueprint proof) and
`exists_relPresentation` (the data the proofs of parts (a) and (b) start from) have no blueprint
node. The formalization departs from the blueprint proof of part (a) in one point, recorded in
`rem:relative-normal-form`: injectivity is proved by comparing two elements of the source of
`val_Q` case by case, rather than through a map between the source of `val_Q` and that of
`nc_{R,Q}`.

## Background

A presented extension `E : PresentedExt Θ` (`PresentedComplexes/Presented.lean`,
`def:presented-extension`) has an underlying globular extension `E.ext`, a base `E.base : Θ → E.ext`
(written `λ`), sets of generators `E.Gen T n` and outputs `E.output W`, an `(n+1)`-cell of `D^T`,
such that the outputs present `λ` (`E.presents`, `def:outputs-present`). For a morphism of models
`u : D^T → Y`, `E.generated W u` is the generated cell `W[u] = u(φ_W)`
(`PresentedComplexes/Generated.lean`, `def:generated-cell`). `IsCompletion Θ` says that `Θ` is a
globular completion (`Globular/Completion.lean`, `def:completion`). A presentation
`Q : RelCellComplex i` of a morphism of models as a relative cell complex (`Models/Complex.lean`,
`def:rel-cell-complex`) has an index set `Q.Idx` (written `A_Q`) and attached cells
`Q.cellOf a = (k, z_a)` (`def:presentation-index`). For a presentation `R : RelCellular E.base` of
`λ` as a relative cellular morphism, `normalCellMap R Q` is the normal-form map
`nc_{R,Q} : Cell(X) ⊔ R_{Γ_R}(Q) → Cell(Y)` (`NormalForm/Cells.lean`, `def:normal-cell-map`), whose
generated indices are the pairs `(g, w)` of a generator `g` of `R` and an element `w` not in the
image of `i`, sent to `φ_g^* w`.
-/
set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- The bridge `lem:generated-bridge`, with the factoring criterion (Steps 1 and 2 of the
blueprint proof of `thm:relative-normal-form`; no blueprint node of its own). Let `Θ` be a globular
completion, `E` a presented extension over `Θ`, `Q` a presentation of `i : X → Y` as a relative
cell complex, `R` a presentation of `λ` as a relative cellular morphism, `g` a generator of `R` and
`W ∈ Gen_{T,n}` a generator of `E` whose output is the image of the cell `φ_g` of `g` under the
comparison of a globular sum structure on the arity `a_g` (`hg`, the condition of
`def:outputs-present` at `g`). Then some map `V : Hom(D^T, Y) → Y(λ(a_g))` is injective and
surjective, has `W[f] = φ_g^* V(f)` and every member `f(e) = λ(c)^* V(f)` for a cell `c` of `Θ` at
`a_g`, and `f` factors through `i` if and only if `V(f)` lies in the image of `i`. -/
theorem PresentedExt.exists_relBridge (hΘ : IsCompletion Θ) (E : PresentedExt Θ) {X Y : Mod E.ext}
    {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) (R : RelCellular E.base) (g : R.tower.Gen)
    {T : Table} {n : Nat} (W : E.Gen T n)
    (hg : ∃ (a : Θ.cat.Obj) (h : (GlobularFunctor.id Θ).obj a = R.genArity g)
      (s : GlobularSumOn Θ a),
      (⟨s.table, R.genSystem.pairDim g,
        (sumCompare ((GlobularFunctor.comp E.base (GlobularFunctor.id Θ)).mapCocone_isColimit
            s.isColimit) (chosenCocone E.ext s.table)).app _
          (E.ext.cat.comp (eqToHom (congrArg E.base.obj h).symm) (R.genSystem.fill g))⟩ :
        Σ T : Table, Σ n : Nat, (tableRep E.ext T).val.Cell (n + 1)) = ⟨T, n, E.output W⟩) :
    ∃ V : (modelCat E.ext).Hom (tableRep E.ext T) Y → Y.val.obj (E.base.obj (R.genArity g)),
      (∀ f, (⟨n + 1, E.generated W f⟩ : Σ k : Nat, Y.val.Cell k)
          = ⟨R.genSystem.pairDim g + 1, Y.val.restrict (R.genSystem.fill g) (V f)⟩) ∧
      (∀ f (k : Nat) (e : T.Cells k), ∃ c : Θ.Cell k (R.genArity g),
          f.app _ ((tableGen E.ext T).app k e) = Y.val.restrict (E.base.cell c) (V f)) ∧
      Function.Injective V ∧ Function.Surjective V ∧
      ∀ f, (FactorsThrough i f) ↔
        ∃ x, i.app _ x = V f := by
  -- Step 1 of the blueprint proof of thm:relative-normal-form: the bridge (lem:generated-bridge)
  -- for the model `Y`; and the injectivity of `i` on cells (lem:presented-cellular (3),
  -- cor:complex-injective).
  refine Exists.elim hg (fun a ha => Exists.elim ha (fun h hh => Exists.elim hh (fun s hs => ?_)))
  refine Exists.elim (E.exists_generated_eq_restrict Y R g a h s W hs) (fun V hV => ?_)
  have hN := hΘ.normalCellMap_bijective R Q
  have hi : ∀ m : Nat, Function.Injective (α := X.val.Cell m) (β := Y.val.Cell m)
      (i.app (E.ext.incl.obj m)) :=
    fun m => (E.isCellular hΘ).relCellComplex_injective Q _
  refine ⟨V, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2, fun f => ⟨fun hf => ?_, fun hx => ?_⟩⟩
  · -- Step 2 of the blueprint proof, "only if": for `f = i ∘ v`, `W[f] = i(W[v])` is an old cell
    -- of `nc_{R,Q}`; were `V(f)` outside `im i`, it would also be the generated cell of
    -- `(g, V(f))`, against the injectivity in thm:normal-form.
    refine Classical.byContradiction (fun hnot => ?_)
    refine Exists.elim hf (fun v hv => ?_)
    have h1 : normalCellMap R Q (Sum.inl ⟨n + 1, E.generated W v⟩)
        = normalCellMap R Q (Sum.inr (Sum.inr ⟨g, ⟨V f, hnot⟩⟩)) := by
      show (⟨n + 1, i.app _ (E.generated W v)⟩ : Σ k : Nat, Y.val.Cell k)
        = ⟨R.genSystem.pairDim g + 1, Y.val.restrict (R.genSystem.fill g) (V f)⟩
      rw [E.app_generated W i v, hv]
      exact hV.1 f
    cases hN.1 h1
  · -- Step 2 of the blueprint proof, "if": every member
    -- `f(e) = λ(c)^* V(f) = λ(c)^* i(x) = i(λ(c)^* x)` lies in `im i`, so `f` factors through `i`
    -- (lem:factor-through-base).
    refine (factors_iff_members_mem_range i hi f).2 (fun k e => ?_)
    refine Exists.elim hx (fun x hx' => Exists.elim (hV.2.1 f k e) (fun c hc => ?_))
    refine ⟨X.val.restrict (E.base.cell c) x, ?_⟩
    refine Eq.trans (i.naturality (E.base.cell c) x) ?_
    rw [hx']
    exact hc.symm


/-- The data the proofs of `thm:relative-normal-form` (a) and (b) start from (the paragraph "First,
a presentation of `λ`" of the blueprint proof; no blueprint node). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` and `Q` a presentation of `i : X → Y` as a relative
cell complex. There are a presentation `R` of `λ` as a relative cellular morphism and a surjection
`e` from the generators of `R` onto the generators of `E` (from `E.presents`) such that the
normal-form map `nc_{R,Q}` is injective and surjective (`thm:normal-form`) and, for every generator
`g` of `R` with `e(g) = W ∈ Gen_{T,n}`, the conclusion of `exists_relBridge` holds. -/
theorem PresentedExt.exists_relPresentation (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    ∃ (R : RelCellular E.base) (e : R.tower.Gen → Σ T : Table, Σ n : Nat, E.Gen T n),
      Function.Surjective e ∧
      (Function.Injective (normalCellMap R Q) ∧ Function.Surjective (normalCellMap R Q)) ∧
      ∀ (g : R.tower.Gen) {T : Table} {n : Nat} (W : E.Gen T n), e g = ⟨T, n, W⟩ →
        ∃ V : (modelCat E.ext).Hom (tableRep E.ext T) Y → Y.val.obj (E.base.obj (R.genArity g)),
          (∀ f, (⟨n + 1, E.generated W f⟩ : Σ k : Nat, Y.val.Cell k)
              = ⟨R.genSystem.pairDim g + 1, Y.val.restrict (R.genSystem.fill g) (V f)⟩) ∧
          (∀ f (k : Nat) (e : T.Cells k), ∃ c : Θ.Cell k (R.genArity g),
              f.app _ ((tableGen E.ext T).app k e) = Y.val.restrict (E.base.cell c) (V f)) ∧
          Function.Injective V ∧ Function.Surjective V ∧
          ∀ f, (FactorsThrough i f) ↔
            ∃ x, i.app _ x = V f := by
  refine Exists.elim E.presents (fun R hR => Exists.elim hR (fun e he => ?_))
  refine ⟨R, e, he.2.1, hΘ.normalCellMap_bijective R Q, fun g T n W heg => ?_⟩
  refine Exists.elim (he.2.2 g) (fun a ha => Exists.elim ha (fun h hh =>
    Exists.elim hh (fun s hs => ?_)))
  exact E.exists_relBridge hΘ Q R g W ⟨a, h, s, Eq.trans hs (congrArg
    (fun t : Σ T : Table, Σ n : Nat, E.Gen T n =>
      (⟨t.1, t.2.1, E.output t.2.2⟩ : Σ T : Table, Σ n : Nat, (tableRep E.ext T).val.Cell (n + 1)))
    heg)⟩

/-- **The generated indices relative to the base** (blueprint `def:relative-normal-form-map` (1)).
For a globular extension `Θ`, a presented extension `E` over `Θ` and a morphism of models
`i : X → Y` of `E`, the set `G(i)` of the quadruples `(T, n, W, u)` of a table `T`, a number
`n ≥ 0`, a generator `W ∈ Gen_{T,n}` and a morphism of models `u : D^T → Y` that does not factor
through `i`, that is, `u ≠ i ∘ v` for every `v : D^T → X`. -/
abbrev PresentedExt.RelGenIdx (E : PresentedExt Θ) {X Y : Mod E.ext}
    (i : (modelCat E.ext).Hom X Y) : Type :=
  Σ T : Table, Σ n : Nat, E.Gen T n × {u : (modelCat E.ext).Hom (tableRep E.ext T) Y //
    ¬ FactorsThrough i u}

/-- **The value map relative to the base** (blueprint `def:relative-normal-form-map` (2)). For a
globular extension `Θ`, a presented extension `E` over `Θ` and a presentation `Q` of a morphism of
models `i : X → Y` of `E` as a relative cell complex, the map
`val_Q : Cell(X) ⊔ A_Q ⊔ G(i) → Cell(Y)` with `val_Q(k, x) = (k, i(x))`, `val_Q(a) = (k, z_a)` and
`val_Q(T, n, W, u) = (n + 1, W[u])`. Here `Cell(X)` is the set of pairs `(k, x)` of a number `k` and
a `k`-cell `x`, and `⊔` is a nested sum type. -/
def PresentedExt.relNfMap (E : PresentedExt Θ) {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y}
    (Q : RelCellComplex i) :
    Sum (Σ k : Nat, X.val.Cell k) (Sum Q.Idx (E.RelGenIdx i)) → Σ k : Nat, Y.val.Cell k
  | Sum.inl ⟨k, x⟩ => ⟨k, i.app _ x⟩
  | Sum.inr (Sum.inl a) => Q.cellOf a
  | Sum.inr (Sum.inr ⟨_, n, W, u⟩) => ⟨n + 1, E.generated W u.val⟩

/-- **The normal form relative to the base**, part (a) (blueprint `thm:relative-normal-form` (a);
restated in `Main.lean`). Let `Θ` be a globular completion, `E` a presented extension over `Θ` and
`Q` a presentation of a morphism of models `i : X → Y` of `E` as a relative cell complex. Then the
value map `val_Q` is injective and surjective: every cell of `Y` is exactly one of `i(x)` for a
unique cell `x` of `X`, the attached cell `z_a` of a unique index `a`, or a generated cell `W[u]`
for unique `T`, `n`, `W ∈ Gen_{T,n}` and `u : D^T → Y` not factoring through `i`. -/
theorem PresentedExt.relNfMap_bijective (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    Function.Injective (E.relNfMap Q) ∧ Function.Surjective (E.relNfMap Q) := by
  -- Step 3 of the blueprint proof, part (a). A presentation `R` of `λ`, the bijectivity of
  -- `nc_{R,Q}` (thm:normal-form) and the bridge of Steps 1 and 2 (`exists_relPresentation`).
  -- Injectivity is proved by comparing two elements of the source of `val_Q` case by case
  -- (rem:relative-normal-form).
  refine Exists.elim (E.exists_relPresentation hΘ Q) (fun R hR => Exists.elim hR (fun e he => ?_))
  have hN := he.2.1
  have key := he.2.2
  -- Two generated cells `φ_g^* w` and `φ_{g'}^* w'` of `nc_{R,Q}` are equal only if
  -- `(g, w) = (g', w')`.
  have hgen : ∀ (g g' : R.tower.Gen) (w : Y.val.obj (E.base.obj (R.genArity g)))
      (w' : Y.val.obj (E.base.obj (R.genArity g'))) (hw : ¬ ∃ x, i.app _ x = w)
      (hw' : ¬ ∃ x, i.app _ x = w'),
      (⟨R.genSystem.pairDim g + 1, Y.val.restrict (R.genSystem.fill g) w⟩ :
          Σ k : Nat, Y.val.Cell k)
        = ⟨R.genSystem.pairDim g' + 1, Y.val.restrict (R.genSystem.fill g') w'⟩ →
      (⟨g, w⟩ : Σ g : R.tower.Gen, Y.val.obj (E.base.obj (R.genArity g))) = ⟨g', w'⟩ := by
    intro g g' w w' hw hw' hww
    have h2 := Sum.inr.inj (Sum.inr.inj (hN.1 (a₁ := Sum.inr (Sum.inr ⟨g, ⟨w, hw⟩⟩))
      (a₂ := Sum.inr (Sum.inr ⟨g', ⟨w', hw'⟩⟩)) hww))
    exact congrArg (fun p : (Σ g : R.tower.Gen,
          {w : Y.val.obj (E.base.obj (R.genArity g)) // ¬ ∃ x, i.app _ x = w}) =>
        (⟨p.1, p.2.val⟩ : Σ g : R.tower.Gen, Y.val.obj (E.base.obj (R.genArity g)))) h2
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · -- Injectivity, case by case.
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Sum.inl.inj (hN.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) hxy))
      | inr y =>
        cases y with
        | inl b => cases hN.1 (a₁ := Sum.inl x) (a₂ := Sum.inr (Sum.inl b)) hxy
        | inr t =>
          refine Exists.elim (he.1 ⟨t.1, t.2.1, t.2.2.1⟩) (fun g heg => ?_)
          refine Exists.elim (key g t.2.2.1 heg) (fun V hV => ?_)
          have hw : ¬ ∃ x, i.app _ x = V t.2.2.2.val :=
            fun hx => t.2.2.2.property ((hV.2.2.2.2 t.2.2.2.val).2 hx)
          cases hN.1 (a₁ := Sum.inl x) (a₂ := Sum.inr (Sum.inr ⟨g, ⟨V t.2.2.2.val, hw⟩⟩))
            (Eq.trans hxy (hV.1 t.2.2.2.val))
    | inr x =>
      cases x with
      | inl a =>
        cases y with
        | inl y => cases hN.1 (a₁ := Sum.inr (Sum.inl a)) (a₂ := Sum.inl y) hxy
        | inr y =>
          cases y with
          | inl b =>
            exact congrArg (fun c => Sum.inr (Sum.inl c)) (Sum.inl.inj (Sum.inr.inj
              (hN.1 (a₁ := Sum.inr (Sum.inl a)) (a₂ := Sum.inr (Sum.inl b)) hxy)))
          | inr t =>
            refine Exists.elim (he.1 ⟨t.1, t.2.1, t.2.2.1⟩) (fun g heg => ?_)
            refine Exists.elim (key g t.2.2.1 heg) (fun V hV => ?_)
            have hw : ¬ ∃ x, i.app _ x = V t.2.2.2.val :=
              fun hx => t.2.2.2.property ((hV.2.2.2.2 t.2.2.2.val).2 hx)
            cases hN.1 (a₁ := Sum.inr (Sum.inl a))
              (a₂ := Sum.inr (Sum.inr ⟨g, ⟨V t.2.2.2.val, hw⟩⟩)) (Eq.trans hxy (hV.1 t.2.2.2.val))
      | inr t =>
        refine Exists.elim (he.1 ⟨t.1, t.2.1, t.2.2.1⟩) (fun g heg => ?_)
        refine Exists.elim (key g t.2.2.1 heg) (fun V hV => ?_)
        have hw : ¬ ∃ x, i.app _ x = V t.2.2.2.val :=
          fun hx => t.2.2.2.property ((hV.2.2.2.2 t.2.2.2.val).2 hx)
        cases y with
        | inl y =>
          cases hN.1 (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inr ⟨g, ⟨V t.2.2.2.val, hw⟩⟩))
            (Eq.trans hxy.symm (hV.1 t.2.2.2.val))
        | inr y =>
          cases y with
          | inl b =>
            cases hN.1 (a₁ := Sum.inr (Sum.inl b))
              (a₂ := Sum.inr (Sum.inr ⟨g, ⟨V t.2.2.2.val, hw⟩⟩))
              (Eq.trans hxy.symm (hV.1 t.2.2.2.val))
          | inr t' =>
            refine Exists.elim (he.1 ⟨t'.1, t'.2.1, t'.2.2.1⟩) (fun g' heg' => ?_)
            refine Exists.elim (key g' t'.2.2.1 heg') (fun V' hV' => ?_)
            have hw' : ¬ ∃ x, i.app _ x = V' t'.2.2.2.val :=
              fun hx => t'.2.2.2.property ((hV'.2.2.2.2 t'.2.2.2.val).2 hx)
            -- the generators agree: `g = g'`, hence the triples `(T, n, W)` agree
            have h1 := hgen g g' _ _ hw hw'
              (Eq.trans (hV.1 t.2.2.2.val).symm (Eq.trans hxy (hV'.1 t'.2.2.2.val)))
            have hg : g = g' := (Sigma.mk.inj h1).1
            subst hg
            cases t with
            | mk T t =>
              cases t with
              | mk n t =>
                cases t with
                | mk W u =>
                  cases t' with
                  | mk T' t' =>
                    cases t' with
                    | mk n' t' =>
                      cases t' with
                      | mk W' u' =>
                        have h2 := Sigma.mk.inj (Eq.trans heg.symm heg')
                        have hT : T = T' := h2.1
                        subst hT
                        have h3 := Sigma.mk.inj (eq_of_heq h2.2)
                        have hn : n = n' := h3.1
                        subst hn
                        have hW : W = W' := eq_of_heq h3.2
                        subst hW
                        -- the morphisms agree, by the injectivity of `V`
                        have hw'' : ¬ ∃ x, i.app _ x = V u'.val :=
                          fun hx => u'.property ((hV.2.2.2.2 u'.val).2 hx)
                        have h4 := hgen g g (V u.val) (V u'.val) hw hw''
                          (Eq.trans (hV.1 u.val).symm (Eq.trans hxy (hV.1 u'.val)))
                        have hu : u = u' := Subtype.ext (hV.2.2.1 (eq_of_heq (Sigma.mk.inj h4).2))
                        subst hu
                        rfl
  · -- Surjectivity.
    refine Exists.elim (hN.2 z) (fun c hc => ?_)
    cases c with
    | inl x => exact ⟨Sum.inl x, hc⟩
    | inr c =>
      cases c with
      | inl a => exact ⟨Sum.inr (Sum.inl a), hc⟩
      | inr p =>
        refine Exists.elim (key p.1 (e p.1).2.2 rfl) (fun V hV => ?_)
        refine Exists.elim (hV.2.2.2.1 p.2.val) (fun f hf => ?_)
        have hnf : ¬ FactorsThrough i f :=
          fun hv => p.2.property (Eq.subst (motive := fun w => ∃ x, i.app _ x = w) hf
            ((hV.2.2.2.2 f).1 hv))
        refine ⟨Sum.inr (Sum.inr ⟨(e p.1).1, (e p.1).2.1, (e p.1).2.2, ⟨f, hnf⟩⟩), ?_⟩
        refine Eq.trans (hV.1 f) (Eq.trans ?_ hc)
        exact congrArg (fun v => (⟨R.genSystem.pairDim p.1 + 1,
          Y.val.restrict (R.genSystem.fill p.1) v⟩ : Σ k : Nat, Y.val.Cell k)) hf

/-- **The rank relative to the base**, existence (blueprint `thm:relative-normal-form` (b);
restated in `Main.lean`). Let `Θ` be a globular completion, `E` a presented extension over `Θ` and
`Q` a presentation of a morphism of models `i : X → Y` of `E` as a relative cell complex, with
attached cells `z_a`. There is a function `ρ : Cell(Y) → ℕ` such that: (1) `ρ(y) = 0` if and only
if `y = i(x)` for some cell `x` of `X`; (2) for every index `a` with `Q.cellOf a = (m + 1, y)`,
`ρ(s(y)) < ρ(y)` and `ρ(t(y)) < ρ(y)`; (3) for every table `T`, every `n`, every `W ∈ Gen_{T,n}`
and every `u : D^T → Y` that does not factor through `i`, `ρ(u(e)) < ρ(W[u])` for every cell `e`
of `[T]`, and `ρ(s(W[u])) < ρ(W[u])`, `ρ(t(W[u])) < ρ(W[u])`. -/
theorem PresentedExt.exists_relRank (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {X Y : Mod E.ext} {i : (modelCat E.ext).Hom X Y} (Q : RelCellComplex i) :
    ∃ ρ : (Σ k : Nat, Y.val.Cell k) → Nat,
      (∀ (k : Nat) (y : Y.val.Cell k), ρ ⟨k, y⟩ = 0 ↔ ∃ x : X.val.Cell k, i.app _ x = y) ∧
      (∀ (a : Q.Idx) (m : Nat) (y : Y.val.Cell (m + 1)), Q.cellOf a = ⟨m + 1, y⟩ →
        ρ ⟨m, Y.val.src y⟩ < ρ ⟨m + 1, y⟩ ∧ ρ ⟨m, Y.val.tgt y⟩ < ρ ⟨m + 1, y⟩) ∧
      ∀ (T : Table) (n : Nat) (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) Y),
        (¬ FactorsThrough i u) →
        (∀ (k : Nat) (e : T.Cells k),
          ρ ⟨k, u.app _ ((tableGen E.ext T).app k e)⟩ < ρ ⟨n + 1, E.generated W u⟩) ∧
        ρ ⟨n, Y.val.src (E.generated W u)⟩ < ρ ⟨n + 1, E.generated W u⟩ ∧
        ρ ⟨n, Y.val.tgt (E.generated W u)⟩ < ρ ⟨n + 1, E.generated W u⟩ := by
  -- Step 4 of the blueprint proof, part (b): a rank of thm:normal-form-rank for a presentation `R`
  -- of `λ` and `Q`.
  refine Exists.elim (E.exists_relPresentation hΘ Q) (fun R hR => Exists.elim hR (fun e he => ?_))
  refine Exists.elim (hΘ.exists_rank R Q).2 (fun ρ hρ => ⟨ρ, hρ.1, hρ.2.1, fun T n W u hu => ?_⟩)
  -- `W = e(g)`, `W[u] = φ_g^* V(u)` with `V(u)` outside `im i` (`u` does not factor, Step 2), and
  -- the members of `W[u]` are the cells `λ(c)^* V(u)` (Step 1).
  refine Exists.elim (he.1 ⟨T, n, W⟩) (fun g heg => ?_)
  refine Exists.elim (he.2.2 g W heg) (fun V hV => ?_)
  have hw : ¬ ∃ x, i.app _ x = V u := fun hx => hu ((hV.2.2.2.2 u).2 hx)
  have h1 := Sigma.mk.inj (hV.1 u)
  have hn : n = R.genSystem.pairDim g := Nat.succ.inj h1.1
  subst hn
  have hX : E.generated W u = Y.val.restrict (R.genSystem.fill g) (V u) := eq_of_heq h1.2
  have hr := hρ.2.2 g (V u) hw
  -- The inequalities of thm:normal-form-rank (b) (3), read through this equation.
  rw [hX]
  refine ⟨fun k e' => ?_, hr.2.1, hr.2.2⟩
  refine Exists.elim (hV.2.1 u k e') (fun c hc => ?_)
  rw [hc]
  exact hr.1 k c

end HomotopyHypothesis.Globular
