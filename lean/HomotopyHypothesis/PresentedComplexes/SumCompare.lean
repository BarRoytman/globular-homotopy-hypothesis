import HomotopyHypothesis.PresentedComplexes.Representables
import HomotopyHypothesis.Prerequisites.FiniteSets

/-!
# The comparison of two globular sums of a table, fillers at representables, and the finiteness
# of the cells of a table

Let `E` be a globular extension and `T` a table of width `k` with long labels `a_0, …, a_k`. For a
globular sum `c` of `T` in `E` with vertex `Z` and a cocone `c'` under `ι ∘ Δ_T` with vertex `Z'`,
this file defines the comparison `ζ_{c,c'} : y(Z) → y(Z')`, the morphism of models named through
`c` by the family `(c'_{L_0}, …, c'_{L_k})` of the legs of `c'` at the long vertices. It proves
that `ζ_{c,c'}` sends the generating cell `c_♯(e)` to `c'_♯(e)` for every cell `e` of `[T]`; that
`ζ_{c',c''} ∘ ζ_{c,c'} = ζ_{c,c''}` when `c` and `c'` are globular sums, and that `ζ_{c,c}` is the
identity; and that `ζ_{c,c'}` sends a cell `y` of `y(Z)` to `h ∘ y`, for the mediating morphism
`h : Z → Z'`. It then defines models with fillers, proves that the representable model on every
object of a globular extension with fillers has fillers, and proves that a tabular globular
extension has fillers as soon as every parallel pair of cells of its representables has a filler. The last part of the file proves that a table has
finitely many cells, of all dimensions together.

The file formalizes the second part of the blueprint section "Representables of tables"
(`sec:presentedcomplexes-representables`): `def:globular-sum-comparison` (`sumCompare`),
`lem:globular-sum-comparison` (`sumCompare_tableCell`, `sumCompare_comp`, `sumCompare_self`),
`lem:globular-sum-comparison-desc` (`sumCompare_leg`, `sumCompare_app`), `def:model-fillers`
(`HasCellFillers`), `lem:representable-fillers` (`hasCellFillers_yonedaModel`),
`lem:fillers-of-representables` (`hasFillers_iff_representables`), `lem:finite-set-image`
(`IsFinite.of_surjective`) and `lem:table-cells-finite` (`Table.isFinite_cells`). The isomorphism
of `rem:globular-sum-comparison` is not stated as a separate result. The lemmas
`parallel_yonedaModel` and `parallel_of_yonedaModel` have no blueprint label: they identify the
parallel `m`-cells of `E` at an object `Z` with the parallel `m`-cells of the representable model
`y(Z)`, which the blueprint does without comment, and are used here, in `OneStep.lean` and in the
chapter "Ara coherators".

The comparison lemmas are proved as in the blueprint. The proof of `lem:table-cells-finite`
departs from the blueprint proof, which covers the cells by finitely many sets `R_{i,n}` of at most
three elements and uses `lem:finite-set-small` and `lem:finite-set-unions`. The formal proof names
every cell by a triple `(i, n, ε)` of a position `i ≤ k`, a natural number `n ≤ dim T` and a label
`ε ∈ {σ, τ}`: the triple names the face `ε_{n,a_i}^* m_i` when `n < a_i`, and the main disk `m_i`
otherwise. The set of these triples is a product of three finite sets, finite by the auxiliary
lemmas `IsFinite.prod`, `isFinite_fin` and `Globe.isFinite_face`, which have no blueprint label;
every cell is named by a triple, and `lem:finite-set-image` concludes. The main disk `m_i` is named
by the triple `(i, a_i, σ)`, so no third symbol for the identity of `D_{a_i}` is needed.

The main declarations are `sumCompare` with its five lemmas, `hasCellFillers_yonedaModel`,
`hasFillers_iff_representables` and `Table.isFinite_cells`. The proof of
`hasFillers_iff_representables` follows the blueprint: the condition is necessary by the
definition of having fillers; conversely, a parallel pair at the vertex of a globular sum `c` of `T`
is moved by `ζ_{c,c̄}` to the chosen cocone `c̄`, filled there, and moved back by `ζ_{c̄,c}`.

## Background

In this chapter a globular sum of `T` in `E` is a colimit cocone under `ι ∘ Δ_T`. In Lean it is a
cocone `c : Cocone (Functor.comp E.incl T.functor)` together with a proof `hc : IsColimit c`, and
`hc.desc c'` is the mediating morphism `desc_c(c')` from `c` to a cocone `c'` (`def:colimit`). The
positions of `T` are the elements `i` of `Fin (T.width + 1)`, the long vertex `L_i` is `Sum.inl i`,
and `c.leg (Sum.inl i)` is the leg `c_{L_i} : ι(D_{a_i}) → Z`. The representable model `y(Z)` on
an object `Z` of `E` is `yonedaModel E Z` (`Models/Model.lean`, `def:representable-model`); its
`n`-cells are the `n`-cells `ι(D_n) → Z` of `E` at `Z` (`E.Cell n Z`), and `u.app _ x` is the value
`u(x)` of a morphism of models `u` at such a cell `x`. For a cocone `c` with vertex `Z` and a cell
`e = [X, y]` of `[T]`, `tableCell c e` is the generating cell `c_♯(e) = c_X ∘ ι(y)`
(`Globular/TableCell.lean`, `def:table-cell-map`). For a globular sum `c` and a family `y` over `T`
in a model `Y`, `familyMap hc Y y hy` is the morphism of models `⟨y⟩_c : y(Z) → Y` named by `y`
(`PresentedComplexes/Representables.lean`, `def:family-morphism`), the unique one sending `c_{L_i}`
to `y_i` for every position `i`. A set `V` is finite (`IsFinite V`, `Prerequisites/Free.lean`,
`def:finite-set`) when every family of natural numbers indexed by `V` has an upper bound.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### The comparison of two globular sums -/

/-- The comparison of two globular sums (`def:globular-sum-comparison`). Let `T` be a table of
width `k`, `c` a globular sum of `T` in `E` with vertex `Z`, and `c'` a cocone under `ι ∘ Δ_T` with
vertex `Z'`. The comparison is the morphism of models
`ζ_{c,c'} = ⟨c'_{L_0}, …, c'_{L_k}⟩_c : y(Z) → y(Z')`
named through `c` by the legs of `c'` at the long vertices. These legs form a family over `T` in
`y(Z')`, as the images of the legs of `c'` under the identity of `y(Z')`. -/
noncomputable def sumCompare {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (c' : Cocone (Functor.comp E.incl T.functor)) :
    (modelCat E).Hom (yonedaModel E c.pt) (yonedaModel E c'.pt) :=
  familyMap hc (yonedaModel E c'.pt) (fun i => c'.leg (Sum.inl i))
    (isFamily_legs (yonedaModel E c'.pt) ((modelCat E).id (yonedaModel E c'.pt)))

/-- The comparison on legs (`lem:globular-sum-comparison-desc` (a)). Let `T` be a table of width
`k`, `c` a globular sum of `T` in `E` and `c'` a cocone under `ι ∘ Δ_T`. For every position
`i ≤ k`, `ζ_{c,c'}(c_{L_i}) = c'_{L_i}`. -/
theorem sumCompare_leg {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (c' : Cocone (Functor.comp E.incl T.functor)) (i : Fin (T.width + 1)) :
    (sumCompare hc c').app _ (c.leg (Sum.inl i)) = c'.leg (Sum.inl i) :=
  familyMap_leg hc _ _ _ i

/-- The comparison is the identity on generating cells (`lem:globular-sum-comparison` (a)). Let
`T` be a table, `c` a globular sum of `T` in `E` and `c'` a cocone under `ι ∘ Δ_T`. For every
`n ≥ 0` and every `n`-cell `e` of `[T]`, `ζ_{c,c'}(c_♯(e)) = c'_♯(e)`. -/
theorem sumCompare_tableCell {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (c' : Cocone (Functor.comp E.incl T.functor)) {n : Nat} (e : T.Cells n) :
    (sumCompare hc c').app _ (tableCell c e) = tableCell c' e := by
  have h : T.familyHom (globCells (yonedaModel E c'.pt).val) (fun i => c'.leg (Sum.inl i))
      (isFamily_legs (yonedaModel E c'.pt) ((modelCat E).id (yonedaModel E c'.pt)))
      = tableCellHom c' :=
    -- The morphism of globular sets `[T] → y(Z')` named by the legs of `c'` is `c'_♯`: both send
    -- the main disk `m_i` to `c'_{L_i}` (`lem:table-family-hom`, `lem:table-cell-leg`).
    T.hom_ext_disk _ _ (fun i => Eq.trans
      (T.familyHom_disk (globCells (yonedaModel E c'.pt).val) (fun i => c'.leg (Sum.inl i))
        (isFamily_legs (yonedaModel E c'.pt) ((modelCat E).id (yonedaModel E c'.pt))) i)
      (tableCell_leg c' i).symm)
  exact Eq.trans (familyMap_tableCell hc _ _ _ e) (PresheafHom.congr_app h n e)

/-- Comparisons compose (`lem:globular-sum-comparison` (b)). Let `T` be a table, `c` and `c'`
globular sums of `T` in `E`, and `c''` a cocone under `ι ∘ Δ_T`. Then
`ζ_{c',c''} ∘ ζ_{c,c'} = ζ_{c,c''}`. -/
theorem sumCompare_comp {T : Table} {c c' : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (hc' : IsColimit c') (c'' : Cocone (Functor.comp E.incl T.functor)) :
    (modelCat E).comp (sumCompare hc' c'') (sumCompare hc c') = sumCompare hc c'' := by
  -- Both sides send each leg `c_{L_i}` to `c''_{L_i}`.
  refine hom_ext_legs hc _ _ (fun i => ?_)
  show (sumCompare hc' c'').app _ ((sumCompare hc c').app _ (c.leg (Sum.inl i)))
    = (sumCompare hc c'').app _ (c.leg (Sum.inl i))
  rw [sumCompare_leg hc c' i, sumCompare_leg hc' c'' i, sumCompare_leg hc c'' i]

/-- The comparison of a globular sum with itself is the identity (`lem:globular-sum-comparison`
(b), last sentence). For a table `T` and a globular sum `c` of `T` in `E` with vertex `Z`,
`ζ_{c,c}` is the identity of `y(Z)`. -/
theorem sumCompare_self {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) : sumCompare hc c = (modelCat E).id (yonedaModel E c.pt) :=
  hom_ext_legs hc _ _ (fun i => sumCompare_leg hc c i)

/-- The comparison on cells (`lem:globular-sum-comparison-desc` (b)). Let `T` be a table, `c` a
globular sum of `T` in `E` with vertex `Z`, `c'` a cocone under `ι ∘ Δ_T` with vertex `Z'`, and
`h = desc_c(c') : Z → Z'` the mediating morphism. For every `n ≥ 0` and every `n`-cell
`y : ι(D_n) → Z` of `E` at `Z`, `ζ_{c,c'}(y) = h ∘ y`; that is, `ζ_{c,c'} = y(h)`. -/
theorem sumCompare_app {T : Table} {c : Cocone (Functor.comp E.incl T.functor)}
    (hc : IsColimit c) (c' : Cocone (Functor.comp E.incl T.functor)) {n : Nat}
    (y : E.Cell n c.pt) : (sumCompare hc c').app _ y = E.cat.comp (hc.desc c') y := by
  -- `ζ_{c,c'}` and `y(h)` both send each leg `c_{L_i}` to `c'_{L_i}`.
  have h : sumCompare hc c' = yonedaMap (hc.desc c') :=
    hom_ext_legs hc _ _ (fun i => Eq.trans (sumCompare_leg hc c' i)
      (hc.desc_leg c' (Sum.inl i)).symm)
  exact PresheafHom.congr_app h _ y

/-! ### Models with fillers -/

/-- **Models with fillers** (blueprint `def:model-fillers`). A model `Y` of `E` has fillers if every
parallel pair of cells of `Y` has a filler: for every `n ≥ 0` and all parallel `n`-cells `c`, `c'`
of `Y` (`def:presheaf-parallel`) there is an `(n+1)`-cell `h` of `Y` with `src(h) = c` and
`tgt(h) = c'`. -/
def HasCellFillers (Y : Mod E) : Prop :=
  ∀ (n : Nat) (c c' : Y.val.Cell n), Y.val.Parallel n c c' →
    ∃ h : Y.val.Cell (n + 1), Y.val.src h = c ∧ Y.val.tgt h = c'

end HomotopyHypothesis.Model

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}

/-! ### Fillers at representables -/

/-- Parallel `m`-cells of `E` at an object `Z` are parallel `m`-cells of the representable model
`y(Z)`, whose `m`-cells are the `m`-cells of `E` at `Z`: the conditions of `def:parallel-pair` and
`def:presheaf-parallel` coincide there. It has no blueprint label, since the blueprint uses this
identification without comment. -/
theorem parallel_yonedaModel {Z : E.cat.Obj} :
    ∀ (m : Nat) (y y' : E.Cell m Z), Parallel E m y y' → (yonedaModel E Z).val.Parallel m y y'
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => h

/-- The converse of `parallel_yonedaModel`: parallel `m`-cells of the representable model `y(Z)`
are parallel `m`-cells of `E` at `Z`. It has no blueprint label. -/
theorem parallel_of_yonedaModel {Z : E.cat.Obj} :
    ∀ (m : Nat) (y y' : E.Cell m Z), (yonedaModel E Z).val.Parallel m y y' → Parallel E m y y'
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => h

/-- **Representable models have fillers** (blueprint `lem:representable-fillers`). Let `E` be a
globular extension with fillers (`hE`). For every object `Z` of `E`, the representable model `y(Z)`
has fillers. The `n`-cells of `y(Z)` are the `n`-cells of `E` at `Z`, with the same sources and
targets, so a parallel pair of cells of `y(Z)` is a parallel pair of `E` (`parallel_of_yonedaModel`)
and its filler is the wanted cell. -/
theorem hasCellFillers_yonedaModel (hE : HasFillers E) (Z : E.cat.Obj) :
    HasCellFillers (yonedaModel E Z) := by
  intro n c c' hp
  refine Nonempty.elim (hE ⟨n, Z, c, c', parallel_of_yonedaModel n c c' hp⟩) (fun f => ?_)
  exact ⟨f.cell, f.is_filler.left, f.is_filler.right⟩

/-- **Fillers at representables suffice** (blueprint `lem:fillers-of-representables`). Let `E` be a
tabular globular extension. Then `E` has fillers if and only if, for every table `U`, every `m ≥ 0`
and every pair `(y, y')` of parallel `m`-cells of `E` at the vertex `|U|_E` of the chosen cocone of
`U`, the parallel pair `(y, y')` has a filler. The condition is necessary by the definition of
having fillers (`def:has-fillers`) at the object `|U|_E`. -/
theorem hasFillers_iff_representables {E : GlobularExtension} (hE : IsTabular E) :
    HasFillers E ↔ ∀ (U : Table) (m : Nat) (y y' : E.Cell m (chosenCocone E U).pt)
      (hp : Parallel E m y y'), Nonempty (Filler E ⟨m, (chosenCocone E U).pt, y, y', hp⟩) := by
  -- Necessity: the definition of having fillers at the object `|U|_E`.
  refine ⟨fun h U m y y' hp => h ⟨m, (chosenCocone E U).pt, y, y', hp⟩, fun h p => ?_⟩
  cases p with
  | mk n Z s t hpar =>
    -- `Z` is the vertex of a globular sum `c` of some table `U`; write `c̄` for the chosen cocone
    -- of `U`. The cells `ζ_{c,c̄}(s)` and `ζ_{c,c̄}(t)` are parallel (`lem:presheaf-map-parallel`).
    refine Exists.elim (hE Z) (fun U hU => Exists.elim hU (fun c hc => ?_))
    have hpt : c.pt = Z := hc.right
    subst hpt
    have hpar' : Parallel E n ((sumCompare hc.left (chosenCocone E U)).app _ s)
        ((sumCompare hc.left (chosenCocone E U)).app _ t) :=
      parallel_of_yonedaModel n _ _ (Presheaf.map_parallel (sumCompare hc.left (chosenCocone E U)) n
        s t (parallel_yonedaModel n s t hpar))
    -- `ζ_{c̄,c} ∘ ζ_{c,c̄} = ζ_{c,c} = id` (`lem:globular-sum-comparison` (b)).
    have hback : ∀ z : E.Cell n c.pt,
        (sumCompare (chosenCocone_isColimit E U) c).app _ ((sumCompare hc.left (chosenCocone E U)).app _ z)
          = z := by
      intro z
      have h1 := PresheafHom.congr_app (sumCompare_comp hc.left (chosenCocone_isColimit E U) c) _ z
      rw [sumCompare_self] at h1
      exact h1
    -- The image `ζ_{c̄,c}(f)` of a filler `f` at `|U|_E` fills `(s, t)`
    -- (`lem:presheaf-map-src-tgt`).
    refine Nonempty.elim (h U n _ _ hpar') (fun f => ⟨⟨(sumCompare (chosenCocone_isColimit E U) c).app _ f.cell,
      ?_, ?_⟩⟩)
    · exact Eq.trans (Presheaf.map_src (sumCompare (chosenCocone_isColimit E U) c) f.cell).symm
        (Eq.trans (congrArg ((sumCompare (chosenCocone_isColimit E U) c).app _) f.is_filler.left)
          (hback s))
    · exact Eq.trans (Presheaf.map_tgt (sumCompare (chosenCocone_isColimit E U) c) f.cell).symm
        (Eq.trans (congrArg ((sumCompare (chosenCocone_isColimit E U) c).app _) f.is_filler.right)
          (hback t))

end HomotopyHypothesis.Globular

/-! ### Finiteness of the cells of a table -/

namespace HomotopyHypothesis.CategoryTheory

/-- Surjective images of finite sets are finite (`lem:finite-set-image`). Let `V` and `W` be
sets with `V` finite, and `f : V → W` a surjective map. Then `W` is finite. -/
theorem IsFinite.of_surjective {V W : Type} (hV : IsFinite V) (f : V → W)
    (hf : Function.Surjective f) : IsFinite W := by
  intro g
  refine Exists.elim (hV (fun v => g (f v))) (fun N hN => ⟨N, fun w => ?_⟩)
  refine Exists.elim (hf w) (fun v hv => ?_)
  rw [← hv]
  exact hN v

/-- A product of two finite sets is finite: if `V` and `W` are finite, so is `V × W`. It serves
the proof of `Table.isFinite_cells`. For a family `g` on `V × W`, a bound of the family of chosen
bounds `N_v` of `w ↦ g(v, w)` bounds `g`. -/
theorem IsFinite.prod {V W : Type} (hV : IsFinite V) (hW : IsFinite W) : IsFinite (V × W) := by
  intro g
  have hb : ∀ v : V, ∃ N : Nat, ∀ w : W, g (v, w) ≤ N := fun v => hW (fun w => g (v, w))
  refine Exists.elim (hV (fun v => Classical.choose (hb v))) (fun M hM => ⟨M, fun p => ?_⟩)
  have h₁ : g (p.1, p.2) ≤ Classical.choose (hb p.1) := Classical.choose_spec (hb p.1) p.2
  exact Nat.le_trans h₁ (hM p.1)

/-- The set `{0, …, k - 1}` is finite, since the sum of a family of natural numbers indexed by it
bounds the family (`lem:zigzag-bound`). It serves the proof of `Table.isFinite_cells`. -/
theorem isFinite_fin (k : Nat) : IsFinite (Fin k) :=
  fun g => ⟨Zigzag.finBound k g, Zigzag.le_finBound k g⟩

end HomotopyHypothesis.CategoryTheory

namespace HomotopyHypothesis.Globular.Globe

open CategoryTheory

/-- The set `{σ, τ}` of the two labels is finite, since `g(σ) + g(τ)` bounds a family `g` of
natural numbers on it. It serves the proof of `Table.isFinite_cells`. -/
theorem isFinite_face : IsFinite Face := by
  intro g
  refine ⟨g Face.sigma + g Face.tau, fun e => ?_⟩
  cases e with
  | sigma => exact Nat.le_add_right (g Face.sigma) (g Face.tau)
  | tau => exact Nat.le_add_left (g Face.tau) (g Face.sigma)

end HomotopyHypothesis.Globular.Globe

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- A table has finitely many cells (`lem:table-cells-finite`). For a table `T`, the set of pairs
`(n, x)` of a natural number `n` and an `n`-cell `x` of `[T]` is finite. Lean writes this set as
the type `Σ n, T.Cells n` of dependent pairs, so that cells of different dimensions are different
elements. -/
theorem Table.isFinite_cells (T : Table) : IsFinite (Σ n : Nat, T.Cells n) := by
  -- Step 1: the finite set of triples `(i, n, ε)` with `i ≤ k`, `n ≤ dim T` and `ε ∈ {σ, τ}`.
  have hV : IsFinite (Fin (T.width + 1) × (Fin (T.dim + 1) × Globe.Face)) :=
    IsFinite.prod (isFinite_fin (T.width + 1))
      (IsFinite.prod (isFinite_fin (T.dim + 1)) Globe.isFinite_face)
  -- Step 2: the triple `(i, n, ε)` names the face `ε_{n,a_i}^* m_i` when `n < a_i`, and the main
  -- disk `m_i` otherwise.
  let f : Fin (T.width + 1) × (Fin (T.dim + 1) × Globe.Face) → Σ n : Nat, T.Cells n :=
    fun v => if h : v.2.1.val < T.label (Sum.inl v.1)
      then ⟨v.2.1.val, gsFace T.cellSet h v.2.2 (T.disk v.1)⟩
      else ⟨T.label (Sum.inl v.1), T.disk v.1⟩
  -- Step 3: every cell is named by a triple, being a main disk or a face of one
  -- (`lem:table-cell-main-disk` (b)). In the first case the lemma gives `a_i = n` and
  -- `x = y^* m_i` for a globe map `y : D_n → D_{a_i}` (`rem:table-cell-main-disk`), which is the
  -- identity (`lem:globe-hom`); the main disk `m_i` is named by `(i, a_i, σ)`, since `a_i < a_i`
  -- fails, and `a_i ≤ dim T` is `lem:table-dim` (a). In the case of a face, `n ≤ dim T` is
  -- `lem:table-cell-dim`.
  have hf : Function.Surjective f := by
    intro w
    cases w with
    | mk n x =>
      refine Exists.elim (T.eq_disk_or_face x) (fun i hi => ?_)
      cases hi with
      | inl hd =>
        refine Exists.elim hd.2 (fun y hy => ?_)
        have hn : T.label (Sum.inl i) = n := hd.1
        subst hn
        have hlt : T.label (Sum.inl i) < T.dim + 1 := Nat.lt_succ_of_le (T.label_le_dim i)
        refine ⟨(i, (⟨T.label (Sum.inl i), hlt⟩, Globe.Face.sigma)), ?_⟩
        have hval : f (i, (⟨T.label (Sum.inl i), hlt⟩, Globe.Face.sigma))
            = ⟨T.label (Sum.inl i), T.disk i⟩ :=
          dite_eq_right (Nat.lt_irrefl (T.label (Sum.inl i)))
        have hy' : y = Globe.id (T.label (Sum.inl i)) := Globe.eq_id _ y
        have hx : x = T.disk i := by
          rw [hy, hy']
          exact T.cellSet.restrict_id _ (T.disk i)
        rw [hval, hx]
      | inr hface =>
        refine Exists.elim hface (fun h he => Exists.elim he (fun e hx => ?_))
        have hlt : n < T.dim + 1 := Nat.lt_succ_of_le (T.le_dim_of_cell x)
        refine ⟨(i, (⟨n, hlt⟩, e)), ?_⟩
        have hval : f (i, (⟨n, hlt⟩, e)) = ⟨n, gsFace T.cellSet h e (T.disk i)⟩ := dite_eq_left h
        rw [hval, hx]
  exact IsFinite.of_surjective hV f hf

end HomotopyHypothesis.Globular
