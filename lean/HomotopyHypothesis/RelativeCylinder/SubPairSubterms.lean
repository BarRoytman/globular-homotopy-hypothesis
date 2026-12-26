import HomotopyHypothesis.RelativeCylinder.SubPairs

/-!
# Occurrences in a sub-pair

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `(Z, A)` a pair over `E`
relative to a model `B` with attached cells `z_a`, and `G` a closed set of indices of `Z`. The
sub-pair on `G` is `(Z_G, A|_G)`, with the inclusion `j_G : Z_G → Z`. This file compares occurrences
of generated cells in `Z_G` and in `Z` (blueprint `lem:sub-pair-subterms`, in the subsection
"Existence" of `sec:relcylinders-paircylinders`): every subterm of `j_G(z̃)`, for a cell `z̃` of
`Z_G`, is the image `j_G(ỹ)` of a subterm `ỹ` of `z̃` (`exists_eq_subcomplexIncl_of_isSubterm`,
part (a)), and, for a generator `W` and a morphism of models `u` into `Z_G`, the cell `W[u]` is a
subterm of `z̃` if and only if `W[j_G ∘ u]` is a subterm of `j_G(z̃)` (`isSubterm_subPairIncl_iff`,
part (b)). When `A ⊆ G`, corresponding occurrences have the same preimage marking
(`preimageMarking_subPair`; that `j_G` preserves and reflects membership in the subcomplexes is
`mem_subPair_iff`, SubPairRestrict.lean), and for a filler set `Φ` on `E` the file proves
`lem:sub-pair-occurrences` (`definedAtOccurrences_subPair_iff`): `Φ` is defined at the occurrences of
a cell `z̃` of `Z_G` relative to the sub-pair if and only if it is defined at the occurrences of
`j_G(z̃)` relative to `(Z, A)`. Its onto step is `exists_comp_subPairIncl_of_isSubterm`.

`lem:sub-pair-occurrences` serves the comparison of cylinders of a pair and of a sub-pair
(PairCylinderSub.lean), the construction of cylinders of pairs stage by stage, which shows that the
values of a compatible datum for the sub-pair on one stage are defined at the proper faces of the
cells attached at the next stage (PairStageCells.lean), and `lem:values-defined-closed`
(VerticalTable/ValuesClosed.lean). The file sits before the existence of cylinders of pairs for the
second use.

The proof of `lem:sub-pair-subterms` follows the blueprint. Part (a) is proved by induction on the
derivation of a subterm; at a member `u(e)` of a generated cell `W[u] = j_G(ỹ)`, the cell `W[u]`
lies in `Z_G`, so every member lies in `Z_G` (`thm:membership` (2) for the pair `(Z, G)`) and `u`
factors through the injective morphism `j_G` (`lem:factor-through-base`); this is
`exists_comp_subcomplexIncl_of_generated_mem`. The equation `j_G(W[u]) = W[j_G ∘ u]` holds by the
definitions of generated cells and of composites, so `lem:generated-cell-natural` is not invoked.
The lemmas `exists_comp_subcomplexIncl_of_generated_mem`, `preimageMarking_subPair` and
`exists_comp_subPairIncl_of_isSubterm` have no blueprint node.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is the composite `g ∘ f`, `g.app _ x` is the cell `g(x)`, and
`tableRep E.ext T` is the representable model `D^T`. A cell given with its dimension is a pair
`⟨k, z⟩`. The relation `E.IsSubterm y x` says that `y` is a subterm of `x`
(`PresentedComplexes/Subterms.lean`, `def:subterm`). For a generator `W ∈ Gen_{T,n}` (the type
`E.Gen T n`) and a morphism of models `u : D^T → Y`, the generated cell `W[u]` is `E.generated W u`
(`def:generated-cell`), and `(W, u)` is an occurrence of `x` when `W[u]` is a subterm of `x`.

`hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`Globular/Completion.lean`,
`def:completion`), and `E.isCellular hΘ` is the proof that the globular extension `E.ext` is
cellular (`lem:presented-cellular`). A pair `P : ComplexPair E.ext B` over `E` relative to a model
`B` (`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is the pair `(Z, A)`: `P.cx` is the
complex `Z` relative to `B`, with base map `i_Z : B → Z` and presentation `P.cx.pres` of `i_Z`, type
of indices `P.cx.pres.Idx` and attached cells `P.cx.pres.cellOf a = ⟨k, z_a⟩`; `P.sub` is the closed
set `A`; and `P.Mem z` says that the cell `z` lies in `Z_A`. `P.cx.pres.IsClosedSet G` says that the
set `G` of indices is closed (`def:closed-index-set`). `P.subPair hE G hG` is the sub-pair
`(Z_G, A|_G)` on `G`, and `P.subPairIncl hE G hG` is its inclusion `j_G`
(`RelativeCylinder/PairDatum.lean`, `def:sub-pair`). Here `A|_G` is the set of indices `t` of `Z_G`
with `k_G(t) ∈ A`, where `k_G` is the index map of the subcomplex, with `j_G(z_t) = z_{k_G(t)}`
(`ComplexPair.subcomplexIdx`, `def:complex-subcomplex`). For a complex `Z` relative to `B`
(`RelComplex E.ext B`, `def:presented-complex`) and a closed set `G`, the subcomplex of the pair
`(Z, G)` is `(⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex hE`, whose model is the submodel `Z_G`,
and `ComplexPair.subcomplexIncl hE ⟨Z, G, hG⟩` is `j_G`. A morphism of models `u` *factors through*
`j_G` if `u = j_G ∘ u'` for some `u'` (`FactorsThrough`, `def:factors-through`). For a generated
cell `W[u]` of `Z` outside `Z_A`, `E.preimageMarking hΘ P W u hout` is the preimage `u⁻¹(Z_A)` read
as a marking of `T` (`RelativeCylinder/Values.lean`, the paragraph before `def:pair-values`); the
proof `hout` that `W[u]` lies outside `Z_A` provides a mark. For a filler set `Φ` (`def:filler-set`),
`DefinedAtOccurrences hΘ Φ P z` (`RelativeCylinder/ValuesDefined.lean`, `def:defined-at-occurrences`)
says that `Φ` is defined at `(W, u⁻¹(Z_A))` for every occurrence `(W, u)` of `z` with `W[u]` outside
`Z_A`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {B : Mod E.ext}

/-- A generated cell of `Z` that lies in `Z_G` comes from `Z_G`: for a complex `Z` over `E` relative
to `B`, a closed set `G` of indices of `Z`, a generator `W ∈ Gen_{T,n}` and a morphism of models
`u : D^T → Z` such that `W[u]` lies in `Z_G`, the morphism `u` factors through `j_G : Z_G → Z`:
`u = j_G ∘ u'` for a morphism of models `u' : D^T → Z_G`. Every member `u(e)` lies in `Z_G` by
`thm:membership` (2) for the pair `(Z, G)`, and `u` factors through the inclusion `j_G`, which is
injective, by `lem:factor-through-base`. No blueprint node of its own; it is the member step of the
proof of `lem:sub-pair-subterms`. -/
theorem exists_comp_subcomplexIncl_of_generated_mem (hΘ : IsCompletion Θ)
    (Z : RelComplex E.ext B) (G : Z.pres.Idx → Prop) (hG : Z.pres.IsClosedSet G) {T : Table}
    {n : Nat} (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (h : (⟨Z, G, hG⟩ : ComplexPair E.ext B).Mem (E.generated W u)) :
    FactorsThrough (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩) u := by
  -- The members of `W[u]` lie in `Z_G` (thm:membership (2)).
  have hmem : ∀ (m : Nat) (e : T.Cells m),
      (⟨Z, G, hG⟩ : ComplexPair E.ext B).Mem (u.app _ ((tableGen E.ext T).app m e)) :=
    E.members_mem_of_generated_mem hΘ ⟨Z, G, hG⟩ W u h
  -- The inclusion `j_G` is injective on cells, and its image is `Z_G`; lem:factor-through-base.
  have hinj : ∀ m : Nat, Function.Injective (α := ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex
      (E.isCellular hΘ)).model.val.Cell m) (β := Z.model.val.Cell m)
      ((ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app (E.ext.incl.obj m)) :=
    fun _ _ _ hxy => Subtype.ext hxy
  exact (factors_iff_members_mem_range _ hinj u).mpr (fun m e => ⟨⟨_, hmem m e⟩, rfl⟩)

/-- **Occurrences in a subcomplex**, part (a) (blueprint `lem:sub-pair-subterms` (a)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `B` a model of `E`, `Z` a complex over `E`
relative to `B` and `G` a closed set of indices of `Z`, with the subcomplex `Z_G` of the pair
`(Z, G)` regarded as a complex relative to `B` and its inclusion `j_G : Z_G → Z`. Let `z̃` be a cell
of `Z_G` (`z` in Lean) and `y` a subterm of `j_G(z̃)` in `Z`. Then `y = j_G(ỹ)` for a subterm `ỹ`
of `z̃` in `Z_G`. The proof is an induction on the derivation of the subterm; at a member `u(e)` of
a generated cell `W[u] = j_G(ỹ)`, the morphism `u` factors through `j_G`
(`exists_comp_subcomplexIncl_of_generated_mem`), and the factorization `u = j_G ∘ u'` has
`W[u'] = ỹ` since `j_G` is injective. -/
theorem exists_eq_subcomplexIncl_of_isSubterm (hΘ : IsCompletion Θ)
    (Z : RelComplex E.ext B) (G : Z.pres.Idx → Prop) (hG : Z.pres.IsClosedSet G)
    (z : Σ k : Nat,
      ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex (E.isCellular hΘ)).model.val.Cell k)
    (y : Σ k : Nat, Z.model.val.Cell k)
    (h : E.IsSubterm y
      ⟨z.1, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ z.2⟩) :
    ∃ y' : Σ k : Nat,
        ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex (E.isCellular hΘ)).model.val.Cell k,
      E.IsSubterm y' z ∧
        y = ⟨y'.1, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ y'.2⟩ := by
  -- The target of the derivation is generalized to an arbitrary cell `x` of `Z` equal to `j_G(z̃)`.
  suffices hgen : ∀ (x : Σ k : Nat, Z.model.val.Cell k), E.IsSubterm y x →
      x = ⟨z.1, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ z.2⟩ →
      ∃ y' : Σ k : Nat,
          ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex (E.isCellular hΘ)).model.val.Cell k,
        E.IsSubterm y' z ∧
          y = ⟨y'.1, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ y'.2⟩ from
    hgen _ h rfl
  clear h
  intro x hx
  induction hx with
  | refl x =>
    -- First rule: `y = j_G(z̃)` is the image of `z̃` itself.
    intro hxz
    exact ⟨z, PresentedExt.IsSubterm.refl _, hxz⟩
  | member W u _ e ih =>
    -- Second rule: `y = u(e)` for a generated cell `W[u]` that is a subterm of `j_G(z̃)`. By the
    -- induction hypothesis `W[u] = j_G(ỹ)` for a subterm `ỹ` of `z̃`.
    intro hxz
    refine Exists.elim (ih hxz) (fun y' hy' => ?_)
    cases y' with
    | mk m w =>
      have hinj := Sigma.mk.inj hy'.2
      cases hinj with
      | intro hm hw =>
        subst hm
        have hw' : E.generated W u
            = (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ w := eq_of_heq hw
        -- `W[u]` lies in `Z_G`, so `u = j_G ∘ u'`.
        have hmem : (⟨Z, G, hG⟩ : ComplexPair E.ext B).Mem (E.generated W u) := by
          rw [hw']
          exact ComplexPair.mem_subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩ w
        refine Exists.elim (exists_comp_subcomplexIncl_of_generated_mem hΘ Z G hG W u hmem)
          (fun u' hu' => ?_)
        subst hu'
        -- `j_G(W[u']) = W[j_G ∘ u'] = j_G(w)`, and `j_G` is injective, so `W[u'] = w`.
        have hw'' : E.generated W u' = w := Subtype.ext hw'
        subst hw''
        exact ⟨⟨_, u'.app _ ((tableGen E.ext _).app _ e)⟩,
          PresentedExt.IsSubterm.member W u' hy'.1 e, rfl⟩

/-- **Occurrences in a subcomplex**, part (b) (blueprint `lem:sub-pair-subterms` (b)). Let `Θ` be a
globular completion, `E` a presented extension over `Θ`, `B` a model of `E`, `Z` a complex over `E`
relative to `B` and `G` a closed set of indices of `Z`, with the subcomplex `Z_G` of the pair
`(Z, G)` regarded as a complex relative to `B` and its inclusion `j_G : Z_G → Z`. Let `T` be a
table, `n ≥ 0`, `W ∈ Gen_{T,n}` a generator, `u : D^T → Z_G` a morphism of models (`u'` in Lean) and
`z` a `k`-cell of `Z_G`. Then `W[u]` is a subterm of `z` in `Z_G` if and only if `W[j_G ∘ u]` is a
subterm of `j_G(z)` in `Z`. -/
theorem isSubterm_subPairIncl_iff (hΘ : IsCompletion Θ) (Z : RelComplex E.ext B)
    (G : Z.pres.Idx → Prop) (hG : Z.pres.IsClosedSet G) {T : Table} {n : Nat}
    (W : E.Gen T n)
    (u' : (modelCat E.ext).Hom (tableRep E.ext T)
      ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex (E.isCellular hΘ)).model)
    {k : Nat}
    (z : ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex (E.isCellular hΘ)).model.val.Cell k) :
    E.IsSubterm ⟨n + 1, E.generated W u'⟩ ⟨k, z⟩ ↔
      E.IsSubterm ⟨n + 1, E.generated W
          ((modelCat E.ext).comp (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩) u')⟩
        ⟨k, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ z⟩ := by
  constructor
  · -- "Only if": the image under `j_G` of a subterm of `z` is a subterm of `j_G(z)`, by induction
    -- on the derivation; `j_G(W'[f]) = W'[j_G ∘ f]` holds by the definitions of generated cells and
    -- of composites (lem:generated-cell-natural (a)).
    have himg : ∀ {y x : Σ m : Nat,
          ((⟨Z, G, hG⟩ : ComplexPair E.ext B).subcomplex (E.isCellular hΘ)).model.val.Cell m},
        E.IsSubterm y x →
          E.IsSubterm ⟨y.1, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ y.2⟩
            ⟨x.1, (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩).app _ x.2⟩ := by
      intro y x hyx
      induction hyx with
      | refl x => exact PresentedExt.IsSubterm.refl _
      | member W' f _ e ih =>
        exact PresentedExt.IsSubterm.member W'
          ((modelCat E.ext).comp (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨Z, G, hG⟩) f) ih e
    exact himg
  · -- "If": `W[j_G ∘ u] = j_G(y)` for a subterm `y` of `z`
    -- (`exists_eq_subcomplexIncl_of_isSubterm`), and `j_G` is injective, so `y = W[u]`.
    intro h
    refine Exists.elim (exists_eq_subcomplexIncl_of_isSubterm hΘ Z G hG ⟨k, z⟩ _ h) (fun y hy => ?_)
    cases y with
    | mk m w =>
      have hinj := Sigma.mk.inj hy.2
      cases hinj with
      | intro hm hw =>
        subst hm
        have hw' : E.generated W u' = w := Subtype.ext (eq_of_heq hw)
        rw [hw']
        exact hy.1

/-- For a closed set `G` of indices of `Z` with `A ⊆ G`, a generator `W ∈ Gen_{T,n}` and a morphism
of models `u' : D^T → Z_G` such that `W[u']` lies outside the subcomplex of the sub-pair
`(Z_G, A|_G)` and `W[j_G ∘ u']` lies outside `Z_A`, the preimage marking of `u'` for the sub-pair
and the preimage marking `(j_G ∘ u')⁻¹(Z_A)` are the same marking of `T`. It is used for the
preimage markings in the proofs of `lem:pair-cylinder-sub-condition` and `lem:pair-cylinder-sub`
(b). -/
theorem preimageMarking_subPair (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a)
    {T : Table} {n : Nat} (W : E.Gen T n)
    (u' : (modelCat E.ext).Hom (tableRep E.ext T) (P.subPair (E.isCellular hΘ) G hG).cx.model)
    (hout' : ¬ (P.subPair (E.isCellular hΘ) G hG).Mem (E.generated W u'))
    (hout : ¬ P.Mem (E.generated W ((modelCat E.ext).comp (P.subPairIncl (E.isCellular hΘ) G hG) u'))) :
    E.preimageMarking hΘ (P.subPair (E.isCellular hΘ) G hG) W u' hout'
      = E.preimageMarking hΘ P W ((modelCat E.ext).comp (P.subPairIncl (E.isCellular hΘ) G hG) u') hout := by
  -- Step 1: the two markings have the same cells: for a cell `e` of `[T]`, `u'(e)` lies in the
  -- subcomplex of the sub-pair if and only if `j_G(u'(e))` lies in `Z_A` (`mem_subPair_iff`).
  have hmem : (E.preimageMarking hΘ (P.subPair (E.isCellular hΘ) G hG) W u' hout').cells.mem
      = (E.preimageMarking hΘ P W ((modelCat E.ext).comp (P.subPairIncl (E.isCellular hΘ) G hG) u')
          hout).cells.mem :=
    funext fun m => funext fun e => propext (mem_subPair_iff hΘ P G hG hle _)
  -- Step 2: a marking is determined by its cells, since the closure of the cells under restriction
  -- and the existence of a mark are propositions.
  generalize E.preimageMarking hΘ (P.subPair (E.isCellular hΘ) G hG) W u' hout' = M at hmem
  generalize E.preimageMarking hΘ P W ((modelCat E.ext).comp (P.subPairIncl (E.isCellular hΘ) G hG) u')
    hout = M' at hmem
  cases M with
  | mk A hA =>
    cases M' with
    | mk A' hA' =>
      cases A with
      | mk mem r =>
        cases A' with
        | mk mem' r' =>
          have hm : mem = mem' := hmem
          subst hm
          rfl

/-- For a closed set `G` of indices of `Z`, a cell `z̃` of `Z_G`, a generator `W ∈ Gen_{T,n}` and a
morphism of models `u : D^T → Z` such that `W[u]` is a subterm of `j_G(z̃)` in `Z`, there is a
morphism of models `u' : D^T → Z_G` with `u = j_G ∘ u'`. So every occurrence of `j_G(z̃)` comes from
an occurrence of `z̃`; this is the step of the proof of `lem:sub-pair-occurrences` that shows the
correspondence of occurrences to be onto. In Lean `z̃` is `z`. -/
theorem exists_comp_subPairIncl_of_isSubterm (hΘ : IsCompletion Θ) (P : ComplexPair E.ext B)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) {T : Table} {n : Nat}
    (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model)
    {k : Nat} (z : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k)
    (hsub : E.IsSubterm ⟨n + 1, E.generated W u⟩ ⟨k, (P.subPairIncl (E.isCellular hΘ) G hG).app _ z⟩) :
    ∃ u' : (modelCat E.ext).Hom (tableRep E.ext T) (P.subPair (E.isCellular hΘ) G hG).cx.model,
      (modelCat E.ext).comp (P.subPairIncl (E.isCellular hΘ) G hG) u' = u := by
  -- `W[u] = j_G(y)` for a subterm `y` of `z̃` (`exists_eq_subcomplexIncl_of_isSubterm`), so `W[u]`
  -- lies in `Z_G`, and `u` factors through `j_G` (`exists_comp_subcomplexIncl_of_generated_mem`).
  refine Exists.elim (exists_eq_subcomplexIncl_of_isSubterm hΘ P.cx G hG ⟨k, z⟩ _ hsub)
    (fun y hy => ?_)
  have hmem : (⟨P.cx, G, hG⟩ : ComplexPair E.ext B).Mem (E.generated W u) := by
    cases y with
    | mk m w =>
      have hinj := Sigma.mk.inj hy.2
      cases hinj with
      | intro hm hw =>
        subst hm
        have hw' : E.generated W u
            = (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨P.cx, G, hG⟩).app _ w := eq_of_heq hw
        rw [hw']
        exact ComplexPair.mem_subcomplexIncl (E.isCellular hΘ) ⟨P.cx, G, hG⟩ w
  exact exists_comp_subcomplexIncl_of_generated_mem hΘ P.cx G hG W u hmem

/-- **Occurrences on a sub-pair** (blueprint `lem:sub-pair-occurrences`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a filler set on `E` for `O`, `(Z, A)` a pair over `E` relative to a model `B` and `G`
a closed set of indices of `Z` with `A ⊆ G` (`hle`), with sub-pair `(Z_G, A|_G)` and inclusion
`j_G : Z_G → Z`. For every cell `z̃` of `Z_G`, the filler set `Φ` is defined at the occurrences of
`z̃` relative to the sub-pair if and only if it is defined at the occurrences of `j_G(z̃)` relative
to `(Z, A)`. An occurrence `(W, u)` of `j_G(z̃)` is `(W, j_G ∘ u')` for an occurrence `(W, u')` of
`z̃` (`exists_comp_subPairIncl_of_isSubterm`), and conversely (`lem:sub-pair-subterms` (b)); `W[u']`
lies in the subcomplex of the sub-pair if and only if `W[j_G ∘ u']` lies in `Z_A`
(`mem_subPair_iff`), and the two markings are equal (`preimageMarking_subPair`). In Lean `z̃` is
`y`. -/
theorem definedAtOccurrences_subPair_iff {O : CompositionOps E.ext} (hΘ : IsCompletion Θ)
    (Φ : FillerSet E O) (P : ComplexPair E.ext B) (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G)
    (hle : ∀ a, P.sub a → G a) {k : Nat}
    (y : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k) :
    DefinedAtOccurrences hΘ Φ (P.subPair (E.isCellular hΘ) G hG) y ↔
      DefinedAtOccurrences hΘ Φ P ((P.subPairIncl (E.isCellular hΘ) G hG).app _ y) := by
  constructor
  · -- An occurrence `(W, u)` of `j_G(y)` outside `Z_A` comes from the occurrence `(W, u')` of `y`
    -- with `u = j_G ∘ u'`, outside the subcomplex of the sub-pair, with the same marking.
    intro hocc T n W u hsub hout
    refine Exists.elim (exists_comp_subPairIncl_of_isSubterm hΘ P G hG W u y hsub) (fun u' hu' => ?_)
    subst hu'
    have hout' : ¬ (P.subPair (E.isCellular hΘ) G hG).Mem (E.generated W u') :=
      fun hm => hout ((mem_subPair_iff hΘ P G hG hle (E.generated W u')).mp hm)
    have hsub' := (isSubterm_subPairIncl_iff hΘ P.cx G hG W u' y).mpr hsub
    rw [← preimageMarking_subPair hΘ P G hG hle W u' hout' hout]
    exact hocc W u' hsub' hout'
  · -- An occurrence `(W, u')` of `y` outside the subcomplex of the sub-pair gives the occurrence
    -- `(W, j_G ∘ u')` of `j_G(y)` outside `Z_A`, with the same marking.
    intro hocc T n W u' hsub hout'
    have hout : ¬ P.Mem (E.generated W ((modelCat E.ext).comp (P.subPairIncl (E.isCellular hΘ) G hG) u')) :=
      fun hm => hout' ((mem_subPair_iff hΘ P G hG hle (E.generated W u')).mpr hm)
    have hsub' := (isSubterm_subPairIncl_iff hΘ P.cx G hG W u' y).mp hsub
    rw [preimageMarking_subPair hΘ P G hG hle W u' hout' hout]
    exact hocc W _ hsub' hout

end HomotopyHypothesis.Globular.FillerSet
