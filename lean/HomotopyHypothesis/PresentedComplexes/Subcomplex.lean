import HomotopyHypothesis.PresentedComplexes.Pairs

/-!
# The subcomplex of a pair as a complex

Blueprint chapter "Complexes over a presented extension" (`ch:presentedcomplexes`), section
"Complexes and pairs" (`sec:presentedcomplexes-complexes`), subsection "The subcomplex of a pair as
a complex" (labels def:complex-subcomplex, lem:complex-subcomplex-indices,
def:complex-subcomplex-set, lem:complex-subcomplex-closed).

Let `E` be a cellular globular extension, `X` a model of `E` and `(Z, S)` a pair over `E` relative
to `X`, where `Z` has the base map `i : X → Z` and the presentation `Q` with indices `A_Q` and
attached cells `z_a`. The submodel `Z_S` on `S` is a complex over `E` relative to `X`
(`ComplexPair.subcomplex`): its base map is the corestriction `i_S : X → Z_S` of `i`, and its
presentation is the presentation `Q^S` of `i_S` constructed in the Supports chapter. It comes with
the inclusion `j_S : Z_S → Z` (`ComplexPair.subcomplexIncl`) and the index map
`k_S : A_{Q^S} → A_Q` (`ComplexPair.subcomplexIdx`), which sends the index `(n, a)` of `Q^S` to the
index `(n, a)` of `Q`. The results are:
* `k_S` is a bijection from `A_{Q^S}` onto `S`, and `j_S` sends the attached cell of `t` in `Q^S`
  to the attached cell of `k_S(t)` in `Q` (lem:complex-subcomplex-indices);
* for a set `S' ⊆ A_Q`, read in the subcomplex as `S'|_S = {t | k_S(t) ∈ S'}`
  (`ComplexPair.subcomplexSet`, def:complex-subcomplex-set): if `S'` is closed and `S' ⊆ S`,
  then a cell `z` of `Z_S` lies in the submodel of the subcomplex on `S'|_S` if and only if
  `j_S(z)` lies in `Z_{S'}`; and if `S'` is closed for `Q`, then `S'|_S` is closed for `Q^S`
  (lem:complex-subcomplex-closed).

The subcomplex and its inclusion are used in the chapter "Relative cylinders", for the cylinders
of sub-pairs.

The formalization departs from the blueprint in three places. An index of `Q^S` is a pair `(n, a)`
together with a proof that `(n, a) ∈ S`, so `k_S` is a map rather than an identity and a set of
indices of `Z` must be read in the subcomplex before it is used there (rem:complex-subcomplex).
The "if" half of the equivalence, which needs `S' ⊆ S` and no closedness, is the separate theorem
`ComplexPair.mem_subcomplexSet_of_mem` (part (1) of lem:complex-subcomplex-closed), placed first
because the closedness of `S'|_S` uses it. The equivalence `ComplexPair.mem_subcomplexSet_iff`
(part (2)) needs `S' ⊆ S` and no closedness either.

The declarations `ComplexPair.subcomplex_model`, `ComplexPair.subcomplexIncl_app` and
`ComplexPair.mem_subcomplexIncl` are unfolding equations with no blueprint node.

## Background

A complex over `E` relative to `X` (`RelComplex E X`, def:presented-complex,
PresentedComplexes/Complexes.lean) is a model `Z` of `E` with a morphism of models `i : X → Z` and a
presentation `Q` of `i` as a relative cell complex. An index of `Q` (`Q.Idx`,
def:presentation-index) is a pair `(n, a)` of a step `n` and an index `a` of the cell data at stage
`n`; `Q.cellOf (n, a)` is the pair of the dimension of the attached cell `z_{(n,a)}` and that cell.
A pair relative to `X` (`ComplexPair E X`, def:complex-pair, PresentedComplexes/Pairs.lean) is a
complex `Z` relative to `X` with a closed set `S` of indices, and `P.Mem z` says that the cell `z`
lies in `Z_S`.

From the Supports chapter: the submodel `Y_S` on a set `S` of indices (`submodelOn`,
def:submodel-on, Supports/Submodel.lean) is the least sub-presheaf of `Y` that is closed under
amalgamation and contains the base and the attached cells of the members of `S`; `submodelOnModel`
and `submodelOnBase` are `Y_S` regarded as a model and its base map `i_S`
(def:submodel-on-model). A set `S` is closed (`IsClosedSet`, def:closed-index-set,
Supports/Closed.lean) if for every `s ∈ S` whose attached cell has dimension `m + 1`, its source
and target lie in `Y_{S_{<step(s)}}`, where `S_{<n}` (`below S n`, def:index-truncation) is the
set of members of `S` of step less than `n`. For a closed set `S` over a cellular extension,
`subcomplexPresentation` (def:subcomplex-presentation, Supports/Subcomplex.lean) is the
presentation `Q^S` of `i_S` whose indices at step `n` are the indices `a` of `Q` at step `n` with
`(n, a) ∈ S`, each attaching `z_{(n,a)}`. A globular extension is cellular (`IsCellular`,
def:cellular, Cellular/Tower.lean) if it has a relative cellular morphism from a globular
completion.

An `n`-cell of a model `Y` is an element of `Y` at the globe `ι(D_n)`. A cell `z` of the model
`Z_S` is an element of `Z` together with a proof that it lies in `Z_S`, and `z.val` is that element
of `Z`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X : Mod E}

/-- The subcomplex of a pair as a complex (def:complex-subcomplex, part (1)): for a cellular
globular extension `E` and a pair `(Z, S)` over `E` relative to a model `X`, where `Z` has the base
map `i : X → Z` and the presentation `Q`, the complex `(Z_S, i_S, Q^S)` over `E` relative to `X`
formed by the submodel `Z_S` regarded as a model, its base map `i_S : X → Z_S`, the corestriction
of `i` (def:submodel-on-model), and the presentation `Q^S` of `i_S` (def:subcomplex-presentation).
Cellularity is needed to form `Q^S`. -/
noncomputable def ComplexPair.subcomplex (hE : IsCellular E) (P : ComplexPair E X) :
    RelComplex E X where
  model := P.cx.pres.submodelOnModel P.sub
  base := P.cx.pres.submodelOnBase P.sub
  pres := P.cx.pres.subcomplexPresentation hE P.closed

/-- The model of the subcomplex of a pair `(Z, S)` is the submodel `Z_S`. An unfolding equation
of `ComplexPair.subcomplex`. -/
theorem ComplexPair.subcomplex_model (hE : IsCellular E) (P : ComplexPair E X) :
    (P.subcomplex hE).model = P.cx.pres.submodelOnModel P.sub := rfl

/-- The inclusion of the subcomplex (def:complex-subcomplex, part (2)): for a cellular globular
extension `E` and a pair `(Z, S)` over `E` relative to a model `X`, the morphism of models `j_S :
Z_S → Z`, the inclusion of the sub-presheaf `Z_S` of `Z` (def:sub-presheaf-corestrict), which sends
every element to itself. The hypothesis that `E` is cellular only names the source as the model of
the subcomplex. -/
def ComplexPair.subcomplexIncl (hE : IsCellular E) (P : ComplexPair E X) :
    (modelCat E).Hom (P.subcomplex hE).model P.cx.model :=
  (P.cx.pres.submodelOn P.sub).incl

/-- The inclusion `j_S` sends every element `z` of `Z_S`, at every object `b` of `E`, to the
element `z` of `Z`. An unfolding equation of `ComplexPair.subcomplexIncl`. -/
theorem ComplexPair.subcomplexIncl_app (hE : IsCellular E) (P : ComplexPair E X) {b : E.cat.Obj}
    (z : (P.subcomplex hE).model.val.obj b) : (P.subcomplexIncl hE).app b z = z.val := rfl

/-- For every `n`-cell `z` of `Z_S`, the cell `j_S(z)` of `Z` lies in the subcomplex of the pair
`(Z, S)`. It is the proof carried by `z`. -/
theorem ComplexPair.mem_subcomplexIncl (hE : IsCellular E) (P : ComplexPair E X) {n : Nat}
    (z : (P.subcomplex hE).model.val.Cell n) : P.Mem ((P.subcomplexIncl hE).app _ z) :=
  z.property

/-- The index map of the subcomplex (def:complex-subcomplex, part (3)): for a cellular globular
extension `E` and a pair `(Z, S)` over `E` relative to a model `X`, where `Z` has the presentation
`Q`, the map `k_S : A_{Q^S} → A_Q` that sends an index `(n, a)` of `Q^S`, a pair of a step `n` and
an index `a` of `Q` at step `n` with `(n, a) ∈ S` (def:subcomplex-chain), to the index `(n, a)` of
`Q`. In Lean an index of `Q^S` carries the proof that `(n, a) ∈ S`, and `k_S` forgets it. -/
def ComplexPair.subcomplexIdx (hE : IsCellular E) (P : ComplexPair E X)
    (t : (P.subcomplex hE).pres.Idx) : P.cx.pres.Idx :=
  ⟨t.1, t.2.val⟩

/-- The indices of the subcomplex lie in `S` (lem:complex-subcomplex-indices, part (1)): for a
cellular globular extension `E`, a pair `(Z, S)` over `E` relative to a model `X` and every index
`t` of `Q^S`, the index `k_S(t)` of `Q` lies in `S`. -/
theorem ComplexPair.subcomplexIdx_mem (hE : IsCellular E) (P : ComplexPair E X)
    (t : (P.subcomplex hE).pres.Idx) : P.sub (P.subcomplexIdx hE t) :=
  t.2.property

/-- The index map is a bijection onto `S` (lem:complex-subcomplex-indices, part (2)): for a cellular
globular extension `E` and a pair `(Z, S)` over `E` relative to a model `X` with presentation `Q`,
the map `k_S` is injective, and every `a ∈ S` is `k_S(t)` for some index `t` of `Q^S`. With
`ComplexPair.subcomplexIdx_mem`, `k_S` is a bijection from `A_{Q^S}` onto `S`. -/
theorem ComplexPair.subcomplexIdx_bijective (hE : IsCellular E) (P : ComplexPair E X) :
    Function.Injective (P.subcomplexIdx hE) ∧
      ∀ a : P.cx.pres.Idx, P.sub a → ∃ t, P.subcomplexIdx hE t = a := by
  refine ⟨fun t t' h => ?_, fun a ha => ⟨⟨a.1, ⟨a.2, ha⟩⟩, rfl⟩⟩
  cases t with
  | mk n x =>
    cases t' with
    | mk n' x' =>
      have h1 := Sigma.mk.inj h
      cases h1 with
      | intro hn hx =>
        subst hn
        exact congrArg (Sigma.mk n) (Subtype.ext (eq_of_heq hx))

/-- The inclusion keeps attached cells (lem:complex-subcomplex-indices, part (3)): for a cellular
globular extension `E`, a pair `(Z, S)` over `E` relative to a model `X` with presentation `Q` and
every index `t` of `Q^S`, `j_S(cell_{Q^S}(t)) = cell_Q(k_S(t))`. Both sides are pairs of a dimension
and a cell; on the left `j_S` is applied to the cell and the dimension is kept. -/
theorem ComplexPair.subcomplexIncl_cellOf (hE : IsCellular E) (P : ComplexPair E X)
    (t : (P.subcomplex hE).pres.Idx) :
    (⟨((P.subcomplex hE).pres.cellOf t).1,
        (P.subcomplexIncl hE).app _ ((P.subcomplex hE).pres.cellOf t).2⟩ :
        Σ k : Nat, P.cx.model.val.Cell k)
      = P.cx.pres.cellOf (P.subcomplexIdx hE t) := by
  cases t with
  | mk n x => rfl

/-- A set of indices read in the subcomplex (def:complex-subcomplex-set): for a cellular globular
extension `E`, a pair `(Z, S)` over `E` relative to a model `X` with presentation `Q` and a set
`S' ⊆ A_Q`, the set `S'|_S = {t ∈ A_{Q^S} | k_S(t) ∈ S'}` of indices of the subcomplex. -/
def ComplexPair.subcomplexSet (hE : IsCellular E) (P : ComplexPair E X)
    (S' : P.cx.pres.Idx → Prop) : (P.subcomplex hE).pres.Idx → Prop :=
  fun t => S' (P.subcomplexIdx hE t)

/-- Membership in the submodel on a set read in the subcomplex, the "if" direction
(lem:complex-subcomplex-closed, part (1)): let `E` be a cellular globular extension, `(Z, S)` a pair
over `E` relative to a model `X` with presentation `Q`, and `S' ⊆ A_Q` a set with `S' ⊆ S`. For
every `n ≥ 0` and every `n`-cell `z` of `Z_S`, if `j_S(z)` lies in `Z_{S'}`, then `z` lies in the
submodel `(Z_S)_{S'|_S}` on `S'|_S` for `Q^S`. The set `S'` need not be closed. -/
theorem ComplexPair.mem_subcomplexSet_of_mem (hE : IsCellular E) (P : ComplexPair E X)
    {S' : P.cx.pres.Idx → Prop} (h : ∀ a, S' a → P.sub a)
    {n : Nat} (z : (P.subcomplex hE).model.val.Cell n)
    (hz : (P.cx.pres.submodelOn S').mem _ ((P.subcomplexIncl hE).app _ z)) :
    ((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).mem _ z := by
  -- Step 1: write `R = (Z_S)_{S'|_S}`. The image `T` of `R` in `Z` under the composite
  -- inclusion `R → Z_S → Z` is a submodel of `Z`, since the composite is injective
  -- (lem:submodel-image).
  have hinj : ∀ m : Nat, Function.Injective
      (((modelCat E).comp (P.subcomplexIncl hE)
        (((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).incl) :
          (modelCat E).Hom ((P.subcomplex hE).pres.submodelOnModel (P.subcomplexSet hE S'))
            P.cx.model).app (E.incl.obj m)) :=
    fun _ w w' hw => Subtype.ext (Subtype.ext hw)
  have hT : IsClosedUnderAmalgamation P.cx.model.val (SubPresheaf.range
      ((modelCat E).comp (P.subcomplexIncl hE)
        (((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).incl) :
          (modelCat E).Hom ((P.subcomplex hE).pres.submodelOnModel (P.subcomplexSet hE S'))
            P.cx.model)) :=
    isClosedUnderAmalgamation_range _ hinj
  -- Step 2: `T` contains the base and `z_a` for every `a ∈ S'`. Since `S' ⊆ S`, the index `a`
  -- is `k_S(t)` for the index `t = (n, a)` of `Q^S`, which lies in `S'|_S`, and `z_a` is the
  -- image of the attached cell of `t`, which lies in `R`. Hence `Z_{S'} ⊆ T`
  -- (lem:submodel-on-least).
  have hle : (P.cx.pres.submodelOn S').Le (SubPresheaf.range
      ((modelCat E).comp (P.subcomplexIncl hE)
        (((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).incl) :
          (modelCat E).Hom ((P.subcomplex hE).pres.submodelOnModel (P.subcomplexSet hE S'))
            P.cx.model)) :=
    P.cx.pres.submodelOn_le hT
      (fun b x => ⟨((P.subcomplex hE).pres.submodelOnBase (P.subcomplexSet hE S')).app b x, rfl⟩)
      (fun a ha => ⟨((P.subcomplex hE).pres.submodelOnCell (P.subcomplexSet hE S')
        ⟨⟨a.1, ⟨a.2, h a ha⟩⟩, ha⟩).2, rfl⟩)
  -- Step 3: `j_S(z)` is the image of an element `w` of `R`. Since `j_S` is injective, `w` is
  -- `z`, so `z` lies in `R`.
  refine Exists.elim (hle _ _ hz) (fun w hw => ?_)
  have hwz : w.val = z := Subtype.ext hw
  exact Eq.subst
    (motive := fun u => ((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).mem _ u)
    hwz w.property

/-- A closed set read in the subcomplex is closed (lem:complex-subcomplex-closed, part (3)): let `E`
be a cellular globular extension, `(Z, S)` a pair over `E` relative to a model `X` with presentation
`Q`, and `S' ⊆ A_Q` a closed set (def:closed-index-set). Then `S'|_S` is a closed set of indices of
`Q^S`. The set `S'` need not be contained in `S`. -/
theorem ComplexPair.isClosedSet_subcomplexSet (hE : IsCellular E) (P : ComplexPair E X)
    {S' : P.cx.pres.Idx → Prop} (hS' : P.cx.pres.IsClosedSet S') :
    (P.subcomplex hE).pres.IsClosedSet (P.subcomplexSet hE S') := by
  -- Let `t ∈ S'|_S` with `cell_{Q^S}(t) = (m + 1, y)`, and let `n` be the step of `t`, which is
  -- also the step of `k_S(t)`.
  intro t ht m y hy
  -- Step 1: `cell_Q(k_S(t)) = (m + 1, j_S(y))` (lem:complex-subcomplex-indices, part (3)).
  have hy2 : (⟨((P.subcomplex hE).pres.cellOf t).1,
        (P.subcomplexIncl hE).app _ ((P.subcomplex hE).pres.cellOf t).2⟩ :
        Σ k : Nat, P.cx.model.val.Cell k) = ⟨m + 1, y.val⟩ :=
    congrArg (fun c : (Σ k : Nat, (P.subcomplex hE).model.val.Cell k) =>
      (⟨c.1, (P.subcomplexIncl hE).app _ c.2⟩ : Σ k : Nat, P.cx.model.val.Cell k)) hy
  have hy' : P.cx.pres.cellOf (P.subcomplexIdx hE t) = ⟨m + 1, y.val⟩ :=
    Eq.trans (P.subcomplexIncl_cellOf hE t).symm hy2
  -- Step 2: since `S'` is closed and `k_S(t) ∈ S'`, the source and target of `j_S(y)` lie in
  -- `Z_{S'_{<n}}`.
  have hc : (P.cx.pres.submodelOn (P.cx.pres.below S' t.1)).mem _ (P.cx.model.val.src y.val) ∧
      (P.cx.pres.submodelOn (P.cx.pres.below S' t.1)).mem _ (P.cx.model.val.tgt y.val) :=
    hS' (P.subcomplexIdx hE t) ht m y.val hy'
  -- Step 3: the sets `S` and `S'_{<n}` are closed, the second by lem:closed-union-truncation,
  -- part (2), and their intersection is contained in `S`. The intersection is taken as that of
  -- the family indexed by `Bool` (`false ↦ S`, `true ↦ S'_{<n}`), the form in which
  -- lem:closed-intersection is formalized. Its closedness is not needed.
  have hF : ∀ j : Bool, P.cx.pres.IsClosedSet
      (Bool.rec (motive := fun _ => P.cx.pres.Idx → Prop) P.sub (P.cx.pres.below S' t.1) j) := by
    intro j
    cases j with
    | false => exact P.closed
    | true => exact hS'.below t.1
  have hCS : ∀ a, (∀ j : Bool,
      Bool.rec (motive := fun _ => P.cx.pres.Idx → Prop) P.sub (P.cx.pres.below S' t.1) j a) →
        P.sub a :=
    fun _ ha => ha false
  -- Step 4: every member of `(S'_{<n} ∩ S)|_S` lies in `S'|_S` and has step less than `n`, since
  -- `k_S` keeps steps; so the submodel of the subcomplex on the first set is contained in the one
  -- on `(S'|_S)_{<n}` (lem:submodel-on-least, part (2)).
  have hmono : ((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE (fun a => ∀ j : Bool,
      Bool.rec (motive := fun _ => P.cx.pres.Idx → Prop) P.sub (P.cx.pres.below S' t.1) j a))).Le
        ((P.subcomplex hE).pres.submodelOn
          ((P.subcomplex hE).pres.below (P.subcomplexSet hE S') t.1)) :=
    (P.subcomplex hE).pres.submodelOn_mono (fun _ hu => ⟨(hu true).left, (hu true).right⟩)
  -- Step 5: a cell `w` of `Z_S` with `j_S(w)` in `Z_{S'_{<n}}` lies in `Z_{S'_{<n} ∩ S}`
  -- (lem:closed-intersection, part (2); this is where the cellularity of `E` is used), hence in
  -- the submodel of the subcomplex on `(S'_{<n} ∩ S)|_S` by part (1) of the lemma
  -- (`mem_subcomplexSet_of_mem`, for the set `S'_{<n} ∩ S ⊆ S`), hence in the one on
  -- `(S'|_S)_{<n}` by Step 4. The source and target of `y` are such cells.
  have face : ∀ w : (P.subcomplex hE).model.val.Cell m,
      (P.cx.pres.submodelOn (P.cx.pres.below S' t.1)).mem _ w.val →
        ((P.subcomplex hE).pres.submodelOn
          ((P.subcomplex hE).pres.below (P.subcomplexSet hE S') t.1)).mem _ w := by
    intro w hw
    have hwC : (P.cx.pres.submodelOn (fun a => ∀ j : Bool,
        Bool.rec (motive := fun _ => P.cx.pres.Idx → Prop) P.sub (P.cx.pres.below S' t.1) j a)).mem
          _ w.val := by
      refine (P.cx.pres.mem_submodelOn_iInter hE _ hF w.val).mpr (fun j => ?_)
      cases j with
      | false => exact w.property
      | true => exact hw
    exact hmono _ w (P.mem_subcomplexSet_of_mem hE hCS w hwC)
  exact ⟨face _ hc.left, face _ hc.right⟩

/-- Membership in the submodel on a set read in the subcomplex (lem:complex-subcomplex-closed, part
(2)): let `E` be a cellular globular extension, `(Z, S)` a pair over `E` relative to a model `X`
with presentation `Q`, and `S' ⊆ A_Q` a set with `S' ⊆ S`. For every `n ≥ 0` and every `n`-cell `z`
of `Z_S`, the cell `z` lies in the submodel `(Z_S)_{S'|_S}` on `S'|_S` for `Q^S` if and only if
`j_S(z)` lies in `Z_{S'}`. -/
theorem ComplexPair.mem_subcomplexSet_iff (hE : IsCellular E) (P : ComplexPair E X)
    {S' : P.cx.pres.Idx → Prop} (h : ∀ a, S' a → P.sub a)
    {n : Nat} (z : (P.subcomplex hE).model.val.Cell n) :
    ((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).mem _ z
      ↔ (P.cx.pres.submodelOn S').mem _ ((P.subcomplexIncl hE).app _ z) := by
  -- Both directions go through lem:submodel-on-least alone; `S' ⊆ S` is used in the "if"
  -- direction only.
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · -- Step 1 ("only if"): the preimage of `Z_{S'}` under `j_S` is a submodel of `Z_S`
    -- (lem:submodel-preimage). It contains the base, and the attached cell of every
    -- `t ∈ S'|_S`, which `j_S` sends to `z_{k_S(t)}` with `k_S(t) ∈ S'`
    -- (lem:complex-subcomplex-indices, part (3)). So it contains `(Z_S)_{S'|_S}`.
    have hT : IsClosedUnderAmalgamation (P.subcomplex hE).model.val
        ((P.cx.pres.submodelOn S').preimage (P.subcomplexIncl hE)) :=
      isClosedUnderAmalgamation_preimage (P.subcomplexIncl hE)
        (P.cx.pres.isClosedUnderAmalgamation_submodelOn S')
    have hle : ((P.subcomplex hE).pres.submodelOn (P.subcomplexSet hE S')).Le
        ((P.cx.pres.submodelOn S').preimage (P.subcomplexIncl hE)) :=
      (P.subcomplex hE).pres.submodelOn_le hT
        (fun _ x => P.cx.pres.base_mem_submodelOn S' x)
        (fun t ht => P.cx.pres.cellOf_mem_submodelOn (S := S') (a := P.subcomplexIdx hE t) ht)
    exact hle _ z hz
  · -- Step 2 ("if"): part (1) of the lemma, `mem_subcomplexSet_of_mem`.
    exact P.mem_subcomplexSet_of_mem hE h z hz

end HomotopyHypothesis.Model
