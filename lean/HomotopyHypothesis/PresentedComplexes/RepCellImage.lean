import HomotopyHypothesis.PresentedComplexes.RepImage
import HomotopyHypothesis.Coherator.FacesAndElements

/-!
# Images of cells of representables along a morphism of globular extensions

Let `σ : E → E'` be a morphism of globular extensions and `U` a table. This file defines the image
`σ(z)` of a `k`-cell `z` of the representable `D^U_E`: the `k`-cell `ζ^σ_U(z)` of `σ^* D^U_{E'}`,
read as a `k`-cell of `D^U_{E'}` (blueprint `def:repcell-image`). It formalizes the subsection
"Images of cells of representables" of the section "Representables along a morphism of globular
extensions" (`sec:presentedcomplexes-basechange`) of the chapter "Complexes over a presented
extension". It proves the rules for computing with images: images commute with restriction along
morphisms of globes and preserve parallel pairs (`lem:repcell-image-faces`), send the main disks and
the cells `ι(g)` of a point table to the corresponding cells (`lem:repcell-image-disks`), are
functorial in `σ` (`lem:repcell-image-compose`), and commute with composition by morphisms between
the vertices of chosen cocones that agree on the main disks, among them the extensions of binary
globular sums (`lem:repcell-image-extend`). The last theorem, `sumCompare_repCompareCell`, relates
`σ(y)` to an image cell at the vertex of the image of a globular sum of `U`
(`lem:repcell-image-sum-comparison`). That
images along a morphism of presented extensions over a globular completion are injective is
`repCompareCell_injective`, in `EnlargeTables.lean`, since it rests on `thm:enlarge`.

The proofs follow the blueprint, with two differences. On paper, reading a cell of `σ^* Y` as a
cell of `Y` is the identity; in Lean it is a restriction along a transport morphism
(`rem:cell-to-restrict-encoding`). So the step of the proof of `lem:repcell-image-faces` saying that
reading back commutes with restriction along morphisms of globes is the lemma
`cellOfRestrict_restrict_incl` of `Globular/RestrictCell.lean`. And the chosen cocone of a point table `⟨m⟩` is by definition the
one-leg cocone on `ι(D_m)` (`lem:chosen-cocone-point`), so the cells `ι(g)` of `E` are cells of
`D^{⟨m⟩}_E` without transport. The declarations used most in later files are `repCompareCell`,
`repCompareCell_src`, `repCompareCell_tgt`, `parallel_repCompareCell` and `repCompareCell_comp`.

In Lean, `(tableRep E U).val.Cell k` is the set of `k`-cells of `D^U_E`, the `k`-cells of `E` at the
vertex `|U|_E` of the chosen cocone `c^E_U`; `E.cat.comp f g` is `f ∘ g`; `E.incl.map g` is the cell
`ι(g)` of a morphism of globes `g : D_n → D_m` (`Globe.Hom n m`); `Globe.Face.sigma` and
`Globe.Face.tau` are the source and target labels, written `σ_{a,b}` and `τ_{a,b}` on faces;
`Table.point m` is the point table `⟨m⟩` and `Table.pair p j q _ _` the binary table `T^{p,q}_j`;
`GlobularFunctor.comp τ σ` is `τ ∘ σ`.

## Background

The restriction of a presheaf `Y` on `E'` along `σ` is `σ^* Y` (`Y.restrictAlong σ.functor`; for a
model, `restrictModel σ Y`, `def:restrict-model`). An `n`-cell of `Y` is read as an `n`-cell of
`σ^* Y` by `Presheaf.cellToRestrict`, and back by `Presheaf.cellOfRestrict`
(`Globular/RestrictCell.lean`, `def:cell-to-restrict`); the two readings are mutually inverse.

The representable `D^U_E = y(|U|_E)` is `tableRep E U` (`PresentedComplexes/Representables.lean`,
`def:table-representable`); its main disk at a position `i` is the leg `(c^E_U)_{L_i}` of the chosen
cocone at the long vertex `L_i` (`tableDisk E U i`), and its generating cell at an `n`-cell `e` of
`[U]` is `(c^E_U)_♯(e)` (`(tableGen E U).app n e`). The comparison morphism
`ζ^σ_U : D^U_E → σ^* D^U_{E'}` (`repCompare σ U`, `def:representable-comparison`) is the morphism of
models named by the main disks of `D^U_{E'}`. For a morphism of models `u : D^{T'}_E → D^T_E`, the
image `σ_! u : D^{T'}_{E'} → D^T_{E'}` (`repImage σ u`, `def:representable-image`) is the morphism of
models with `σ^*(σ_! u) ∘ ζ^σ_{T'} = ζ^σ_T ∘ u`.

For a globular sum `c` of `U` in `E` and a cocone `c'` under the same diagram, the comparison
`ζ_{c,c'}` from `y` of the vertex of `c` to `y` of the vertex of `c'` (`sumCompare hc c'`, with `hc`
the proof that `c` is a colimit cocone; `def:globular-sum-comparison`) is named through `c` by the
legs of `c'` at the long vertices. The image cocone `σ_* c` (`σ.mapCocone c`, `def:image-cocone`)
has vertex `σ(Z)` for `Z` the vertex of `c`, and the image cell `σ(z)` of an `n`-cell `z` of `E` at
`Z` (`σ.cell z`, `def:image-cell`) is an `n`-cell of `E'` at `σ(Z)`.

For `a < b`, `cellFace Y h ε x` is the face `(ε_{a,b})^* x` of label `ε` in dimension `a` of a
`b`-cell `x` (`Coherator/FacesAndElements.lean`, `def:iterated-face`). For `j < p` and `j < q`, the
extensions `ext_1(ε) : D_p ⨿_j D_q → D_p ⨿_j D_{q+1}` and `ext_0(ε) : D_p ⨿_j D_q → D_{p+1} ⨿_j D_q`
(`pairExt1`, `pairExt0`, `Coherator/PairSum.lean`, `def:pair-sum-extend`) satisfy
`ext_1(ε) ∘ ℓ_0 = ℓ_0`, `ext_1(ε) ∘ ℓ_1 = ℓ_1 ∘ ι(ε_{q,q+1})`, and symmetrically for `ext_0(ε)`,
where `ℓ_0`, `ℓ_1` are the legs of the binary globular sums. A morphism of
presented extensions `(σ, γ)` (`PresentedExt.Hom`, `def:presented-hom`) has `σ` as its field `map`;
`IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' E'' : GlobularExtension}

/-- **The image of a cell of a representable** (blueprint `def:repcell-image`). Let
`σ : E → E'` be a morphism of globular extensions, `U` a table and `z` a `k`-cell of `D^U_E`. The
image `σ(z)` is the `k`-cell `ζ^σ_U(z)` of `σ^* D^U_{E'}`, read as a `k`-cell of `D^U_{E'}`. -/
noncomputable def repCompareCell (σ : GlobularFunctor E E') (U : Table) {k : Nat}
    (z : (tableRep E U).val.Cell k) : (tableRep E' U).val.Cell k :=
  Presheaf.cellOfRestrict σ (tableRep E' U).val ((repCompare σ U).app _ z)

/-- Unfolding equation of `repCompareCell`, for rewriting. -/
theorem repCompareCell_def (σ : GlobularFunctor E E') (U : Table) {k : Nat}
    (z : (tableRep E U).val.Cell k) :
    repCompareCell σ U z
      = Presheaf.cellOfRestrict σ (tableRep E' U).val ((repCompare σ U).app _ z) := rfl

/-! ### Faces -/

/-- **Images of restrictions** (blueprint `lem:repcell-image-faces` (a)). Let `σ : E → E'` be a
morphism of globular extensions, `U` a table, `g : D_n → D_m` a morphism of globes and `z` an
`m`-cell of `D^U_E`. Then `σ(ι(g)^* z) = ι(g)^* σ(z)`. -/
theorem repCompareCell_restrict (σ : GlobularFunctor E E') (U : Table) {n m : Nat}
    (g : Globe.Hom n m) (z : (tableRep E U).val.Cell m) :
    repCompareCell σ U ((tableRep E U).val.restrict (E.incl.map g) z)
      = (tableRep E' U).val.restrict (E'.incl.map g) (repCompareCell σ U z) := by
  show Presheaf.cellOfRestrict σ (tableRep E' U).val
      ((repCompare σ U).app _ ((tableRep E U).val.restrict (E.incl.map g) z)) = _
  -- `ζ^σ_U` is a morphism of models, so it commutes with restriction along `ι(g)`; then read back.
  rw [(repCompare σ U).naturality (E.incl.map g) z]
  exact cellOfRestrict_restrict_incl σ (tableRep E' U).val g _

/-- Images commute with sources: `σ(s z) = s(σ(z))` for an `(m+1)`-cell `z` of `D^U_E`. The case
`g = σ_{m,m+1}` of `repCompareCell_restrict`. -/
theorem repCompareCell_src (σ : GlobularFunctor E E') (U : Table) {m : Nat}
    (z : (tableRep E U).val.Cell (m + 1)) :
    repCompareCell σ U ((tableRep E U).val.src z) = (tableRep E' U).val.src (repCompareCell σ U z) :=
  repCompareCell_restrict σ U (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.sigma) z

/-- Images commute with targets: `σ(t z) = t(σ(z))` for an `(m+1)`-cell `z` of `D^U_E`. The case
`g = τ_{m,m+1}` of `repCompareCell_restrict`. -/
theorem repCompareCell_tgt (σ : GlobularFunctor E E') (U : Table) {m : Nat}
    (z : (tableRep E U).val.Cell (m + 1)) :
    repCompareCell σ U ((tableRep E U).val.tgt z) = (tableRep E' U).val.tgt (repCompareCell σ U z) :=
  repCompareCell_restrict σ U (Globe.face m (m + 1) (Nat.lt_succ_self m) Globe.Face.tau) z

/-- **Images of faces** (blueprint `lem:repcell-image-faces` (a), second sentence). Let
`σ : E → E'` be a morphism of globular extensions, `U` a table, `a < b`, `ε` the source or the
target label, and `z` a `b`-cell of `D^U_E`. The face of `σ(z)` of label `ε` in dimension `a` is the
image of the face of `z` of label `ε` in dimension `a`: `σ((ε_{a,b})^* z) = (ε_{a,b})^* σ(z)`. -/
theorem repCompareCell_cellFace (σ : GlobularFunctor E E') (U : Table) {a b : Nat} (h : a < b)
    (e : Globe.Face) (z : (tableRep E U).val.Cell b) :
    repCompareCell σ U (cellFace (tableRep E U).val h e z)
      = cellFace (tableRep E' U).val h e (repCompareCell σ U z) :=
  repCompareCell_restrict σ U (Globe.face a b h e) z

/-- **Images of parallel cells are parallel** (blueprint `lem:repcell-image-faces` (b)). Let
`σ : E → E'` be a morphism of globular extensions and `U` a table. For every `m ≥ 0` and every two
parallel `m`-cells `y`, `y'` of `D^U_E`, the `m`-cells `σ(y)` and `σ(y')` of `D^U_{E'}` are
parallel. The proof is by cases on `m`. -/
theorem parallel_repCompareCell (σ : GlobularFunctor E E') (U : Table) :
    ∀ {m : Nat} {y y' : (tableRep E U).val.Cell m}, Parallel E m y y' →
      Parallel E' m (repCompareCell σ U y) (repCompareCell σ U y')
  | 0, _, _, _ => True.intro
  | _ + 1, y, y', h =>
    ⟨Eq.trans (repCompareCell_src σ U y).symm
        (Eq.trans (congrArg (repCompareCell σ U) h.left) (repCompareCell_src σ U y')),
      Eq.trans (repCompareCell_tgt σ U y).symm
        (Eq.trans (congrArg (repCompareCell σ U) h.right) (repCompareCell_tgt σ U y'))⟩

/-! ### Generating cells and main disks -/

/-- Images of generating cells: for an `n`-cell `e` of `[U]`, `σ((c^E_U)_♯(e)) = (c^{E'}_U)_♯(e)`.
This is `thm:representable-comparison-free` (a) read back in `D^U_{E'}`. -/
theorem repCompareCell_tableGen (σ : GlobularFunctor E E') (U : Table) {n : Nat} (e : U.Cells n) :
    repCompareCell σ U ((tableGen E U).app n e) = (tableGen E' U).app n e := by
  show Presheaf.cellOfRestrict σ (tableRep E' U).val ((repCompare σ U).app _ ((tableGen E U).app n e))
    = _
  rw [repCompare_tableGen σ U e]
  exact Presheaf.cellOfRestrict_cellToRestrict σ _ _

/-- Images of main disks: `σ` sends the main disk of `D^U_E` at a position `i` to the main disk of
`D^U_{E'}` at `i`. This is the last sentence of `lem:repcell-image-disks` (a), and holds because
`ζ^σ_U` is the morphism of models named by the main disks of `D^U_{E'}`
(`def:representable-comparison`). -/
theorem repCompareCell_tableDisk (σ : GlobularFunctor E E') (U : Table) (i : Fin (U.width + 1)) :
    repCompareCell σ U (tableDisk E U i) = tableDisk E' U i := by
  show Presheaf.cellOfRestrict σ (tableRep E' U).val ((repCompare σ U).app _ (tableDisk E U i)) = _
  rw [repCompare_disk σ U i]
  exact Presheaf.cellOfRestrict_cellToRestrict σ _ _

/-- **Images of the main disks** (blueprint `lem:repcell-image-disks` (a)). Let `σ : E → E'` be a
morphism of globular extensions, `U` a table with long labels `a_0, …, a_k`, `i ≤ k` a position and
`g : D_n → D_{a_i}` a morphism of globes. Then
`σ((c^E_U)_{L_i} ∘ ι(g)) = (c^{E'}_U)_{L_i} ∘ ι(g)`. -/
theorem repCompareCell_tableDisk_comp (σ : GlobularFunctor E E') (U : Table)
    (i : Fin (U.width + 1)) {n : Nat} (g : Globe.Hom n (U.label (Sum.inl i))) :
    repCompareCell σ U (E.cat.comp (tableDisk E U i) (E.incl.map g))
      = E'.cat.comp (tableDisk E' U i) (E'.incl.map g) :=
  Eq.trans (repCompareCell_restrict σ U g (tableDisk E U i))
    (congrArg (fun t => E'.cat.comp t (E'.incl.map g)) (repCompareCell_tableDisk σ U i))

/-- **Images of the cells of a globe** (blueprint `lem:repcell-image-disks` (b)). Let
`σ : E → E'` be a morphism of globular extensions and `g : D_n → D_m` a morphism of globes. The
`n`-cell `ι(g)` of `E` at `ι(D_m)` is an `n`-cell of `D^{⟨m⟩}_E`, and `σ(ι(g)) = ι(g)`, the cell of
`E'` at `ι(D_m)`. The vertex of the chosen cocone of `⟨m⟩` is `ι(D_m)` and its main disk is the
identity of `ι(D_m)`, both by definition, so the statement needs no transport. -/
theorem repCompareCell_incl_map (σ : GlobularFunctor E E') {n m : Nat} (g : Globe.Hom n m) :
    repCompareCell σ (Table.point m) (E.incl.map g) = E'.incl.map g := by
  -- In `E` and in `E'`, `ι(g)` is the main disk `ι(id_{D_m})` of `⟨m⟩` composed with `ι(g)`.
  have hE : ∀ (D : GlobularExtension),
      D.cat.comp (tableDisk D (Table.point m) ⟨0, Nat.zero_lt_succ 0⟩) (D.incl.map g)
        = D.incl.map g := by
    intro D
    show D.cat.comp (D.incl.map (Globe.category.id m)) (D.incl.map g) = D.incl.map g
    rw [D.incl.map_id m]
    exact D.cat.id_comp _
  exact Eq.trans (congrArg (fun t => repCompareCell σ (Table.point m) t) (hE E).symm)
    (Eq.trans (repCompareCell_tableDisk_comp σ (Table.point m) ⟨0, Nat.zero_lt_succ 0⟩ g) (hE E'))

/-- **The image of the identity of a globe** (blueprint `lem:repcell-image-disks` (b), last
sentence). For a morphism of globular extensions `σ : E → E'` and `m ≥ 0`, `σ` sends the identity
of `ι(D_m)` in `E`, an `m`-cell of `D^{⟨m⟩}_E`, to the identity of `ι(D_m)` in `E'`. -/
theorem repCompareCell_catId (σ : GlobularFunctor E E') (m : Nat) :
    repCompareCell σ (Table.point m) (E.cat.id (E.incl.obj m)) = E'.cat.id (E'.incl.obj m) := by
  rw [← E.incl.map_id m, ← E'.incl.map_id m]
  exact repCompareCell_incl_map σ (Globe.category.id m)

/-! ### Identities and composites -/

/-- **Images along the identity** (blueprint `lem:repcell-image-compose` (a)). For a globular
extension `E`, a table `U` and a `k`-cell `z` of `D^U_E`, the image of `z` along the identity
morphism of `E` is `z`. -/
theorem repCompareCell_id (U : Table) {k : Nat} (z : (tableRep E U).val.Cell k) :
    repCompareCell (GlobularFunctor.id E) U z = z := by
  show Presheaf.cellOfRestrict (GlobularFunctor.id E) (tableRep E U).val
      ((repCompare (GlobularFunctor.id E) U).app _ z) = z
  rw [repCompare_id]
  exact Globular.cellOfRestrict_id E _ z

/-- **Images along composites** (blueprint `lem:repcell-image-compose` (b)). For morphisms of
globular extensions `σ : E → E'` and `τ : E' → E''`, a table `U` and a `k`-cell `z` of `D^U_E`,
`(τ ∘ σ)(z) = τ(σ(z))`. -/
theorem repCompareCell_comp (σ : GlobularFunctor E E') (τ : GlobularFunctor E' E'') (U : Table)
    {k : Nat} (z : (tableRep E U).val.Cell k) :
    repCompareCell (GlobularFunctor.comp τ σ) U z = repCompareCell τ U (repCompareCell σ U z) := by
  show Presheaf.cellOfRestrict (GlobularFunctor.comp τ σ) (tableRep E'' U).val
      ((repCompare (GlobularFunctor.comp τ σ) U).app _ z) = _
  rw [repCompare_comp σ τ U]
  exact (Eq.trans (congrArg (Presheaf.cellOfRestrict τ (tableRep E'' U).val)
    (Presheaf.cellOfRestrict_map σ (repCompare τ U) _)) (Globular.cellOfRestrict_comp τ σ _ _)).symm

/-! ### Morphisms of representables -/

/-- Images of values of a morphism of representables: for a morphism of models
`u : D^{T'}_E → D^T_E` and a `k`-cell `z` of `D^{T'}_E`, `σ(u(z)) = (σ_! u)(σ(z))`. This is the
defining equation of `σ_! u` (`def:representable-image`) evaluated at `z` and read back in
`D^T_{E'}`, the first step of the proof of `lem:repcell-image-extend` (a). -/
theorem repCompareCell_app (σ : GlobularFunctor E E') {T T' : Table}
    (u : (modelCat E).Hom (tableRep E T') (tableRep E T)) {k : Nat}
    (z : (tableRep E T').val.Cell k) :
    repCompareCell σ T (u.app _ z) = (repImage σ u).app _ (repCompareCell σ T' z) := by
  have h1 : (restrictModelHom σ (repImage σ u)).app _ ((repCompare σ T').app _ z)
      = (repCompare σ T).app _ (u.app _ z) := PresheafHom.congr_app (repImage_spec σ u) _ z
  show Presheaf.cellOfRestrict σ (tableRep E' T).val ((repCompare σ T).app _ (u.app _ z))
    = (repImage σ u).app _ (Presheaf.cellOfRestrict σ (tableRep E' T').val
        ((repCompare σ T').app _ z))
  rw [← h1]
  exact (Presheaf.cellOfRestrict_map σ (repImage σ u) _).symm

/-- **Images of composites with morphisms between the vertices of chosen cocones** (blueprint
`lem:repcell-image-extend` (a)). Let `σ : E → E'` be a morphism of globular extensions, `T` and `T'`
tables, `k'` the width of `T'`, `f : |T'|_E → |T|_E` a morphism of `E` and
`f' : |T'|_{E'} → |T|_{E'}` a morphism of `E'` such that
`σ(f ∘ (c^E_{T'})_{L_i}) = f' ∘ (c^{E'}_{T'})_{L_i}` for every position `i ≤ k'`. Then
`σ(f ∘ z) = f' ∘ σ(z)` for every `k ≥ 0` and every `k`-cell `z` of `D^{T'}_E`. -/
theorem repCompareCell_comp_of_disks (σ : GlobularFunctor E E') {T T' : Table}
    (f : E.cat.Hom (chosenCocone E T').pt (chosenCocone E T).pt)
    (f' : E'.cat.Hom (chosenCocone E' T').pt (chosenCocone E' T).pt)
    (hf : ∀ i : Fin (T'.width + 1),
      repCompareCell σ T (E.cat.comp f (tableDisk E T' i)) = E'.cat.comp f' (tableDisk E' T' i))
    {k : Nat} (z : (tableRep E T').val.Cell k) :
    repCompareCell σ T (E.cat.comp f z) = E'.cat.comp f' (repCompareCell σ T' z) := by
  -- Step 1: `σ_! y(f) = y(f')`: both agree on the main disks (`thm:table-representable-families`).
  have hu : repImage σ (yonedaMap (C := E.cat) f) = yonedaMap (C := E'.cat) f' := by
    refine hom_ext_legs (chosenCocone_isColimit E' T') _ _ (fun i => ?_)
    show (repImage σ (yonedaMap (C := E.cat) f)).app _ (tableDisk E' T' i)
      = E'.cat.comp f' (tableDisk E' T' i)
    rw [← tableGen_disk, repImage_tableGen σ (yonedaMap (C := E.cat) f) (T'.disk i), tableGen_disk]
    exact Eq.trans (hf i) (congrArg (fun t => E'.cat.comp f' t) (tableGen_disk (E := E') T' i).symm)
  -- Step 2: `σ(f ∘ z) = (σ_! y(f))(σ(z))` by `repCompareCell_app`.
  refine Eq.trans (repCompareCell_app σ (yonedaMap (C := E.cat) f) z) ?_
  rw [hu]
  rfl

/-! ### Comparisons of globular sums -/

/-- **Images of cells and comparisons of globular sums** (blueprint
`lem:repcell-image-sum-comparison`). Let `σ : E → E'` be a morphism of globular extensions, `U` a
table, `c` a colimit cocone under `ι ∘ Δ_U` in `E` with vertex `Z`, and `y` an `n`-cell of `D^U_E`.
Write `c̄ = c^E_U`, `c̄' = c^{E'}_U` and `z = ζ_{c̄,c}(y)`, an `n`-cell of `E` at `Z`, with image
cell `σ(z)` at `σ(Z)`. Then `ζ_{c̄',σ_* c}(σ(y)) = σ(z)`. -/
theorem sumCompare_repCompareCell (σ : GlobularFunctor E E') {U : Table}
    {c : Cocone (Functor.comp E.incl U.functor)} (hc : IsColimit c) {n : Nat}
    (y : (tableRep E U).val.Cell n) :
    (sumCompare (chosenCocone_isColimit E' U) (σ.mapCocone c)).app _ (repCompareCell σ U y)
      = σ.cell ((sumCompare (chosenCocone_isColimit E U) c).app _ y) := by
  -- Step 1 of the blueprint proof: `ζ_{c,c̄}(z) = y`, since `ζ_{c,c̄} ∘ ζ_{c̄,c} = ζ_{c̄,c̄} = id`.
  have h1 : (sumCompare hc (chosenCocone E U)).app _
      ((sumCompare (chosenCocone_isColimit E U) c).app _ y) = y := by
    have h := PresheafHom.congr_app
      (sumCompare_comp (chosenCocone_isColimit E U) hc (chosenCocone E U)) _ y
    rw [sumCompare_self] at h
    exact h
  -- Step 2: `lem:representable-comparison-image-cell` at `z`, read back in `D^U_{E'}`, gives
  -- `σ(y) = ζ_{σ_* c, c̄'}(σ(z))`.
  have h3 := repCompare_sumCompare σ hc ((sumCompare (chosenCocone_isColimit E U) c).app _ y)
  rw [h1] at h3
  have h2 : repCompareCell σ U y
      = (sumCompare (σ.mapCocone_isColimit hc) (chosenCocone E' U)).app _
          (σ.cell ((sumCompare (chosenCocone_isColimit E U) c).app _ y)) := by
    show Presheaf.cellOfRestrict σ (tableRep E' U).val ((repCompare σ U).app _ y) = _
    rw [h3]
    exact Presheaf.cellOfRestrict_cellToRestrict σ _ _
  -- Step 3: apply `ζ_{c̄', σ_* c}`, a left inverse of `ζ_{σ_* c, c̄'}`.
  rw [h2]
  have h4 := PresheafHom.congr_app (sumCompare_comp (σ.mapCocone_isColimit hc)
    (chosenCocone_isColimit E' U) (σ.mapCocone c)) _
    (σ.cell ((sumCompare (chosenCocone_isColimit E U) c).app _ y))
  rw [sumCompare_self] at h4
  exact h4

/-! ### Extensions of pair sums -/

/-- **Images of composites with the extensions at position one** (blueprint
`lem:repcell-image-extend` (b), first equation). Let `σ : E → E'` be a morphism of globular
extensions, `p`, `j`, `q` natural numbers with `j < p` and `j < q`, `ε` the source or the target
label, and `w` a `k`-cell of `D^{T^{p,q}_j}_E`. Then `σ(ext_1(ε) ∘ w) = ext_1(ε) ∘ σ(w)` in
`D^{T^{p,q+1}_j}_{E'}`, with the extension of `E` on the left and that of `E'` on the right. -/
theorem repCompareCell_pairExt1 (σ : GlobularFunctor E E') (p j q : Nat) (hp : j < p) (hq : j < q)
    (e : Globe.Face) {k : Nat} (w : (tableRep E (Table.pair p j q hp hq)).val.Cell k) :
    repCompareCell σ (Table.pair p j (q + 1) hp (Nat.lt_succ_of_lt hq))
        (E.cat.comp (pairExt1 E p j q hp hq e) w)
      = E'.cat.comp (pairExt1 E' p j q hp hq e) (repCompareCell σ (Table.pair p j q hp hq) w) := by
  refine repCompareCell_comp_of_disks σ (pairExt1 E p j q hp hq e) (pairExt1 E' p j q hp hq e)
    (fun i => ?_) w
  -- The hypothesis of `repCompareCell_comp_of_disks`, by cases on the position: at `0` the
  -- extension fixes the leg `ℓ_0`, at `1` it sends `ℓ_1` to `ℓ_1 ∘ ι(ε_{q,q+1})`
  -- (`lem:pair-sum-extend-legs-one`), and `repCompareCell_tableDisk_comp` applies.
  cases i with
  | mk v hv =>
    cases v with
    | zero =>
      exact Eq.trans (congrArg (fun t : E.Cell p (pairSum E p j (q + 1) hp (Nat.lt_succ_of_lt hq)) =>
          repCompareCell σ (Table.pair p j (q + 1) hp (Nat.lt_succ_of_lt hq)) t)
          (pairExt1_leg0 E p j q hp hq e))
        (Eq.trans (repCompareCell_tableDisk σ _ ⟨0, Nat.zero_lt_succ 1⟩)
          (pairExt1_leg0 E' p j q hp hq e).symm)
    | succ v =>
      cases v with
      | zero =>
        exact Eq.trans (congrArg (fun t : E.Cell q (pairSum E p j (q + 1) hp (Nat.lt_succ_of_lt hq)) =>
            repCompareCell σ (Table.pair p j (q + 1) hp (Nat.lt_succ_of_lt hq)) t)
            (pairExt1_leg1 E p j q hp hq e))
          (Eq.trans (repCompareCell_tableDisk_comp σ _ ⟨1, Nat.lt_succ_self 1⟩ _)
            (pairExt1_leg1 E' p j q hp hq e).symm)
      | succ v =>
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)) (Nat.not_lt_zero v)

/-- **Images of composites with the extensions at position zero** (blueprint
`lem:repcell-image-extend` (b), second equation). Let `σ : E → E'` be a morphism of globular
extensions, `p`, `j`, `q` natural numbers with `j < p` and `j < q`, `ε` the source or the target
label, and `w` a `k`-cell of `D^{T^{p,q}_j}_E`. Then `σ(ext_0(ε) ∘ w) = ext_0(ε) ∘ σ(w)` in
`D^{T^{p+1,q}_j}_{E'}`, with the extension of `E` on the left and that of `E'` on the right. -/
theorem repCompareCell_pairExt0 (σ : GlobularFunctor E E') (p j q : Nat) (hp : j < p) (hq : j < q)
    (e : Globe.Face) {k : Nat} (w : (tableRep E (Table.pair p j q hp hq)).val.Cell k) :
    repCompareCell σ (Table.pair (p + 1) j q (Nat.lt_succ_of_lt hp) hq)
        (E.cat.comp (pairExt0 E p j q hp hq e) w)
      = E'.cat.comp (pairExt0 E' p j q hp hq e) (repCompareCell σ (Table.pair p j q hp hq) w) := by
  refine repCompareCell_comp_of_disks σ (pairExt0 E p j q hp hq e) (pairExt0 E' p j q hp hq e)
    (fun i => ?_) w
  -- As for `repCompareCell_pairExt1`, by `lem:pair-sum-extend-legs-zero`.
  cases i with
  | mk v hv =>
    cases v with
    | zero =>
      exact Eq.trans (congrArg (fun t : E.Cell p (pairSum E (p + 1) j q (Nat.lt_succ_of_lt hp) hq) =>
          repCompareCell σ (Table.pair (p + 1) j q (Nat.lt_succ_of_lt hp) hq) t)
          (pairExt0_leg0 E p j q hp hq e))
        (Eq.trans (repCompareCell_tableDisk_comp σ _ ⟨0, Nat.zero_lt_succ 1⟩ _)
          (pairExt0_leg0 E' p j q hp hq e).symm)
    | succ v =>
      cases v with
      | zero =>
        exact Eq.trans (congrArg (fun t : E.Cell q (pairSum E (p + 1) j q (Nat.lt_succ_of_lt hp) hq) =>
            repCompareCell σ (Table.pair (p + 1) j q (Nat.lt_succ_of_lt hp) hq) t)
            (pairExt0_leg1 E p j q hp hq e))
          (Eq.trans (repCompareCell_tableDisk σ _ ⟨1, Nat.lt_succ_self 1⟩)
            (pairExt0_leg1 E' p j q hp hq e).symm)
      | succ v =>
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)) (Nat.not_lt_zero v)

end HomotopyHypothesis.Model
