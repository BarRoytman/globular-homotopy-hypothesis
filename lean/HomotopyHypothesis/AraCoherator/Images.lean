import HomotopyHypothesis.Coherator.IdentityCells
import HomotopyHypothesis.PresentedComplexes.RepCellImage

/-!
# The image of composition operations, and the morphism named by two cells

Let `σ : E → E'` be a morphism of globular extensions and `O` composition operations on `E`. Each
operation of `O` is a cell of a representable of a table over `E`: the whiskering operations of the
representables of binary tables, the reversal and identity operations of the representables of point
tables. This file defines the image `σ_♯O`, the composition operations on `E'` whose operations are
the images `σ(z)` of those of `O` (blueprint `def:ops-image`), and proves that images along the
identity and along a composite are `O` and `τ_♯(σ_♯O)` (`lem:ops-image-functorial`). It then
defines, for cells `u ∈ Y_p` and `v ∈ Y_q` of a model `Y` of `E` with `σ_{j,p}^* u = τ_{j,q}^* v`,
the morphism of models `⟨u, v⟩ : D^{T^{p,q}_j}_E → Y` named by `u` and `v` (`def:pair-morphism`). It
proves that the value of this morphism at a cell `w` is the restriction along `w` of the element
`⟨u, v⟩` of `Y(D_p ⨿_j D_q)`, and that `g ∘ ⟨u, v⟩ = ⟨g(u), g(v)⟩` for a morphism of models
`g : Y → Y'` (`lem:pair-element-family`). All four labels belong to the section "Operations along a
morphism of globular extensions" (`sec:aracoherators-images`). As in the blueprint, the letter `σ`
also names the source label of the faces `σ_{a,b} : D_a → D_b` of the globes; the label always
carries its subscript.

The proofs follow the blueprint. The morphism `⟨u, v⟩` is the general morphism of models named by a
family (`familyMap`, `def:family-morphism`), at the family `(u, v)` defined by cases on the position
(`pairCells`, `rem:pair-morphism-notation`). As the blueprint proof says, part (b) of
`lem:pair-element-family` is not derived from the general composition rule `comp_familyMap`
(`lem:family-morphism-comp`): its proof repeats that argument through `pairHom_ext`, the case of the
binary table of part (c) of `thm:table-representable-families`.

The main declarations are `CompositionOps.image`, `CompositionOps.image_id`,
`CompositionOps.image_comp`, `pairMap` with its values `pairMap_leg0` and `pairMap_leg1`,
`pairHom_ext` and `restrict_pairElt`.

## Background

*Composition operations* `O` on `E` (`CompositionOps`, `Coherator/CompositionOps.lean`,
`def:composition-operations`) consist of, for `j < b`, a left whiskering operation `w^L_{j,b}`, a
`b`-cell of `E` at `D_{j+1} ⨿_j D_b`, and a right whiskering operation `w^R_{j,b}`, a `b`-cell at
`D_b ⨿_j D_{j+1}`; for every `j`, a reversal operation `r_j`, a `(j+1)`-cell at `ι(D_{j+1})`, and an
identity operation `e_j`, a `(j+1)`-cell at `ι(D_j)`; and twelve equations prescribing the source
and the target of each operation. Two composition operations with the same operations are equal
(`CompositionOps.ext`, `lem:composition-ops-ext`).

The representable `D^U_E` of a table `U` over `E` (`tableRep E U`, `def:table-representable`) is the
representable model on the vertex of the chosen cocone of `U`. For the binary table `T^{p,q}_j`
(`Table.pair p j q hp hq`, where `hp`, `hq` prove `j < p`, `j < q`) this vertex is the binary
globular sum `D_p ⨿_j D_q` (`pairSum`, `Coherator/PairSum.lean`, `def:pair-sum`), with legs `ℓ₀` and
`ℓ₁` at positions `0` and `1` (`pairLeg0`, `pairLeg1`); for the point table `⟨m⟩` (`Table.point m`)
it is `ι(D_m)`. The image `σ(z)` of a `k`-cell `z` of `D^U_E` (`repCompareCell σ U z`,
`PresentedComplexes/RepCellImage.lean`, `def:repcell-image`) is the `k`-cell of `D^U_{E'}` obtained by
applying the comparison morphism `ζ^σ_U : D^U_E → σ^* D^U_{E'}` to `z` and reading the result in
`D^U_{E'}`.

For `a < b`, `cellFace Y h ε x` is the face `(ε_{a,b})^* x` of label `ε` in dimension `a` of a
`b`-cell `x` (`Coherator/FacesAndElements.lean`, `def:iterated-face`). For `u ∈ Y_p` and `v ∈ Y_q` with
`σ_{j,p}^* u = τ_{j,q}^* v`, the element `⟨u, v⟩ ∈ Y(D_p ⨿_j D_q)` (`pairElt`, `def:pair-element`)
is the unique element whose restrictions along `ℓ₀` and `ℓ₁` are `u` and `v`. A tuple
`(y_0, …, y_k)` of cells of `Y` is a *family* over a table `T` of width `k`
(`T.IsFamily (globCells Y.val) y`, `Globular/TableFamilies.lean`, `def:table-family`) when consecutive
cells satisfy the gluing equations of `T`; `globCells Y.val` is the underlying globular set of `Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Globular

variable {E E' E'' : GlobularExtension}

/-! ### The image of composition operations -/

/-- **The image of composition operations** (blueprint `def:ops-image`). Let `σ : E → E'` be a
morphism of globular extensions and `O` composition operations on `E`. The image `σ_♯O` is the
composition operations on `E'` with
`w^L_{j,b}(σ_♯O) = σ(w^L_{j,b}(O))` and `w^R_{j,b}(σ_♯O) = σ(w^R_{j,b}(O))` for `j < b`, and
`r_j(σ_♯O) = σ(r_j(O))` and `e_j(σ_♯O) = σ(e_j(O))` for every `j`. Here `w^L_{j,b}(O)` is read as
a `b`-cell of `D^{T^{j+1,b}_j}_E`, `w^R_{j,b}(O)` as a `b`-cell of `D^{T^{b,j+1}_j}_E`, `r_j(O)` as
a `(j+1)`-cell of `D^{⟨j+1⟩}_E` and `e_j(O)` as a `(j+1)`-cell of `D^{⟨j⟩}_E`, without transport,
since the chosen globular sums of these tables are `D_{j+1} ⨿_j D_b`, `D_b ⨿_j D_{j+1}`,
`ι(D_{j+1})` and `ι(D_j)` by definition. -/
noncomputable def CompositionOps.image (O : CompositionOps E) (σ : GlobularFunctor E E') :
    CompositionOps E' where
  whiskerOpL j b h :=
    repCompareCell σ (Table.pair (j + 1) j b (Nat.lt_succ_self j) h) (O.whiskerOpL j b h)
  whiskerOpR j b h :=
    repCompareCell σ (Table.pair b j (j + 1) h (Nat.lt_succ_self j)) (O.whiskerOpR j b h)
  reversalOp j := repCompareCell σ (Table.point (j + 1)) (O.reversalOp j)
  identityOp j := repCompareCell σ (Table.point j) (O.identityOp j)
  -- Each equation: the face of an image is the image of the face (`repCompareCell_src`,
  -- `repCompareCell_tgt`, from lem:repcell-image-faces (a)), the face of the operation of `O` is
  -- given by the corresponding equation of `O`, and its image is computed by
  -- lem:repcell-image-disks (a) for the whiskering operations at `b = j + 1`, by
  -- lem:repcell-image-extend (b) for those at `b + 1`, and by lem:repcell-image-disks (b) for the
  -- reversal and identity operations.
  whiskerOpL_src_base j :=
    Eq.trans (repCompareCell_src σ _ (O.whiskerOpL j (j + 1) (Nat.lt_succ_self j))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpL_src_base j))
        (repCompareCell_tableDisk_comp σ _ ⟨1, Nat.lt_succ_self 1⟩ _))
  whiskerOpL_tgt_base j :=
    Eq.trans (repCompareCell_tgt σ _ (O.whiskerOpL j (j + 1) (Nat.lt_succ_self j))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpL_tgt_base j))
        (repCompareCell_tableDisk_comp σ _ ⟨0, Nat.zero_lt_succ 1⟩ _))
  whiskerOpL_src_succ j b h :=
    Eq.trans (repCompareCell_src σ _ (O.whiskerOpL j (b + 1) (Nat.lt_succ_of_lt h))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpL_src_succ j b h))
        (repCompareCell_pairExt1 σ (j + 1) j b (Nat.lt_succ_self j) h Globe.Face.sigma _))
  whiskerOpL_tgt_succ j b h :=
    Eq.trans (repCompareCell_tgt σ _ (O.whiskerOpL j (b + 1) (Nat.lt_succ_of_lt h))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpL_tgt_succ j b h))
        (repCompareCell_pairExt1 σ (j + 1) j b (Nat.lt_succ_self j) h Globe.Face.tau _))
  whiskerOpR_src_base j :=
    Eq.trans (repCompareCell_src σ _ (O.whiskerOpR j (j + 1) (Nat.lt_succ_self j))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpR_src_base j))
        (repCompareCell_tableDisk_comp σ _ ⟨1, Nat.lt_succ_self 1⟩ _))
  whiskerOpR_tgt_base j :=
    Eq.trans (repCompareCell_tgt σ _ (O.whiskerOpR j (j + 1) (Nat.lt_succ_self j))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpR_tgt_base j))
        (repCompareCell_tableDisk_comp σ _ ⟨0, Nat.zero_lt_succ 1⟩ _))
  whiskerOpR_src_succ j b h :=
    Eq.trans (repCompareCell_src σ _ (O.whiskerOpR j (b + 1) (Nat.lt_succ_of_lt h))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpR_src_succ j b h))
        (repCompareCell_pairExt0 σ b j (j + 1) h (Nat.lt_succ_self j) Globe.Face.sigma _))
  whiskerOpR_tgt_succ j b h :=
    Eq.trans (repCompareCell_tgt σ _ (O.whiskerOpR j (b + 1) (Nat.lt_succ_of_lt h))).symm
      (Eq.trans (congrArg (repCompareCell σ _) (O.whiskerOpR_tgt_succ j b h))
        (repCompareCell_pairExt0 σ b j (j + 1) h (Nat.lt_succ_self j) Globe.Face.tau _))
  reversalOp_src j :=
    Eq.trans (repCompareCell_src σ (Table.point (j + 1)) (O.reversalOp j)).symm
      (Eq.trans (congrArg (repCompareCell σ (Table.point (j + 1))) (O.reversalOp_src j))
        (repCompareCell_incl_map σ (Globe.face j (j + 1) (Nat.lt_succ_self j) Globe.Face.tau)))
  reversalOp_tgt j :=
    Eq.trans (repCompareCell_tgt σ (Table.point (j + 1)) (O.reversalOp j)).symm
      (Eq.trans (congrArg (repCompareCell σ (Table.point (j + 1))) (O.reversalOp_tgt j))
        (repCompareCell_incl_map σ (Globe.face j (j + 1) (Nat.lt_succ_self j) Globe.Face.sigma)))
  identityOp_src j :=
    Eq.trans (repCompareCell_src σ (Table.point j) (O.identityOp j)).symm
      (Eq.trans (congrArg (repCompareCell σ (Table.point j)) (O.identityOp_src j))
        (repCompareCell_catId σ j))
  identityOp_tgt j :=
    Eq.trans (repCompareCell_tgt σ (Table.point j) (O.identityOp j)).symm
      (Eq.trans (congrArg (repCompareCell σ (Table.point j)) (O.identityOp_tgt j))
        (repCompareCell_catId σ j))

/-- The image of composition operations at its left whiskering operations. For a morphism of
globular extensions `σ : E → E'`, composition operations `O` on `E` and natural numbers `j < b`,
`w^L_{j,b}(σ_♯O) = σ(w^L_{j,b}(O))`. It is the unfolding equation of `def:ops-image` and has no
blueprint node of its own. -/
theorem CompositionOps.image_whiskerOpL (O : CompositionOps E) (σ : GlobularFunctor E E')
    (j b : Nat) (h : j < b) :
    (O.image σ).whiskerOpL j b h
      = repCompareCell σ (Table.pair (j + 1) j b (Nat.lt_succ_self j) h) (O.whiskerOpL j b h) := rfl

/-- The image of composition operations at its right whiskering operations. For a morphism of
globular extensions `σ : E → E'`, composition operations `O` on `E` and natural numbers `j < b`,
`w^R_{j,b}(σ_♯O) = σ(w^R_{j,b}(O))`. It is the unfolding equation of `def:ops-image` and has no
blueprint node of its own. -/
theorem CompositionOps.image_whiskerOpR (O : CompositionOps E) (σ : GlobularFunctor E E')
    (j b : Nat) (h : j < b) :
    (O.image σ).whiskerOpR j b h
      = repCompareCell σ (Table.pair b j (j + 1) h (Nat.lt_succ_self j)) (O.whiskerOpR j b h) := rfl

/-- The reversal operation `r_j(σ_♯O)` is the image `σ(r_j(O))`, part of `def:ops-image`; stated
for rewriting. -/
theorem CompositionOps.image_reversalOp (O : CompositionOps E) (σ : GlobularFunctor E E')
    (j : Nat) :
    (O.image σ).reversalOp j = repCompareCell σ (Table.point (j + 1)) (O.reversalOp j) := rfl

/-- The identity operation `e_j(σ_♯O)` is the image `σ(e_j(O))`, part of `def:ops-image`; stated
for rewriting. -/
theorem CompositionOps.image_identityOp (O : CompositionOps E) (σ : GlobularFunctor E E')
    (j : Nat) : (O.image σ).identityOp j = repCompareCell σ (Table.point j) (O.identityOp j) := rfl

/-- **Images of composition operations along identities** (blueprint `lem:ops-image-functorial`
(a)). For composition operations `O` on a globular extension `E`, the image of `O` along the
identity morphism of `E` is `O`. -/
theorem CompositionOps.image_id (O : CompositionOps E) : O.image (GlobularFunctor.id E) = O :=
  CompositionOps.ext (fun _ _ _ => repCompareCell_id _ _) (fun _ _ _ => repCompareCell_id _ _)
    (fun _ => repCompareCell_id _ _) (fun _ => repCompareCell_id _ _)

/-- **Images of composition operations along composites** (blueprint `lem:ops-image-functorial`
(b)). For composition operations `O` on a globular extension `E` and morphisms of globular
extensions `σ : E → E'` and `τ : E' → E''`, `(τ ∘ σ)_♯O = τ_♯(σ_♯O)`. In Lean
`GlobularFunctor.comp τ σ` is `τ ∘ σ`. -/
theorem CompositionOps.image_comp (O : CompositionOps E) (σ : GlobularFunctor E E')
    (τ : GlobularFunctor E' E'') : O.image (GlobularFunctor.comp τ σ) = (O.image σ).image τ :=
  CompositionOps.ext (fun _ _ _ => repCompareCell_comp σ τ _ _)
    (fun _ _ _ => repCompareCell_comp σ τ _ _) (fun _ => repCompareCell_comp σ τ _ _)
    (fun _ => repCompareCell_comp σ τ _ _)

end Globular

namespace Model

variable {E : GlobularExtension}

/-! ### Elements of a binary globular sum and the morphisms they name -/

/-- The pair `(u, v)` of a `p`-cell and a `q`-cell of a model `Y` as a tuple over the binary table
`T^{p,q}_j`, with `u` at position `0` and `v` at position `1`; the family of `def:pair-morphism`. -/
def pairCells (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q) :
    (i : Fin ((Table.pair p j q hp hq).width + 1)) →
      Y.val.Cell ((Table.pair p j q hp hq).label (Sum.inl i))
  | ⟨0, _⟩ => u
  | ⟨_ + 1, _⟩ => v

/-- For `u ∈ Y_p` and `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`, the pair `(u, v)` is a family
over `T^{p,q}_j` in `Y`: this equation is the only gluing equation of the table. Part of
`def:pair-morphism`. -/
theorem isFamily_pairCells (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    (Table.pair p j q hp hq).IsFamily (globCells Y.val) (pairCells Y hp hq u v) := by
  intro i
  cases i with
  | mk v' hv =>
    cases v' with
    | zero => exact hc
    | succ v' => exact absurd (Nat.lt_of_succ_lt_succ hv) (Nat.not_lt_zero v')

/-- **The morphism named by two cells** (blueprint `def:pair-morphism`). Let `E` be a globular
extension, `Y` a model of `E`, `p`, `j`, `q` natural numbers with `j < p` and `j < q`, and
`u ∈ Y_p`, `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`. The morphism named by `u` and `v` is the
morphism of models `⟨u, v⟩ : D^{T^{p,q}_j}_E → Y` named by the family `(u, v)` through the chosen
globular sum of `T^{p,q}_j` (`def:family-morphism`). The hypothesis `hc` is the displayed equation
of faces. -/
noncomputable def pairMap (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    (modelCat E).Hom (tableRep E (Table.pair p j q hp hq)) Y :=
  familyMap (chosenCocone_isColimit E (Table.pair p j q hp hq)) Y (pairCells Y hp hq u v)
    (isFamily_pairCells Y hp hq u v hc)

/-- **The values of the morphism named by two cells at the legs**, the first leg (blueprint
`lem:pair-morphism-legs`). For a model `Y` of a globular extension `E`, natural numbers `j < p` and
`j < q`, and `u ∈ Y_p`, `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`, `⟨u, v⟩(ℓ₀) = u`. -/
theorem pairMap_leg0 (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    (pairMap Y hp hq u v hc).app _ (pairLeg0 E p j q hp hq) = u :=
  familyMap_leg _ Y _ _ ⟨0, Nat.zero_lt_succ 1⟩

/-- **The values of the morphism named by two cells at the legs**, the second leg (blueprint
`lem:pair-morphism-legs`). For a model `Y` of a globular extension `E`, natural numbers `j < p` and
`j < q`, and `u ∈ Y_p`, `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`, `⟨u, v⟩(ℓ₁) = v`. -/
theorem pairMap_leg1 (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    (pairMap Y hp hq u v hc).app _ (pairLeg1 E p j q hp hq) = v :=
  familyMap_leg _ Y _ _ ⟨1, Nat.lt_succ_self 1⟩

/-- Two morphisms of models `D^{T^{p,q}_j}_E → Y` that agree at the legs `ℓ₀` and `ℓ₁` are equal:
the case of the binary table of part (c) of `thm:table-representable-families`. -/
theorem pairHom_ext {Y : Mod E} {p j q : Nat} {hp : j < p} {hq : j < q}
    (f g : (modelCat E).Hom (tableRep E (Table.pair p j q hp hq)) Y)
    (h0 : f.app _ (pairLeg0 E p j q hp hq) = g.app _ (pairLeg0 E p j q hp hq))
    (h1 : f.app _ (pairLeg1 E p j q hp hq) = g.app _ (pairLeg1 E p j q hp hq)) : f = g := by
  refine hom_ext_legs (chosenCocone_isColimit E (Table.pair p j q hp hq)) f g (fun i => ?_)
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ v =>
      cases v with
      | zero => exact h1
      | succ v => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)) (Nat.not_lt_zero v)

/-- **Elements of a binary globular sum and the morphisms they name** (blueprint
`lem:pair-element-family` (a)). Let `E` be a globular extension, `Y` a model of `E`, `p`, `j`, `q`
natural numbers with `j < p` and `j < q`, and `u ∈ Y_p`, `v ∈ Y_q` with
`σ_{j,p}^* u = τ_{j,q}^* v`. For every `n ≥ 0` and every `n`-cell `w` of `E` at `D_p ⨿_j D_q`, the
restriction of the element `⟨u, v⟩ ∈ Y(D_p ⨿_j D_q)` along `w` is the value at `w` of the morphism
`⟨u, v⟩`: `w^*⟨u, v⟩ = ⟨u, v⟩(w)`. -/
theorem restrict_pairElt (Y : Mod E) {p j q : Nat} (hp : j < p) (hq : j < q) (u : Y.val.Cell p)
    (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) {n : Nat}
    (w : E.Cell n (pairSum E p j q hp hq)) :
    Y.val.restrict w (pairElt Y hp hq u v hc) = (pairMap Y hp hq u v hc).app _ w := by
  -- The morphism named by the element `⟨u, v⟩` under Yoneda and the morphism `⟨u, v⟩` take the
  -- values `u` and `v` at the two legs (lem:pair-element-components), so they are equal.
  have h : (yonedaElt (X := Y.val) (pairElt Y hp hq u v hc) :
      (modelCat E).Hom (tableRep E (Table.pair p j q hp hq)) Y) = pairMap Y hp hq u v hc :=
    pairHom_ext _ _ (Eq.trans (pairElt_leg0 Y hp hq u v hc) (pairMap_leg0 Y hp hq u v hc).symm)
      (Eq.trans (pairElt_leg1 Y hp hq u v hc) (pairMap_leg1 Y hp hq u v hc).symm)
  exact PresheafHom.congr_app h _ w

/-- **Morphisms of models keep composability** (blueprint `lem:pair-element-family` (b), first
claim). Let `E` be a globular extension, `g : Y → Y'` a morphism of models of `E`, `p`, `j`, `q`
natural numbers with `j < p` and `j < q`, and `u ∈ Y_p`, `v ∈ Y_q` with
`σ_{j,p}^* u = τ_{j,q}^* v`. Then `σ_{j,p}^* g(u) = τ_{j,q}^* g(v)`. The proof uses that morphisms
of models commute with faces (`lem:iterated-face-face`). -/
theorem composable_map {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') {p j q : Nat} (hp : j < p)
    (hq : j < q) {u : Y.val.Cell p} {v : Y.val.Cell q}
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    cellFace Y'.val hp Globe.Face.sigma (g.app _ u) = cellFace Y'.val hq Globe.Face.tau (g.app _ v) :=
  Eq.trans (cellFace_map g hp Globe.Face.sigma u).symm
    (Eq.trans (congrArg (g.app _) hc) (cellFace_map g hq Globe.Face.tau v))

/-- **Composing the morphism named by two cells** (blueprint `lem:pair-element-family` (b)). Let
`E` be a globular extension, `g : Y → Y'` a morphism of models of `E`, `p`, `j`, `q` natural numbers
with `j < p` and `j < q`, and `u ∈ Y_p`, `v ∈ Y_q` with `σ_{j,p}^* u = τ_{j,q}^* v`. Then
`g ∘ ⟨u, v⟩ = ⟨g(u), g(v)⟩`; the equation of faces for `g(u)` and `g(v)` is `composable_map`. -/
theorem comp_pairMap {Y Y' : Mod E} (g : (modelCat E).Hom Y Y') {p j q : Nat} (hp : j < p)
    (hq : j < q) (u : Y.val.Cell p) (v : Y.val.Cell q)
    (hc : cellFace Y.val hp Globe.Face.sigma u = cellFace Y.val hq Globe.Face.tau v) :
    (modelCat E).comp g (pairMap Y hp hq u v hc)
      = pairMap Y' hp hq (g.app _ u) (g.app _ v) (composable_map g hp hq hc) :=
  pairHom_ext _ _
    (Eq.trans (congrArg (g.app _) (pairMap_leg0 Y hp hq u v hc)) (pairMap_leg0 Y' hp hq _ _ _).symm)
    (Eq.trans (congrArg (g.app _) (pairMap_leg1 Y hp hq u v hc)) (pairMap_leg1 Y' hp hq _ _ _).symm)

end Model

end HomotopyHypothesis
