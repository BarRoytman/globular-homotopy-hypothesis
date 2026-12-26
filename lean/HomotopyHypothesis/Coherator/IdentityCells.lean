import HomotopyHypothesis.Coherator.Composites

/-!
# Identity cells, and the faces of reversals below codimension one

Let `E` be a globular extension, `O` composition operations on `E` and `Y` a model of `E`. This
file defines the identity cell `1_y = e_j^* y` of a `j`-cell `y` of `Y`, the restriction of `y`
along the identity operation `e_j` of `O` (blueprint `def:ops-identity-cells`), and proves that
`1_y` is a `(j+1)`-cell from `y` to `y` and that morphisms of models preserve identity cells
(`lem:ops-identity-faces`). It also proves part (2) of `lem:ops-reversal-faces`: the reversal `m⁻¹`
of a `(j+1)`-cell `m` has the faces of `m` in every dimension `a < j`. Part (1) of that lemma, the
source and the target of `m⁻¹`, is in `Coherator/Composites.lean`. All three labels belong to
the section "Composites, reversals and identity cells" (`sec:aracoherators-composites`).

The proofs follow the blueprint. The source and the target of `e_j` are identities by the
equations that `O` carries, so each of `s(1_y) = y` and `t(1_y) = y` is one application of the
composition law of restriction followed by restriction along an identity.

The main declarations are `CompositionOps.identity`, `CompositionOps.identity_src_tgt`,
`CompositionOps.identity_map` and `CompositionOps.reversal_cellFace_below`.

## Background

*Composition operations* `O` on `E` (`CompositionOps`, in `Coherator/CompositionOps.lean`)
consist of left and right whiskering operations and, for every `j`, a reversal operation `r_j`, a
`(j+1)`-cell of `E` at `ι(D_{j+1})`, and an identity operation `e_j` (`identityOp`), a
`(j+1)`-cell of `E` at `ι(D_j)`, together with equations saying that each operation fills a
prescribed parallel pair; for `e_j` these are `s(e_j) = t(e_j) = id_{ι(D_j)}`. The reversal
`m⁻¹ = r_j^* m` of a `(j+1)`-cell `m` of `Y` (`CompositionOps.reversal`, in
`Coherator/Composites.lean`) runs from `t(m)` to `s(m)`. For `a < b` and a label
`ε ∈ {σ, τ}`, the face `ε_{a,b}^* x` of a `b`-cell `x` of a presheaf `X` in dimension `a` is
written `cellFace X h ε x` (in `Coherator/FacesAndElements.lean`); it is the restriction of `x` along
`ι(ε_{a,b})`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {E : GlobularExtension}

/-- The identity cell `1_y = e_j^* y` of a `j`-cell `y` of a model `Y` of `E`, computed with
composition operations `O` on `E`: the `(j+1)`-cell of `Y` obtained by restricting `y` along the
identity operation `e_j : ι(D_{j+1}) → ι(D_j)` of `O` (blueprint `def:ops-identity-cells`). Here
`Y.val.Cell j` is the set `Y(ι(D_j))` of `j`-cells of the underlying presheaf of `Y`. -/
def CompositionOps.identity (O : CompositionOps E) (Y : Mod E) {j : Nat} (y : Y.val.Cell j) :
    Y.val.Cell (j + 1) :=
  Y.val.restrict (O.identityOp j) y

/-- The defining equation `1_y = e_j^* y` of the identity cell, stated for rewriting. -/
theorem CompositionOps.identity_def (O : CompositionOps E) (Y : Mod E) {j : Nat}
    (y : Y.val.Cell j) : O.identity Y y = Y.val.restrict (O.identityOp j) y := rfl

/-- Source and target of identity cells (blueprint `lem:ops-identity-faces`, part (1)). Let `O` be
composition operations on a globular extension `E`, `Y` a model of `E` and `y` a `j`-cell of `Y`.
Then the identity cell `1_y` computed with `O` runs from `y` to `y`: `s(1_y) = y` and
`t(1_y) = y`. -/
theorem CompositionOps.identity_src_tgt (O : CompositionOps E) (Y : Mod E) {j : Nat}
    (y : Y.val.Cell j) : Y.val.src (O.identity Y y) = y ∧ Y.val.tgt (O.identity Y y) = y :=
  -- In each component, `s(e_j^* y) = (e_j ∘ ι(σ_{j,j+1}))^* y = id^* y = y` (respectively with
  -- `t` and `τ`): the composition law of restriction, the equation `s(e_j) = id` (respectively
  -- `t(e_j) = id`) carried by `O`, and restriction along an identity.
  ⟨Eq.trans (Y.val.restrict_comp (O.identityOp j) (E.globeFace j Globe.Face.sigma) y).symm
      (Eq.trans (congrArg (fun f => Y.val.restrict f y) (O.identityOp_src j))
        (Y.val.restrict_id _ y)),
    Eq.trans (Y.val.restrict_comp (O.identityOp j) (E.globeFace j Globe.Face.tau) y).symm
      (Eq.trans (congrArg (fun f => Y.val.restrict f y) (O.identityOp_tgt j))
        (Y.val.restrict_id _ y))⟩

/-- Morphisms of models preserve identity cells (blueprint `lem:ops-identity-faces`, part (2)).
Let `O` be composition operations on a globular extension `E`, `g : Y → Y'` a morphism of models of
`E` and `y` a `j`-cell of `Y`. Then `g(1_y) = 1_{g(y)}`, both identity cells computed with `O`.
Here `g.app _` is the map that `g` induces on cells; the proof is the naturality of `g` at the
identity operation `e_j`. -/
theorem CompositionOps.identity_map {Y Y' : Mod E} (O : CompositionOps E)
    (g : (modelCat E).Hom Y Y') {j : Nat} (y : Y.val.Cell j) :
    g.app _ (O.identity Y y) = O.identity Y' (g.app _ y) :=
  g.naturality _ y

/-- Faces of reversals below codimension one (blueprint `lem:ops-reversal-faces`, part (2)). Let
`O` be composition operations on a globular extension `E`, `Y` a model of `E`, `m` a `(j+1)`-cell
of `Y`, `a < j` a natural number and `ε ∈ {σ, τ}` a label. Then the reversal `m⁻¹` computed with
`O` satisfies `ε_{a,j+1}^* (m⁻¹) = ε_{a,j+1}^* m`. -/
theorem CompositionOps.reversal_cellFace_below (O : CompositionOps E) (Y : Mod E) {a j : Nat}
    (haj : a < j) (e : Globe.Face) (m : Y.val.Cell (j + 1)) :
    cellFace Y.val (Nat.lt_trans haj (Nat.lt_succ_self j)) e (O.reversal Y m)
      = cellFace Y.val (Nat.lt_trans haj (Nat.lt_succ_self j)) e m := by
  -- First, a face of `m⁻¹` in dimension `a < j` is the face of its source
  -- (`lem:iterated-face-face`, inner label `σ`).
  have h₁ : cellFace Y.val (Nat.lt_trans haj (Nat.lt_succ_self j)) e (O.reversal Y m)
      = cellFace Y.val haj e (Y.val.src (O.reversal Y m)) :=
    (cellFace_cellFace Y.val haj (Nat.lt_succ_self j) e Globe.Face.sigma (O.reversal Y m)).symm
  -- The source of `m⁻¹` is `t(m)` (part (1) of the lemma).
  have h₂ : cellFace Y.val haj e (Y.val.src (O.reversal Y m)) = cellFace Y.val haj e (Y.val.tgt m) :=
    congrArg (cellFace Y.val haj e) (O.reversal_src Y m)
  -- Finally, the face of `t(m)` in dimension `a` is that of `m` (`lem:iterated-face-face`, inner
  -- label `τ`).
  exact Eq.trans h₁ (Eq.trans h₂
    (cellFace_cellFace Y.val haj (Nat.lt_succ_self j) e Globe.Face.tau m))

end HomotopyHypothesis.Globular
