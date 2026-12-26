import HomotopyHypothesis.PresentedComplexes.FreeChain
import HomotopyHypothesis.Globular.RestrictCell

/-!
# Free models of an attachment, and the free models of the stages of a complex

Let `σ : E → E'` be a morphism of globular extensions. This file formalizes the middle of the
subsection "Free models along a morphism" of the blueprint section "Complexes and pairs"
(`sec:presentedcomplexes-complexes`). Boundary data and cell data of a restriction `σ^*Y` are read
in `Y` (`bdryOfRestrict`, `def:bdry-of-restrict`; `CellData.ofRestrict`, `def:free-complex-cells`).
If a morphism of models `i : X → X'` attaches cells `c_a` along cell data `K`, and `u : X → σ^*M`
and `u' : X' → σ^*M'` exhibit free models, then the factorization `F(i) = lift^σ(u' ∘ i) : M → M'`
attaches the cells `u'(c_a)`, read in `M'`, along the cell data `u(K)` read in `M`
(`IsAttachment.freeLift`, `lem:free-complex-attach`). For a chain `X = X_0 → X_1 → ⋯` of models
of `E` and a free model `u_X : X → σ^*F_X` of `X`, the chosen free models of its stages are
`(F_X, u_X)` at stage `0` and the free models `σ_!X_{n+1}` with their units at stage `n + 1`
(`FreeStages.ofBase`, `def:free-complex-chain`). The file `FreeComplex.lean` assembles those of the
chain of a complex into the free model of the complex (`def:free-complex`), and the chapter
"Attaching cells along their sources" those of the chain of a relative J_σ-cell complex.

The proofs are those of the blueprint. The empty model of `E'`, with the morphism from the empty
model of `E`, is a free model of the empty model (`isFreeModel_emptyHom`); it is the free model at
stage `0` for a complex, the case of the empty model.

## Background

For a morphism of globular extensions `σ : E → E'` and a model `Y` of `E'`, the restriction
`σ^*Y` (`restrictModel σ Y`, and `restrictModelHom σ u` for a morphism `u`, in
`Restriction/Restrict.lean`, `def:restrict-model`) is a model of `E`. Its `n`-cells are identified
with those of `Y` by `cellToRestrict` and the reverse map `cellOfRestrict`, and its boundary data
with those of `Y` by `bdryToRestrict` (in `Globular/RestrictCell.lean`, `def:cell-to-restrict` and
`def:bdry-to-restrict`). Cell data `K` on a presheaf (`CellData`, `Models/Attach.lean`,
`def:cell-data`) have a set `K.Index`, dimensions `K.dim a` and boundary data `K.bdry a`, and
`K.map g` is their image under a morphism `g` (`def:cell-data-operations` (1)). A morphism of models
`i : X → X'` attaches the cells `c_a` to `X` along `K` (`IsAttachment i K c`, `def:is-attachment`)
if each `c_a` has boundary `i(β_a)`, and if for every morphism of models `g : X → Y` and every
choice of cells `y_a` of `Y` with boundaries `g(β_a)` there is exactly one morphism of models
`g' : X' → Y` with `g' ∘ i = g` and `g'(c_a) = y_a`. Free models along `σ` (`IsFreeModel σ η`,
`def:free-model`), the factorization `hX.lift W f` (`def:free-model-lift`) and free models of the
stages of a chain (`FreeStages`, `def:free-stages`) are recalled in `FreeChain.lean`; the chosen
free model `σ_! X` and its unit are `freeModel σ X` and `freeModelUnit σ X`
(`Restriction/FreeFunctor.lean`, `def:free-model-construction`). A chain `c : ChainFrom (modelCat
E) X` (`Prerequisites/Chain.lean`, `def:chain`) has the stages `c.next n = X_{n+1}`; the morphism of
models from the empty model to `Y` is `emptyHom Y`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E E' : GlobularExtension}

/-- Two parallel `m`-cells of the restriction `σ^* Y`, read as cells of `Y`, are parallel in `Y`.
This is the converse of lem:cell-to-restrict-parallel; it is the argument, in the proof of
def:free-complex-cells, that the boundary data `β'_{n,a}` are well defined. -/
theorem parallel_cellOfRestrict (σ : GlobularFunctor E E') (Y : Presheaf E'.cat) :
    ∀ (m : Nat) (s t : (Y.restrictAlong σ.functor).Cell m),
      (Y.restrictAlong σ.functor).Parallel m s t →
        Y.Parallel m (Y.cellOfRestrict σ s) (Y.cellOfRestrict σ t)
  | 0, _, _, _ => trivial
  | _ + 1, s, t, h => by
    refine ⟨Y.cellToRestrict_injective σ ?_, Y.cellToRestrict_injective σ ?_⟩
    · refine Eq.trans (Y.cellToRestrict_src σ _).symm ?_
      refine Eq.trans ?_ (Y.cellToRestrict_src σ _)
      rw [Y.cellToRestrict_cellOfRestrict σ s, Y.cellToRestrict_cellOfRestrict σ t]
      exact h.left
    · refine Eq.trans (Y.cellToRestrict_tgt σ _).symm ?_
      refine Eq.trans ?_ (Y.cellToRestrict_tgt σ _)
      rw [Y.cellToRestrict_cellOfRestrict σ s, Y.cellToRestrict_cellOfRestrict σ t]
      exact h.right

/-- **Boundary data of a restricted presheaf read in the presheaf** (def:bdry-of-restrict). Reads a
boundary datum of the restriction `σ^* Y` as a boundary datum of `Y`: the unique datum in dimension
`0`, and in dimension `m + 1` the pair of its members read as `m`-cells of `Y`. It reverses the
identification of def:bdry-to-restrict and is the reading used in def:free-complex-cells (1). -/
def bdryOfRestrict (σ : GlobularFunctor E E') (Y : Presheaf E'.cat) :
    (n : Nat) → (Y.restrictAlong σ.functor).Bdry n → Y.Bdry n
  | 0, _ => ()
  | m + 1, p =>
    ⟨Y.cellOfRestrict σ p.src, Y.cellOfRestrict σ p.tgt,
      parallel_cellOfRestrict σ Y m p.src p.tgt p.parallel⟩

/-- **Cell data of a restriction read in the presheaf** (def:free-complex-cells). For a morphism
of globular extensions `σ : E → E'`, a presheaf `Y` on `E'` and cell data `K` on the restriction
`σ^*Y`, with set `A`, dimensions `n_a` and boundary data `β_a`, the cell data on `Y` with the set
`A`, the dimensions `n_a` and the boundary data `β_a` read in `Y` (def:bdry-of-restrict). -/
def CellData.ofRestrict (σ : GlobularFunctor E E') (Y : Presheaf E'.cat)
    (K : CellData (Y.restrictAlong σ.functor)) : CellData Y where
  Index := K.Index
  dim := K.dim
  bdry a := bdryOfRestrict σ Y (K.dim a) (K.bdry a)

/-- A boundary datum of `σ^* Y`, read in `Y` by `bdryOfRestrict` and read back in `σ^* Y` by the
identification of def:bdry-to-restrict, is the datum itself. It follows from
lem:cell-to-restrict-inv, as in the proof of lem:free-complex-attach. -/
theorem bdryToRestrict_bdryOfRestrict (σ : GlobularFunctor E E') (Y : Presheaf E'.cat) :
    ∀ (n : Nat) (β : (Y.restrictAlong σ.functor).Bdry n),
      Y.bdryToRestrict σ n (bdryOfRestrict σ Y n β) = β
  | 0, () => rfl
  | _ + 1, p => Presheaf.PairOf.ext (Y.cellToRestrict_cellOfRestrict σ p.src)
      (Y.cellToRestrict_cellOfRestrict σ p.tgt)

/-- **Free models of an attachment** (lem:free-complex-attach). Let `σ : E → E'` be a morphism of
globular extensions, `i : X → X'` a morphism of models of `E` that attaches cells `c_a` to `X`
along cell data `K` on `X`, and `u : X → σ^*M`, `u' : X' → σ^*M'` morphisms of models that exhibit
`M` and `M'` as free models of `E'` on `X` and on `X'` along `σ`. Then the factorization
`F(i) = lift^σ(u' ∘ i) : M → M'` of `u' ∘ i` through `u` attaches the cells `u'(c_a)`, read as
cells of `M'`, to `M` along the cell data `u(K)` read in `M` (def:free-complex-cells). -/
theorem IsAttachment.freeLift {σ : GlobularFunctor E E'} {X X' : Mod E}
    {i : (modelCat E).Hom X X'} {K : CellData X.val} {c : (a : K.Index) → X'.val.Cell (K.dim a)}
    (h : IsAttachment i K c) {M M' : Mod E'} {u : (modelCat E).Hom X (restrictModel σ M)}
    {u' : (modelCat E).Hom X' (restrictModel σ M')} (hu : IsFreeModel σ u)
    (hu' : IsFreeModel σ u') :
    IsAttachment (hu.lift M' ((modelCat E).comp u' i)) ((K.map u).ofRestrict σ M.val)
      (fun a => M'.val.cellOfRestrict σ (u'.app _ (c a))) := by
  -- The square `σ^*F(i) ∘ u = u' ∘ i` (lem:free-model-lift (1)), the one fact of the blueprint
  -- proof besides the freeness of `u` and `u'`.
  have hsq : (modelCat E).comp (restrictModelHom σ (hu.lift M' ((modelCat E).comp u' i))) u
      = (modelCat E).comp u' i := hu.lift_unit M' _
  refine ⟨fun a => ?_, fun W g z hz => ?_⟩
  · -- Condition (1) of def:is-attachment. In `σ^*M'` the boundary of `u'(c_a)` is
    -- `u'(i(β_a)) = σ^*F(i)(u(β_a))`, by the boundary condition of `i` and the square.
    have hx : (restrictModel σ M').val.bdryOf (K.dim a) (u'.app _ (c a))
        = Presheaf.Bdry.map (restrictModelHom σ (hu.lift M' ((modelCat E).comp u' i))) (K.dim a)
            (Presheaf.Bdry.map u _ (K.bdry a)) := by
      refine Eq.trans (Presheaf.bdryOf_map u' _ _).symm ?_
      refine Eq.trans (congrArg (Presheaf.Bdry.map u' _) (h.bdry_cell a)) ?_
      refine Eq.trans (Presheaf.Bdry.map_comp u' i _ _).symm ?_
      refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t (K.dim a) (K.bdry a)) hsq.symm) ?_
      exact Presheaf.Bdry.map_comp (restrictModelHom σ (hu.lift M' ((modelCat E).comp u' i))) u _ _
    -- Read in `M'` (lem:bdry-to-restrict-bdry (3)), it is `F(i)` of the datum `u(β_a)` read in `M`.
    refine Presheaf.bdryOf_cellOfRestrict σ M'.val _ _ _ (Eq.trans hx ?_)
    refine Eq.trans (congrArg (Presheaf.Bdry.map
      (restrictModelHom σ (hu.lift M' ((modelCat E).comp u' i))) (K.dim a))
        (bdryToRestrict_bdryOfRestrict σ M.val _ (Presheaf.Bdry.map u _ (K.bdry a))).symm) ?_
    exact Presheaf.bdryToRestrict_map σ (hu.lift M' ((modelCat E).comp u' i)) _ _
  · -- Condition (2). Read in `σ^*W`, each `z_a` fills `g^♭(β_a)`, where `g^♭ = σ^*g ∘ u`.
    have hz' : ∀ a : K.Index,
        (restrictModel σ W).val.bdryOf (K.dim a) (W.val.cellToRestrict σ (z a))
          = Presheaf.Bdry.map ((modelCat E).comp (restrictModelHom σ g) u) (K.dim a)
              (K.bdry a) := by
      intro a
      refine Eq.trans (Presheaf.bdryOf_cellToRestrict_of_eq_map σ g _ _ (z a) (hz a)) ?_
      refine Eq.trans (congrArg (Presheaf.Bdry.map (restrictModelHom σ g) (K.dim a))
        (bdryToRestrict_bdryOfRestrict σ M.val _ (Presheaf.Bdry.map u _ (K.bdry a)))) ?_
      exact (Presheaf.Bdry.map_comp (restrictModelHom σ g) u _ _).symm
    -- The attachment `i` gives `h₁ : X' → σ^*W` with `h₁ ∘ i = g^♭` and `h₁(c_a) = z_a`; its
    -- factorization `h' = lift^σ(h₁)` through `u'` is the wanted morphism.
    refine Exists.elim (h.universal (restrictModel σ W)
      ((modelCat E).comp (restrictModelHom σ g) u)
      (fun a => W.val.cellToRestrict σ (z a)) hz') (fun h₁ hh₁ => ?_)
    have hl : (modelCat E).comp (restrictModelHom σ (hu'.lift W h₁)) u' = h₁ :=
      hu'.lift_unit W h₁
    refine ⟨hu'.lift W h₁, ⟨?_, fun a => ?_⟩, fun g'' hg'' => ?_⟩
    · -- Existence: `h' ∘ F(i) = g`, checked after restriction and composition with `u`.
      refine hu.hom_ext _ _ ?_
      show (modelCat E).comp (restrictModelHom σ (hu'.lift W h₁))
          ((modelCat E).comp (restrictModelHom σ (hu.lift M' ((modelCat E).comp u' i))) u)
        = (modelCat E).comp (restrictModelHom σ g) u
      refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ (hu'.lift W h₁))) hsq) ?_
      exact Eq.trans (congrArg (fun t => (modelCat E).comp t i) hl) hh₁.left.left
    · -- Then `h'(u'(c_a)) = z_a`, read in `W` (lem:cell-of-restrict-map).
      refine Eq.trans (Presheaf.cellOfRestrict_map σ (hu'.lift W h₁) _) ?_
      refine Eq.trans (congrArg (W.val.cellOfRestrict σ)
        (congrArg (fun t : (modelCat E).Hom X' (restrictModel σ W) => t.app _ (c a)) hl)) ?_
      refine Eq.trans (congrArg (W.val.cellOfRestrict σ) (hh₁.left.right a)) ?_
      exact W.val.cellOfRestrict_cellToRestrict σ (z a)
    · -- Uniqueness: `σ^*g'' ∘ u'` has the two properties of `h₁`, so `g'' = lift^σ(h₁)`.
      refine hu'.lift_unique W h₁ g'' (hh₁.right _ ⟨?_, fun a => ?_⟩)
      · show (modelCat E).comp (restrictModelHom σ g'') ((modelCat E).comp u' i)
          = (modelCat E).comp (restrictModelHom σ g) u
        refine Eq.trans (congrArg ((modelCat E).comp (restrictModelHom σ g'')) hsq.symm) ?_
        exact congrArg (fun t => (modelCat E).comp (restrictModelHom σ t) u) hg''.left
      · have hc : W.val.cellOfRestrict σ ((restrictModelHom σ g'').app _ (u'.app _ (c a)))
            = z a :=
          Eq.trans (Presheaf.cellOfRestrict_map σ g'' _).symm (hg''.right a)
        refine Eq.trans (W.val.cellToRestrict_cellOfRestrict σ _).symm ?_
        exact congrArg (W.val.cellToRestrict σ) hc

/-- The morphism of models from the empty model of `E` to `σ^* ∅` exhibits the empty model of `E'`
as a free model of `E'` on the empty model of `E` along `σ` (def:free-model): every morphism of
models out of an empty model is the morphism from the empty model. This makes the unit `u_0`
free. -/
theorem isFreeModel_emptyHom (σ : GlobularFunctor E E') :
    IsFreeModel σ (emptyHom (restrictModel σ (emptyModel E'))) := by
  intro W f
  refine ⟨emptyHom W, Eq.trans (eq_emptyHom _) (eq_emptyHom f).symm, fun u' _ => eq_emptyHom u'⟩

/-- **The chosen free models of the stages of a chain** (def:free-complex-chain). Let `σ : E → E'`
be a morphism of globular extensions, `X = X_0 → X_1 → ⋯` a chain of models of `E` starting at `X`,
and `u_X : X → σ^*F_X` a morphism of models that exhibits `F_X` as a free model of `E'` on `X`
along `σ` (`hX`). The chosen free models of the stages of the chain (def:free-stages) are
`(F_X, u_X)` at stage `0` and the free models `(σ_!X_{n+1}, η^σ_{X_{n+1}})` of
def:free-model-construction at stage `n + 1`, free by thm:free-model-exists. -/
noncomputable def FreeStages.ofBase {X : Mod E} (c : ChainFrom (modelCat E) X)
    (σ : GlobularFunctor E E') {FX : Mod E'} {uX : (modelCat E).Hom X (restrictModel σ FX)}
    (hX : IsFreeModel σ uX) : FreeStages σ c where
  base := FX
  next n := freeModel σ (c.next n)
  unit n := match n with
    | 0 => uX
    | k + 1 => freeModelUnit σ (c.next k)
  isFree n := match n with
    | 0 => hX
    | k + 1 => isFreeModel_freeModelUnit σ (c.next k)

end HomotopyHypothesis.Model
