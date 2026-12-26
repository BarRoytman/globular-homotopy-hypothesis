import HomotopyHypothesis.ComplexRestriction.ComposeIndex

/-!
# Restriction of complexes composes; injectivity of attaching cells propagates

This file proves two results of the blueprint section "Restricting complexes"
(`sec:restricting-complexes`): restriction of relative cell complexes composes
(`thm:restriction-compose`), and injectivity of attaching cells at the objects receiving a globe
passes along a morphism that restricts attachments to relative cell complexes
(`lem:invariant-propagates`). The maps of index sets of the first proof are in `ComposeIndex.lean`.

Composition (`restrictsComplexes_comp`). Let `G₁ : C → D₁` and `G₂ : D₁ → D₂` restrict relative cell
complexes with generator systems `Γ₁` and `Γ₂`, and let `π` be a function from the objects of `D₁`
to those of `C` with `G₁(π(d)) = d` for every object `d`. Then `G₂ ∘ G₁` restricts relative cell
complexes with the composite generator system `Γ₂ ∘_π Γ₁`. The proof is that of the blueprint. Let
`Q` present `i : X → Y` with dependencies `δ` through `G₂ ∘ G₁`.
* Step 1: restrict along `G₂`, with the dependencies `(b, x)` read as `(G₁(b), x)`; this gives a
  presentation `Q₂` of `G₂^*i`.
* Step 2: give each cell of `Q₂` a dependency through `G₁`. A cell of `Q` with dependency `(b, x)`
  gets `(b, x')` for a chosen preimage `x'` of `λ^Q_n(x)` in the stage of `Q₂` that its stage clause
  provides; a generated cell `(g, w)` of `Γ₂` gets `(π(a_g), x'')`, with `x''` a preimage of `w` in
  that stage, read at `G₁(π(a_g)) = a_g`.
* Step 3: restrict `Q₂` along `G₁`; this gives a presentation `Q₁` of `G₁^*G₂^*i = (G₂ ∘ G₁)^*i`.
* Step 4 and the final paragraph: the map of indices `compIdx` is a bijection that carries the cells
  and the stage clauses of `Q₁` to those of the composite system.

Propagation (`attachInjectiveAtGlobes_of_restrictsComplexes`). If attaching cells to models of `C`
is injective at the objects receiving a globe, every object of `D` receiving a globe is `G(b)` for
an object `b` of `C` receiving a globe, and the restriction `G^*i` of every attachment `i` of models
of `D` is a relative cell complex, then attaching cells to models of `D` is injective at the objects
receiving a globe: at such an object `G(b)`, the component of `i` is that of `G^*i` at `b`, which is
injective by `lem:complex-injective-invariant`. For a morphism that adjoins fillers, the hypothesis
on objects holds because it is surjective on objects (`lem:filling-bijective`) and an object of `C`
whose image receives a globe receives one (`thm:receives-globe`), as `rem:invariant-propagates`
records.

## Background

An object `e` receives a globe (`ReceivesGlobe`, `def:receives-globe`, in `Globular/Cell.lean`) if
there is a morphism `ι(Dₙ) → e` for some `n`. A relative cell complex is injective at every object
at which attaching cells is injective (`RelCellComplex.injective_of_attachInjectiveAt`,
`lem:complex-injective-invariant`, in `Models/Complex.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- **Restriction of complexes composes** (blueprint `thm:restriction-compose`). Let `G₁ : C → D₁`
and `G₂ : D₁ → D₂` be morphisms of globular extensions with generator systems `Γ₁` and `Γ₂` such
that `G₁` restricts relative cell complexes with `Γ₁` and `G₂` with `Γ₂`
(`def:restricts-complexes`), and let `π` be a function from the objects of `D₁` to those of `C` with
`G₁(π(d)) = d` for every object `d` of `D₁` (`hπ`). Then `G₂ ∘ G₁` restricts relative cell complexes
with the composite generator system `Γ₂ ∘_π Γ₁` (`Γ₁.comp Γ₂ π hπ`, `def:composite-generators`).

The proof restricts along `G₂`, with the dependencies read through `G₁`, and then along `G₁`, the
cells of the first restriction receiving the dependencies that their stage clauses provide; the map
of indices is a bijection (`compIdx_bijective`) that carries the cells (`compIdx₁_cell`,
`compIdx₂_cell`) and the stage clauses. -/
theorem restrictsComplexes_comp {C D₁ D₂ : GlobularExtension} {G₁ : GlobularFunctor C D₁}
    {G₂ : GlobularFunctor D₁ D₂} {Γ₁ : GenSystem G₁} {Γ₂ : GenSystem G₂}
    (h₁ : RestrictsComplexes Γ₁) (h₂ : RestrictsComplexes Γ₂)
    (π : D₁.cat.Obj → C.cat.Obj) (hπ : ∀ d : D₁.cat.Obj, G₁.obj (π d) = d) :
    RestrictsComplexes (Γ₁.comp Γ₂ π hπ) := by
  intro X Y i Q dep
  -- Step 1: restrict along `G₂`, with the dependencies read through `G₁`.
  let dep₂ : Q.Deps G₂ := fun a => (dep a).map (fun δ => ⟨G₁.obj δ.1, δ.2⟩)
  refine Exists.elim (h₂ X Y i Q dep₂) (fun Q₂ hQ₂ => Exists.elim hQ₂ (fun e₂ he₂ => ?_))
  -- Step 2: the dependencies of the cells of `Q₂` through `G₁`: a chosen preimage of the image of
  -- the dependency for a cell of `Q`, and a preimage of `w`, read at `G₁(π(a_g))`, for a generated
  -- cell `(g, w)` of `Γ₂`.
  let depA : (a₂ : Q₂.Idx) → (a : Q.Idx) →
      (o : Option (Σ b : C.cat.Obj, (Q.chain.obj a.1).val.obj (G₂.obj (G₁.obj b)))) →
      (∀ δ, o = some δ → Q₂.InStage a₂.1 (b := G₁.obj δ.1) ((Q.cocone.leg a.1).app _ δ.2)) →
      Option (Σ b : C.cat.Obj, (Q₂.chain.obj a₂.1).val.obj (G₁.obj b)) :=
    fun a₂ a o ho => match o, ho with
    | none, _ => none
    | some δ, ho' => some ⟨δ.1, Classical.choose (ho' δ rfl)⟩
  have hdepA : ∀ (a₂ : Q₂.Idx) (a : Q.Idx) o ho δ (hδ : o = some δ),
      depA a₂ a o ho = some ⟨δ.1, Classical.choose (ho δ hδ)⟩ := by
    intro a₂ a o ho δ hδ
    subst hδ
    rfl
  let depOf : (a₂ : Q₂.Idx) → (s : restrictIdx Γ₂ Q) → restrictIdxStage Γ₂ Q dep₂ Q₂ s a₂.1 →
      Option (Σ b : C.cat.Obj, (Q₂.chain.obj a₂.1).val.obj (G₁.obj b)) :=
    fun a₂ s hs => match s, hs with
    | Sum.inl a, hs' => depA a₂ a (dep a) (fun δ hδ => hs' ⟨G₁.obj δ.1, δ.2⟩ (by
        show (dep a).map _ = _
        rw [hδ]
        rfl))
    | Sum.inr ⟨g, _⟩, hs' => some ⟨π (Γ₂.arity g),
        (Q₂.chain.obj a₂.1).val.restrict (eqToHom (hπ (Γ₂.arity g))) (Classical.choose hs')⟩
  let dep₁ : Q₂.Deps G₁ := fun a₂ => depOf a₂ (e₂ a₂) ((he₂.right.right a₂).right)
  -- Step 3: restrict along `G₁`.
  refine Exists.elim (h₁ _ _ _ Q₂ dep₁) (fun Q₁ hQ₁ => Exists.elim hQ₁ (fun e₁ he₁ => ?_))
  have hb := compIdx_bijective Γ₁ Γ₂ π hπ Q Q₂ e₂ ⟨he₂.left, he₂.right.left⟩
  refine ⟨Q₁, fun q => compIdx Γ₁ Γ₂ π hπ Q Q₂ e₂ (e₁ q),
    fun q q' h => he₁.left (hb.left h), fun t => ?_, fun q => ⟨?_, ?_⟩⟩
  · refine Exists.elim (hb.right t) (fun s hs => Exists.elim (he₁.right.left s)
      (fun q hq => ⟨q, Eq.trans (congrArg _ hq) hs⟩))
  · -- Finally, the cells.
    refine Eq.trans ?_ (he₁.right.right q).left
    show restrictIdxCell (Γ₁.comp Γ₂ π hπ) Q (compIdx Γ₁ Γ₂ π hπ Q Q₂ e₂ (e₁ q)) = _
    generalize e₁ q = s
    match s with
    | Sum.inl a₂ =>
      refine Eq.trans (compIdx₁_cell Γ₁ Γ₂ π hπ Q (e₂ a₂)) ?_
      exact congrArg (fun c => (⟨c.1, (Y.val.restrictAlong G₂.functor).cellToRestrict G₁ c.2⟩ :
        Σ k : Nat, (restrictModel (GlobularFunctor.comp G₂ G₁) Y).val.Cell k))
        (he₂.right.right a₂).left
    | Sum.inr x => exact compIdx₂_cell Γ₁ Γ₂ π hπ Q Q₂ x
  · -- And the stage clauses.
    have hst := (he₁.right.right q).right
    show restrictIdxStage (Γ₁.comp Γ₂ π hπ) Q dep Q₁ (compIdx Γ₁ Γ₂ π hπ Q Q₂ e₂ (e₁ q)) q.1
    generalize e₁ q = s at hst
    match s, hst with
    | Sum.inl a₂, hst' =>
      have key : ∀ (t : restrictIdx Γ₂ Q) (ht : restrictIdxStage Γ₂ Q dep₂ Q₂ t a₂.1),
          (∀ δ, depOf a₂ t ht = some δ → Q₁.InStage q.1 ((Q₂.cocone.leg a₂.1).app _ δ.2)) →
          restrictIdxStage (Γ₁.comp Γ₂ π hπ) Q dep Q₁ (compIdx₁ Γ₁ Γ₂ π hπ Q t) q.1 := by
        intro t ht h
        match t, ht, h with
        | Sum.inl a, ht', h' =>
          intro δ hδ
          have h'' := h' _ (hdepA a₂ a (dep a) _ δ hδ)
          refine Eq.subst (motive := fun y => Q₁.InStage q.1 y) ?_ h''
          exact Classical.choose_spec (ht' ⟨G₁.obj δ.1, δ.2⟩ (by
            show (dep a).map _ = _
            rw [hδ]
            rfl))
        | Sum.inr ⟨g, ⟨w, _⟩⟩, ht', h' =>
          have h'' := h' _ rfl
          refine Eq.subst (motive := fun y => Q₁.InStage q.1 y) ?_ h''
          show (Q₂.cocone.leg a₂.1).app _ ((Q₂.chain.obj a₂.1).val.restrict
              (eqToHom (hπ (Γ₂.arity g))) (Classical.choose ht')) = compRead π hπ _ w
          refine Eq.trans ((Q₂.cocone.leg a₂.1).naturality _ _) ?_
          refine Eq.trans (congrArg _ (Classical.choose_spec ht')) ?_
          show Y.val.restrict (G₂.functor.map (eqToHom (hπ (Γ₂.arity g)))) w = _
          exact congrArg (fun t => Y.val.restrict t w) (G₂.functor.map_eqToHom _)
      exact key (e₂ a₂) ((he₂.right.right a₂).right) hst'
    | Sum.inr ⟨_, ⟨_, _⟩⟩, hst' => exact hst'

/-- **Injectivity of attaching cells propagates** (blueprint `lem:invariant-propagates`). Let
`G : C → D` be a morphism of globular extensions such that (a) attaching cells to models of `C` is
injective at the objects receiving a globe (`def:attach-injective`); (b) every object of `D` that
receives a globe (`def:receives-globe`) is `G(b)` for an object `b` of `C` that receives a globe;
and (c) for every morphism of models `i : X → X'` of `D` that attaches cells `c_a` to `X` along cell
data `L` (`def:is-attachment`), the restriction `G^*i` is a relative cell complex of models of `C`
(`def:rel-cell-complex`). Then attaching cells to models of `D` is injective at the objects
receiving a globe. At such an object `d = G(b)`, the component of `i` at `d` is that of `G^*i` at
`b`, which is injective by (a) and `lem:complex-injective-invariant`. -/
theorem attachInjectiveAtGlobes_of_restrictsComplexes {C D : GlobularExtension}
    {G : GlobularFunctor C D} (hC : AttachInjectiveAtGlobes C)
    (hG : ∀ d : D.cat.Obj, ReceivesGlobe D d → ∃ b : C.cat.Obj, G.obj b = d ∧ ReceivesGlobe C b)
    (h : ∀ (X X' : Mod D) (i : (modelCat D).Hom X X') (L : CellData X.val)
      (c : (a : L.Index) → X'.val.Cell (L.dim a)), IsAttachment i L c →
        IsRelCellComplex (restrictModelHom G i)) :
    AttachInjectiveAtGlobes D := by
  intro d hd X X' i L c hi
  refine Exists.elim (hG d hd) (fun b hb => ?_)
  have hbd : G.obj b = d := hb.left
  subst hbd
  refine Nonempty.elim (h X X' i L c hi) (fun Q' => ?_)
  have hinj : Function.Injective ((restrictModelHom G i).app b) :=
    Q'.injective_of_attachInjectiveAt (hC b hb.right)
  exact hinj

end HomotopyHypothesis.Model
