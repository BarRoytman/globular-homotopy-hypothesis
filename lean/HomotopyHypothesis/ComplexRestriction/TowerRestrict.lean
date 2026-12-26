import HomotopyHypothesis.ComplexRestriction.RestrictComplexes
import HomotopyHypothesis.ComplexRestriction.GeneratorsUpTo
import HomotopyHypothesis.Models.FlattenCells
import HomotopyHypothesis.Restriction.LaxSystem

/-!
# Restricting a lax system of relative cell complexes to the bottom

This file formalizes the subsection "Restricting a lax system to the bottom"
(`sec:restriction-towers-lax`) of the blueprint section "Towers": moving a presentation together
with its named cells (`lem:attaches-exactly-transport`), the tower index set (`def:tower-index`),
and the restriction theorem for a lax system (`thm:restriction-lax-system`).

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with chain `C = C_0 → C_1 → ⋯`,
steps `F_ℓ`, composites `F_{<ℓ} : C → C_ℓ` and legs `λ_ℓ : C_ℓ → D`, and suppose that every `F_{<ℓ}`
restricts relative cell complexes with `Γ_{<ℓ}` (which holds when attaching cells to models of `C`
is injective at the objects receiving a globe, `thm:restriction-finite-tower`). Let
`(X^{(ℓ)}, i_ℓ)_ℓ` be a lax system along the chain, with `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}`, let
`Q_ℓ` be a presentation of `i_ℓ` with dependencies `δ_ℓ` through `F_{<ℓ}`, and let
`v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` be morphisms of models whose restrictions
`F_{<ℓ}^* v_ℓ : F_{<ℓ}^* X^{(ℓ)} → F^* Z` form a colimit cocone of the restriction of the lax system
to the bottom (a gluing of the lax system provides them, `thm:glue-exists`). Then
`F_{<0}^* v_0 : X^{(0)} → F^* Z` has a presentation that attaches exactly the cells of the tower
index set (`LaxSystem.towerIdx`): the pairs `(ℓ, s)` of a level `ℓ` and an index `s` of
`R_{Γ_{<ℓ}}(Q_ℓ)`, that is, an index of `Q_ℓ` or a generated index `(g, w)` of `i_ℓ` for a generator
`g` of `Γ_{<ℓ}`. A cell of `Q_ℓ` with a dependency is attached at a step whose source stage contains
the image of the dependency in `F^* Z`, and a generated cell at a step whose source stage contains
the image of its element (`LaxSystem.restrictLeg_relCellComplex`). The proof restricts each `Q_ℓ`
along `F_{<ℓ}`, hands optional elements to the flattening theorem (`thm:flatten`), whose chain is
the restriction of the lax system to the bottom, and composes the bijections of index sets. The
compatibility of the `v_ℓ` is not used.

The restriction theorems for attachments and for the units of free models then rename the index set
and move the presentation: a presentation that attaches exactly a family of cells passes along a
bijection of index sets carrying the cells and the stage clauses (`AttachesExactly.reindex`), along
an isomorphism of the target (`AttachesExactly.pushIso`), and along an equation of morphisms
(`AttachesExactly.ofEq`, which holds by definition).

## Background

* From `Models/Complex.lean`: the index set `Q.Idx` of a presentation `Q` and the attached cell
  `Q.cellOf a` of an index, read in the target with its dimension (`def:presentation-index`); the
  proposition `Q.InStage n y` that `y` lies in stage `n` (`def:in-stage`);
  `Q.AttachesExactly cell stage` (`def:attaches-exactly`): a bijection `e` from `Q.Idx` onto the
  index set of `cell` with `cell (e a) = Q.cellOf a`, and `stage (e a) n` for the step `n` of `a`;
  the presentation `Q.pushIso e` of `e ∘ i` for an isomorphism `e` of the target
  (`def:presentation-push`); and `Q.ofEq h`, the same data read as a presentation of `i'` for an
  equation `h : i = i'`.
* From `RestrictComplexes.lean`, for a morphism `G` with a generator system `Γ` and a presentation
  `Q` of `i : X → Y`: dependencies `Q.Deps G` (`def:cell-dependencies`); the restriction index set
  `R_Γ(Q)` (`restrictIdx Γ Q`) of the indices of `Q` and the generated indices `(g, w)` of `i`, with
  their cells in `G^*Y` (`restrictIdxCell Γ Q`) and, for a presentation `Q'` of `G^*i`, their stage
  clauses (`restrictIdxStage Γ Q dep Q'`, `def:restriction-index`); and `RestrictsComplexes Γ`
  (`def:restricts-complexes`). From `GeneratorsUpTo.lean`, the generator system `Γ_{<ℓ}`
  (`P.tower.genUpTo ℓ`) of `F_{<ℓ}`, whose generators are the fillers adjoined at the steps below
  `ℓ` (`def:finite-tower-generators`).
* From `Restriction/LaxSystem.lean`: a lax system along the chain (`LaxSystem`, `def:lax-system`)
  has models `X^{(ℓ)}` of the stages and maps `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}` (`S.obj`, `S.map`);
  its restriction to the bottom is the chain of models `F_{<ℓ}^* X^{(ℓ)}` of `C` (`restrictObj`)
  with steps `F_{<ℓ}^* i_ℓ` (`restrictStep`); and a family of morphisms `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z`
  restricts to the family `F_{<ℓ}^* v_ℓ`, read in `F^* Z` along `λ_ℓ ∘ F_{<ℓ} = F` (`restrictLeg`,
  `def:lax-compatible-family`). From `Prerequisites/ChainSteps.lean`: `IsChainColimit obj step leg`
  says that the morphisms `leg` form a colimit cocone of the chain with stages `obj` and steps
  `step`, cocone equations included (`def:chain-colimit-unbundled`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Transport

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'}

/-- **Moving a presentation along a bijection of index sets** (blueprint
`lem:attaches-exactly-transport` (1)). Let `Q` attach exactly the cells `cell s`, `s ∈ S`, with
stage clauses `stage` (`def:attaches-exactly`), and let `φ : S → S'` be a bijection with
`cell' (φ s) = cell s`, and `stage' (φ s) n` whenever `stage s n`, for every `s` and `n`. Then `Q`
attaches exactly the cells `cell' s'`, `s' ∈ S'`, with the stage clauses `stage'`, by the bijection
of `Q` followed by `φ`. -/
theorem RelCellComplex.AttachesExactly.reindex {Q : RelCellComplex i} {S S' : Type}
    {cell : S → Σ k : Nat, X'.val.Cell k} {stage : S → Nat → Prop}
    {cell' : S' → Σ k : Nat, X'.val.Cell k} {stage' : S' → Nat → Prop}
    (h : Q.AttachesExactly cell stage) (φ : S → S') (hφi : Function.Injective φ)
    (hφs : Function.Surjective φ) (hcell : ∀ s : S, cell' (φ s) = cell s)
    (hstage : ∀ (s : S) (n : Nat), stage s n → stage' (φ s) n) :
    Q.AttachesExactly cell' stage' :=
  Exists.elim h (fun e he => ⟨fun a => φ (e a), fun _ _ haa => he.left (hφi haa),
    fun s' => Exists.elim (hφs s') (fun s hs => Exists.elim (he.right.left s)
      (fun a ha => ⟨a, Eq.trans (congrArg φ ha) hs⟩)),
    fun a => ⟨Eq.trans (hcell (e a)) (he.right.right a).left,
      hstage (e a) a.1 (he.right.right a).right⟩⟩)

/-- **Moving a presentation along an isomorphism of its target** (blueprint
`lem:attaches-exactly-transport` (2)). Let `Q`, a presentation of `i : X → X'`, attach exactly the
cells `cell s`, `s ∈ S`, with stage clauses `stage`, and let `e : X' ≅ X''` be an isomorphism of
models. If `cell' s = e(cell s)`, and `stage' s n` whenever `stage s n`, for every `s` and `n`, then
the presentation `Q.pushIso e` of `e ∘ i` (`def:presentation-push`) attaches exactly the cells
`cell' s` with the stage clauses `stage'`, by the bijection of `Q`: it has the index set of `Q`, and
its attached cells are the images under `e` of those of `Q` (`lem:presentation-push` (1)). -/
theorem RelCellComplex.AttachesExactly.pushIso {Q : RelCellComplex i} {X'' : Mod E}
    {S : Type} {cell : S → Σ k : Nat, X'.val.Cell k} {stage : S → Nat → Prop}
    (h : Q.AttachesExactly cell stage) (e : Iso (C := modelCat E) X' X'')
    {cell' : S → Σ k : Nat, X''.val.Cell k} {stage' : S → Nat → Prop}
    (hcell : ∀ s : S, cell' s = ⟨(cell s).1, e.hom.app _ (cell s).2⟩)
    (hstage : ∀ (s : S) (n : Nat), stage s n → stage' s n) :
    (Q.pushIso e).AttachesExactly cell' stage' :=
  Exists.elim h (fun f hf => ⟨f, hf.left, hf.right.left, fun a =>
    ⟨Eq.trans (hcell (f a)) (congrArg (fun c : Σ k : Nat, X'.val.Cell k =>
      (⟨c.1, e.hom.app _ c.2⟩ : Σ k : Nat, X''.val.Cell k)) (hf.right.right a).left),
      hstage (f a) a.1 (hf.right.right a).right⟩⟩)

/-- A presentation `Q` of `i₁`, read as a presentation of `i₂` along an equation `h : i₁ = i₂`,
attaches exactly the same cells with the same stage clauses, since `Q.ofEq h` has the chain, the
cells and the cocone of `Q`. This is the third transport mentioned in the proof of blueprint
`lem:attaches-exactly-transport`, which holds by definition. -/
theorem RelCellComplex.AttachesExactly.ofEq {i₁ i₂ : (modelCat E).Hom X X'}
    {Q : RelCellComplex i₁} (h : i₁ = i₂) {S : Type} {cell : S → Σ k : Nat, X'.val.Cell k}
    {stage : S → Nat → Prop} (hQ : Q.AttachesExactly cell stage) :
    (Q.ofEq h).AttachesExactly cell stage :=
  hQ

end Transport

section Tower

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The tower index set** of a lax system of presentations (blueprint `def:tower-index` (1)). For
a presentation `P` of `F : C → D`, a lax system `(X^{(ℓ)}, i_ℓ)_ℓ` along its chain and presentations
`Q_ℓ` of the `i_ℓ`, the pairs `(ℓ, s)` of a level `ℓ` and an index `s` of the restriction index set
`R_{Γ_{<ℓ}}(Q_ℓ)` (`restrictIdx`, `def:restriction-index`): an index of `Q_ℓ`, or a generated index
`(g, w)` of a generator `g` of `Γ_{<ℓ}`, with arity `a_g`, and an element
`w ∈ (F_ℓ^* X^{(ℓ+1)})(F_{<ℓ}(a_g))` that is not `i_ℓ(x)` for any `x`. -/
def LaxSystem.towerIdx (P : RelCellular F) (S : LaxSystem P.tower.chain)
    (Q : (ℓ : Nat) → RelCellComplex (S.map ℓ)) : Type :=
  Σ ℓ : Nat, restrictIdx (P.tower.genUpTo ℓ) (Q ℓ)

/-- **The cell of an index of the tower index set** (blueprint `def:tower-index` (2)), with its
dimension, for morphisms of models `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` into the restrictions of a model `Z` of
`D`: the cell `σ_s` of `s` (`restrictIdxCell`), a cell of `F_{<ℓ}^*(F_ℓ^* X^{(ℓ+1)})`, which is
`F_{<ℓ+1}^* X^{(ℓ+1)}` by definition, carried into `F^* Z` by the restriction `F_{<ℓ+1}^* v_{ℓ+1}`
(`LaxSystem.restrictLeg`). -/
noncomputable def LaxSystem.towerIdxCell (P : RelCellular F) (S : LaxSystem P.tower.chain)
    (Q : (ℓ : Nat) → RelCellComplex (S.map ℓ)) {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) :
    S.towerIdx P Q → Σ k : Nat, (restrictModel F Z).val.Cell k
  | ⟨ℓ, s⟩ => ⟨(restrictIdxCell (P.tower.genUpTo ℓ) (Q ℓ) s).1,
      (S.restrictLeg P v (ℓ + 1)).app _ (restrictIdxCell (P.tower.genUpTo ℓ) (Q ℓ) s).2⟩

/-- **The stage clauses of the tower index set** (blueprint `def:tower-index` (3)), for dependencies
`δ_ℓ` for the `Q_ℓ` through `F_{<ℓ}` (`def:cell-dependencies`) and a presentation `R` of
`F_{<0}^* v_0`. The clause of `(ℓ, (n, a))`, for an index `(n, a)` of `Q_ℓ` with
`δ_ℓ(n, a) = (b, x)`, says that `F_{<ℓ+1}^* v_{ℓ+1}(λ^{Q_ℓ}_n(x))` lies in stage `m` of `R`; it
holds for every `m` if `(n, a)` has no dependency. The clause of `(ℓ, (g, w))` says that
`F_{<ℓ+1}^* v_{ℓ+1}(w)` lies in stage `m` of `R`. -/
def LaxSystem.towerIdxStage (P : RelCellular F) (S : LaxSystem P.tower.chain)
    (Q : (ℓ : Nat) → RelCellComplex (S.map ℓ))
    (dep : (ℓ : Nat) → (Q ℓ).Deps (chainUpTo P.tower.chain ℓ)) {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (R : RelCellComplex (S.restrictLeg P v 0)) : S.towerIdx P Q → Nat → Prop
  | ⟨ℓ, Sum.inl a⟩, n => ∀ δ, dep ℓ a = some δ →
      R.InStage n ((S.restrictLeg P v (ℓ + 1)).app _ (((Q ℓ).cocone.leg a.1).app _ δ.2))
  | ⟨ℓ, Sum.inr ⟨_, w⟩⟩, n => R.InStage n ((S.restrictLeg P v (ℓ + 1)).app _ w.val)

/-- **Restricting a lax system of relative cell complexes to the bottom** (blueprint
`thm:restriction-lax-system`). Let `P = (t, λ)` present a relative cellular morphism `F : C → D`,
with chain `C = C_0 → C_1 → ⋯`, steps `F_ℓ` and composites `F_{<ℓ}`, such that `F_{<ℓ}` restricts
relative cell complexes with `Γ_{<ℓ}` for every `ℓ` (`def:restricts-complexes`,
`def:finite-tower-generators`). Let `(X^{(ℓ)}, i_ℓ)_ℓ` be a lax system along the chain
(`def:lax-system`); for every `ℓ` let `Q_ℓ` be a presentation of `i_ℓ` and `δ_ℓ` dependencies for
`Q_ℓ` through `F_{<ℓ}`; and let `v_ℓ : X^{(ℓ)} → λ_ℓ^* Z` be morphisms of models into the
restrictions of a model `Z` of `D` whose restrictions `F_{<ℓ}^* v_ℓ` form a colimit cocone of the
chain `F_{<ℓ}^* X^{(ℓ)}` with steps `F_{<ℓ}^* i_ℓ` (`def:lax-compatible-family`,
`def:chain-colimit-unbundled`). Then `F_{<0}^* v_0` has a presentation `R` as a relative cell
complex of models of `C` that attaches exactly the cells of the tower index set, with their stage
clauses for `(δ_ℓ)_ℓ` and `R` (`def:tower-index`, `def:attaches-exactly`).

Step 1: each `F_{<ℓ}^* i_ℓ` has a presentation `T_ℓ` that attaches exactly the cells of
`R_{Γ_{<ℓ}}(Q_ℓ)` with their stage clauses. Step 2: each cell of `T_ℓ`, attached at step `k`, gets
as optional element a preimage in stage `k` of `T_ℓ` of the element its stage clause names (the
image of the dependency of a cell of `Q_ℓ`, or the element `w` of a generated cell), and nothing for
a cell of `Q_ℓ` without dependency. Step 3: the `F_{<ℓ}^* i_ℓ` are the steps of the chain of which
the `F_{<ℓ}^* v_ℓ` form a colimit cocone, so `thm:flatten` composes the `T_ℓ` into one presentation
`R`; the bijection of indices is that of the flattening followed by those of the `T_ℓ`. The
compatibility of the `v_ℓ` is not used. -/
theorem LaxSystem.restrictLeg_relCellComplex (P : RelCellular F)
    (ht : ∀ ℓ : Nat, RestrictsComplexes (P.tower.genUpTo ℓ)) (S : LaxSystem P.tower.chain)
    (Q : (ℓ : Nat) → RelCellComplex (S.map ℓ))
    (dep : (ℓ : Nat) → (Q ℓ).Deps (chainUpTo P.tower.chain ℓ)) {Z : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z))
    (hv : IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v)) :
    ∃ R : RelCellComplex (S.restrictLeg P v 0),
      R.AttachesExactly (S.towerIdxCell P Q v) (S.towerIdxStage P Q dep v R) := by
  -- Step 1: each level, restricted to the bottom.
  have hT := fun ℓ : Nat => ht ℓ _ _ (S.map ℓ) (Q ℓ) (dep ℓ)
  let T : (ℓ : Nat) → RelCellComplex (S.restrictStep ℓ) := fun ℓ => Classical.choose (hT ℓ)
  have hTe := fun ℓ : Nat => Classical.choose_spec (hT ℓ)
  let eT : (ℓ : Nat) → (T ℓ).Idx → restrictIdx (P.tower.genUpTo ℓ) (Q ℓ) :=
    fun ℓ => Classical.choose (hTe ℓ)
  have heT := fun ℓ : Nat => Classical.choose_spec (hTe ℓ)
  -- Step 2: the optional elements handed to the flattening theorem.
  let depA : (ℓ : Nat) → (a : (T ℓ).Idx) → (b : (Q ℓ).Idx) →
      (o : Option (Σ c : C.cat.Obj,
        ((Q ℓ).chain.obj b.1).val.obj ((chainUpTo P.tower.chain ℓ).obj c))) →
      (∀ δ, o = some δ → (T ℓ).InStage a.1 (((Q ℓ).cocone.leg b.1).app _ δ.2)) →
      Option (Σ c : C.cat.Obj, ((T ℓ).chain.obj a.1).val.obj c) :=
    fun ℓ a b o ho => match o, ho with
    | none, _ => none
    | some δ, ho' => some ⟨δ.1, Classical.choose (ho' δ rfl)⟩
  have hdepA : ∀ (ℓ : Nat) (a : (T ℓ).Idx) (b : (Q ℓ).Idx) o ho δ (hδ : o = some δ),
      depA ℓ a b o ho = some ⟨δ.1, Classical.choose (ho δ hδ)⟩ := by
    intro ℓ a b o ho δ hδ
    subst hδ
    rfl
  let depOf : (ℓ : Nat) → (a : (T ℓ).Idx) → (s : restrictIdx (P.tower.genUpTo ℓ) (Q ℓ)) →
      restrictIdxStage (P.tower.genUpTo ℓ) (Q ℓ) (dep ℓ) (T ℓ) s a.1 →
      Option (Σ c : C.cat.Obj, ((T ℓ).chain.obj a.1).val.obj c) :=
    fun ℓ a s hs => match s, hs with
    | Sum.inl b, hs' => depA ℓ a b (dep ℓ b) hs'
    | Sum.inr ⟨_, _⟩, hs' => some ⟨_, Classical.choose hs'⟩
  let dep' : (ℓ : Nat) → (a : (T ℓ).Idx) →
      Option (Σ c : C.cat.Obj, ((T ℓ).chain.obj a.1).val.obj c) :=
    fun ℓ a => depOf ℓ a (eT ℓ a) ((heT ℓ).right.right a).right
  -- Step 3: flatten the restricted chain.
  refine Exists.elim (exists_flatten_option S.restrictObj S.restrictStep (S.restrictLeg P v) hv
    T dep') (fun R hR => Exists.elim hR (fun eR heR => ?_))
  refine ⟨R, fun r => ⟨(eR r).1, eT (eR r).1 (eR r).2⟩, ?_, ?_, fun r => ⟨?_, ?_⟩⟩
  · -- The map of indices is injective, as a composite of the bijections of the flattening and of
    -- the `T_ℓ`.
    intro r r' hrr'
    have h' : (⟨(eR r).1, eT (eR r).1 (eR r).2⟩ : S.towerIdx P Q)
        = ⟨(eR r').1, eT (eR r').1 (eR r').2⟩ := hrr'
    refine heR.left ?_
    generalize eR r = p at h' ⊢
    generalize eR r' = p' at h' ⊢
    match p, p', h' with
    | ⟨ℓ, a⟩, ⟨ℓ', a'⟩, h =>
      have h₁ := Sigma.mk.inj h
      have hℓ : ℓ = ℓ' := h₁.left
      subst hℓ
      have ha : a = a' := (heT ℓ).left (eq_of_heq h₁.right)
      subst ha
      rfl
  · -- It is surjective, for the same reason.
    intro t
    match t with
    | ⟨ℓ, s⟩ =>
      refine Exists.elim ((heT ℓ).right.left s) (fun a ha => ?_)
      refine Exists.elim (heR.right.left ⟨ℓ, a⟩) (fun r hr => ⟨r, ?_⟩)
      show (⟨(eR r).1, eT (eR r).1 (eR r).2⟩ : S.towerIdx P Q) = ⟨ℓ, s⟩
      rw [hr]
      exact congrArg (Sigma.mk ℓ) ha
  · -- The cells.
    refine Eq.trans ?_ (heR.right.right r).left.symm
    show S.towerIdxCell P Q v ⟨(eR r).1, eT (eR r).1 (eR r).2⟩ = _
    generalize eR r = p
    match p with
    | ⟨ℓ, a⟩ =>
      exact congrArg (fun c => (⟨c.1, (S.restrictLeg P v (ℓ + 1)).app _ c.2⟩ :
        Σ k : Nat, (restrictModel F Z).val.Cell k)) ((heT ℓ).right.right a).left
  · -- The stage clauses, through the optional elements.
    have hdep := (heR.right.right r).right
    show S.towerIdxStage P Q dep v R ⟨(eR r).1, eT (eR r).1 (eR r).2⟩ r.1
    generalize eR r = p at hdep
    match p, hdep with
    | ⟨ℓ, a⟩, hdep' =>
      have key : ∀ (s : restrictIdx (P.tower.genUpTo ℓ) (Q ℓ))
          (hs : restrictIdxStage (P.tower.genUpTo ℓ) (Q ℓ) (dep ℓ) (T ℓ) s a.1),
          (∀ δ, depOf ℓ a s hs = some δ → R.InStage r.1
            ((S.restrictLeg P v (ℓ + 1)).app _ (((T ℓ).cocone.leg a.1).app _ δ.2))) →
          S.towerIdxStage P Q dep v R ⟨ℓ, s⟩ r.1 := by
        intro s hs h
        match s, hs, h with
        | Sum.inl b, hs', h' =>
          intro δ hδ
          have h'' := h' _ (hdepA ℓ a b (dep ℓ b) hs' δ hδ)
          refine Eq.subst (motive := fun y => R.InStage r.1 y) ?_ h''
          exact congrArg ((S.restrictLeg P v (ℓ + 1)).app _)
            (Classical.choose_spec (hs' δ hδ))
        | Sum.inr ⟨_, ⟨_, _⟩⟩, hs', h' =>
          have h'' := h' _ rfl
          refine Eq.subst (motive := fun y => R.InStage r.1 y) ?_ h''
          exact congrArg ((S.restrictLeg P v (ℓ + 1)).app _) (Classical.choose_spec hs')
      exact key (eT ℓ a) ((heT ℓ).right.right a).right hdep'

end Tower

end HomotopyHypothesis.Model
