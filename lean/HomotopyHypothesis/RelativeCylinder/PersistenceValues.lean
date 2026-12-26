import HomotopyHypothesis.RelativeCylinder.PersistenceMatching

/-!
# Subcomplexes along a matching

Let `Θ` be a globular completion and `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`.
Let `(Z, A)` be a pair of complexes over `E` with attached cells `z_a`, `(Z', A')` a pair of
complexes over `E'` with attached cells `z'_{a'}`, and `η : Z → σ^*Z'` a morphism of models of `E`.
For a matching `(e, η)` of `(Z, A)` with `(Z', A')`, this file proves `lem:matching-subcomplexes`: a
cell `z` of `Z` lies in `Z_A` if and only if `η(z)` lies in `Z'_{A'}` (`mem_iff_of_matching`). It
also proves facts on faces, generated cells and preimage markings along a matching that later proofs
of the section use (`cellOfRestrict_cellFace`, `matching_cellFace`, `matching_generated_eq`,
`preimageMarking_matching`), and defines the map `matchingMap η` of underlying globular sets
`z ↦ η(z)`, along which `lem:matching-conjugates` transports conjugates. Only `mem_iff_of_matching`
has a blueprint node of its own. The notation is that of PersistenceMatching.lean. -/

set_option autoImplicit false

namespace HomotopyHypothesis

open CategoryTheory Globular Model

namespace Globular.FillerSet

variable {Θ : GlobularExtension} {E E' : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **Subcomplexes along a matching** (blueprint `lem:matching-subcomplexes`). Let `Θ` be a globular
completion, `(σ, γ) : E → E'` a morphism of presented extensions over `Θ`, `(Z, A)` a pair of
complexes over `E`, `(Z', A')` a pair of complexes over `E'`, and `(e, η)` a matching of `(Z, A)`
with `(Z', A')` along `η : Z → σ^*Z'`. A cell `z` of `Z` lies in `Z_A` if and only if `η(z)`, read
as a cell of `Z'`, lies in `Z'_{A'}`. -/
theorem mem_iff_of_matching (hΘ : IsCompletion Θ) (σ : PresentedExt.Hom E E')
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {k : Nat} (z : P.cx.model.val.Cell k) :
    P.Mem z ↔ P'.Mem (Presheaf.cellOfRestrict σ.map _ (η.app _ z)) := by
  -- Both directions use `thm:membership` (1) in `Z` and in `Z'`, and `thm:subterms-injective` (a):
  -- the subterms of `η(z)` are the images of the subterms of `z`.
  constructor
  -- Step 1: let `z` lie in `Z_A`. An attached subterm `z'_{a'}` of `η(z)` is `η(y)` for a subterm `y`
  -- of `z`; with `a' = e(a)`, injectivity on cells gives `y = z_a`, so `a ∈ A` and `e(a) ∈ A'`.
  · intro hz
    refine (E'.mem_iff_attachedSubterms hΘ P' ⟨k, Presheaf.cellOfRestrict σ.map _ (η.app _ z)⟩).2 ?_
    intro a' ha'
    refine Exists.elim (M.bijective.2 a') (fun a hidx => ?_)
    subst hidx
    rw [M.cellOf_idx a] at ha'
    refine Exists.elim ((σ.isSubterm_map_iff hΘ P.cx P'.cx η (matching_attached M) ⟨k, z⟩ _).1 ha')
      (fun y hy => ?_)
    have hya : y = P.cx.pres.cellOf a := matching_image_injective hΘ M _ _ hy.2.symm
    subst hya
    have hsub : P.sub a := (E.mem_iff_attachedSubterms hΘ P ⟨k, z⟩).1 hz a hy.1
    exact (M.sub_iff a).mp hsub
  -- Step 2: let `η(z)` lie in `Z'_{A'}`. For an attached subterm `z_a` of `z`, the cell
  -- `η(z_a) = z'_{e(a)}` is a subterm of `η(z)`, so `e(a) ∈ A'` and `a ∈ A`.
  · intro hz
    refine (E.mem_iff_attachedSubterms hΘ P ⟨k, z⟩).2 ?_
    intro a ha
    have hsub := (σ.isSubterm_map_iff hΘ P.cx P'.cx η (matching_attached M) ⟨k, z⟩ _).2
      ⟨P.cx.pres.cellOf a, ha, rfl⟩
    rw [← M.cellOf_idx a] at hsub
    exact (M.sub_iff a).mpr
      ((E'.mem_iff_attachedSubterms hΘ P' ⟨k, Presheaf.cellOfRestrict σ.map _ (η.app _ z)⟩).1 hz
        (M.idx a) hsub)

/-- Reading cells of a restriction commutes with faces. For a morphism of globular extensions
`τ : E₀ → E₁`, a presheaf `Y` on `E₁`, `i < k`, a label `ε` and a `k`-cell `x` of `τ^*Y`, the face
of `x` with label `ε` in dimension `i`, read in `Y`, is the face with label `ε` in dimension `i` of
`x` read in `Y`. It follows from `lem:cell-to-restrict-globe` and `lem:cell-to-restrict-inv`. -/
theorem cellOfRestrict_cellFace {E₀ E₁ : GlobularExtension} (τ : GlobularFunctor E₀ E₁)
    (Y : Presheaf E₁.cat) {i k : Nat} (hi : i < k) (ε : Globe.Face)
    (x : (Y.restrictAlong τ.functor).Cell k) :
    Presheaf.cellOfRestrict τ Y (cellFace (Y.restrictAlong τ.functor) hi ε x)
      = cellFace Y hi ε (Presheaf.cellOfRestrict τ Y x) := by
  have h1 : cellFace (Y.restrictAlong τ.functor) hi ε
        (Presheaf.cellToRestrict τ Y (Presheaf.cellOfRestrict τ Y x))
      = Presheaf.cellToRestrict τ Y (cellFace Y hi ε (Presheaf.cellOfRestrict τ Y x)) :=
    Presheaf.cellToRestrict_restrict_incl τ Y (Globe.face i k hi ε) _
  rw [Presheaf.cellToRestrict_cellOfRestrict] at h1
  rw [h1]
  exact Presheaf.cellOfRestrict_cellToRestrict τ Y _

/-- For a morphism of models `η : Z → σ^*Z'`, `i < k`, a label `ε` and a `k`-cell `z` of `Z`, the
image under `η` of the face of `z` with label `ε` in dimension `i`, read in `Z'`, is the
corresponding face of `η(z)` read in `Z'`. -/
theorem matching_cellFace {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    (η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model))
    {i k : Nat} (hi : i < k) (ε : Globe.Face) (z : P.cx.model.val.Cell k) :
    Presheaf.cellOfRestrict σ.map P'.cx.model.val (η.app _ (cellFace P.cx.model.val hi ε z))
      = cellFace P'.cx.model.val hi ε (Presheaf.cellOfRestrict σ.map P'.cx.model.val (η.app _ z)) := by
  rw [cellFace_map η hi ε z]
  exact cellOfRestrict_cellFace σ.map P'.cx.model.val hi ε _

/-- Generated cells of `Z'` in the image of a matching. Let `Θ` be a globular completion,
`(σ, γ) : E → E'` a morphism of presented extensions over `Θ` and `(e, η)` a matching of `(Z, A)`
with `(Z', A')` along `η : Z → σ^*Z'`. Let `W' ∈ Gen^{E'}_{T,n}`, `u' : D^T_{E'} → Z'` and `y` a
cell of `Z` with `W'[u'] = η(y)`, read in `Z'`. Then `y = W[u]` for a generator
`W ∈ Gen^E_{T,n}` with `γ(W) = W'` and a morphism of models `u : D^T_E → Z` such that `u'` is the
factorization of `η ∘ u` through `ζ^σ_T`. This is the step of the proof of
`lem:persist-cylinder` (a) that identifies the generator; it is
`PresentedExt.Hom.eq_generated_of_map_eq` (the step of the proof of `thm:subterms-injective` (a))
for the morphism `η`, which sends attached cells to attached cells. -/
theorem matching_generated_eq (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'}
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {T : Table} {n : Nat} (W' : E'.Gen T n)
    (u' : (modelCat E'.ext).Hom (tableRep E'.ext T) P'.cx.model) (y : Σ k : Nat, P.cx.model.val.Cell k)
    (h : (⟨n + 1, E'.generated W' u'⟩ : Σ k : Nat, P'.cx.model.val.Cell k)
      = ⟨y.1, Presheaf.cellOfRestrict σ.map P'.cx.model.val (η.app _ y.2)⟩) :
    ∃ (W : E.Gen T n) (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model),
      y = ⟨n + 1, E.generated W u⟩ ∧ σ.gen W = W' ∧
        (isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u) = u' :=
  σ.eq_generated_of_map_eq hΘ P.cx P'.cx η (matching_attached M) W' u' y h

/-- Preimage markings along a matching. Let `Θ` be a globular completion, `(σ, γ) : E → E'` a
morphism of presented extensions over `Θ`, `(e, η)` a matching of `(Z, A)` with `(Z', A')` along
`η : Z → σ^*Z'`, `W ∈ Gen^E_{T,n}`, `u : D^T_E → Z` and `u' : D^T_{E'} → Z'` the factorization of
`η ∘ u` through `ζ^σ_T`. If `W[u]` lies outside `Z_A` and `γ(W)[u']` lies outside `Z'_{A'}`, then
the markings `u'^{-1}Z'_{A'}` and `u^{-1}Z_A` of `T` are equal. This is Step 1 of the proof of
`lem:persist-values` (a): `u'(e₀)` is `η(u(e₀))` read in `Z'`, and `lem:matching-subcomplexes`
applies. -/
theorem preimageMarking_matching (hΘ : IsCompletion Θ) {σ : PresentedExt.Hom E E'}
    {P : ComplexPair E.ext (emptyModel E.ext)} {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    {η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)}
    (M : ComplexPair.Matching σ.map P P' η) {T : Table} {n : Nat} (W : E.Gen T n)
    (u : (modelCat E.ext).Hom (tableRep E.ext T) P.cx.model) (hout : ¬ P.Mem (E.generated W u))
    (hout' : ¬ P'.Mem (E'.generated (σ.gen W)
      ((isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u)))) :
    E'.preimageMarking hΘ P' (σ.gen W)
        ((isFreeModel_repCompare σ.map T).lift P'.cx.model ((modelCat E.ext).comp η u)) hout'
      = E.preimageMarking hΘ P W u hout := by
  refine Table.Marking.ext' (subPresheaf_eq (fun (m : Nat) e => ?_))
  show P'.Mem (((isFreeModel_repCompare σ.map T).lift P'.cx.model
      ((modelCat E.ext).comp η u)).app _ ((tableGen E'.ext T).app m e))
    ↔ P.Mem (u.app _ ((tableGen E.ext T).app m e))
  have h1 := lift_repCompare_tableGen σ.map T P'.cx.model ((modelCat E.ext).comp η u) e
  have h2 := mem_iff_of_matching hΘ σ M (u.app _ ((tableGen E.ext T).app m e))
  constructor
  · intro hm
    exact h2.mpr (Eq.subst (motive := fun t => P'.Mem t) h1 hm)
  · intro hm
    exact Eq.subst (motive := fun t => P'.Mem t) h1.symm (h2.mp hm)

/-- The morphism of underlying globular sets `Z → Z'`, `z ↦ η(z)` read in `Z'`, of a morphism of
models `η : Z → σ^*Z'`. Conjugates are transported along it by `lem:conjugate-transport`. -/
def matchingMap {σ : PresentedExt.Hom E E'} {P : ComplexPair E.ext (emptyModel E.ext)}
    {P' : ComplexPair E'.ext (emptyModel E'.ext)}
    (η : (modelCat E.ext).Hom P.cx.model (restrictModel σ.map P'.cx.model)) :
    PresheafHom (globCells P.cx.model.val) (globCells P'.cx.model.val) :=
  PresheafHom.comp (cellOfRestrictHom σ.map P'.cx.model) (PresheafHom.restrictAlong E.ext.incl η)

end Globular.FillerSet

end HomotopyHypothesis
