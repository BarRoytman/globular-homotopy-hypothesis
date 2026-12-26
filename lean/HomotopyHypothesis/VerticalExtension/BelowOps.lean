import HomotopyHypothesis.VerticalExtension.BelowClosure

/-!
# Composites and conjugates of cells below an ancestor

Let `Θ` be a globular completion, `𝓐` and `E` presented extensions over `Θ`, `χ` an admissible contraction of
`𝓐`, `υ : 𝓐 → E` a morphism of presented extensions, and `Z` a complex over `E`; composites, reversals and identity
cells are those of the operations `𝒪^υ = υ_♯O(χ)`. This file proves, in section `sec:verticalext-below`, that the
cells of `Z` below a pair `(g, h)` are closed under composites, reversals and identity cells (`lem:below-images` (b)(1),
`VerticalExt.Ancestry.isBelow_ops`) and under partial conjugates whose middle cells at the proper faces of the cell
conjugated along are below `(g, h)` (`lem:below-images` (b)(2), `VerticalExt.Ancestry.isBelow_conjugateUpTo_faces`).
The same closure of the cells over the formal coherences (`lem:formal-images` (b)) is in `BelowOpsFormal.lean`. Parts
(a) of `lem:formal-images` and `lem:below-images` are proved in `BelowClosure.lean`, and the squares of
`lem:below-squares` in `BelowSquares.lean`.

The proofs follow the blueprint. A composite, a reversal or an identity cell of composable cells is an image
`F(υ(w))` of an operation cell `w` of `O(χ)` (`lem:extension-ops-images`), and `υ(w)` is over the formal coherences
(`lem:faces-over-image` (a)). Step 1 of the proof of `lem:below-images` (b), that such an image is below `(g, h)` when
the values of `F` at the main disks are, is the separate lemma `Ancestry.isBelow_image_formal` (by
`lem:image-occurrences`). It rests on two lemmas without blueprint node: the restriction of a cell along a morphism of
globes `D_k → D_l` is the cell or one of its proper faces, so it inherits the bound (`Ancestry.isBelow_restrict`), and
every value of a morphism out of `D^T` at a generating cell is such a restriction of a value at a main disk
(`Ancestry.isBelow_tableGen_of_disks`). The operations are total
functions (`rem:below-total`): a composite `u ∗_j x` or `x ∗_j u` of cells that are not composable is the `b`-cell
`x`, and the proofs split on composability.

## Background

The blueprint's `υ` is the argument `ι : PresentedExt.Hom 𝓐 E` (`def:presented-hom`), whose map of generators is
`ι.gen`; `hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`def:completion`). A complex over `E`
(`CellComplex E.ext`, `def:presented-complex`) is a model `Z.model` with a presentation `Z.pres` as a relative cell
complex from the empty model. The predicates below take a `k`-cell `x` as the pair `⟨k, x⟩`.

A cell is over the formal coherences (`AraCoherator.IsOverFormal ι`, `def:formal-coherences-of-extension` (2), in
`AraCoherator/Generators.lean`) if the generator of each of its occurrences is of the form `υX₀` for a generator `X₀`
of `𝓐`. A complex `Z` has formal faces (`HasFormalFaces ι Z`, `def:formal-morphism` (2), in `Below.lean`) if every
proper face of every attached cell of `Z` is over the formal coherences.

An ancestry `A` of `E` over a presented extension `𝓜` (`VerticalExt.Ancestry`, `def:ancestry`) assigns to every
generator `W` of `E` an ancestor, a generator of `𝓜` or none, and a generation, a natural number; a level function
`lv` assigns a natural number to every generator of `𝓜`. For a generator `g` of `𝓜` and a natural number `h`, a cell
is below `(g, h)` (`A.IsBelow lv ι g h`, `def:below`, in `Below.lean`) if every occurrence `W[f]` of it has `W` a
formal coherence, or an ancestor of level less than `lv g`, or the ancestor `g`, a generation less than `h` and `f`
formal. The ancestry has bounded faces (`A.BoundedFaces lv ι`, `def:bounds` (1), in `BelowAlong.lean`) if every
proper face of the output of a generator `W` with ancestor `g` is below `(g, generation(W))`.

The operations `𝒪^υ` are `AraCoherator.extensionOps χ ι` (`def:extension-ops`). For `j < b` (the proof `hjb`), a
`(j+1)`-cell `u` and a `b`-cell `x`, the composites `u ∗_j x` and `x ∗_j u` are `whiskerL Z.model hjb u x` and
`whiskerR Z.model hjb x u` (`def:ops-composites`); `reversal Z.model u` is `u⁻¹`, and `identity Z.model y` is the
identity cell `1_y` of a `j`-cell `y` (`def:ops-identity-cells`). For a globular set `W` (a presheaf on
`Globe.category`) with a sub-presheaf `A'`, an `n`-cell `w` of `W`, a `b`-cell `x` with `n ≤ b` and a family `mid` of
middle cells below `n` for `A' ⊆ W` (`Model.MiddleCellsBelow`, `def:middle-cells`),
`conjugateUpTo O W A' Z.model hnb w x mid j hj`, with `O = 𝒪^υ`, is the partial conjugate `x^{mid,w}_{<j}`
(`def:conjugate-along`, in `RelativeCylinder/ConjugateDefs.lean`). -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model AraCoherator

variable {Θ : GlobularExtension}

namespace VerticalExt

variable {𝓜 E : PresentedExt Θ}

/-- For an ancestry `A` with bounded faces and a complex `Z` with formal faces, the restriction of an `l`-cell `x` below
`(g, h)` along a morphism of globes `y : D_k → D_l` is below `(g, h)`. It has no blueprint node; it is the step
"`F(e)` is the value at a main disk or one of its proper faces" of the proof of `lem:below-images` (b). -/
theorem Ancestry.isBelow_restrict (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι)
    (Z : CellComplex E.ext) (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) {k l : Nat} (x : Z.model.val.Cell l) (hx : A.IsBelow lv ι g h ⟨l, x⟩)
    (y : Globe.Hom k l) : A.IsBelow lv ι g h ⟨k, Z.model.val.restrict (E.ext.incl.map y) x⟩ := by
  -- `y` is a face if `k < l` (`lem:globe-hom` (2)), handled by `lem:below-faces` (b); there is no `y` if `k > l`
  -- (`lem:globe-hom-descend`), and `y` is the identity if `k = l` (`lem:globe-hom` (1)).
  cases Nat.lt_or_ge k l with
  | inl hlt =>
    obtain ⟨ε, hy⟩ := Globe.hom_eq_face_of_lt y hlt
    subst hy
    exact Ancestry.isBelow_face hΘ lv A ι hFaces Z hZ x g h hx hlt ε
  | inr hge =>
    cases Nat.lt_or_ge l k with
    | inl hlk => exact (Globe.hom_elim_of_lt hlk y).elim
    | inr hle =>
      have hkl : k = l := Nat.le_antisymm hle hge
      subst hkl
      have hy : y = Globe.id k := Globe.eq_id k y
      subst hy
      have h1 : E.ext.incl.map (Globe.id k) = E.ext.cat.id _ := E.ext.incl.map_id k
      have hid : Z.model.val.restrict (E.ext.incl.map (Globe.id k)) x = x :=
        Eq.trans (congrArg (fun t => Z.model.val.restrict t x) h1) (Z.model.val.restrict_id _ x)
      rw [hid]
      exact hx

/-- For an ancestry `A` with bounded faces and a complex `Z` with formal faces, if the values of a morphism of
models `f : D^T → Z` at the generating cells of the main disks are below `(g, h)`, then so is its value at the
generating cell of every cell `e` of the globular set of `T`, since `e` is a restriction of a main disk
(`lem:table-cell-main-disk` (a)). It is used in `isBelow_image_formal` and, as the hypothesis of `lem:below-images`
(a), in the proof of `lem:below-squares` (b). -/
theorem Ancestry.isBelow_tableGen_of_disks (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι)
    (Z : CellComplex E.ext) (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) {T : Table} (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : ∀ i : Fin (T.width + 1), A.IsBelow lv ι g h ⟨_, f.app _ (tableDisk E.ext T i)⟩) (k : Nat)
    (e : T.Cells k) : A.IsBelow lv ι g h ⟨k, f.app _ ((tableGen E.ext T).app k e)⟩ := by
  obtain ⟨i, y, hy⟩ := T.exists_eq_restrict_disk e
  subst hy
  have h₁ : (tableGen E.ext T).app k (T.cellSet.restrict y (T.disk i))
      = (tableRep E.ext T).val.restrict (E.ext.incl.map y) (tableDisk E.ext T i) :=
    Eq.trans ((tableGen E.ext T).naturality y (T.disk i)) (congrArg _ (tableGen_disk T i))
  rw [h₁, f.naturality]
  exact Ancestry.isBelow_restrict hΘ lv A ι hFaces Z hZ g h _ (hf i) y

/-- Step 1 of the proof of `lem:below-images` (b). For an ancestry `A` with bounded faces, a complex `Z` with
formal faces, a table `T` and a morphism `f : D^T → Z` whose values at the generating cells of the main disks are below
`(g, h)`, the image `f(z)` of every cell `z` of `D^T` over the formal coherences is below `(g, h)`. By
`lem:image-occurrences`, an occurrence `(W, f')` of `f(z)` is `(W, f ∘ f'')` for an occurrence `(W, f'')` of `z`, so
that `W` is a formal coherence, or an occurrence of `f(e)` for a cell `e` of `[T]`, which is below `(g, h)`
(`isBelow_tableGen_of_disks`). -/
theorem Ancestry.isBelow_image_formal (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι)
    (Z : CellComplex E.ext) (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) {T : Table} (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : ∀ i : Fin (T.width + 1), A.IsBelow lv ι g h ⟨_, f.app _ (tableDisk E.ext T i)⟩)
    {k : Nat} (z : (tableRep E.ext T).val.Cell k) (hz : AraCoherator.IsOverFormal ι ⟨k, z⟩) :
    A.IsBelow lv ι g h ⟨k, f.app _ z⟩ := by
  intro T' n' W g' hocc
  cases E.isOccurrence_image_tableRep hΘ Z f ⟨k, z⟩ W g' hocc with
  | inl h1 => exact Exists.elim h1 (fun g'' hg'' => Or.inl (hz T' n' W g'' hg''.1))
  | inr h2 =>
    exact Exists.elim h2 (fun l hl => Exists.elim hl (fun e he =>
      Ancestry.isBelow_tableGen_of_disks hΘ lv A ι hFaces Z hZ g h f hf l e T' n' W g' he))

/-- **Composites of cells below an ancestor** (blueprint `lem:below-images` (b)(1)). Let `Θ` be a globular
completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a
morphism of presented extensions, `lv` a level function on `𝓜`, `A` an ancestry of `E` over `𝓜` with bounded faces,
`Z` a complex over `E` with formal faces, `g` a generator of `𝓜` and `h` a natural number, and take the operations
`𝒪^υ`. The four conjuncts say: for `j < b`, a `(j+1)`-cell `u` (the argument `m`) and a `b`-cell `x` of `Z` below
`(g, h)`, `u ∗_j x` and `x ∗_j u` are below `(g, h)`; for a `(j+1)`-cell `u` below `(g, h)`, `u⁻¹` is; for a `j`-cell
`y` below `(g, h)`, `1_y` is. The composites carry no composability hypothesis. -/
theorem Ancestry.isBelow_ops (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (hFaces :
        A.BoundedFaces lv ι)
    (Z : CellComplex E.ext) (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (h : Nat) :
    (∀ {j b : Nat} (hjb : j < b) (m : Z.model.val.Cell (j + 1)) (x : Z.model.val.Cell b),
      A.IsBelow lv ι g h ⟨j + 1, m⟩ → A.IsBelow lv ι g h ⟨b, x⟩ →
        A.IsBelow lv ι g h ⟨b, (AraCoherator.extensionOps χ ι).whiskerL Z.model hjb m x⟩) ∧
    (∀ {j b : Nat} (hjb : j < b) (x : Z.model.val.Cell b) (m : Z.model.val.Cell (j + 1)),
      A.IsBelow lv ι g h ⟨b, x⟩ → A.IsBelow lv ι g h ⟨j + 1, m⟩ →
        A.IsBelow lv ι g h ⟨b, (AraCoherator.extensionOps χ ι).whiskerR Z.model hjb x m⟩) ∧
    (∀ {j : Nat} (m : Z.model.val.Cell (j + 1)), A.IsBelow lv ι g h ⟨j + 1, m⟩ →
        A.IsBelow lv ι g h ⟨j + 1, (AraCoherator.extensionOps χ ι).reversal Z.model m⟩) ∧
    (∀ {j : Nat} (y : Z.model.val.Cell j), A.IsBelow lv ι g h ⟨j, y⟩ →
        A.IsBelow lv ι g h ⟨j + 1, (AraCoherator.extensionOps χ ι).identity Z.model y⟩) := by
  have key : ∀ {a : Nat} {t t' : Z.model.val.Cell a}, t = t' →
      A.IsBelow lv ι g h ⟨a, t'⟩ → A.IsBelow lv ι g h ⟨a, t⟩ := by
    intro a t t' he ht
    subst he
    exact ht
  -- Step 2 of the blueprint proof: on composable cells each operation is an image `F(υ(w))` of an operation
  -- cell `w` of `O(χ)` (`lem:extension-ops-images`), `υ(w)` is over the formal coherences (`lem:faces-over-image` (a))
  -- and the values of `F` at the main disks are the given cells, so Step 1 (`isBelow_image_formal`) applies.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j b hjb m x hm hx
    cases b with
    | zero => exact absurd hjb (Nat.not_lt_zero j)
    | succ b =>
      by_cases hc : cellFace Z.model.val (Nat.lt_succ_self j) Globe.Face.sigma m
          = cellFace Z.model.val hjb Globe.Face.tau x
      · rw [AraCoherator.extensionOps_whiskerL_eq_image χ ι _ hjb m x hc]
        refine Ancestry.isBelow_image_formal hΘ lv A ι hFaces Z hZ g h _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
        obtain ⟨_ | _ | i, hi⟩ := i
        · exact key (pairMap_leg0 _ (Nat.lt_succ_self j) hjb m x hc) hm
        · exact key (pairMap_leg1 _ (Nat.lt_succ_self j) hjb m x hc) hx
        · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
      · have he : (AraCoherator.extensionOps χ ι).whiskerL Z.model hjb m x = x := dite_eq_right hc
        rw [he]
        exact hx
  · intro j b hjb x m hx hm
    cases b with
    | zero => exact absurd hjb (Nat.not_lt_zero j)
    | succ b =>
      by_cases hc : cellFace Z.model.val hjb Globe.Face.sigma x
          = cellFace Z.model.val (Nat.lt_succ_self j) Globe.Face.tau m
      · rw [AraCoherator.extensionOps_whiskerR_eq_image χ ι _ hjb x m hc]
        refine Ancestry.isBelow_image_formal hΘ lv A ι hFaces Z hZ g h _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
        obtain ⟨_ | _ | i, hi⟩ := i
        · exact key (pairMap_leg0 _ hjb (Nat.lt_succ_self j) x m hc) hx
        · exact key (pairMap_leg1 _ hjb (Nat.lt_succ_self j) x m hc) hm
        · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero i)
      · have he : (AraCoherator.extensionOps χ ι).whiskerR Z.model hjb x m = x := dite_eq_right hc
        rw [he]
        exact hx
  · intro j m hm
    rw [(AraCoherator.extensionOps_reversal_identity_eq_image χ ι _ m (Z.model.val.src m)).left]
    refine Ancestry.isBelow_image_formal hΘ lv A ι hFaces Z hZ g h _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
    obtain ⟨_ | i, hi⟩ := i
    · exact key (globeMap_disk _ m) hm
    · exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
  · intro j y hy
    rw [(AraCoherator.extensionOps_reversal_identity_eq_image χ ι _
      ((AraCoherator.extensionOps χ ι).identity Z.model y) y).right]
    refine Ancestry.isBelow_image_formal hΘ lv A ι hFaces Z hZ g h _ (fun i => ?_) _ (ι.isOver_repCompare hΘ _ _)
    obtain ⟨_ | i, hi⟩ := i
    · exact key (globeMap_disk _ y) hy
    · exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)

/-- **Conjugates of cells below an ancestor** (blueprint `lem:below-images` (b)(2)). Let `Θ` be a globular
completion, `𝓐`, `E` and `𝓜` presented extensions over `Θ`, `χ` an admissible contraction of `𝓐`, `υ : 𝓐 → E` a
morphism of presented extensions (the argument `ι`), `lv` a level function on `𝓜`, `A` an ancestry of `E` over `𝓜`
with bounded faces (for `lv` and `υ`), `Z` a complex over `E` with formal faces, `g` a generator of `𝓜` and `h` a
natural number. Let `W` be a globular set, `A'` a sub-presheaf of `W`, `n ≤ b` natural numbers, `w` an `n`-cell of
`W`, `x` a `b`-cell of `Z` below `(g, h)`, and `mid` a family of middle cells below `n` for `A' ⊆ W` in the model of
`Z` such that `mid(s_k(w))` and `mid(t_k(w))` are below `(g, h)` for every `k < n` at which these faces lie outside
`A'`. Then the partial conjugate `x^{mid,w}_{<j}`, formed with `𝒪^υ`, is below `(g, h)` for every `j ≤ n`. The face
`gsFace W hk ε w` is `s_k(w)` for `ε = Globe.Face.sigma` and `t_k(w)` for `ε = Globe.Face.tau`. The proof is by
induction on `j`. -/
theorem Ancestry.isBelow_conjugateUpTo_faces (hΘ : IsCompletion Θ)
    (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E)
    {𝓐 : PresentedExt Θ} (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι) (Z :
        CellComplex E.ext)
    (hZ : VerticalExt.HasFormalFaces ι Z) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (h : Nat)
    (W : Presheaf Globe.category) (A' : SubPresheaf W) {n b : Nat} (hnb : n ≤ b) (w : W.obj n)
    (x : Z.model.val.Cell b) (mid : Model.MiddleCellsBelow W A' Z.model n)
    (hx : A.IsBelow lv ι g h ⟨b, x⟩)
    (hmid : ∀ (k : Nat) (hk : k < n) (ε : Globe.Face) (hv : ¬ A'.mem k (gsFace W hk ε w)),
      A.IsBelow lv ι g h ⟨k + 1, mid k hk (gsFace W hk ε w) hv⟩) :
    ∀ (j : Nat) (hj : j ≤ n),
      A.IsBelow lv ι g h ⟨b, conjugateUpTo (AraCoherator.extensionOps χ ι) W A' Z.model hnb w x mid j hj⟩ := by
  have hops := Ancestry.isBelow_ops hΘ lv A χ ι hFaces Z hZ g h
  intro j
  -- Induction on `j`. Step `j` applies the left factor over `t_j(w)`, then the right factor over
  -- `s_j(w)`; a factor over a face in `A'` is the identity.
  induction j with
  | zero => exact fun _ => hx
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    have hjb : j < b := Nat.lt_of_lt_of_le hj hnb
    show A.IsBelow lv ι g h ⟨b, conjStep (AraCoherator.extensionOps χ ι) W A' Z.model hnb w mid j hj
      (conjugateUpTo (AraCoherator.extensionOps χ ι) W A' Z.model hnb w x mid j (Nat.le_of_succ_le hj))⟩
    rw [conjStep_def]
    -- Step 1: the left factor over `t_j(w)`.
    have hleft : A.IsBelow lv ι g h ⟨b, conjLeft (AraCoherator.extensionOps χ ι) W A' Z.model hjb
        (gsFace W hj Globe.Face.tau w) (mid j hj (gsFace W hj Globe.Face.tau w))
        (conjugateUpTo (AraCoherator.extensionOps χ ι) W A' Z.model hnb w x mid j (Nat.le_of_succ_le hj))⟩ := by
      unfold conjLeft
      cases Classical.em (A'.mem j (gsFace W hj Globe.Face.tau w)) with
      | inl hu =>
        rw [dite_eq_left hu]
        exact hprev
      | inr hu =>
        rw [dite_eq_right hu]
        exact hops.1 hjb _ _ (hmid j hj _ hu) hprev
    -- Step 2: the right factor over `s_j(w)`.
    unfold conjRight
    cases Classical.em (A'.mem j (gsFace W hj Globe.Face.sigma w)) with
    | inl hv =>
      rw [dite_eq_left hv]
      exact hleft
    | inr hv =>
      rw [dite_eq_right hv]
      exact hops.2.1 hjb _ _ hleft (hops.2.2.1 _ (hmid j hj _ hv))

end VerticalExt

end HomotopyHypothesis.Globular
