import HomotopyHypothesis.BallLifting.Class

/-!
# Operations on ball shapes, and the closure of homotopy lifting

This file formalizes the section "Operations" (`sec:balllifting-operations`) of the blueprint
chapter "Homotopy lifting for balls" (`ch:balllifting`): degeneracies on ball shapes
(`BallDegeneracies`, `def:ball-degeneracies`), concatenation and reversal of cells
(`BallShapes.HasConcatenation`, `def:ball-concatenation`; `BallShapes.HasReversal`,
`def:ball-reversal`), operations, which are the three together (`BallOperations`,
`def:ball-operations`), the identity cells `c ∘ ρ_n` (`BallDegeneracies.isCellFromTo_degen`,
`lem:ball-identity-cell`), and the closure properties of the class `W(S)` of morphisms with
homotopy lifting for balls that use them, each with exactly the part it uses: either half of the
condition suffices, by reversal: `W^→(S)` and `W^←(S)` are contained in `W(S)`
(`BallShapes.hasBallLifting_of_cells_to_image`,
`BallShapes.hasBallLifting_of_cells_from_image`, `lem:ball-lifting-one-side`); `I(S)`-injective
morphisms lie in `W(S)`, and so do isomorphisms and identities, by the degeneracies
(`BallDegeneracies.hasBallLifting_of_inj`, `lem:ball-lifting-injective`;
`BallDegeneracies.hasBallLifting_iso`, `BallDegeneracies.hasBallLifting_id`,
`lem:ball-lifting-identity`); `W(S)` is closed under composites, by concatenation
(`BallShapes.hasBallLifting_comp`, `lem:ball-lifting-comp`); and if `g ∘ f` and `g` lie in `W(S)`,
so does `f`, by reversal (`BallShapes.hasBallLifting_cancel_left`, `lem:ball-lifting-cancel-left`).

The formalization follows the blueprint. Concatenation and reversal are properties (existence of a
cell), not chosen operations: no statement needs a choice.

## Background

Recall from `Shapes.lean` that ball shapes `S` have spheres `S^n`, balls `B^n`, boundary
inclusions `δ_n`, source and target inclusions `σ_n, τ_n` and hemispheres `h^σ_n, h^τ_n`, with
`S^{n+1}` a pushout of `δ_n` along `δ_n` (`def:ball-shapes`); that `S.IsCellFromTo H c c'` says
`H ∘ σ_n = c` and `H ∘ τ_n = c'` (`def:ball-cell`); that `S.HasBallLifting f` is homotopy lifting
for balls (`def:ball-lifting`), with the halves `S.HasBallLiftingToImage f` and
`S.HasBallLiftingFromImage f` (`def:ball-lifting-halves`); and that `S.bdryFamily` is the family `I(S)` of the `δ_n`
(`def:ball-families`). `A.Inj p` says that `p` has the right lifting property against every member
of `A` (`Lifting/Lifting.lean`, `def:injective`), and `Iso X Y` is an isomorphism with forward
morphism `hom` (`Prerequisites/Iso.lean`, `def:iso`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Degeneracies on ball shapes** (blueprint `def:ball-degeneracies`): morphisms
`ρ_n : B^{n+1} → B^n` (`degen n`) with `ρ_n ∘ σ_n = id` and `ρ_n ∘ τ_n = id`. -/
structure BallDegeneracies {C : Category.{u}} (S : BallShapes C) where
  degen : (n : Nat) → C.Hom (S.ball (n + 1)) (S.ball n)
  degen_comp_src : ∀ n : Nat, C.comp (degen n) (S.src n) = C.id (S.ball n)
  degen_comp_tgt : ∀ n : Nat, C.comp (degen n) (S.tgt n) = C.id (S.ball n)

/-- **Concatenation of cells** (blueprint `def:ball-concatenation`): for every object `Z` and
cells `H₁` from `c` to `c'` and `H₂` from `c'` to `c''` (morphisms `B^{n+1} → Z`) there is a cell
from `c` to `c''`. -/
def BallShapes.HasConcatenation {C : Category.{u}} (S : BallShapes C) : Prop :=
  ∀ {Z : C.Obj} {n : Nat} {c c' c'' : C.Hom (S.ball n) Z} {H₁ H₂ : C.Hom (S.ball (n + 1)) Z},
    S.IsCellFromTo H₁ c c' → S.IsCellFromTo H₂ c' c'' →
      ∃ H : C.Hom (S.ball (n + 1)) Z, S.IsCellFromTo H c c''

/-- **Reversal of cells** (blueprint `def:ball-reversal`): for every object `Z` and every cell `H`
from `c` to `c'` (a morphism `B^{n+1} → Z`) there is a cell from `c'` to `c`. -/
def BallShapes.HasReversal {C : Category.{u}} (S : BallShapes C) : Prop :=
  ∀ {Z : C.Obj} {n : Nat} {c c' : C.Hom (S.ball n) Z} {H : C.Hom (S.ball (n + 1)) Z},
    S.IsCellFromTo H c c' → ∃ H' : C.Hom (S.ball (n + 1)) Z, S.IsCellFromTo H' c' c

/-- **Operations on ball shapes** (blueprint `def:ball-operations`): degeneracies
(`def:ball-degeneracies`), concatenation (`concat`, `def:ball-concatenation`) and reversal
(`reverse`, `def:ball-reversal`). -/
structure BallOperations {C : Category.{u}} (S : BallShapes C) extends BallDegeneracies S where
  concat : S.HasConcatenation
  reverse : S.HasReversal

variable {C : Category.{u}}

/-- **Identity cells** (blueprint `lem:ball-identity-cell`): for degeneracies `ρ` on ball shapes
`S` and every morphism `c : B^n → Z`, `c ∘ ρ_n` is a cell from `c` to `c`, since
`c ∘ ρ_n ∘ σ_n = c ∘ ρ_n ∘ τ_n = c`. -/
theorem BallDegeneracies.isCellFromTo_degen {S : BallShapes C} (D : BallDegeneracies S)
    {Z : C.Obj} {n : Nat} (c : C.Hom (S.ball n) Z) :
    S.IsCellFromTo (C.comp c (D.degen n)) c c :=
  ⟨Eq.trans (C.assoc c (D.degen n) (S.src n))
      (Eq.trans (congrArg (fun t => C.comp c t) (D.degen_comp_src n)) (C.comp_id c)),
    Eq.trans (C.assoc c (D.degen n) (S.tgt n))
      (Eq.trans (congrArg (fun t => C.comp c t) (D.degen_comp_tgt n)) (C.comp_id c))⟩

/-- **Either half of the condition suffices**, first half (blueprint `lem:ball-lifting-one-side`
(1)): let `S` be ball shapes with reversal of cells. Every morphism `f` of `W^→(S)` (for every
lifting problem `(u, b)` there are `a` with `a ∘ δ_n = u` and a cell from `b` to `f ∘ a`) lies in
`W(S)`. The cell from `f ∘ a` to `b` is the reversal. -/
theorem BallShapes.hasBallLifting_of_cells_to_image (S : BallShapes C) (hr : S.HasReversal)
    {X Y : C.Obj} (f : C.Hom X Y) (h : S.HasBallLiftingToImage f) :
    S.HasBallLifting f := by
  intro n u b hb
  obtain ⟨a, ha, H, hH⟩ := h n u b hb
  exact ⟨a, ha, ⟨H, hH⟩, hr hH⟩

/-- **Either half of the condition suffices**, second half (blueprint `lem:ball-lifting-one-side`
(2)): let `S` be ball shapes with reversal of cells. Every morphism `f` of `W^←(S)` (for every
lifting problem `(u, b)` there are `a` with `a ∘ δ_n = u` and a cell from `f ∘ a` to `b`) lies in
`W(S)`. The cell from `b` to `f ∘ a` is the reversal. -/
theorem BallShapes.hasBallLifting_of_cells_from_image (S : BallShapes C) (hr : S.HasReversal)
    {X Y : C.Obj} (f : C.Hom X Y) (h : S.HasBallLiftingFromImage f) :
    S.HasBallLifting f := by
  intro n u b hb
  obtain ⟨a, ha, H', hH'⟩ := h n u b hb
  exact ⟨a, ha, hr hH', ⟨H', hH'⟩⟩

/-- **`I(S)`-injective morphisms have homotopy lifting** (blueprint `lem:ball-lifting-injective`):
for ball shapes `S` with degeneracies `ρ`, if `f : X → Y` has the right lifting property against
every `δ_n`, then `f` lies in `W(S)`. The
square `f ∘ u = b ∘ δ_n` has a lift `a` with `a ∘ δ_n = u` and `f ∘ a = b`, and the identity cell
`b ∘ ρ_n` (`lem:ball-identity-cell`) is a cell from `b` to `f ∘ a` and from `f ∘ a` to `b`. -/
theorem BallDegeneracies.hasBallLifting_of_inj {S : BallShapes C} (D : BallDegeneracies S)
    {X Y : C.Obj} {f : C.Hom X Y} (hf : S.bdryFamily.Inj f) : S.HasBallLifting f := by
  intro n u b hb
  obtain ⟨a, ha, hfa⟩ := hf n u b hb.symm
  have k : S.IsCellFromTo (C.comp b (D.degen n)) b b := D.isCellFromTo_degen b
  have hfa' : C.comp f a = b := hfa
  exact ⟨a, ha, ⟨_, k.left, Eq.trans k.right hfa'.symm⟩,
    ⟨_, Eq.trans k.left hfa'.symm, k.right⟩⟩

/-- **Isomorphisms have homotopy lifting** (blueprint `lem:ball-lifting-identity`, isomorphisms):
for ball shapes `S` with degeneracies and an isomorphism `e : X ≅ Y`, the morphism `e : X → Y` lies
in `W(S)`. It is `I(S)`-injective (`lem:lifting-iso`, `HasLift.of_iso_right`), so
`lem:ball-lifting-injective` applies. -/
theorem BallDegeneracies.hasBallLifting_iso {S : BallShapes C} (D : BallDegeneracies S)
    {X Y : C.Obj} (e : Iso (C := C) X Y) : S.HasBallLifting e.hom :=
  D.hasBallLifting_of_inj (fun n => HasLift.of_iso_right (S.bdryFamily.map n) e)

/-- **Identities have homotopy lifting** (blueprint `lem:ball-lifting-identity`, identities): for
ball shapes `S` with degeneracies and every object `X`, `id_X` lies in `W(S)`, as the isomorphism
`Iso.refl X`. -/
theorem BallDegeneracies.hasBallLifting_id {S : BallShapes C} (D : BallDegeneracies S)
    (X : C.Obj) : S.HasBallLifting (C.id X) :=
  D.hasBallLifting_iso (Iso.refl X)

/-- **Composites** (blueprint `lem:ball-lifting-comp`): for ball shapes `S` with concatenation of
cells, if `f : X → Y` and `g : Y → Z` lie in `W(S)`, so does `g ∘ f`.

Proof. Let `(u, b)` be a lifting problem for `g ∘ f`. Step 1: homotopy lifting for `g` at
`(f ∘ u, b)` gives `a₁ : B^n → Y` with `a₁ ∘ δ_n = f ∘ u` and cells `H₁` from `b` to `g ∘ a₁` and
`H₁'` back. Step 2: homotopy lifting for `f` at `(u, a₁)` gives `a` with `a ∘ δ_n = u` and cells
`H₂` from `a₁` to `f ∘ a` and `H₂'` back. Step 3: `g ∘ H₂` is a cell from `g ∘ a₁` to
`g ∘ f ∘ a` (`lem:ball-cell-comp`); concatenating it with `H₁`, and `H₁'` with `g ∘ H₂'`, gives the
two cells between `b` and `(g ∘ f) ∘ a`. -/
theorem BallShapes.hasBallLifting_comp (S : BallShapes C) (hcat : S.HasConcatenation)
    {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} (hf : S.HasBallLifting f)
    (hg : S.HasBallLifting g) : S.HasBallLifting (C.comp g f) := by
  intro n u b hb
  -- Step 1: homotopy lifting for `g` at `(f ∘ u, b)`.
  have hb' : C.comp b (S.bdry n) = C.comp g (C.comp f u) := Eq.trans hb (C.assoc g f u)
  obtain ⟨a₁, ha₁, ⟨H₁, hH₁⟩, ⟨H₁', hH₁'⟩⟩ := hg n (C.comp f u) b hb'
  -- Step 2: homotopy lifting for `f` at `(u, a₁)`.
  obtain ⟨a, ha, ⟨H₂, hH₂⟩, ⟨H₂', hH₂'⟩⟩ := hf n u a₁ ha₁
  -- Step 3: the images under `g` of the cells of Step 2, and the concatenations.
  have k₂ := hH₂.comp g
  have k₂' := hH₂'.comp g
  have e : C.comp g (C.comp f a) = C.comp (C.comp g f) a := (C.assoc g f a).symm
  rw [e] at k₂ k₂'
  exact ⟨a, ha, hcat hH₁ k₂, hcat k₂' hH₁'⟩

/-- **Cancellation on the left** (blueprint `lem:ball-lifting-cancel-left`): for ball shapes `S`
with reversal of cells, if `f : X → Y` and `g : Y → Z` are morphisms with `g ∘ f` and `g` in
`W(S)`, then `f` lies in `W(S)`.

Proof. Let `(u, b)` be a lifting problem for `f`. Step 1: homotopy lifting for `g ∘ f` at
`(u, g ∘ b)` gives `a` with `a ∘ δ_n = u` and a cell `H` from `g ∘ b` to `g ∘ f ∘ a`. Step 2: since
`b ∘ δ_n = f ∘ u = f ∘ a ∘ δ_n`, the pushout gives `v : S^{n+1} → Y` with `v ∘ h^σ_n = b` and
`v ∘ h^τ_n = f ∘ a`; and `g ∘ v = H ∘ δ_{n+1}`, since both agree after `h^σ_n` and `h^τ_n`. Step 3:
homotopy lifting for `g` in dimension `n + 1` at `(v, H)` gives `K : B^{n+1} → Y` with
`K ∘ δ_{n+1} = v`, so `K ∘ σ_n = v ∘ h^σ_n = b` and `K ∘ τ_n = f ∘ a`: a cell from `b` to `f ∘ a`.
The other cell is its reversal (`lem:ball-lifting-one-side` (1)). -/
theorem BallShapes.hasBallLifting_cancel_left (S : BallShapes C) (hr : S.HasReversal)
    {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hgf : S.HasBallLifting (C.comp g f)) (hg : S.HasBallLifting g) : S.HasBallLifting f := by
  refine S.hasBallLifting_of_cells_to_image hr f (fun n u b hb => ?_)
  -- Step 1: homotopy lifting for `g ∘ f` at `(u, g ∘ b)`.
  have hb' : C.comp (C.comp g b) (S.bdry n) = C.comp (C.comp g f) u :=
    Eq.trans (C.assoc g b (S.bdry n))
      (Eq.trans (congrArg (fun t => C.comp g t) hb) (C.assoc g f u).symm)
  obtain ⟨a, ha, ⟨H, hH⟩, _⟩ := hgf n u (C.comp g b) hb'
  -- Step 2: the morphism `v : S^{n+1} → Y` with hemispheres `b` and `f ∘ a`.
  have hba : C.comp b (S.bdry n) = C.comp (C.comp f a) (S.bdry n) :=
    Eq.trans hb (Eq.trans (congrArg (fun t => C.comp f t) ha.symm)
      (C.assoc f a (S.bdry n)).symm)
  obtain ⟨v, ⟨hvσ, hvτ⟩, _⟩ := (S.isPushout n).right Y b (C.comp f a) hba
  -- `g ∘ v = H ∘ δ_{n+1}`: both are the morphism of the pushout for `(g ∘ b, g ∘ f ∘ a)`.
  have hgba : C.comp (C.comp g b) (S.bdry n) = C.comp (C.comp g (C.comp f a)) (S.bdry n) :=
    Eq.trans (C.assoc g b (S.bdry n))
      (Eq.trans (congrArg (fun t => C.comp g t) hba) (C.assoc g (C.comp f a) (S.bdry n)).symm)
  obtain ⟨m, _, hmu⟩ := (S.isPushout n).right Z (C.comp g b) (C.comp g (C.comp f a)) hgba
  have hgv : C.comp g v = m := hmu _
    (Eq.trans (C.assoc g v (S.hemiSrc n)) (congrArg (fun t => C.comp g t) hvσ))
    (Eq.trans (C.assoc g v (S.hemiTgt n)) (congrArg (fun t => C.comp g t) hvτ))
  have hHδ : C.comp H (S.bdry (n + 1)) = m := hmu _
    (Eq.trans (C.assoc H (S.bdry (n + 1)) (S.hemiSrc n))
      (Eq.trans (congrArg (fun t => C.comp H t) (S.bdry_comp_hemiSrc n)) hH.left))
    (Eq.trans (C.assoc H (S.bdry (n + 1)) (S.hemiTgt n))
      (Eq.trans (congrArg (fun t => C.comp H t) (S.bdry_comp_hemiTgt n))
        (Eq.trans hH.right (C.assoc g f a))))
  -- Step 3: homotopy lifting for `g` in dimension `n + 1` at `(v, H)`.
  obtain ⟨K, hK, _⟩ := hg (n + 1) v H (Eq.trans hHδ hgv.symm)
  refine ⟨a, ha, K, ?_, ?_⟩
  · -- `K ∘ σ_n = K ∘ δ_{n+1} ∘ h^σ_n = v ∘ h^σ_n = b`.
    refine Eq.trans (congrArg (fun t => C.comp K t) (S.bdry_comp_hemiSrc n).symm) ?_
    refine Eq.trans (C.assoc K (S.bdry (n + 1)) (S.hemiSrc n)).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t (S.hemiSrc n)) hK) hvσ
  · -- `K ∘ τ_n = K ∘ δ_{n+1} ∘ h^τ_n = v ∘ h^τ_n = f ∘ a`.
    refine Eq.trans (congrArg (fun t => C.comp K t) (S.bdry_comp_hemiTgt n).symm) ?_
    refine Eq.trans (C.assoc K (S.bdry (n + 1)) (S.hemiTgt n)).symm ?_
    exact Eq.trans (congrArg (fun t => C.comp t (S.hemiTgt n)) hK) hvτ

end HomotopyHypothesis.CategoryTheory
