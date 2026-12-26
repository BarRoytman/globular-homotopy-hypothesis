import HomotopyHypothesis.Models.FlattenCells

/-!
# Two presentations composed

For morphisms of models `f : X₀ → X₁` and `g : X₁ → X₂` of a globular extension `E` with
presentations `P` of `f` and `P'` of `g`, this file gives `g ∘ f` a presentation whose indices are
in bijection with the disjoint union of the indices of `P` and of `P'`
(`exists_relCellComplex_twoStep`). The proof applies `thm:flatten` to the chain
`X₀ → X₁ → X₂ → X₂ → ⋯` whose steps from the third on are identities. The file has no blueprint
node; it serves the proof of `thm:marking-relative-cylinder-exists` (MarkingCylinderExists.lean).

## Background

A presentation `P` of a morphism of models `i : X → X'` (`RelCellComplex i`, `Models/Complex.lean`,
`def:rel-cell-complex`) has indices `P.Idx`, the pairs of a step and a cell attached at it, and
`P.cellOf a` is the attached cell of `a`, read in `X'`, with its dimension
(`def:presentation-index`); the trivial presentation `trivialComplex X` of the identity of `X`
attaches no cells (`Models/Enlargement.lean`, `def:trivial-presentation`). The predicate
`IsChainColimit obj step leg` (`Prerequisites/ChainSteps.lean`, `def:chain-colimit-unbundled`)
says that the `leg n` form a colimit cocone of the chain with stages `obj n` and steps `step n`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Two presentations composed -/

section TwoStep

variable {X₀ X₁ X₂ : Mod E}

/-- The stages of the chain `X₀ → X₁ → X₂ → X₂ → ⋯`. -/
def twoStepObj (X₀ X₁ X₂ : Mod E) : Nat → Mod E
  | 0 => X₀
  | 1 => X₁
  | _ + 2 => X₂

/-- The steps of the chain `X₀ → X₁ → X₂ → X₂ → ⋯`: `f`, `g`, and then identities of `X₂`. -/
def twoStepStep (f : (modelCat E).Hom X₀ X₁) (g : (modelCat E).Hom X₁ X₂) :
    (n : Nat) → (modelCat E).Hom (twoStepObj X₀ X₁ X₂ n) (twoStepObj X₀ X₁ X₂ (n + 1))
  | 0 => f
  | 1 => g
  | _ + 2 => (modelCat E).id X₂

/-- The legs `g ∘ f`, `g`, and then identities, from the stages of `X₀ → X₁ → X₂ → X₂ → ⋯`
to `X₂`. -/
def twoStepLeg (f : (modelCat E).Hom X₀ X₁) (g : (modelCat E).Hom X₁ X₂) :
    (n : Nat) → (modelCat E).Hom (twoStepObj X₀ X₁ X₂ n) X₂
  | 0 => (modelCat E).comp g f
  | 1 => g
  | _ + 2 => (modelCat E).id X₂

/-- The legs `g ∘ f`, `g`, `id, id, …` form a colimit cocone of the chain `X₀ → X₁ → X₂ → X₂ → ⋯`
with vertex `X₂` (in the sense of `def:chain-colimit-unbundled`). -/
theorem isChainColimit_twoStep (f : (modelCat E).Hom X₀ X₁) (g : (modelCat E).Hom X₁ X₂) :
    IsChainColimit (twoStepObj X₀ X₁ X₂) (twoStepStep f g) (twoStepLeg f g) := by
  refine IsChainColimit.of_desc (fun i => ?_) (fun W e he => ⟨e 2, fun i => ?_⟩)
    (fun W m m' h => Eq.trans ((modelCat E).comp_id m).symm
      (Eq.trans (h 2) ((modelCat E).comp_id m')))
  · -- Step 1: the cocone equations.
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => exact (modelCat E).id_comp g
      | succ k => exact (modelCat E).id_comp ((modelCat E).id X₂)
  · -- Step 2: a cocone `e` under the chain is constant from stage `2` on, so `e₂` factors it.
    have hconst : ∀ k : Nat, e (k + 2) = e 2 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h₁ : (modelCat E).comp (e (k + 3)) ((modelCat E).id X₂) = e (k + 2) := he (k + 2)
        exact Eq.trans ((modelCat E).comp_id (e (k + 3))).symm (Eq.trans h₁ ih)
    cases i with
    | zero =>
      have h₁ : (modelCat E).comp (e 2) g = e 1 := he 1
      have h₂ : (modelCat E).comp (e 1) f = e 0 := he 0
      refine Eq.trans ((modelCat E).assoc (e 2) g f).symm ?_
      rw [h₁]
      exact h₂
    | succ i =>
      cases i with
      | zero => exact he 1
      | succ k =>
        exact Eq.trans ((modelCat E).comp_id (e 2)) (hconst k).symm

variable {f : (modelCat E).Hom X₀ X₁} {g : (modelCat E).Hom X₁ X₂}

/-- The presentations of the steps of the chain `X₀ → X₁ → X₂ → X₂ → ⋯`: `P`, `P'`, and then the
trivial presentations of the identities. -/
def twoStepComplex (P : RelCellComplex f) (P' : RelCellComplex g) :
    (n : Nat) → RelCellComplex (twoStepStep f g n)
  | 0 => P
  | 1 => P'
  | _ + 2 => trivialComplex X₂

/-- Sends an index of the presentation of step `0` or `1` to the same index of `P` or of `P'`; the
trivial presentations of the later steps have no indices. -/
def twoStepLabel (P : RelCellComplex f) (P' : RelCellComplex g) :
    (Σ n : Nat, (twoStepComplex P P' n).Idx) → Sum P.Idx P'.Idx
  | ⟨0, a⟩ => Sum.inl a
  | ⟨1, a⟩ => Sum.inr a
  | ⟨_ + 2, a⟩ => Empty.elim a.2

/-- The cell of `X₂`, with its dimension, of an index of `P` or of `P'`: the image under `g` of the
attached cell of an index of `P`, and the attached cell of an index of `P'`. -/
def twoStepCell (P : RelCellComplex f) (P' : RelCellComplex g) :
    Sum P.Idx P'.Idx → Σ k : Nat, X₂.val.Cell k
  | Sum.inl a => ⟨(P.cellOf a).1, g.app _ (P.cellOf a).2⟩
  | Sum.inr a => P'.cellOf a

/-- The map `twoStepLabel` is injective. -/
theorem twoStepLabel_injective (P : RelCellComplex f) (P' : RelCellComplex g) :
    Function.Injective (twoStepLabel P P') := by
  intro x y h
  cases x with
  | mk n a =>
    cases y with
    | mk m b =>
      cases n with
      | zero =>
        cases m with
        | zero => cases h; rfl
        | succ m =>
          cases m with
          | zero => cases h
          | succ m => exact Empty.elim b.2
      | succ n =>
        cases n with
        | zero =>
          cases m with
          | zero => cases h
          | succ m =>
            cases m with
            | zero => cases h; rfl
            | succ m => exact Empty.elim b.2
        | succ n => exact Empty.elim a.2

/-- The map `twoStepLabel` is surjective. -/
theorem twoStepLabel_surjective (P : RelCellComplex f) (P' : RelCellComplex g) :
    Function.Surjective (twoStepLabel P P') := by
  intro y
  cases y with
  | inl a => exact ⟨⟨0, a⟩, rfl⟩
  | inr a => exact ⟨⟨1, a⟩, rfl⟩

/-- The attached cell of an index of the presentation of step `n`, carried to `X₂` by the leg at
stage `n + 1`, is the cell `twoStepCell` of its label; this matches part (1) of `thm:flatten`. -/
theorem twoStepCell_label (P : RelCellComplex f) (P' : RelCellComplex g)
    (x : Σ n : Nat, (twoStepComplex P P' n).Idx) :
    (⟨((twoStepComplex P P' x.1).cellOf x.2).1,
      (twoStepLeg f g (x.1 + 1)).app _ ((twoStepComplex P P' x.1).cellOf x.2).2⟩ :
        Σ k : Nat, X₂.val.Cell k) = twoStepCell P P' (twoStepLabel P P' x) := by
  cases x with
  | mk n a =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => exact Empty.elim a.2

/-- *Composing two presentations* (a case of blueprint `thm:flatten`, with no node of its own). Let
`f : X₀ → X₁` and `g : X₁ → X₂` be morphisms of models of `E`, `P` a presentation of `f` and `P'` a
presentation of `g`. Then `g ∘ f` has a presentation `R` with a bijection `e` from the indices of
`R` onto the disjoint union `Sum P.Idx P'.Idx` of the indices of `P` and of `P'` such that, for
every index `r` of `R`, the attached cell of `r` is `g(c)` if `e(r)` is an index of `P` with
attached cell `c`, and is `c'` if `e(r)` is an index of `P'` with attached cell `c'`, in the same
dimension. -/
theorem exists_relCellComplex_twoStep (P : RelCellComplex f) (P' : RelCellComplex g) :
    ∃ (R : RelCellComplex ((modelCat E).comp g f)) (e : R.Idx → Sum P.Idx P'.Idx),
      Function.Injective e ∧ Function.Surjective e ∧
        ∀ r : R.Idx, R.cellOf r = twoStepCell P P' (e r) := by
  -- Step 1: `thm:flatten` for the chain `X₀ → X₁ → X₂ → X₂ → ⋯`, with no dependencies.
  refine Exists.elim (exists_flatten_option (twoStepObj X₀ X₁ X₂) (twoStepStep f g)
    (twoStepLeg f g) (isChainColimit_twoStep f g) (twoStepComplex P P') (fun _ _ => none))
    (fun R hR => Exists.elim hR (fun e he => ?_))
  -- Step 2: the bijection is the flattening bijection followed by `twoStepLabel`.
  refine ⟨R, fun r => twoStepLabel P P' (e r), fun r r' h => ?_, fun y => ?_, fun r => ?_⟩
  · exact he.1 (twoStepLabel_injective P P' h)
  · refine Exists.elim (twoStepLabel_surjective P P' y) (fun x hx => ?_)
    refine Exists.elim (he.2.1 x) (fun r hr => ⟨r, ?_⟩)
    exact Eq.trans (congrArg (twoStepLabel P P') hr) hx
  · exact Eq.trans (he.2.2 r).1 (twoStepCell_label P P' (e r))

end TwoStep

end HomotopyHypothesis.Model
