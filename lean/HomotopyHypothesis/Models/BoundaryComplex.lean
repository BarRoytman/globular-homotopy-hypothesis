import HomotopyHypothesis.Models.BoundaryExists
import HomotopyHypothesis.Models.Complex
import HomotopyHypothesis.Prerequisites.ChainOfSteps

/-!
# The boundary models are cell complexes

This file formalizes `lem:boundary-model-complex` of the section "Attachments and boundary models
exist" (`sec:models-existence`) of the blueprint chapter on models (`exists_bdryModelPres`). Let
`E` be a globular extension and `n ≥ 0`. The boundary models `∂D^k` with their universal boundary
data `u_k` are built by recursion (`def:boundary-model-construction`): `∂D^0` is the empty model and
`∂D^{k+1}` is `∂D^k` with two `k`-cells `c^k_σ`, `c^k_τ` attached along `u_k`. Let
`e_k : ∂D^k → ∂D^{k+1}` be the morphism of the attachment and, for `k ≤ m`,
`e_{k,m} : ∂D^k → ∂D^m` the composite of `e_k, …, e_{m-1}` (`chainUp`, `def:chain-composite`). The
lemma says that `e_{0,n} : ∅ → ∂D^n` has a presentation as a relative cell complex (`def:rel-cell-complex`) that attaches exactly the cells
`e_{k+1,n}(c^k_ε)` for `k < n` and `ε ∈ {σ, τ}`, each at step `k` (`def:attaches-exactly`).

The presentation is that of the construction, followed by identities. Its stage `k` is
`∂D^{min(k,n)}`, its step `k` is the composite `e_{min(k,n),min(k+1,n)}`, which is the attachment
`∂D^k → ∂D^{k+1}` for `k < n` and an identity for `k ≥ n`, and its cell data at step `k` are the
two cells along `u_k` when `k < n` and none otherwise. The legs of the cocone are the composites
`e_{min(k,n),n}`; they form a colimit cocone by `lem:chain-colimit-eventually-iso`, because the
steps from `n` on are identities and the leg at `n` is an identity.

## Formalization

The number `min(k, n)` is written `bdryCap n k`, defined by recursion on `k` so that it is `0` at
`k = 0` by definition; the first stage is then `∂D^0`, the empty model, by definition, as the
presentation of a morphism out of `∂D^0` requires. The cell data at step `k` are indexed by the
labels `ε` together with a proof of `k < n` (`bdryStageCells`), an empty set when `k ≥ n`. The step
`k` is shown to attach the cells by substituting `min(k, n) = k` and `min(k+1, n) = k+1`
(`isAttachment_bdryInc_of_lt`), or `min(k, n) = min(k+1, n) = n`
(`isAttachment_bdryInc_of_ge`), after which the composites are the attachment and identities
(`chainUp_succ`, `chainUp_refl`). The chain is the chain of the stages and steps
(`ChainFrom.ofSteps`, `def:chain-of-steps`), whose cell data and attached cells are given by cases
on the step, as `rem:chain-of-steps` describes. None of the auxiliary declarations has a blueprint
node: they are the construction in the proof of the lemma.

## Background

`bdryModel E k` is `∂D^k` and `bdryModelBdry E k` its universal boundary datum `u_k`
(`Models/BoundaryExists.lean`); `CellData.pair u` are the two cells along `u` (`def:cell-data-pair`),
and `attachIncl X K`, `attachCell X K a` are the morphism `X → X ∪_K` and the attached cell of index
`a` (`Models/AttachExists.lean`, `def:attach-model`), so that `bdryModel E (k + 1)` is
`attachModel (bdryModel E k) (CellData.pair (bdryModelBdry E k))` by definition.
`chainUp obj step h` is the composite of the steps of a chain given by stages and steps
(`Prerequisites/Chain.lean`, `def:chain-composite`). `RelCellComplex i` is a presentation of `i`
(`Models/Complex.lean`, `def:rel-cell-complex`) and `Q.AttachesExactly cell stage` says that `Q`
attaches exactly the family `cell` with the stage clauses `stage` (`def:attaches-exactly`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### The composites of the construction -/

variable (E) in
/-- The composite `e_{a,b} : ∂D^a → ∂D^b` of the attachments of the construction, for `a ≤ b`
(`def:chain-composite` for the stages `∂D^k` and the steps `∂D^k → ∂D^{k+1}`). No blueprint node. -/
noncomputable def bdryInc {a b : Nat} (h : a ≤ b) :
    (modelCat E).Hom (bdryModel E a) (bdryModel E b) :=
  chainUp (bdryModel E) (fun k => attachIncl (bdryModel E k) (CellData.pair (bdryModelBdry E k))) h

/-- The number `min(k, n)`, by recursion on `k` so that it is `0` at `k = 0` by definition. No
blueprint node. -/
def bdryCap (n k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun j _ => min (j + 1) n) k

theorem bdryCap_eq_min (n : Nat) : ∀ k : Nat, bdryCap n k = min k n
  | 0 => (Nat.zero_min n).symm
  | _ + 1 => rfl

theorem bdryCap_of_le {n k : Nat} (h : k ≤ n) : bdryCap n k = k :=
  Eq.trans (bdryCap_eq_min n k) (Nat.min_eq_left h)

theorem bdryCap_of_ge {n k : Nat} (h : n ≤ k) : bdryCap n k = n :=
  Eq.trans (bdryCap_eq_min n k) (Nat.min_eq_right h)

theorem bdryCap_le (n k : Nat) : bdryCap n k ≤ n :=
  Eq.subst (motive := fun m => m ≤ n) (bdryCap_eq_min n k).symm (Nat.min_le_right k n)

theorem bdryCap_mono (n : Nat) {k m : Nat} (h : k ≤ m) : bdryCap n k ≤ bdryCap n m := by
  rw [bdryCap_eq_min n k, bdryCap_eq_min n m]
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left k n) h, Nat.min_le_right k n⟩

theorem bdryCap_le_succ (n k : Nat) : bdryCap n k ≤ bdryCap n (k + 1) :=
  bdryCap_mono n (Nat.le_succ k)

theorem le_bdryCap {n k : Nat} (h : k < n) : k ≤ bdryCap n k :=
  Nat.le_of_eq (bdryCap_of_le (Nat.le_of_lt h)).symm

theorem le_bdryCap_succ {n k : Nat} (h : k < n) : k + 1 ≤ bdryCap n (k + 1) :=
  Nat.le_of_eq (bdryCap_of_le h).symm

/-! ### The stages, steps and cell data -/

variable (E) in
/-- The cell data at step `k` of the presentation of `∂D^n`: the two labels `ε`, when `k < n`, with
dimension `k` and boundary datum `e_{k,min(k,n)}(u_k)`; no index when `k ≥ n`. No blueprint node. -/
noncomputable def bdryStageCells (n k : Nat) : CellData (bdryModel E (bdryCap n k)).val where
  Index := Subtype (fun _ : Globe.Face => k < n)
  dim _ := k
  bdry e := Presheaf.Bdry.map (bdryInc E (le_bdryCap e.property)) k (bdryModelBdry E k)

variable (E) in
/-- The cell attached at step `k` for the label `ε`: `e_{k+1,min(k+1,n)}(c^k_ε)`. No blueprint
node. -/
noncomputable def bdryStageNewCell (n k : Nat) (e : (bdryStageCells E n k).Index) :
    (bdryModel E (bdryCap n (k + 1))).val.Cell k :=
  (bdryInc E (le_bdryCap_succ e.property)).app _
    (attachCell (bdryModel E k) (CellData.pair (bdryModelBdry E k)) e.val)

/-- For `k < n` the step `k` attaches the two cells: with `a = min(k, n) = k` and
`b = min(k+1, n) = k + 1` substituted, the composite `e_{a,b}` is the attachment
`∂D^k → ∂D^{k+1}` and the composites `e_{k,a}` and `e_{k+1,b}` are identities; the universal
property of the attachment is read with the labels `ε` together with the proof of `p`. -/
theorem isAttachment_bdryInc_of_lt {k a b : Nat} (ha : a = k) (hb : b = k + 1) (p : Prop)
    (hp : p) (hab : a ≤ b) (hka : k ≤ a) (hkb : k + 1 ≤ b) :
    IsAttachment (bdryInc E hab)
      { Index := Subtype (fun _ : Globe.Face => p), dim := fun _ => k,
        bdry := fun _ => Presheaf.Bdry.map (bdryInc E hka) k (bdryModelBdry E k) }
      (fun e => (bdryInc E hkb).app _
        (attachCell (bdryModel E k) (CellData.pair (bdryModelBdry E k)) e.val)) := by
  subst ha
  subst hb
  have h₁ : bdryInc E hab = attachIncl (bdryModel E a) (CellData.pair (bdryModelBdry E a)) :=
    chainUp_succ (bdryModel E) _ a
  have h₂ : bdryInc E hka = (modelCat E).id (bdryModel E a) := chainUp_refl (bdryModel E) _ a
  have h₃ : bdryInc E hkb = (modelCat E).id (bdryModel E (a + 1)) :=
    chainUp_refl (bdryModel E) _ (a + 1)
  rw [h₁, h₂, h₃]
  have hu : Presheaf.Bdry.map ((modelCat E).id (bdryModel E a)) a (bdryModelBdry E a)
      = bdryModelBdry E a := Presheaf.Bdry.map_id _ a _
  rw [hu]
  have hA := isAttachment_attachIncl (bdryModel E a) (CellData.pair (bdryModelBdry E a))
  refine ⟨fun e => hA.bdry_cell e.val, fun Y g z hz => ?_⟩
  -- The universal property of the attachment, with the cells `z ⟨ε, hp⟩`.
  refine Exists.elim (hA.universal Y g (fun ε => z ⟨ε, hp⟩) (fun ε => hz ⟨ε, hp⟩))
    (fun g' hg' => ⟨g', ⟨hg'.1.1, fun e => hg'.1.2 e.val⟩, fun g'' hg'' => ?_⟩)
  exact hg'.2 g'' ⟨hg''.1, fun ε => hg''.2 ⟨ε, hp⟩⟩

/-- For `k ≥ n` the step `k` attaches nothing: with `min(k, n) = min(k+1, n) = n` substituted, the
composite is the identity of `∂D^n`, and the cell data have no index. -/
theorem isAttachment_bdryInc_of_ge {n a b : Nat} (ha : a = n) (hb : b = n) (hab : a ≤ b)
    (K : CellData (bdryModel E a).val) (hK : K.Index → False)
    (c : (a : K.Index) → (bdryModel E b).val.Cell (K.dim a)) :
    IsAttachment (bdryInc E hab) K c := by
  subst ha
  subst hb
  have h₁ : bdryInc E hab = (modelCat E).id _ := chainUp_refl (bdryModel E) _ _
  rw [h₁]
  refine ⟨fun e => (hK e).elim, fun Y g z _ => ⟨g, ⟨(modelCat E).comp_id g, fun e => (hK e).elim⟩,
    fun g'' hg'' => Eq.trans ((modelCat E).comp_id g'').symm hg''.1⟩⟩

/-- The step `k` attaches the cells `bdryStageNewCell` along `bdryStageCells`. -/
theorem isAttachment_bdryStageStep (n k : Nat) :
    IsAttachment (bdryInc E (bdryCap_le_succ n k)) (bdryStageCells E n k)
      (bdryStageNewCell E n k) := by
  cases Nat.lt_or_ge k n with
  | inl h =>
    exact isAttachment_bdryInc_of_lt (bdryCap_of_le (Nat.le_of_lt h)) (bdryCap_of_le h) (k < n) h
      (bdryCap_le_succ n k) (le_bdryCap h) (le_bdryCap_succ h)
  | inr h =>
    exact isAttachment_bdryInc_of_ge (bdryCap_of_ge h) (bdryCap_of_ge (Nat.le_succ_of_le h))
      (bdryCap_le_succ n k) (bdryStageCells E n k) (fun e => Nat.lt_irrefl k
        (Nat.lt_of_lt_of_le e.property h)) (bdryStageNewCell E n k)

/-! ### The colimit of the stages -/

/-- The composites `e_{min(k,n),n}` are a colimit cocone of the stages `∂D^{min(k,n)}`
(`lem:chain-colimit-eventually-iso` with `N = n`): the leg at `n` is `e_{min(n,n),n}`, with inverse
`e_{n,min(n,n)}`, and every step from `n` on is the composite `e_{n,n}` of no attachment, which has
the section `e_{n,n}`. -/
theorem isChainColimit_bdryStage (n : Nat) :
    IsChainColimit (fun k => bdryModel E (bdryCap n k)) (fun k => bdryInc E (bdryCap_le_succ n k))
      (fun k => bdryInc E (bdryCap_le n k)) := by
  have hn : n ≤ bdryCap n n := Nat.le_of_eq (bdryCap_of_le (Nat.le_refl n)).symm
  refine IsChainColimit.of_eventually_iso n
    (fun k => chainUp_trans (bdryModel E) _ (bdryCap_le_succ n k) (bdryCap_le n (k + 1)))
    (bdryInc E hn)
    (Eq.trans (chainUp_trans (bdryModel E) _ (bdryCap_le n n) hn)
      (chainUp_refl (bdryModel E) _ (bdryCap n n)))
    (Eq.trans (chainUp_trans (bdryModel E) _ hn (bdryCap_le n n)) (chainUp_refl (bdryModel E) _ n))
    (fun k hk => ?_)
  have h' : bdryCap n (k + 1) ≤ bdryCap n k :=
    Nat.le_of_eq (Eq.trans (bdryCap_of_ge (Nat.le_succ_of_le hk)) (bdryCap_of_ge hk).symm)
  exact ⟨bdryInc E h', Eq.trans (chainUp_trans (bdryModel E) _ h' (bdryCap_le_succ n k))
    (chainUp_refl (bdryModel E) _ (bdryCap n (k + 1)))⟩

/-! ### The presentation -/

variable (E) in
/-- The presentation of `e_{0,n} : ∅ → ∂D^n` of the construction: the chain of the stages
`∂D^{min(k,n)}` and steps `e_{min(k,n),min(k+1,n)}`, the cell data `bdryStageCells` with the cells
`bdryStageNewCell`, given by cases on the step, and the cocone of the composites `e_{min(k,n),n}`.
No blueprint node: it is the construction in the proof of `lem:boundary-model-complex`. -/
noncomputable def bdryModelPres (n : Nat) : RelCellComplex (bdryInc E (Nat.zero_le n)) where
  chain := ChainFrom.ofSteps (fun k => bdryModel E (bdryCap n k))
    (fun k => bdryInc E (bdryCap_le_succ n k))
  cells k := match k with
    | 0 => bdryStageCells E n 0
    | j + 1 => bdryStageCells E n (j + 1)
  newCell k := match k with
    | 0 => bdryStageNewCell E n 0
    | j + 1 => bdryStageNewCell E n (j + 1)
  attach k := match k with
    | 0 => isAttachment_bdryStageStep n 0
    | j + 1 => isAttachment_bdryStageStep n (j + 1)
  cocone := ChainFrom.ofStepsCocone (fun k => bdryInc E (bdryCap_le n k))
    (isChainColimit_bdryStage n).leg_step
  leg_zero := rfl
  isColimit := ChainFrom.ofStepsCocone_isColimit (isChainColimit_bdryStage n)

/-- The cell attached at step `k` for the label `ε`, read in `∂D^n`, is `e_{k+1,n}(c^k_ε)`:
`e_{min(k+1,n),n} ∘ e_{k+1,min(k+1,n)} = e_{k+1,n}` (`chainUp_trans`). -/
theorem bdryInc_bdryStageNewCell (n k : Nat) (e : (bdryStageCells E n k).Index) :
    (bdryInc E (bdryCap_le n (k + 1))).app _ (bdryStageNewCell E n k e)
      = (bdryInc E (e.property : k + 1 ≤ n)).app _
          (attachCell (bdryModel E k) (CellData.pair (bdryModelBdry E k)) e.val) :=
  PresheafHom.congr_app (chainUp_trans (bdryModel E) _ (le_bdryCap_succ e.property)
    (bdryCap_le n (k + 1))) _ (attachCell (bdryModel E k) (CellData.pair (bdryModelBdry E k)) e.val)

/-- The label of an index `(k, ε)` of `bdryModelPres`: the pair of `k < n` and the label `ε`. -/
def bdryModelPresLabel (n : Nat) : (bdryModelPres E n).Idx → Fin n × Globe.Face
  | ⟨0, a⟩ => (⟨0, a.property⟩, a.val)
  | ⟨j + 1, a⟩ => (⟨j + 1, a.property⟩, a.val)

/-- **The boundary models are cell complexes** (blueprint `lem:boundary-model-complex`). Let `E`
be a globular extension and `n ≥ 0`. For `k ≥ 0` let `e_k : ∂D^k → ∂D^{k+1}` be the morphism that
attaches the two `k`-cells `c^k_σ`, `c^k_τ` along the universal boundary datum of `∂D^k`
(`def:boundary-model-construction`), and for `k ≤ m` let `e_{k,m} : ∂D^k → ∂D^m` be the composite of
`e_k, …, e_{m-1}` (`def:chain-composite`). Then `e_{0,n} : ∂D^0 → ∂D^n`, a morphism out of the
empty model, has a presentation as a relative cell complex that attaches exactly the cells
`(k, e_{k+1,n}(c^k_ε))`, indexed by the pairs `(k, ε)` with `k < n` and `ε ∈ {σ, τ}`, with the stage
clause of `(k, ε)` that holds at `m` exactly when `m = k`. -/
theorem exists_bdryModelPres (E : GlobularExtension) (n : Nat) :
    ∃ Q : RelCellComplex (chainUp (bdryModel E)
        (fun k => attachIncl (bdryModel E k) (CellData.pair (bdryModelBdry E k))) (Nat.zero_le n)),
      Q.AttachesExactly
        (fun c : Fin n × Globe.Face => ⟨c.1.val, (chainUp (bdryModel E)
          (fun k => attachIncl (bdryModel E k) (CellData.pair (bdryModelBdry E k))) c.1.isLt).app _
            (attachCell (bdryModel E c.1.val) (CellData.pair (bdryModelBdry E c.1.val)) c.2)⟩)
        (fun c k => k = c.1.val) := by
  refine ⟨bdryModelPres E n, bdryModelPresLabel n, ?_, ?_, ?_⟩
  · -- The label is injective: the step and the label determine the index.
    intro x y h
    match x, y with
    | ⟨0, a⟩, ⟨0, b⟩ =>
      exact congrArg (Sigma.mk 0) (Subtype.ext (congrArg Prod.snd h))
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => exact absurd (congrArg (fun c => c.1.val) h) (Nat.succ_ne_zero _).symm
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => exact absurd (congrArg (fun c => c.1.val) h) (Nat.succ_ne_zero _)
    | ⟨j + 1, a⟩, ⟨j' + 1, b⟩ =>
      have hj : j = j' := Nat.succ.inj (congrArg (fun c => c.1.val) h)
      subst hj
      exact congrArg (Sigma.mk (j + 1)) (Subtype.ext (congrArg Prod.snd h))
  · -- Every pair `(k, ε)` with `k < n` is a label.
    intro c
    match c with
    | (⟨0, hk⟩, ε) => exact ⟨⟨0, ⟨ε, hk⟩⟩, rfl⟩
    | (⟨j + 1, hk⟩, ε) => exact ⟨⟨j + 1, ⟨ε, hk⟩⟩, rfl⟩
  · -- The attached cell of `(k, ε)` is `e_{k+1,n}(c^k_ε)`, attached at step `k`.
    intro x
    match x with
    | ⟨0, a⟩ => exact ⟨congrArg (Sigma.mk 0) (bdryInc_bdryStageNewCell n 0 a).symm, rfl⟩
    | ⟨j + 1, a⟩ => exact ⟨congrArg (Sigma.mk (j + 1)) (bdryInc_bdryStageNewCell n (j + 1) a).symm, rfl⟩

end HomotopyHypothesis.Model
