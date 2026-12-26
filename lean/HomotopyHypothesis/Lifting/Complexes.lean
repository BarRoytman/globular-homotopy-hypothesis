import HomotopyHypothesis.Lifting.Attachments
import HomotopyHypothesis.Prerequisites.Chain

/-!
# Relative cell complexes of a family

This file formalizes the section "Relative cell complexes of a family" (`sec:lifting-complexes`) of
the blueprint chapter "Lifting properties and the small object argument" (`ch:lifting`): chains
whose steps attach cells of a family (`MorphismFamily.IsCellChain`, `def:cell-chain`), relative
cell complexes of a family (`MorphismFamily.IsCellComplex`, `def:family-cell-complex`), the left
lifting property of the first leg of a colimit of a chain whose steps have it (`hasLift_leg_zero`,
`lem:lifting-chain`), and of relative cell complexes against the injectives of the family
(`MorphismFamily.IsCellComplex.hasLift`, `lem:cell-complex-lifting`).

The formalization follows the blueprint. The lifts at the stages in the proof of
`lem:lifting-chain` are defined by recursion on the stage (`chainLifts`), with the recursor
`Nat.rec`, so that the lift at stage `n + 1` is by definition the lift chosen from the one at
stage `n`.

## Background

Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom C X` starting at `X`
(`def:chain`) has objects `c.obj n`, with `c.obj 0 = X` and `c.obj (n + 1) = c.next n` by
definition, and steps `c.step n : c.obj n → c.next n`; that a cocone `d : c.CoconeAt Z`
(`def:chain-cocone`) has legs `d.leg n : c.obj n → Z` with `d.leg (n + 1) ∘ c.step n = d.leg n`
(`leg_step`); and that `d.IsColimit` (`def:chain-colimit`) says that every cocone factors through
`d` by exactly one morphism. Recall from `Attachments.lean` that
`A.IsCellAttachment g i c` says that `i` attaches `A`-cells along the attaching maps `g` with
characteristic maps `c` (`def:family-attachment`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

variable {C : Category.{u}}

/-- **Cell chains of a family** (blueprint `def:cell-chain`): a chain `c` starting at `X` is an
`A`-cell chain if every step `c.step n : X_n → X_{n+1}` attaches `A`-cells to `X_n` along some
attaching maps with some characteristic maps. -/
def MorphismFamily.IsCellChain (A : MorphismFamily C) {X : C.Obj} (c : ChainFrom C X) : Prop :=
  ∀ n : Nat, ∃ (g : A.AttachingMaps (c.obj n))
    (ch : (k : g.Index) → C.Hom (A.tgt (g.label k)) (c.next n)), A.IsCellAttachment g (c.step n) ch

/-- **Relative cell complexes of a family** (blueprint `def:family-cell-complex`): a morphism
`f : X → Y` is a relative `A`-cell complex if there are an `A`-cell chain `c` starting at `X` and a
colimit cocone `d` under `c` with vertex `Y` whose first leg is `f`. -/
def MorphismFamily.IsCellComplex (A : MorphismFamily C) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ (c : ChainFrom C X) (d : c.CoconeAt Y), A.IsCellChain c ∧ d.IsColimit ∧ d.leg 0 = f

/-- The lifts at the stages of a chain, in the proof of `lem:lifting-chain` (no blueprint node of
its own). For a chain `c` starting at `X` whose steps have the left lifting property against
`p : E → B`, a cocone `d` under `c` with vertex `Z`, and a square `p ∘ u = v ∘ d_0`, the morphism
`w_n : X_n → E` with `p ∘ w_n = v ∘ d_n`, defined by recursion on `n`: `w_0 = u`, and `w_{n+1}` is
a chosen lift of the square `(w_n, v ∘ d_{n+1})` from the step `x_n` to `p`. -/
noncomputable def chainLifts {X Z E B : C.Obj} {c : ChainFrom C X} (d : c.CoconeAt Z)
    {p : C.Hom E B} (hstep : ∀ n : Nat, HasLift (c.step n) p) (u : C.Hom X E) (v : C.Hom Z B)
    (huv : C.comp p u = C.comp v (d.leg 0)) :
    (n : Nat) → {w : C.Hom (c.obj n) E // C.comp p w = C.comp v (d.leg n)} :=
  fun n => Nat.rec (motive := fun n => {w : C.Hom (c.obj n) E // C.comp p w = C.comp v (d.leg n)})
    ⟨u, huv⟩
    (fun n w =>
      ⟨(hstep n w.val (C.comp v (d.leg (n + 1)))
          (Eq.trans w.property (Eq.trans (congrArg (fun t => C.comp v t) (d.leg_step n).symm)
            (C.assoc v (d.leg (n + 1)) (c.step n)).symm))).choose,
        (hstep n w.val (C.comp v (d.leg (n + 1)))
          (Eq.trans w.property (Eq.trans (congrArg (fun t => C.comp v t) (d.leg_step n).symm)
            (C.assoc v (d.leg (n + 1)) (c.step n)).symm))).choose_spec.right⟩) n

/-- The lifts at the stages are compatible with the steps: `w_{n+1} ∘ x_n = w_n` (no blueprint
node of its own; a step of the proof of `lem:lifting-chain`). -/
theorem chainLifts_step {X Z E B : C.Obj} {c : ChainFrom C X} (d : c.CoconeAt Z)
    {p : C.Hom E B} (hstep : ∀ n : Nat, HasLift (c.step n) p) (u : C.Hom X E) (v : C.Hom Z B)
    (huv : C.comp p u = C.comp v (d.leg 0)) (n : Nat) :
    C.comp (chainLifts d hstep u v huv (n + 1)).val (c.step n)
      = (chainLifts d hstep u v huv n).val :=
  (hstep n (chainLifts d hstep u v huv n).val (C.comp v (d.leg (n + 1)))
    (Eq.trans (chainLifts d hstep u v huv n).property
      (Eq.trans (congrArg (fun t => C.comp v t) (d.leg_step n).symm)
        (C.assoc v (d.leg (n + 1)) (c.step n)).symm))).choose_spec.left

/-- **The first leg of a colimit of a chain inherits the left lifting property of the steps**
(blueprint `lem:lifting-chain`). Let `c` be a chain starting at `X` with steps `x_n`, `d` a colimit
cocone under `c` with vertex `Z`, and `p : E → B` a morphism such that every step `x_n` has the
left lifting property against `p`. Then the leg `d_0 : X → Z` has the left lifting property
against `p`.

Proof. Given a square `(u, v)` from `d_0` to `p`, the lifts `w_n : X_n → E` of `chainLifts`
satisfy `w_{n+1} ∘ x_n = w_n` and `p ∘ w_n = v ∘ d_n`, so they form a cocone under `c`; the
colimit gives `w : Z → E` with `w ∘ d_n = w_n`, in particular `w ∘ d_0 = w_0 = u`, and
`p ∘ w = v` because both agree after every leg. -/
theorem hasLift_leg_zero {X Z : C.Obj} {c : ChainFrom C X} {d : c.CoconeAt Z} (hd : d.IsColimit)
    {E B : C.Obj} (p : C.Hom E B) (hstep : ∀ n : Nat, HasLift (c.step n) p) :
    HasLift (d.leg 0) p := by
  intro u v huv
  -- Step 1: the cocone of the lifts at the stages.
  let e : c.CoconeAt E :=
    { leg := fun n => (chainLifts d hstep u v huv n).val
      leg_step := chainLifts_step d hstep u v huv }
  -- Step 2: the morphism out of the colimit.
  refine Exists.elim (hd E e) (fun w hw => ⟨w, hw.left 0, ?_⟩)
  -- Step 3: `p ∘ w = v`, after every leg.
  refine hd.hom_ext (C.comp p w) v (fun n => ?_)
  refine Eq.trans (C.assoc p w (d.leg n)) ?_
  refine Eq.trans (congrArg (fun t => C.comp p t) (hw.left n)) ?_
  exact (chainLifts d hstep u v huv n).property

/-- **Relative cell complexes have the left lifting property against the injectives** (blueprint
`lem:cell-complex-lifting`). If `f : X → Y` is a relative `A`-cell complex and `p` is
`A`-injective, then `f` has the left lifting property against `p`. Every step of the chain
attaches `A`-cells, so has the property (`IsCellAttachment.hasLift`), and `f` is the first leg of
a colimit cocone of the chain (`hasLift_leg_zero`). -/
theorem MorphismFamily.IsCellComplex.hasLift {A : MorphismFamily C} {X Y : C.Obj}
    {f : C.Hom X Y} (hf : A.IsCellComplex f) {E B : C.Obj} (p : C.Hom E B) (hp : A.Inj p) :
    HasLift f p := by
  obtain ⟨c, d, hc, hd, h0⟩ := hf
  rw [← h0]
  refine hasLift_leg_zero hd p (fun n => ?_)
  obtain ⟨g, ch, hg⟩ := hc n
  exact hg.hasLift p hp

end HomotopyHypothesis.CategoryTheory
