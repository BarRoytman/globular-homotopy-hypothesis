import HomotopyHypothesis.Prerequisites.Elementary
import HomotopyHypothesis.Models.ChainColimitOfSteps

/-!
# Counting the new elements of the stages of a chain of models

This file formalizes def:new-elements, lem:new-elements and lem:count-from-stage of the
subsection "The new elements of the stages" (`sec:models-new-elements`) of the section "Chains of
models" of the blueprint chapter on models.

Let `X_0 → X_1 → ⋯` be a chain of models of a globular extension `E`, with steps
`i_n : X_n → X_{n+1}`, and let `γ_n : X_n → Y` be a colimit cocone of it in the category of
models. Fix an object `b` of `E`. An element `w ∈ X_{n+1}(b)` is new if it is not `i_n(x)` for any
`x ∈ X_n(b)`. The elements of `Y(b)` are counted by the new elements of the stages:
* the map `(n, w) ↦ γ_{n+1}(w)` on the pairs of a number `n` and a new element `w` of
  `X_{n+1}(b)` (`newEltMap`, def:new-elements) misses the image of `γ_0`, is injective, and
  reaches every element of `Y(b)` outside that image, as soon as the steps `i_n` with `n ≥ 1` are
  injective at `b` (`newEltMap_spec`, lem:new-elements);
* for a chain given by its stages and steps and a colimit cocone in the sense of
  `IsChainColimit`, and a stage `m₀` from which on the steps are injective at `b`, every element
  of `Y(b)` is exactly one of: `γ_{m₀}(x)` for an `x ∈ X_{m₀}(b)`, or `γ_{m₀+n+1}(w)` for a number
  `n` and a new element `w` of `X_{m₀+n+1}(b)` (`count_from_stage`, lem:count-from-stage).

Both proofs rest on one observation: an element of a stage `N + 1` with the same image in `Y` as
an element of a stage `M ≤ N` is the image under `i_N` of an element of stage `N`, since the leg
at `N + 1` is injective at `b`. It holds for any legs satisfying the cocone equations and is
stated on its own (`exists_step_of_leg_eq`). For the existence half, every element of `Y(b)`
comes from some stage, and from a least one; the element there is new unless that stage is the
first one considered. The chapter on the restriction of cell complexes uses these counts to index
the cells attached by the presentations it constructs.

## Background

The first count is stated for a chain `c` written as a `ChainFrom`, with a cocone `d` under it
that is a colimit (`d.IsColimit`, def:chain-colimit, `Prerequisites/Chain.lean`). The second is
stated for a chain given by two functions, its stages `X_n` and its steps `i_n`, with legs
`γ_n : X_n → Y` that are a colimit cocone (`IsChainColimit`, def:chain-colimit-unbundled,
`Prerequisites/ChainSteps.lean`): they satisfy `γ_{n+1} ∘ i_n = γ_n`, and every family
`e_n : X_n → W` with the same equations factors through them by exactly one morphism `Y → W`. The
two notions agree on a `ChainFrom` (lem:chain-colimit-unbundled).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

section NewElements

variable {X : Mod E} {c : ChainFrom (modelCat E) X} {Y : Mod E}

/-- New elements of a stage (blueprint def:new-elements). For a cocone `γ_n : X_n → Y` under a
chain of models with steps `i_n` and an object `b`, the map sending a pair of a number `n` and a
new element `w ∈ X_{n+1}(b)`, one that is not `i_n(x)` for any `x ∈ X_n(b)`, to
`γ_{n+1}(w) ∈ Y(b)`. In Lean `c.next n` is the stage `X_{n+1}`. -/
def newEltMap (d : c.CoconeAt Y) (b : E.cat.Obj) :
    (Σ n : Nat, {w : (c.next n).val.obj b // ¬ ∃ x, (c.step n).app b x = w}) → Y.val.obj b :=
  fun u => (d.leg (u.1 + 1)).app b u.2.val

/-- Counting the elements of a colimit by the new elements of the stages (blueprint
lem:new-elements). Let `γ_n : X_n → Y` be a colimit cocone of a chain of models with steps `i_n`,
and `b` an object at which every step `i_n` with `n ≥ 1` is injective. Then the map
`(n, w) ↦ γ_{n+1}(w)` on the new elements (`newEltMap`)
(1) misses the image of `γ_0`,
(2) is injective, and
(3) reaches every element of `Y(b)` outside the image of `γ_0`.

Each leg `γ_{n+1}` is injective at `b` (lem:model-chain-injective), since the steps from `n + 1`
on are; an element of a stage `m + 1` with the same image as an element of a stage `n ≤ m`
therefore comes from stage `m`, which gives (1) and (2). For (3), `y` comes from a least stage
(lem:model-chain-elt, `exists_least`), which is not `0`, and the element there is new.
Injectivity of the step `i_0` is not needed: only legs from stage `1` on are compared. -/
theorem newEltMap_spec {d : c.CoconeAt Y} (hd : d.IsColimit) (b : E.cat.Obj)
    (hinj : ∀ n : Nat, 1 ≤ n → Function.Injective ((c.step n).app b)) :
    (∀ u, ¬ ∃ x, (d.leg 0).app b x = newEltMap d b u) ∧
      Function.Injective (newEltMap d b) ∧
      ∀ y : Y.val.obj b, (¬ ∃ x, (d.leg 0).app b x = y) → ∃ u, newEltMap d b u = y := by
  -- The legs from stage `1` on are injective at `b`.
  have hleg : ∀ n : Nat, Function.Injective ((d.leg (n + 1)).app b) :=
    fun n => leg_injective_of_step_injective hd b (n + 1)
      (fun k hk => hinj k (Nat.le_trans (Nat.le_add_left 1 n) hk))
  -- The leg after a composite of steps is the earlier leg, at an element.
  have hup : ∀ {n m : Nat} (h : n ≤ m) (x : (c.obj n).val.obj b),
      (d.leg m).app b ((chainUp (C := modelCat E) c.obj c.step h).app b x) = (d.leg n).app b x :=
    fun h x => congrArg (fun t : (modelCat E).Hom _ Y => t.app b x) (d.leg_chainUp h)
  -- A composite ending with the step `m` factors through it.
  have hlast : ∀ {n m : Nat} (h : n ≤ m) (x : (c.obj n).val.obj b),
      (chainUp (C := modelCat E) c.obj c.step (Nat.le_succ_of_le h)).app b x
        = (c.step m).app b ((chainUp (C := modelCat E) c.obj c.step h).app b x) := by
    intro n m h x
    refine Eq.trans (congrArg (fun t : (modelCat E).Hom _ _ => t.app b x)
      (chainUp_trans c.obj c.step h (Nat.le_succ m))).symm ?_
    exact congrArg (fun t : (modelCat E).Hom _ _ => t.app b ((chainUp (C := modelCat E) c.obj
      c.step h).app b x)) (chainUp_succ c.obj c.step m)
  -- An element of stage `m + 1` with the same image in `Y` as one of an earlier stage `n ≤ m`
  -- is not new.
  have hold : ∀ {n m : Nat} (h : n ≤ m) (x : (c.obj n).val.obj b) (w : (c.next m).val.obj b),
      (d.leg n).app b x = (d.leg (m + 1)).app b w → ∃ x', (c.step m).app b x' = w := by
    intro n m h x w hxw
    refine ⟨(chainUp (C := modelCat E) c.obj c.step h).app b x, ?_⟩
    refine Eq.trans (hlast h x).symm (hleg m ?_)
    exact Eq.trans (hup (Nat.le_succ_of_le h) x) hxw
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact Exists.elim hu (fun x hx => u.2.property (hold (Nat.zero_le u.1) x u.2.val hx))
  · intro u v huv
    match u, v with
    | ⟨n, ⟨w, hw⟩⟩, ⟨n', ⟨w', hw'⟩⟩ =>
      cases Nat.lt_trichotomy n n' with
      | inl hlt => exact absurd (hold (Nat.succ_le_of_lt hlt) w w' huv) hw'
      | inr hge =>
        cases hge with
        | inl heq =>
          subst heq
          have hww : w = w' := hleg n huv
          subst hww
          rfl
        | inr hgt => exact absurd (hold (Nat.succ_le_of_lt hgt) w' w huv.symm) hw
  · intro y hy
    refine Exists.elim
      (exists_least (P := fun n => ∃ x : (c.obj n).val.obj b, (d.leg n).app b x = y)
        (exists_stage_elt hd b y)) (fun m hm => ?_)
    cases m with
    | zero => exact absurd hm.left hy
    | succ k =>
      refine Exists.elim hm.left (fun x₀ hx₀ => ⟨⟨k, ⟨x₀, fun hnew => ?_⟩⟩, hx₀⟩)
      refine Exists.elim hnew (fun x' hx' => hm.right k (Nat.lt_succ_self k) ⟨x', ?_⟩)
      refine Eq.trans ?_ hx₀
      refine Eq.trans ?_ (congrArg ((d.leg (k + 1)).app b) hx')
      exact (congrArg (fun t : (modelCat E).Hom _ Y => t.app b x') (d.leg_step k)).symm

end NewElements

section CountFromStage

variable {obj : Nat → Mod E} {step : (n : Nat) → (modelCat E).Hom (obj n) (obj (n + 1))}
  {Y : Mod E} {leg : (n : Nat) → (modelCat E).Hom (obj n) Y}

/-- For morphisms `γ_n : X_n → Y` satisfying the cocone equations `γ_{n+1} ∘ i_n = γ_n` under a
chain of models with steps `i_n`, an element `w ∈ X_{N+1}(b)` with the same image as an element
`x ∈ X_M(b)` of a stage `M ≤ N` comes from stage `N`, if the leg `γ_{N+1}` is injective at `b`: it
is the image under `i_N` of `x` carried from stage `M` to stage `N`
(lem:chain-steps-cocone-composite). Only the cocone equations are used, not the colimit property.
No blueprint node: it is the argument shared by the proofs of lem:new-elements and
lem:count-from-stage. -/
theorem exists_step_of_leg_eq
    (hleg : ∀ i : Nat, (modelCat E).comp (leg (i + 1)) (step i) = leg i) {b : E.cat.Obj}
    {M N : Nat} (hMN : M ≤ N) (hinj : Function.Injective ((leg (N + 1)).app b))
    (x : (obj M).val.obj b) (w : (obj (N + 1)).val.obj b)
    (hxw : (leg M).app b x = (leg (N + 1)).app b w) : ∃ x', (step N).app b x' = w := by
  refine ⟨(chainUp (C := modelCat E) obj step hMN).app b x, hinj ?_⟩
  refine Eq.trans (PresheafHom.congr_app (hleg N) b _) ?_
  exact Eq.trans (PresheafHom.congr_app (leg_comp_chainUp hleg hMN) b x) hxw

/-- Counting the elements of a colimit from a stage on (blueprint lem:count-from-stage). Let
`γ_n : X_n → Y` be a colimit cocone of the chain of models with stages `X_n` and steps `i_n`
(`IsChainColimit`), `b` an object, and `m₀` a stage such that every step `i_n` with `n ≥ m₀` is
injective at `b`. For each `n`, let `N_n` be the set of new elements of `X_{m₀+n+1}(b)`, those
that are not `i_{m₀+n}(x)` for any `x`. Then the map `f` from `X_{m₀}(b) ⊔ Σ_n N_n` to `Y(b)`
sending `x ∈ X_{m₀}(b)` to `γ_{m₀}(x)` and `(n, w)` to `γ_{m₀+n+1}(w)` is a bijection.

The legs from `m₀` on are injective at `b` (lem:model-chain-steps-injective); an element of a
stage `N + 1` with the same image as one of a stage `M` with `m₀ ≤ M ≤ N` comes from stage `N`,
which gives injectivity. Every element comes from a stage (lem:model-chain-steps-elt), hence
from a stage `m₀ + N` and from a least such (`exists_least`); for `N = 0` it is in the first
summand, otherwise the element there is new. Injectivity of the steps before `m₀` is not needed:
only legs from `m₀` on are compared. -/
theorem count_from_stage (hcol : IsChainColimit obj step leg) (b : E.cat.Obj) (m₀ : Nat)
    (hinj : ∀ n : Nat, m₀ ≤ n → Function.Injective ((step n).app b)) :
    let f : Sum ((obj m₀).val.obj b)
        (Σ n : Nat, {w : (obj (m₀ + n + 1)).val.obj b // ¬ ∃ x, (step (m₀ + n)).app b x = w}) →
        Y.val.obj b := fun s => match s with
      | Sum.inl x => (leg m₀).app b x
      | Sum.inr ⟨n, w⟩ => (leg (m₀ + n + 1)).app b w.val
    Function.Injective f ∧ Function.Surjective f := by
  intro f
  -- The legs from stage `m₀` on are injective at `b`.
  have hlegi : ∀ n : Nat, m₀ ≤ n → Function.Injective ((leg n).app b) :=
    fun n hn => hcol.leg_injective b n (fun k hk => hinj k (Nat.le_trans hn hk))
  have hup : ∀ {M N : Nat} (h : M ≤ N) (x : (obj M).val.obj b),
      (leg N).app b ((chainUp (C := modelCat E) obj step h).app b x) = (leg M).app b x :=
    fun h x => congrArg (fun t : (modelCat E).Hom _ Y => t.app b x)
      (leg_comp_chainUp hcol.leg_step h)
  -- An element of a stage `N + 1` with the same image in `Y` as one of a stage `M`, where
  -- `m₀ ≤ M ≤ N`, comes from stage `N`.
  have hold : ∀ {M N : Nat} (hM : m₀ ≤ M) (h : M ≤ N) (x : (obj M).val.obj b)
      (w : (obj (N + 1)).val.obj b),
      (leg M).app b x = (leg (N + 1)).app b w → ∃ x', (step N).app b x' = w := by
    intro M N hM h x w hxw
    refine ⟨(chainUp (C := modelCat E) obj step h).app b x,
      hlegi (N + 1) (Nat.le_trans hM (Nat.le_succ_of_le h)) ?_⟩
    refine Eq.trans (congrArg (fun t : (modelCat E).Hom (obj N) Y =>
      t.app b ((chainUp (C := modelCat E) obj step h).app b x)) (hcol.leg_step N)) ?_
    exact Eq.trans (hup h x) hxw
  refine ⟨fun s s' h => ?_, fun y => ?_⟩
  · match s, s', h with
    | Sum.inl x, Sum.inl x', h' => exact congrArg Sum.inl (hlegi m₀ (Nat.le_refl m₀) h')
    | Sum.inl x, Sum.inr ⟨n, ⟨w, hw⟩⟩, h' =>
      exact absurd (hold (Nat.le_refl m₀) (Nat.le_add_right m₀ n) x w h') hw
    | Sum.inr ⟨n, ⟨w, hw⟩⟩, Sum.inl x, h' =>
      exact absurd (hold (Nat.le_refl m₀) (Nat.le_add_right m₀ n) x w h'.symm) hw
    | Sum.inr ⟨n, ⟨w, hw⟩⟩, Sum.inr ⟨n', ⟨w', hw'⟩⟩, h' =>
      cases Nat.lt_trichotomy n n' with
      | inl hlt =>
        exact absurd (hold (Nat.le_add_right m₀ (n + 1))
          (Nat.add_le_add_left (Nat.succ_le_of_lt hlt) m₀) w w' h') hw'
      | inr hge =>
        cases hge with
        | inl heq =>
          subst heq
          have hww : w = w' := hlegi (m₀ + n + 1) (Nat.le_add_right m₀ (n + 1)) h'
          subst hww
          rfl
        | inr hgt =>
          exact absurd (hold (Nat.le_add_right m₀ (n' + 1))
            (Nat.add_le_add_left (Nat.succ_le_of_lt hgt) m₀) w' w h'.symm) hw
  · refine Exists.elim (hcol.exists_leg_elt b y) (fun n hn => Exists.elim hn (fun x hx => ?_))
    have hP : ∃ N, ∃ x : (obj (m₀ + N)).val.obj b, (leg (m₀ + N)).app b x = y :=
      ⟨n, (chainUp (C := modelCat E) obj step (Nat.le_add_left n m₀)).app b x,
        Eq.trans (hup _ x) hx⟩
    refine Exists.elim (exists_least hP) (fun N hN => ?_)
    cases N with
    | zero => exact Exists.elim hN.left (fun x₀ hx₀ => ⟨Sum.inl x₀, hx₀⟩)
    | succ k =>
      refine Exists.elim hN.left (fun x₀ hx₀ => ⟨Sum.inr ⟨k, ⟨x₀, fun hnew => ?_⟩⟩, hx₀⟩)
      refine Exists.elim hnew (fun x' hx' => hN.right k (Nat.lt_succ_self k) ⟨x', ?_⟩)
      refine Eq.trans ?_ hx₀
      refine Eq.trans ?_ (congrArg ((leg (m₀ + k + 1)).app b) hx')
      exact (congrArg (fun t : (modelCat E).Hom _ Y => t.app b x') (hcol.leg_step (m₀ + k))).symm

end CountFromStage

end HomotopyHypothesis.Model
