import HomotopyHypothesis.Prerequisites.Directed
import HomotopyHypothesis.Prerequisites.Squares

/-!
# Finitely presentable objects

This file formalizes the section "Finitely presentable objects" (`sec:presentable`) of the
Prerequisites chapter: finitely presentable objects of a category (blueprint
`def:finitely-presentable`, `IsFinitelyPresentable`), locally finitely presentable categories
(`def:locally-finitely-presentable`, `IsLocallyFinitelyPresentable`), and the criterion that an
object representing data which commute with colimits over directed sets is finitely presentable
(`lem:represented-finitely-presentable`, `isFinitelyPresentable_of_represents`); objects small for,
and separated for, the legs of a cocone of a chain given by its stages and steps (`IsSmallFor`,
`def:small-for-cocone`; `IsSeparatedFor`, `def:separated-for-cocone`), and the fact that a finitely
presentable object is both for every colimit cocone of such a chain
(`isSmallFor_of_isFinitelyPresentable`, `isSeparatedFor_of_isFinitelyPresentable`,
`lem:finitely-presentable-chain`).

Finite presentability is stated elementwise, as the two conditions that say that morphisms out of
`P` into the vertex of a colimit over a directed set are the colimit of the morphisms into the
stages; the library has no category of sets in which to state that `Hom(P, -)` preserves such
colimits (`rem:finitely-presentable`). The data of the criterion are given by an assignment
`Φ` of a set `Φ(X)` to every object and of a map `Φ(f)` to every morphism, compatible with
composites, and an element `e ∈ Φ(P)` through which every element of every `Φ(Y)` is the image of
exactly one morphism `P → Y`: `P` represents `Φ`. The globe models, the boundary models and the
models presented by generators and relations are instances (`Models/Presentable.lean`).

## Background

Recall from `Prerequisites/Directed.lean` that a directed set `O : DirectedOrder I` has a category
`O.cat` with exactly one morphism `i → j`, `PLift.up h`, for every proof `h` of `i ≤ j`; from
`Prerequisites/Colimit.lean` that a cocone `c` under `F` has a vertex `c.pt` and legs `c.leg i`, and
is a colimit (`IsColimit c`) when every cocone receives exactly one compatible morphism from its
vertex; and from `Prerequisites/Squares.lean` that a category is cocomplete (`IsCocomplete`) when
every functor from a small category into it has a colimit cocone. A chain is given by its stages
`X_i` (`obj i`) and steps `x_i : X_i → X_{i+1}` (`step i`); for `m ≤ M`, `chainUp obj step h`
(with `h : m ≤ M`) is the composite `x_{m,M}` of the steps (`Prerequisites/Chain.lean`,
`def:chain-composite`), and `IsChainColimit obj step λ` says that the legs `λ_i` form a colimit
cocone of the chain (`Prerequisites/ChainSteps.lean`, `def:chain-colimit-unbundled`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Finitely presentable object** (blueprint `def:finitely-presentable`): an object `P` of a
category `M` is finitely presentable if for every directed set `I`, every functor `F` from the
category of `I` to `M` and every colimit cocone `c` under `F`:
(a) every morphism `u : P → c.pt` is `c_i ∘ v` for some `i ∈ I` and some `v : P → F(i)`;
(b) if `v, v' : P → F(i)` satisfy `c_i ∘ v = c_i ∘ v'`, then `F(i ≤ k) ∘ v = F(i ≤ k) ∘ v'` for
some `k ≥ i`.
The directed set ranges over the sets of the lowest universe, `I : Type`. -/
def IsFinitelyPresentable (M : Category.{u}) (P : M.Obj) : Prop :=
  ∀ (I : Type) (O : DirectedOrder I) (F : Functor O.cat M) (c : Cocone F), IsColimit c →
    (∀ w : M.Hom P c.pt, ∃ (i : I) (v : M.Hom P (F.obj i)), M.comp (c.leg i) v = w) ∧
      ∀ (i : I) (v v' : M.Hom P (F.obj i)), M.comp (c.leg i) v = M.comp (c.leg i) v' →
        ∃ (k : I) (h : O.le i k),
          M.comp (F.map (PLift.up h)) v = M.comp (F.map (PLift.up h)) v'

/-- **Locally finitely presentable category** (blueprint `def:locally-finitely-presentable`;
Adámek and Rosický, Definition 1.9): a category `M` is locally finitely presentable if it is
cocomplete and there are a set `A` and a family `(P_a)_{a ∈ A}` of finitely presentable objects of
`M` such that every object `X` of `M` is the vertex of a colimit cocone under a functor from the
category of a directed set whose objects are all among the `P_a`. -/
def IsLocallyFinitelyPresentable (M : Category.{u}) : Prop :=
  IsCocomplete M ∧
    ∃ (A : Type) (P : A → M.Obj), (∀ a : A, IsFinitelyPresentable M (P a)) ∧
      ∀ X : M.Obj, ∃ (I : Type) (O : DirectedOrder I) (F : Functor O.cat M) (c : Cocone F),
        IsColimit c ∧ c.pt = X ∧ ∀ i : I, ∃ a : A, F.obj i = P a

/-- **Objects representing data that commute with directed colimits are finitely presentable**
(blueprint `lem:represented-finitely-presentable`). Let `M` be a category, `Φ` an assignment of a
set `Φ(X)` to every object `X` and of a map `Φ(f) : Φ(X) → Φ(Y)` to every morphism `f : X → Y`
with `Φ(g ∘ f) = Φ(g) ∘ Φ(f)`, `P` an object and `e ∈ Φ(P)` such that for every object `Y` every
`d ∈ Φ(Y)` is `Φ(φ)(e)` for exactly one morphism `φ : P → Y`. Suppose that for every directed set
`I`, every functor `F` from its category to `M` and every colimit cocone `c` under `F`:
(1) every `d ∈ Φ(c.pt)` is `Φ(c_i)(d')` for some `i` and some `d' ∈ Φ(F(i))`;
(2) if `d, d' ∈ Φ(F(i))` satisfy `Φ(c_i)(d) = Φ(c_i)(d')`, then
`Φ(F(i ≤ k))(d) = Φ(F(i ≤ k))(d')` for some `k ≥ i`.
Then `P` is finitely presentable. Proof: a morphism `w : P → c.pt` is determined by `Φ(w)(e)`;
by (1) that element is `Φ(c_i)(d')`, and the morphism `v : P → F(i)` with `Φ(v)(e) = d'` satisfies
`Φ(c_i ∘ v)(e) = Φ(w)(e)`, so `c_i ∘ v = w`. Condition (b) follows from (2) in the same way. -/
theorem isFinitelyPresentable_of_represents {M : Category.{u}} (Φ : M.Obj → Type)
    (Φmap : {X Y : M.Obj} → M.Hom X Y → Φ X → Φ Y)
    (Φcomp : ∀ {X Y Z : M.Obj} (g : M.Hom Y Z) (f : M.Hom X Y) (d : Φ X),
      Φmap (M.comp g f) d = Φmap g (Φmap f d))
    {P : M.Obj} (e : Φ P)
    (he : ∀ (Y : M.Obj) (d : Φ Y), ∃ φ : M.Hom P Y,
      Φmap φ e = d ∧ ∀ φ' : M.Hom P Y, Φmap φ' e = d → φ' = φ)
    (hdir : ∀ (I : Type) (O : DirectedOrder I) (F : Functor O.cat M) (c : Cocone F),
      IsColimit c →
        (∀ d : Φ c.pt, ∃ (i : I) (d' : Φ (F.obj i)), Φmap (c.leg i) d' = d) ∧
          ∀ (i : I) (d d' : Φ (F.obj i)), Φmap (c.leg i) d = Φmap (c.leg i) d' →
            ∃ (k : I) (h : O.le i k),
              Φmap (F.map (PLift.up h)) d = Φmap (F.map (PLift.up h)) d') :
    IsFinitelyPresentable M P := by
  -- Morphisms out of `P` with the same image of `e` are equal.
  have hext : ∀ {Y : M.Obj} (φ φ' : M.Hom P Y), Φmap φ e = Φmap φ' e → φ = φ' := by
    intro Y φ φ' h
    obtain ⟨ψ, _, hψ⟩ := he Y (Φmap φ' e)
    exact Eq.trans (hψ φ h) (hψ φ' rfl).symm
  intro I O F c hc
  obtain ⟨h₁, h₂⟩ := hdir I O F c hc
  constructor
  · -- Condition (a): the element `Φ(w)(e)` comes from a stage `i`.
    intro w
    obtain ⟨i, d', hd'⟩ := h₁ (Φmap w e)
    obtain ⟨v, hv, _⟩ := he (F.obj i) d'
    refine ⟨i, v, hext _ _ ?_⟩
    refine Eq.trans (Φcomp (c.leg i) v e) ?_
    exact Eq.trans (congrArg (Φmap (c.leg i)) hv) hd'
  · -- Condition (b): the elements `Φ(v)(e)` and `Φ(v')(e)` agree at a later stage `k`.
    intro i v v' hvv
    have hd : Φmap (c.leg i) (Φmap v e) = Φmap (c.leg i) (Φmap v' e) :=
      Eq.trans (Φcomp (c.leg i) v e).symm
        (Eq.trans (congrArg (fun t => Φmap t e) hvv) (Φcomp (c.leg i) v' e))
    obtain ⟨k, h, hk⟩ := h₂ i (Φmap v e) (Φmap v' e) hd
    refine ⟨k, h, hext _ _ ?_⟩
    exact Eq.trans (Φcomp _ v e) (Eq.trans hk (Φcomp _ v' e).symm)

/-- **Small objects for a cocone** (blueprint `def:small-for-cocone`): for legs `λ_i : X_i → B`
(`ℓ i`), an object `P` is small for `λ` if every morphism `P → B` is `λ_k ∘ g` for some `k` and
some `g : P → X_k`. -/
def IsSmallFor {C : Category.{u}} {obj : Nat → C.Obj} {B : C.Obj}
    (ℓ : (i : Nat) → C.Hom (obj i) B) (P : C.Obj) : Prop :=
  ∀ u : C.Hom P B, ∃ (k : Nat) (g : C.Hom P (obj k)), C.comp (ℓ k) g = u

/-- **Separated objects for a cocone** (blueprint `def:separated-for-cocone`): for a chain with
stages `X_i` and steps `x_i`, and legs `λ_i : X_i → B`, an object `P` is separated for `λ` if for
all `k` and `g, g' : P → X_k` with `λ_k ∘ g = λ_k ∘ g'` there is `M ≥ k` with
`x_{k,M} ∘ g = x_{k,M} ∘ g'`. -/
def IsSeparatedFor {C : Category.{u}} (obj : Nat → C.Obj)
    (step : (i : Nat) → C.Hom (obj i) (obj (i + 1))) {B : C.Obj} (ℓ : (i : Nat) → C.Hom (obj i) B)
    (P : C.Obj) : Prop :=
  ∀ (k : Nat) (g g' : C.Hom P (obj k)), C.comp (ℓ k) g = C.comp (ℓ k) g' →
    ∃ (M : Nat) (h : k ≤ M), C.comp (chainUp obj step h) g = C.comp (chainUp obj step h) g'

section Chains

variable {C : Category.{u}} {P : C.Obj} {obj : Nat → C.Obj}
  {step : (i : Nat) → C.Hom (obj i) (obj (i + 1))} {B : C.Obj} {ℓ : (i : Nat) → C.Hom (obj i) B}

/-- **Finitely presentable objects are small for colimits of chains** (blueprint
`lem:finitely-presentable-chain`, part (1)): a finitely presentable object `P` of a category `C` is
small for the legs `λ_i` of every colimit cocone of a chain given by its stages and steps. The legs
are the legs of a colimit cocone under the diagram of the chain over the directed set ℕ
(`isChainColimit_iff_isColimit_chainDiagram`, `lem:chain-steps-diagram-colimit`), and condition (a)
of finite presentability is smallness for them. -/
theorem isSmallFor_of_isFinitelyPresentable (hP : IsFinitelyPresentable C P)
    (h : IsChainColimit obj step ℓ) : IsSmallFor ℓ P :=
  (hP Nat DirectedOrder.nat (chainDiagram obj step) _
    ((isChainColimit_iff_isColimit_chainDiagram h.leg_step).mp h)).left

/-- **Finitely presentable objects are separated for colimits of chains** (blueprint
`lem:finitely-presentable-chain`, part (2)): a finitely presentable object `P` of a category `C` is
separated for the legs `λ_i` of every colimit cocone of a chain given by its stages and steps.
Condition (b) of finite presentability for the cocone under the diagram of the chain
(`lem:chain-steps-diagram-colimit`) is separation, since the diagram sends `k ≤ M` to the composite
`x_{k,M}` of the steps. -/
theorem isSeparatedFor_of_isFinitelyPresentable (hP : IsFinitelyPresentable C P)
    (h : IsChainColimit obj step ℓ) : IsSeparatedFor obj step ℓ P :=
  (hP Nat DirectedOrder.nat (chainDiagram obj step) _
    ((isChainColimit_iff_isColimit_chainDiagram h.leg_step).mp h)).right

end Chains

end HomotopyHypothesis.CategoryTheory
