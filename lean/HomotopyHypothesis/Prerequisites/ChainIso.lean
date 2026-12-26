import HomotopyHypothesis.Prerequisites.Directed
import HomotopyHypothesis.Prerequisites.ColimitNatIso

/-!
# Chains up to isomorphism

This file formalizes the section "Chains up to isomorphism" (`sec:chain-iso`) of the
Prerequisites chapter: cocones and colimits read along isomorphisms of chains (blueprint
`def:chain-cocone-of-chain-iso`, `lem:chain-colimit-of-chain-iso`), cocones with equal legs
(`lem:chain-cocone-ext`), the first step of a chain precomposed with an isomorphism
(`def:chain-precomp-iso`, `lem:chain-precomp-iso-colimit`), and composites of isomorphisms
(`lem:chain-composite-iso`).

For two chains `c₁` and `c₂`, starting at objects `X₁` and `X₂`, and isomorphisms
`φ_n : c₁(n) ≅ c₂(n)` commuting with the steps, a cocone `d` under `c₂` is read under `c₁` with
the legs `d_n ∘ φ_n` (`ChainFrom.CoconeAt.ofChainIso`), and it is a colimit cocone under `c₁` when
`d` is one under `c₂` (`ChainFrom.CoconeAt.IsColimit.ofChainIso`). The proof is
`lem:colimit-of-nat-iso` (`IsColimit.of_natIso`, `Prerequisites/ColimitNatIso.lean`) for the
diagrams of the two chains over ℕ: the `φ_n` commute with the composites of the steps
(`chainUp_natural`, `lem:chain-map-composite`), so they form a natural isomorphism of the diagrams,
and a cocone under a chain is a colimit exactly when its cocone under the diagram is one
(`ChainFrom.CoconeAt.isColimit_iff_toCocone`, `lem:chain-diagram-colimit`).

Let `c` be a chain `X = c_0 → c_1 → c_2 → ⋯` with steps `x_n : c_n → c_{n+1}`, and let
`v : X₀ ≅ X` be an isomorphism. The chain `c.precompIso v` starts at `X₀`: its first step is
`x_0 ∘ v : X₀ → c_1`, and its later objects and steps are those of `c` (`ChainFrom.precompIso`).
A cocone `d` under `c` is read under it with first leg `d_0 ∘ v` (`ChainFrom.CoconeAt.precompIso`),
and a colimit cocone stays a colimit cocone (`ChainFrom.CoconeAt.IsColimit.precompIso`): it is the
cocone read along the isomorphisms `v` at `0` and the identities after it.

A composite of steps that are isomorphisms is an isomorphism (`chainUp_isIso`, and
`climbHom_isIso` along a climb). As in the blueprint, "`f` is an isomorphism" means that `f` is the
forward morphism of an isomorphism, and is written `∃ e : Iso _ _, e.hom = f`.

## Background

Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom C X` (`def:chain`) has objects
`c.obj n`, with `c.obj 0 = X` by definition, and steps `c.step n : c.obj n → c.obj (n + 1)`; that
a cocone `d : c.CoconeAt Z` with vertex `Z` (`def:chain-cocone`) is a family of legs
`d.leg n : c.obj n → Z` with `d.leg (n + 1) ∘ c.step n = d.leg n` (`leg_step`); and that `d` is a
colimit (`d.IsColimit`, `def:chain-colimit`) when every cocone `e` with vertex `W` is reached from
`d` by exactly one morphism `m : Z → W` with `m ∘ d.leg n = e.leg n` for every `n`. A climb from
`a` to `b` (`Climb a b`, `def:climb`) is a string of successor steps, of which there is exactly
one when `a ≤ b`; for a chain given by its objects `obj i` and steps
`step i : obj i → obj (i + 1)`, `climbHom obj step p` is the composite of the steps along a climb
`p`, and `chainUp obj step h`, for `h : a ≤ b`, is the composite `x_{a,b} : obj a → obj b` of the
steps from `a` to `b` (`def:chain-composite`). Recall from `Prerequisites/Directed.lean` that the
diagram `c.toDiagram` of a chain is the functor from the category of the directed set ℕ sending
`n` to `X_n` and `n → m` to `x_{n,m}` (`def:chain-diagram`), and that `d.toCocone` is the cocone
under it with the vertex and the legs of `d`. A natural isomorphism `θ : K ≅ K'` (`NatIso`,
`def:nat-iso`) is a family of isomorphisms `θ_j : K(j) ≅ K'(j)` commuting with the morphisms of
the diagrams, and `θ.symm` is the family of the inverses (`def:nat-iso-ops`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **A cocone read along isomorphisms of chains** (blueprint `def:chain-cocone-of-chain-iso`):
for chains `c₁` and `c₂` in `C`, starting at objects `X₁` and `X₂`, with steps `x¹_n` and `x²_n`,
isomorphisms `φ_n : c₁(n) ≅ c₂(n)` with `φ_{n+1} ∘ x¹_n = x²_n ∘ φ_n` for every `n`, and a cocone
`d` under `c₂` with vertex `Z`, the cocone under `c₁` with vertex `Z` and legs `d_n ∘ φ_n`. Its
cocone equations follow from those of `d` and the equations of the `φ_n`. -/
def ChainFrom.CoconeAt.ofChainIso {C : Category.{u}} {X₁ X₂ : C.Obj} {c₁ : ChainFrom C X₁}
    {c₂ : ChainFrom C X₂} (φ : (n : Nat) → Iso (C := C) (c₁.obj n) (c₂.obj n))
    (hφ : ∀ n : Nat, C.comp (φ (n + 1)).hom (c₁.step n) = C.comp (c₂.step n) (φ n).hom)
    {Z : C.Obj} (d : c₂.CoconeAt Z) : c₁.CoconeAt Z where
  leg n := C.comp (d.leg n) (φ n).hom
  leg_step n := by
    show C.comp (C.comp (d.leg (n + 1)) (φ (n + 1)).hom) (c₁.step n) = C.comp (d.leg n) (φ n).hom
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun t => C.comp (d.leg (n + 1)) t) (hφ n)) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    exact congrArg (fun t => C.comp t (φ n).hom) (d.leg_step n)

/-- **Colimits read along isomorphisms of chains** (blueprint `lem:chain-colimit-of-chain-iso`):
let `c₁` and `c₂` be chains in `C`, starting at objects `X₁` and `X₂`, with steps `x¹_n` and
`x²_n`, and let `φ_n : c₁(n) ≅ c₂(n)` be isomorphisms with `φ_{n+1} ∘ x¹_n = x²_n ∘ φ_n` for every
`n`. If `d` is a colimit cocone under `c₂` with vertex `Z`, then the cocone under `c₁` with vertex
`Z` and legs `d_n ∘ φ_n` is a colimit cocone. Proof: the `φ_n` commute with the composites of the
steps (`lem:chain-map-composite`), so they form a natural isomorphism `θ` from the diagram of `c₁`
to that of `c₂`; `lem:colimit-of-nat-iso`, for `θ⁻¹`, the cocone of `d` under the diagram of `c₂`
(a colimit by `lem:chain-diagram-colimit`) and the identity of `Z`, shows that the cocone of legs
`d_n ∘ φ_n` under the diagram of `c₁` is a colimit, since `d_n = (d_n ∘ φ_n) ∘ φ_n⁻¹`; and
`lem:chain-diagram-colimit` reads it back under `c₁`. -/
theorem ChainFrom.CoconeAt.IsColimit.ofChainIso {C : Category.{u}} {X₁ X₂ : C.Obj}
    {c₁ : ChainFrom C X₁} {c₂ : ChainFrom C X₂}
    (φ : (n : Nat) → Iso (C := C) (c₁.obj n) (c₂.obj n))
    (hφ : ∀ n : Nat, C.comp (φ (n + 1)).hom (c₁.step n) = C.comp (c₂.step n) (φ n).hom)
    {Z : C.Obj} {d : c₂.CoconeAt Z} (hd : d.IsColimit) : (d.ofChainIso φ hφ).IsColimit := by
  -- Step 1: the isomorphisms `φ_n` form a natural isomorphism of the diagrams of the chains.
  let θ : NatIso c₁.toDiagram c₂.toDiagram :=
    { app := φ
      naturality := fun f => chainUp_natural (f := fun n => (φ n).hom) hφ f.down }
  -- Step 2: the legs `d_n` are the legs `d_n ∘ φ_n` followed by `φ_n⁻¹`.
  have hleg : ∀ n : Nat, C.comp (Iso.refl (C := C) Z).hom (d.leg n)
      = C.comp (C.comp (d.leg n) (φ n).hom) (φ n).inv := by
    intro n
    refine Eq.trans (C.id_comp (d.leg n)) ?_
    refine Eq.trans (C.comp_id (d.leg n)).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp (d.leg n) t) (φ n).hom_inv.symm) ?_
    exact (C.assoc _ _ _).symm
  -- Step 3: `lem:colimit-of-nat-iso` under the diagrams, read back under `c₁`.
  have hc : HomotopyHypothesis.CategoryTheory.IsColimit d.toCocone :=
    (ChainFrom.CoconeAt.isColimit_iff_toCocone d).mp hd
  exact (ChainFrom.CoconeAt.isColimit_iff_toCocone (d.ofChainIso φ hφ)).mpr
    (HomotopyHypothesis.CategoryTheory.IsColimit.of_natIso θ.symm hc
      (d.ofChainIso φ hφ).toCocone (Iso.refl (C := C) Z) hleg)

/-- **A cocone under a chain is determined by its legs** (blueprint `lem:chain-cocone-ext`): if
`d` and `d'` are cocones with vertex `Z` under a chain `c` in `C` and `d_n = d'_n` for every `n`,
then `d = d'`. The cocone equations are proofs, and any two proofs of one equation are equal. -/
theorem ChainFrom.CoconeAt.ext' {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X} {Z : C.Obj}
    {d d' : c.CoconeAt Z} (h : ∀ n : Nat, d.leg n = d'.leg n) : d = d' := by
  cases d with
  | mk l s =>
    cases d' with
    | mk l' s' =>
      have hl : l = l' := funext h
      subst hl
      rfl

section PrecompIso

variable {C : Category.{u}} {X₀ X : C.Obj} (c : ChainFrom C X) (v : Iso (C := C) X₀ X)

/-- **Precomposing a chain with an isomorphism** (blueprint `def:chain-precomp-iso`): for a chain
`c` starting at `X`, with objects `c_n` and steps `x_n : c_n → c_{n+1}`, and an isomorphism
`v : X₀ ≅ X`, the chain starting at `X₀` with first step `x_0 ∘ v : X₀ → c_1`, followed by the
steps `x_{n+1}` of `c`. Its objects after the first are those of `c`. -/
def ChainFrom.precompIso : ChainFrom C X₀ where
  next := c.next
  step
    | 0 => C.comp (c.step 0) v.hom
    | n + 1 => c.step (n + 1)

/-- **A cocone read under the precomposed chain** (blueprint `def:chain-precomp-iso`): for a chain
`c` starting at `X`, an isomorphism `v : X₀ ≅ X` and a cocone `d` under `c` with vertex `Z`, the
cocone under `c.precompIso v` with vertex `Z`, first leg `d_0 ∘ v` and the legs `d_{n+1}` of `d`
after it. -/
def ChainFrom.CoconeAt.precompIso {Z : C.Obj} (d : c.CoconeAt Z) : (c.precompIso v).CoconeAt Z where
  leg
    | 0 => C.comp (d.leg 0) v.hom
    | n + 1 => d.leg (n + 1)
  leg_step
    | 0 => Eq.trans (C.assoc _ _ _).symm (congrArg (fun t => C.comp t v.hom) (d.leg_step 0))
    | n + 1 => d.leg_step (n + 1)

/-- **Precomposing a colimit with an isomorphism** (blueprint `lem:chain-precomp-iso-colimit`):
for a chain `c` starting at `X`, an isomorphism `v : X₀ ≅ X` and a colimit cocone `d` under `c`
with vertex `Z`, the cocone under `c.precompIso v` with first leg `d_0 ∘ v` and the legs `d_{n+1}`
after it is a colimit cocone. Proof: the isomorphisms `φ_0 = v` and `φ_{n+1} = id` from the objects
of `c.precompIso v` to those of `c` commute with the steps, and the cocone `d` read along them
(`lem:chain-colimit-of-chain-iso`) has the legs `d_0 ∘ v` and `d_{n+1} ∘ id = d_{n+1}`, so it is the
cocone of the statement (`lem:chain-cocone-ext`). -/
theorem ChainFrom.CoconeAt.IsColimit.precompIso {Z : C.Obj} {d : c.CoconeAt Z}
    (hd : d.IsColimit) : (d.precompIso c v).IsColimit := by
  -- Step 1: the isomorphisms `v` at `0` and the identities after it.
  let φ : (n : Nat) → Iso (C := C) ((c.precompIso v).obj n) (c.obj n) := fun n =>
    match n with
    | 0 => v
    | k + 1 => Iso.refl (C := C) (c.next k)
  have hφ : ∀ n : Nat,
      C.comp (φ (n + 1)).hom ((c.precompIso v).step n) = C.comp (c.step n) (φ n).hom := by
    intro n
    cases n with
    | zero => exact C.id_comp _
    | succ k => exact Eq.trans (C.id_comp _) (C.comp_id _).symm
  -- Step 2: `d` read along them is the cocone of the statement.
  have heq : d.ofChainIso φ hφ = d.precompIso c v := by
    refine ChainFrom.CoconeAt.ext' (fun n => ?_)
    cases n with
    | zero => rfl
    | succ k => exact C.comp_id _
  exact Eq.subst (motive := fun t => ChainFrom.CoconeAt.IsColimit t) heq (hd.ofChainIso φ hφ)

end PrecompIso

/-- **Composites of isomorphisms along a climb** (blueprint `lem:chain-composite-iso`, part 1):
for morphisms `x_i : X_i → X_{i+1}` of `C` (`obj`, `step`) and a climb `p` from `a` to `b`, if
every `x_i` with `a ≤ i < b` is an isomorphism, then so is the composite of the steps along `p`.
Proof: by induction on `p`; along the empty climb the composite is the identity, and along `p`
extended to `m + 1` it is `x_m` after the composite along `p`. -/
theorem climbHom_isIso {C : Category.{u}} (obj : Nat → C.Obj)
    (step : (i : Nat) → C.Hom (obj i) (obj (i + 1))) {a : Nat} :
    ∀ {b : Nat} (p : Climb a b),
      (∀ i : Nat, a ≤ i → i < b → ∃ e : Iso (C := C) (obj i) (obj (i + 1)), e.hom = step i) →
        ∃ e : Iso (C := C) (obj a) (obj b), e.hom = climbHom obj step p
  | _, Climb.refl, _ => ⟨Iso.refl _, rfl⟩
  | _, Climb.step (m := m) p, h => by
    obtain ⟨e₁, he₁⟩ := climbHom_isIso obj step p
      (fun i ha hi => h i ha (Nat.lt_succ_of_lt hi))
    obtain ⟨e₂, he₂⟩ := h m (Climb.le p) (Nat.lt_succ_self m)
    refine ⟨e₁.trans e₂, ?_⟩
    show C.comp e₂.hom e₁.hom = C.comp (step m) (climbHom obj step p)
    rw [he₁, he₂]

/-- **Composites of isomorphisms** (blueprint `lem:chain-composite-iso`, part 2): for morphisms
`x_i : X_i → X_{i+1}` of `C` (`obj`, `step`) and `a ≤ b`, if every `x_i` with `a ≤ i < b` is an
isomorphism, then so is the composite `x_{a,b} : X_a → X_b` of the steps from `a` to `b`. Proof:
`climbHom_isIso` along a climb from `a` to `b`, along which the composite is `x_{a,b}`
(`lem:chain-composite-climb`). -/
theorem chainUp_isIso {C : Category.{u}} (obj : Nat → C.Obj)
    (step : (i : Nat) → C.Hom (obj i) (obj (i + 1))) {a b : Nat} (h : a ≤ b)
    (hs : ∀ i : Nat, a ≤ i → i < b → ∃ e : Iso (C := C) (obj i) (obj (i + 1)), e.hom = step i) :
    ∃ e : Iso (C := C) (obj a) (obj b), e.hom = chainUp obj step h := by
  refine Nonempty.elim (Climb.nonempty h) (fun p => ?_)
  rw [chainUp_eq obj step p]
  exact climbHom_isIso obj step p hs

end HomotopyHypothesis.CategoryTheory
