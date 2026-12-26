import HomotopyHypothesis.Prerequisites.Chain

/-!
# Colimits of chains given by their stages and steps

This file formalizes the section "Colimits of chains given by their stages and steps"
(`sec:chain-steps`) of the Prerequisites chapter, except its last part, which is in
`Prerequisites/ChainOfSteps.lean`: colimit cocones of a chain given by its stages and steps
(blueprint `def:chain-colimit-unbundled`, `IsChainColimit`), factorization through them
(`lem:chain-colimit-unbundled-desc`), uniqueness of morphisms out of their vertex
(`lem:chain-colimit-unbundled-hom-ext`), a colimit cocone from these two properties
(`lem:chain-colimit-of-desc`), comparison with colimits of chains (`lem:chain-colimit-unbundled`),
the commutation of a morphism of chains with the composites of the steps (`chainUp_natural`,
`lem:chain-map-composite`), chains whose steps have sections from some stage on and whose leg there
is an isomorphism (`IsChainColimit.of_eventually_iso`, `lem:chain-colimit-eventually-iso`), the legs
from stage `1` on (`IsChainColimit.tail`, `lem:chain-colimit-tail`), and chains of identities
(`lem:chain-colimit-constant`). The constant chain in the form of `def:chain`
(`def:const-chain`, `lem:const-chain-colimit`) is in `Prerequisites/ChainOfSteps.lean`. The push
of a colimit cocone along an isomorphism
(`lem:chain-colimit-unbundled-push`, `IsChainColimit.push`) is read from that of colimits of
diagrams, in `Prerequisites/ChainColimitUnique.lean`; the compatibility of the legs with the
composites of the steps (`lem:chain-steps-cocone-composite`, `leg_comp_chainUp`) is in
`Prerequisites/Chain.lean`.

A chain is given here by two functions: its stages `X_i` (`obj`) and its steps
`x_i : X_i → X_{i+1}` (`step`). Legs `λ_i : X_i → B` form a colimit cocone
(`IsChainColimit obj step λ`) when they satisfy the cocone equations `λ_{i+1} ∘ x_i = λ_i` and
every family of morphisms `e_i : X_i → W` satisfying the same equations factors through them by
exactly one morphism `B → W`. The cocone equations are part of the notion, so a hypothesis "is a
colimit cocone" carries them.

This second form of colimits of chains, beside `ChainFrom.CoconeAt.IsColimit`
(`Prerequisites/Chain.lean`), serves chains whose stages are defined by recursion or by a formula
in the index, such as the restrictions of the stages of a chain of models, or the stages of a
composite of relative cell complexes (`rem:chain-colimit-unbundled`). The objects of a chain
`ChainFrom C X` are given by cases on the index (`chainObj`), so such a chain is a `ChainFrom` only
after a case distinction on the index. The composites of the steps (`chainUp`) already take the
stages and the steps as two functions (`rem:chain-unbundled`). For a `ChainFrom` the two notions
of colimit agree (`isChainColimit_iff`). In the category of models of a globular extension,
`IsChainColimit` is the notion of colimit of a chain of models, so no separate notion for models
is needed.

In the form of stages and steps, a chain of endomorphisms of `X` all equal to the identity has the
identities of `X` as a colimit cocone (`isChainColimit_const`), the case `N = 0` of
`IsChainColimit.of_eventually_iso`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Colimit cocone of a chain given by its stages and steps** (blueprint
`def:chain-colimit-unbundled`): the legs `λ_i : X_i → B` of the chain with stages `X_i` (`obj`)
and steps `x_i : X_i → X_{i+1}` (`step`) satisfy the cocone equations `λ_{i+1} ∘ x_i = λ_i`
(`leg_step`), and for every object `W` and morphisms `e_i : X_i → W` with `e_{i+1} ∘ x_i = e_i`
there is exactly one morphism `m : B → W` with `m ∘ λ_i = e_i` for every `i` (`universal`). -/
structure IsChainColimit {C : Category.{u}} (obj : Nat → C.Obj)
    (step : (i : Nat) → C.Hom (obj i) (obj (i + 1))) {B : C.Obj}
    (ℓ : (i : Nat) → C.Hom (obj i) B) : Prop where
  leg_step : ∀ i : Nat, C.comp (ℓ (i + 1)) (step i) = ℓ i
  universal : ∀ (W : C.Obj) (e : (i : Nat) → C.Hom (obj i) W),
    (∀ i : Nat, C.comp (e (i + 1)) (step i) = e i) →
      ∃ m : C.Hom B W, (∀ i : Nat, C.comp m (ℓ i) = e i) ∧
        ∀ m' : C.Hom B W, (∀ i : Nat, C.comp m' (ℓ i) = e i) → m' = m

section Universal

variable {C : Category.{u}} {obj : Nat → C.Obj} {step : (i : Nat) → C.Hom (obj i) (obj (i + 1))}
  {B : C.Obj} {ℓ : (i : Nat) → C.Hom (obj i) B}

/-- **Factoring through a colimit cocone** (blueprint `lem:chain-colimit-unbundled-desc`): if the
legs `λ_i` are a colimit cocone of the chain `x_i : X_i → X_{i+1}` and `e_i : X_i → W` satisfy
`e_{i+1} ∘ x_i = e_i`, then there is `m : B → W` with `m ∘ λ_i = e_i` for every `i`. It is the
existence half of `universal`. -/
theorem IsChainColimit.desc (h : IsChainColimit obj step ℓ) (W : C.Obj)
    (e : (i : Nat) → C.Hom (obj i) W) (he : ∀ i : Nat, C.comp (e (i + 1)) (step i) = e i) :
    ∃ m : C.Hom B W, ∀ i : Nat, C.comp m (ℓ i) = e i :=
  Exists.elim (h.universal W e he) (fun m hm => ⟨m, hm.left⟩)

/-- **Morphisms out of a colimit cocone are determined by the legs** (blueprint
`lem:chain-colimit-unbundled-hom-ext`): if the legs `λ_i` are a colimit cocone and
`m, m' : B → W` satisfy `m ∘ λ_i = m' ∘ λ_i` for every `i`, then `m = m'`. Proof: both are the
mediating morphism of the cocone with legs `m' ∘ λ_i`, whose equations follow from those of
`λ`. -/
theorem IsChainColimit.hom_ext (h : IsChainColimit obj step ℓ) (W : C.Obj) (m m' : C.Hom B W)
    (hmm : ∀ i : Nat, C.comp m (ℓ i) = C.comp m' (ℓ i)) : m = m' := by
  refine Exists.elim (h.universal W (fun i => C.comp m' (ℓ i)) (fun i => ?_))
    (fun u hu => Eq.trans (hu.right m hmm) (hu.right m' (fun _ => rfl)).symm)
  refine Eq.trans (C.assoc _ _ _) ?_
  exact congrArg (fun t => C.comp m' t) (h.leg_step i)

/-- **A colimit cocone from its three properties** (blueprint `lem:chain-colimit-of-desc`): legs
`λ_i : X_i → B` satisfying the cocone equations, through which every cocone factors, and out of
whose vertex morphisms are determined by their composites with the legs, are a colimit
cocone. -/
theorem IsChainColimit.of_desc (hleg : ∀ i : Nat, C.comp (ℓ (i + 1)) (step i) = ℓ i)
    (hdesc : ∀ (W : C.Obj) (e : (i : Nat) → C.Hom (obj i) W),
      (∀ i : Nat, C.comp (e (i + 1)) (step i) = e i) →
        ∃ m : C.Hom B W, ∀ i : Nat, C.comp m (ℓ i) = e i)
    (hext : ∀ (W : C.Obj) (m m' : C.Hom B W),
      (∀ i : Nat, C.comp m (ℓ i) = C.comp m' (ℓ i)) → m = m') :
    IsChainColimit obj step ℓ :=
  ⟨hleg, fun W e he => Exists.elim (hdesc W e he) (fun m hm =>
    ⟨m, hm, fun m' hm' => hext W m' m (fun i => Eq.trans (hm' i) (hm i).symm)⟩)⟩

end Universal

/-- **Morphisms of chains commute with the composites of the steps** (blueprint
`lem:chain-map-composite`): for chains `(X_i, x_i)` and `(Y_i, y_i)` in a category `C` and
morphisms `f_i : X_i → Y_i` with `f_{i+1} ∘ x_i = y_i ∘ f_i`, `f_M ∘ x_{m,M} = y_{m,M} ∘ f_m` for
`m ≤ M`. Proof: by induction on the climb from `m` to `M`, with one equation
`f_{i+1} ∘ x_i = y_i ∘ f_i` per step. -/
theorem chainUp_natural {C : Category.{u}} {X Y : Nat → C.Obj}
    {x : (i : Nat) → C.Hom (X i) (X (i + 1))} {y : (i : Nat) → C.Hom (Y i) (Y (i + 1))}
    {f : (i : Nat) → C.Hom (X i) (Y i)}
    (hf : ∀ i : Nat, C.comp (f (i + 1)) (x i) = C.comp (y i) (f i)) {m M : Nat} (h : m ≤ M) :
    C.comp (f M) (chainUp X x h) = C.comp (chainUp Y y h) (f m) := by
  have hclimb : ∀ {k : Nat} (p : Climb m k),
      C.comp (f k) (climbHom X x p) = C.comp (climbHom Y y p) (f m) := by
    intro k p
    induction p with
    | refl => exact Eq.trans (C.comp_id (f m)) (C.id_comp (f m)).symm
    | step p ih =>
      -- `f_{k+1} ∘ x_k ∘ x_{m,k} = y_k ∘ f_k ∘ x_{m,k} = y_k ∘ y_{m,k} ∘ f_m`.
      refine Eq.trans (C.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (fun t => C.comp t _) (hf _)) ?_
      refine Eq.trans (C.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun t => C.comp _ t) ih) ?_
      exact (C.assoc _ _ _).symm
  refine Nonempty.elim (Climb.nonempty h) (fun p => ?_)
  rw [chainUp_eq X x p, chainUp_eq Y y p]
  exact hclimb p

/-- **Colimits of a chain in the two forms agree** (blueprint `lem:chain-colimit-unbundled`): for
a chain `c` starting at `X`, a cocone `d` under it is a colimit exactly when its legs are a
colimit cocone of the stages and steps of `c`. The two universal properties quantify over the same
cocones, since a cocone under `c` is a family of legs with the cocone equations. -/
theorem isChainColimit_iff {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X} {Y : C.Obj}
    (d : c.CoconeAt Y) : d.IsColimit ↔ IsChainColimit c.obj c.step d.leg :=
  Iff.intro (fun hd => ⟨d.leg_step, fun W e he => hd W ⟨e, he⟩⟩)
    (fun h W e => h.universal W e.leg e.leg_step)

section EventuallyIso

variable {C : Category.{u}} {obj : Nat → C.Obj} {step : (i : Nat) → C.Hom (obj i) (obj (i + 1))}
  {B : C.Obj} {ℓ : (i : Nat) → C.Hom (obj i) B}

/-- **A chain whose steps have sections from some stage on** (blueprint
`lem:chain-colimit-eventually-iso`): let `(X_i, x_i)` be a chain given by its stages and steps,
`N ≥ 0`, and `λ_i : X_i → B` morphisms with `λ_{i+1} ∘ x_i = λ_i` (`hleg`), such that `λ_N` is an
isomorphism, with inverse `ρ` (`hρ₁`, `hρ₂`), and every step `x_i` with `i ≥ N` has a section, a
morphism `y_i` with `x_i ∘ y_i = id` (`hsec`). Then the `λ_i` are a colimit cocone. Proof: the
mediating morphism of a cocone `e` is `e_N ∘ ρ`; the equation `e_N ∘ ρ ∘ λ_k = e_k` holds at
`k = N`, passes from `k + 1` to `k` by the cocone equations, and from `k` to `k + 1` for `k ≥ N`
through the section `y_k`; uniqueness at `N`. -/
theorem IsChainColimit.of_eventually_iso (N : Nat)
    (hleg : ∀ i : Nat, C.comp (ℓ (i + 1)) (step i) = ℓ i) (ρ : C.Hom B (obj N))
    (hρ₁ : C.comp ρ (ℓ N) = C.id (obj N)) (hρ₂ : C.comp (ℓ N) ρ = C.id B)
    (hsec : ∀ i : Nat, N ≤ i →
      ∃ y : C.Hom (obj (i + 1)) (obj i), C.comp (step i) y = C.id (obj (i + 1))) :
    IsChainColimit obj step ℓ := by
  refine ⟨hleg, fun W e he => ⟨C.comp (e N) ρ, fun k => ?_, fun m' hm' => ?_⟩⟩
  · -- The equation at `N`.
    have hN : C.comp (C.comp (e N) ρ) (ℓ N) = e N :=
      Eq.trans (C.assoc _ _ _) (Eq.trans (congrArg (C.comp (e N)) hρ₁) (C.comp_id (e N)))
    -- From `k + 1` down to `k`.
    have hdown : ∀ k : Nat, C.comp (C.comp (e N) ρ) (ℓ (k + 1)) = e (k + 1) →
        C.comp (C.comp (e N) ρ) (ℓ k) = e k := fun k hk =>
      Eq.trans (congrArg (C.comp (C.comp (e N) ρ)) (hleg k).symm)
        (Eq.trans (C.assoc _ _ _).symm (Eq.trans (congrArg (fun t => C.comp t (step k)) hk) (he k)))
    -- From `k` up to `k + 1`, for `k ≥ N`, through a section of `x_k`.
    have hup : ∀ k : Nat, N ≤ k → C.comp (C.comp (e N) ρ) (ℓ k) = e k →
        C.comp (C.comp (e N) ρ) (ℓ (k + 1)) = e (k + 1) := by
      intro k hk hP
      refine Exists.elim (hsec k hk) (fun y hy => ?_)
      have hx : ∀ f : C.Hom (obj (k + 1)) W, f = C.comp (C.comp f (step k)) y := fun f =>
        Eq.trans (C.comp_id f).symm (Eq.trans (congrArg (C.comp f) hy.symm) (C.assoc _ _ _).symm)
      refine Eq.trans (hx _) (Eq.trans ?_ (hx (e (k + 1))).symm)
      refine congrArg (fun t => C.comp t y) ?_
      exact Eq.trans (C.assoc _ _ _) (Eq.trans (congrArg (C.comp (C.comp (e N) ρ)) (hleg k))
        (Eq.trans hP (he k).symm))
    cases Nat.le_total k N with
    | inl hk =>
      have hd : ∀ j k' : Nat, k' + j = N → C.comp (C.comp (e N) ρ) (ℓ k') = e k' := by
        intro j
        induction j with
        | zero => exact fun k' hk' => Eq.subst (motive := fun n =>
            C.comp (C.comp (e N) ρ) (ℓ n) = e n) hk'.symm hN
        | succ j ih => exact fun k' hk' => hdown k' (ih (k' + 1) (Eq.trans (Nat.succ_add k' j) hk'))
      exact Exists.elim (Nat.le.dest hk) (fun j hj => hd j k hj)
    | inr hk =>
      have hu : ∀ j : Nat, C.comp (C.comp (e N) ρ) (ℓ (N + j)) = e (N + j) := by
        intro j
        induction j with
        | zero => exact hN
        | succ j ih => exact hup (N + j) (Nat.le_add_right N j) ih
      exact Exists.elim (Nat.le.dest hk) (fun j hj => Eq.subst (motive := fun n =>
        C.comp (C.comp (e N) ρ) (ℓ n) = e n) hj (hu j))
  · -- Uniqueness: `m' = m' ∘ λ_N ∘ ρ = e_N ∘ ρ`.
    exact Eq.trans (C.comp_id m').symm (Eq.trans (congrArg (C.comp m') hρ₂.symm)
      (Eq.trans (C.assoc _ _ _).symm (congrArg (fun t => C.comp t ρ) (hm' N))))

/-- **The legs from stage `1` on** (blueprint `lem:chain-colimit-tail`): if the legs `λ_i` are a
colimit cocone of the chain with stages `X_i` and steps `x_i`, then the legs `λ_{i+1}` are a
colimit cocone of the chain with stages `X_{i+1}` and steps `x_{i+1}`. Proof: a cocone `e` under
the second chain extends to the first by `e_0 ∘ x_0` at `X_0`; its mediating morphism serves, and a
morphism `m'` with `m' ∘ λ_{i+1} = e_i` for every `i` satisfies `m' ∘ λ_0 = e_0 ∘ x_0` as well. -/
theorem IsChainColimit.tail (h : IsChainColimit obj step ℓ) :
    IsChainColimit (fun i => obj (i + 1)) (fun i => step (i + 1)) (fun i => ℓ (i + 1)) := by
  refine ⟨fun i => h.leg_step (i + 1), fun W e he => ?_⟩
  -- The extended cocone: `e_0 ∘ x_0` at `X_0`, and `e_{i}` at `X_{i+1}`.
  let e' : (i : Nat) → C.Hom (obj i) W := fun i => match i with
    | 0 => C.comp (e 0) (step 0)
    | k + 1 => e k
  have he' : ∀ i : Nat, C.comp (e' (i + 1)) (step i) = e' i := fun i => match i with
    | 0 => rfl
    | k + 1 => he k
  refine Exists.elim (h.universal W e' he') (fun m hm => ⟨m, fun i => hm.1 (i + 1),
    fun m' hm' => hm.2 m' (fun i => ?_)⟩)
  cases i with
  | zero =>
    exact Eq.trans (congrArg (C.comp m') (h.leg_step 0).symm)
      (Eq.trans (C.assoc _ _ _).symm (congrArg (fun t => C.comp t (step 0)) (hm' 0)))
  | succ k => exact hm' k

end EventuallyIso

/-- **A chain of identities has its object as colimit** (blueprint `lem:chain-colimit-constant`):
if the endomorphisms `s_i : X → X` satisfy `s_i = id_X` for every `i`, then the legs `id_X` are a
colimit cocone of the chain `X → X → ⋯` with steps `s_i`. It is `lem:chain-colimit-eventually-iso`
with `N = 0`: the leg `id_X` is its own inverse, and `id_X` is a section of every step. The
hypothesis on the steps cannot be dropped: the cocone equations of the identities say
`s_i = id_X`. -/
theorem isChainColimit_const {C : Category.{u}} (X : C.Obj) (s : (i : Nat) → C.Hom X X)
    (hs : ∀ i : Nat, s i = C.id X) : IsChainColimit (fun _ => X) s (fun _ => C.id X) :=
  IsChainColimit.of_eventually_iso 0
    (fun i => Eq.trans (congrArg (fun t => C.comp (C.id X) t) (hs i)) (C.id_comp _)) (C.id X)
    (C.id_comp _) (C.id_comp _)
    (fun i _ => ⟨C.id X, Eq.trans (C.comp_id (s i)) (hs i)⟩)

end HomotopyHypothesis.CategoryTheory
