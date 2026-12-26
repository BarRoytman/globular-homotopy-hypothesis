import HomotopyHypothesis.Prerequisites.Category
import HomotopyHypothesis.Prerequisites.Chain
import HomotopyHypothesis.Prerequisites.ChainSteps
import HomotopyHypothesis.Prerequisites.Colimit

/-!
# Directed sets

This file formalizes the section "Directed sets" (`sec:directed-sets`) of the Prerequisites
chapter: directed sets, their categories, the directed set ℕ and the chosen element (blueprint
`def:directed-order`), properties that hold from some element on (`lem:directed-eventually`),
agreement at a later stage (`def:directed-agree`, `lem:directed-agree`,
`def:directed-agree-equiv`), and chains as diagrams over ℕ (`def:chain-steps-diagram`,
`def:chain-diagram`, `lem:chain-steps-diagram-colimit`, `lem:chain-diagram-colimit`). The lemma
`lem:directed-finite-bound` of the same section is in `Prerequisites/DirectedBound.lean`, and the
three lemmas that read the uniqueness of colimits and their push along an isomorphism for chains
(`lem:chain-colimit-unique`, `lem:chain-colimit-push`, `lem:chain-colimit-unbundled-push`) are in
`Prerequisites/ChainColimitUnique.lean`.

A directed set is a nonempty set `I` with a reflexive, transitive relation `≤` in which any two
elements have an upper bound (`DirectedOrder I`); the relation need not be antisymmetric. Its
category (`DirectedOrder.cat`) has the elements of `I` as objects and exactly one morphism `i → j`
when `i ≤ j`, none otherwise; a diagram over `I` in a category `C` is a functor from this category
to `C`. The natural numbers with their order form the directed set `DirectedOrder.nat`.

The results:
* finitely many properties of the elements of a directed set, each of which holds from some
  element on, hold together from some element on (`DirectedOrder.eventually_forall_fin`);
* for sets `X_i` (`i ∈ I`) and maps `p_{ij} : X_i → X_j` (`i ≤ j`) with `p_{jk} ∘ p_{ij} = p_{ik}`,
  agreement at a later stage of pairs `(i, x)` with `x ∈ X_i` (`DirectedOrder.AgreeLater`) is
  symmetric and transitive (`DirectedOrder.agreeLater_symm`, `DirectedOrder.agreeLater_trans`),
  hence an equivalence relation (`DirectedOrder.agreeSetoid`);
* a chain given by its stages `X_n` and steps `x_n` is a diagram over ℕ, sending `n ≤ m` to the
  composite of the steps from `n` to `m` (`chainDiagram`), and so is a chain starting at an object
  (`ChainFrom.toDiagram`). Morphisms `λ_n` compatible with the steps are a colimit cocone of the
  chain exactly when they are the legs of a colimit cocone of its diagram
  (`isChainColimit_iff_isColimit_chainDiagram`); for a chain starting at an object, cocones under
  the chain and under its diagram correspond, with the same vertex and the same legs
  (`ChainFrom.CoconeAt.toCocone`, `ChainFrom.CoconeAt.ofCocone`), and a cocone is a colimit of the
  chain exactly when it is a colimit of the diagram (`ChainFrom.CoconeAt.isColimit_iff_toCocone`).

These serve the colimits over a directed set of diagrams of presheaves
(`Prerequisites/PresheafDirected.lean`), of models (`Models/DirectedColimit.lean`) and of globular
extensions (`sec:ext-colimits`). The facts about colimits of chains, in an arbitrary category and
for presheaves and models, are read from those of colimits of diagrams through the last two lemmas
(`rem:directed-overlaps`).

## Background

Recall from `Prerequisites/Chain.lean` that a chain `c : ChainFrom C X` in a category `C`
(`def:chain`) has objects `X_n = c.obj n` with `X_0 = X` and steps `x_n = c.step n : X_n → X_{n+1}`;
that a cocone `d : c.CoconeAt Z` with vertex `Z` (`def:chain-cocone`) has legs `d_n : X_n → Z` with
`d_{n+1} ∘ x_n = d_n`, and is a colimit (`d.IsColimit`, `def:chain-colimit`) when for every cocone
`e` with vertex `W` there is exactly one `m : Z → W` with `m ∘ d_n = e_n` for every `n`; and that
`chainUp c.obj c.step h`, for `h : n ≤ m`, is the composite `x_{n,m} : X_n → X_m` of the steps from
`n` to `m` (`def:chain-composite`), with `x_{n,n} = id`, `x_{n,n+1} = x_n` and
`x_{m,k} ∘ x_{n,m} = x_{n,k}` (`chainUp_refl`, `chainUp_succ`, `chainUp_trans`,
`lem:chain-composite`), and `d_m ∘ x_{n,m} = d_n` for every cocone `d`
(`ChainFrom.CoconeAt.leg_chainUp`, `lem:chain-cocone-composite`). Recall from
`Prerequisites/Colimit.lean` that a cocone `γ : Cocone F` under a functor `F : J → C`
(`def:cocone`) has a vertex `γ.pt` and legs `γ_j : F(j) → γ.pt` with `γ_k ∘ F(f) = γ_j` for
`f : j → k`, and is a colimit (`IsColimit γ`, `def:colimit`) when for every cocone `δ` there is
exactly one morphism `m : γ.pt → δ.pt` with `m ∘ γ_j = δ_j` for every `j`. Recall from
`Prerequisites/ChainSteps.lean` that `IsChainColimit obj step ℓ` (`def:chain-colimit-unbundled`)
says that the morphisms `λ_n` satisfy `λ_{n+1} ∘ x_n = λ_n` and that every family `e_n` with
`e_{n+1} ∘ x_n = e_n` is `m ∘ λ_n` for exactly one `m`; and from `Prerequisites/Chain.lean` that
morphisms `λ_n` with `λ_{n+1} ∘ x_n = λ_n` satisfy `λ_m ∘ x_{n,m} = λ_n` (`leg_comp_chainUp`,
`lem:chain-steps-cocone-composite`). For a proposition
`P`, `PLift P` is the set with one element when `P` holds and none otherwise.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Directed set** (blueprint `def:directed-order`, part 1): a set `I` with a relation `≤`
(`le`) that is reflexive (`le_refl`) and transitive (`le_trans`), in which any two elements `i`,
`j` have an upper bound, an element `k` with `i ≤ k` and `j ≤ k` (`upper`), and which is nonempty
(`nonempty`). The relation need not be antisymmetric. Nonemptiness is part of the definition
because the colimits of `sec:ext-colimits` need an element of `I`: their globes are taken through
the leg at the chosen element (`DirectedOrder.base`). -/
structure DirectedOrder (I : Type) where
  le : I → I → Prop
  le_refl : ∀ i : I, le i i
  le_trans : ∀ {i j k : I}, le i j → le j k → le i k
  upper : ∀ i j : I, ∃ k : I, le i k ∧ le j k
  nonempty : Nonempty I

namespace DirectedOrder

variable {I : Type} (O : DirectedOrder I)

/-- **The category of a directed set** (blueprint `def:directed-order`, part 2): for a directed set
`I`, the small category whose objects are the elements of `I`, with exactly one morphism `i → j`
when `i ≤ j` and none otherwise; the identity of `i` is `i ≤ i`, and the composite of `i → j` and
`j → k` is `i ≤ k`. The category laws hold because any two morphisms `i → j` are equal. The
hom-set of `i` and `j` is `PLift (i ≤ j)`: hom-sets of a category are sets, and `PLift` turns the
proposition `i ≤ j` into a set with one element when it holds and none otherwise. A diagram over
`I` in a category `C` is a functor from this category to `C`. -/
abbrev cat : SmallCategory where
  Obj := I
  Hom i j := PLift (O.le i j)
  id i := ⟨O.le_refl i⟩
  comp g f := ⟨O.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **The directed set ℕ** (blueprint `def:directed-order`, part 3): ℕ with its order `≤`, in which
`i + j` is an upper bound of `i` and `j`; ℕ is nonempty, as `0` is an element. -/
def nat : DirectedOrder Nat where
  le a b := a ≤ b
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  upper i j := ⟨i + j, Nat.le_add_right i j, Nat.le_add_left j i⟩
  nonempty := ⟨0⟩

/-- The relation of the directed set ℕ is the order of the natural numbers: `n ≤ m` holds in
`DirectedOrder.nat` exactly when `n ≤ m`, by definition (`def:directed-order`; no blueprint node of
its own). -/
theorem nat_le (n m : Nat) : DirectedOrder.nat.le n m ↔ n ≤ m := Iff.rfl

/-- **The chosen element** of a directed set (blueprint `def:directed-order`, part 4): an element
of `I`, chosen once from the nonemptiness of `I`. The colimit of a diagram of globular extensions
over `I` takes its globes through the leg at this element (`lem:ext-colim-leg-globes`,
`def:ext-colim-extension`). -/
noncomputable def base : I := Classical.choice O.nonempty

/-- **Eventually in a directed set** (blueprint `lem:directed-eventually`): let `I` be a directed
set, `n` a natural number and `P_0, …, P_{n-1}` properties of the elements of `I`, indexed by the
numbers `v < n` (`Fin n`), and suppose that for every `v < n` there is `k_v ∈ I` such that
`P_v(M)` holds for every `M ≥ k_v`. Then there is `k ∈ I` such that `P_v(M)` holds for every
`v < n` and every `M ≥ k`. Proof: by induction on `n`. For `n = 0` any element of `I` will do,
and there is one since a directed set is nonempty. For `n + 1`, take an upper bound of `k_n` and
of the element that the induction hypothesis gives for `P_0, …, P_{n-1}`, and use
transitivity. -/
theorem eventually_forall_fin (n : Nat) (P : Fin n → I → Prop)
    (hP : ∀ v : Fin n, ∃ k : I, ∀ M : I, O.le k M → P v M) :
    ∃ k : I, ∀ M : I, O.le k M → ∀ v : Fin n, P v M := by
  revert P hP
  induction n with
  | zero =>
    intro _ _
    refine Nonempty.elim O.nonempty (fun i => ⟨i, fun _ _ v => ?_⟩)
    exact absurd v.isLt (Nat.not_lt_zero v.val)
  | succ n ih =>
    intro P hP
    have hfirst : ∃ k : I, ∀ M : I, O.le k M → ∀ v : Fin n, P v.castSucc M :=
      ih (fun v => P v.castSucc) (fun v => hP v.castSucc)
    obtain ⟨k', hk'⟩ := hfirst
    obtain ⟨kₙ, hkₙ⟩ := hP (Fin.last n)
    obtain ⟨k, h₁, h₂⟩ := O.upper k' kₙ
    refine ⟨k, fun M hM v => ?_⟩
    cases Nat.lt_or_ge v.val n with
    | inl hlt =>
      have hv : (⟨v.val, hlt⟩ : Fin n).castSucc = v := Fin.eq_of_val_eq rfl
      have h : P (⟨v.val, hlt⟩ : Fin n).castSucc M := hk' M (O.le_trans h₁ hM) ⟨v.val, hlt⟩
      rw [hv] at h
      exact h
    | inr hge =>
      have hv : Fin.last n = v :=
        Fin.eq_of_val_eq (Nat.le_antisymm hge (Nat.le_of_lt_succ v.isLt))
      rw [← hv]
      exact hkₙ M (O.le_trans h₂ hM)

/-! ### Agreement at a later stage -/

section Agree

variable {X : I → Type} (p : ∀ {i j : I}, O.le i j → X i → X j)

/-- **Agreement at a later stage** (blueprint `def:directed-agree`): for a directed set `I`, sets
`X_i` (`i ∈ I`) and maps `p_{ij} : X_i → X_j` for `i ≤ j`, two pairs `(i, x)` and `(j, y)` with
`x ∈ X_i` and `y ∈ X_j` agree at a later stage if there is `k ∈ I` with `i ≤ k`, `j ≤ k` and
`p_{ik}(x) = p_{jk}(y)`. The definition asks nothing of the maps; their composition law enters
only for transitivity (`DirectedOrder.agreeLater_trans`). In a colimit of presheaves over a
directed set, two elements of the vertex are equal exactly when they come from pairs that agree at
a later stage (`IsColimit.presheaf_leg_eq_iff`, `lem:presheaf-directed-colimit`); for chains this
is read through the diagram of the chain (`rem:directed-overlaps`). -/
def AgreeLater (u w : Σ i : I, X i) : Prop :=
  ∃ (k : I) (h₁ : O.le u.1 k) (h₂ : O.le w.1 k), p h₁ u.2 = p h₂ w.2

/-- The definition of agreement at a later stage, unfolded: two pairs `(i, x)`, `(j, y)` agree at
a later stage exactly when there is `k ∈ I` with `i ≤ k`, `j ≤ k` and `p_{ik}(x) = p_{jk}(y)`
(`def:directed-agree`; no blueprint node of its own). -/
theorem agreeLater_def (u w : Σ i : I, X i) :
    O.AgreeLater p u w ↔ ∃ (k : I) (h₁ : O.le u.1 k) (h₂ : O.le w.1 k), p h₁ u.2 = p h₂ w.2 :=
  Iff.rfl

/-- **Agreement at a later stage is symmetric** (blueprint `lem:directed-agree`): if `(i, x)` and
`(j, y)` agree at a later stage then so do `(j, y)` and `(i, x)`, at the same stage, with the
equation reversed. -/
theorem agreeLater_symm {u w : Σ i : I, X i} (h : O.AgreeLater p u w) : O.AgreeLater p w u := by
  obtain ⟨k, h₁, h₂, e⟩ := h
  exact ⟨k, h₂, h₁, e.symm⟩

/-- **Agreement at a later stage is transitive** (blueprint `lem:directed-agree`): for maps
`p_{ij} : X_i → X_j` with `p_{jk} ∘ p_{ij} = p_{ik}` whenever `i ≤ j ≤ k`, if `(i, x)` and
`(j, y)` agree at a later stage, and so do `(j, y)` and `(l, z)`, then so do `(i, x)` and `(l, z)`.
Proof: take an upper bound `k` of the two stages `k₁`, `k₂` of agreement and push both equations
to `k` with the composition law. The identity law `p_{ii} = id` is not needed, and not
assumed. -/
theorem agreeLater_trans
    (ptrans : ∀ {i j k : I} (h₁ : O.le i j) (h₂ : O.le j k) (x : X i),
      p h₂ (p h₁ x) = p (O.le_trans h₁ h₂) x)
    {u w v : Σ i : I, X i} (h₁ : O.AgreeLater p u w) (h₂ : O.AgreeLater p w v) :
    O.AgreeLater p u v := by
  obtain ⟨k₁, a₁, b₁, e₁⟩ := h₁
  obtain ⟨k₂, a₂, b₂, e₂⟩ := h₂
  obtain ⟨k, c₁, c₂⟩ := O.upper k₁ k₂
  refine ⟨k, O.le_trans a₁ c₁, O.le_trans b₂ c₂, ?_⟩
  have s₁ : p (O.le_trans a₁ c₁) u.2 = p c₁ (p b₁ w.2) :=
    Eq.trans (ptrans a₁ c₁ u.2).symm (congrArg (p c₁) e₁)
  have s₂ : p c₁ (p b₁ w.2) = p c₂ (p a₂ w.2) :=
    Eq.trans (ptrans b₁ c₁ w.2) (ptrans a₂ c₂ w.2).symm
  have s₃ : p c₂ (p a₂ w.2) = p (O.le_trans b₂ c₂) v.2 :=
    Eq.trans (congrArg (p c₂) e₂) (ptrans b₂ c₂ v.2)
  exact Eq.trans s₁ (Eq.trans s₂ s₃)

/-- **Agreement at a later stage as an equivalence relation** (blueprint
`def:directed-agree-equiv`): for maps `p_{ij} : X_i → X_j` with `p_{jk} ∘ p_{ij} = p_{ik}` whenever
`i ≤ j ≤ k`, the equivalence relation on the pairs `(i, x)` with `x ∈ X_i` under which two pairs
are related when they agree at a later stage. It is reflexive at the pair's own stage, `k = i`;
symmetric by `DirectedOrder.agreeLater_symm`; and transitive by
`DirectedOrder.agreeLater_trans`. The colimits of `sec:ext-colimits` are built from its classes
`[i, x]`. -/
def agreeSetoid
    (ptrans : ∀ {i j k : I} (h₁ : O.le i j) (h₂ : O.le j k) (x : X i),
      p h₂ (p h₁ x) = p (O.le_trans h₁ h₂) x) : Setoid (Σ i : I, X i) where
  r := O.AgreeLater p
  iseqv := ⟨fun u => ⟨u.1, O.le_refl _, O.le_refl _, rfl⟩, fun h => O.agreeLater_symm p h,
    fun h₁ h₂ => O.agreeLater_trans p ptrans h₁ h₂⟩

/-- The equivalence relation of agreement relates exactly the pairs that agree at a later stage,
by definition (`def:directed-agree-equiv`; no blueprint node of its own). -/
theorem agreeSetoid_r
    (ptrans : ∀ {i j k : I} (h₁ : O.le i j) (h₂ : O.le j k) (x : X i),
      p h₂ (p h₁ x) = p (O.le_trans h₁ h₂) x) (u w : Σ i : I, X i) :
    (O.agreeSetoid p ptrans).r u w ↔ O.AgreeLater p u w :=
  Iff.rfl

end Agree

end DirectedOrder

/-! ### The diagram of a chain -/

/-- **The diagram of a chain given by its stages and steps** (blueprint
`def:chain-steps-diagram`): for a category `C`, objects `X_n` and morphisms `x_n : X_n → X_{n+1}`
(`n ∈ ℕ`), the functor from the category of the directed set ℕ to `C` sending `n` to `X_n` and the
morphism `n → m`, for `n ≤ m`, to the composite `x_{n,m} : X_n → X_m` of the steps from `n` to `m`
(`def:chain-composite`). It is a functor by `lem:chain-composite`: `x_{n,n} = id` and
`x_{m,k} ∘ x_{n,m} = x_{n,k}`. -/
noncomputable def chainDiagram {C : Category.{u}} (obj : Nat → C.Obj)
    (step : (n : Nat) → C.Hom (obj n) (obj (n + 1))) : Functor DirectedOrder.nat.cat C where
  obj := obj
  map h := chainUp obj step h.down
  map_id n := chainUp_refl obj step n
  map_comp g f := (chainUp_trans obj step f.down g.down).symm

/-- **The diagram of a chain** (blueprint `def:chain-diagram`): for a category `C` and a chain
`X = X_0 → X_1 → ⋯` in `C` with steps `x_n : X_n → X_{n+1}`, the diagram of its objects and steps
(`chainDiagram`, `def:chain-steps-diagram`), a functor from the category of the directed set ℕ to
`C` sending `n` to `X_n` and `n → m` to `x_{n,m}`. -/
noncomputable def ChainFrom.toDiagram {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X) :
    Functor DirectedOrder.nat.cat C :=
  chainDiagram c.obj c.step

/-- The diagram of a chain sends `n` to `X_n`, by definition (`def:chain-diagram`; no blueprint
node of its own). -/
theorem ChainFrom.toDiagram_obj {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X) (n : Nat) :
    c.toDiagram.obj n = c.obj n := rfl

/-- The diagram of a chain sends the morphism `n → m`, for `n ≤ m`, to the composite `x_{n,m}` of
the steps from `n` to `m`, by definition (`def:chain-diagram`; no blueprint node of its own). -/
theorem ChainFrom.toDiagram_map {C : Category.{u}} {X : C.Obj} (c : ChainFrom C X) {n m : Nat}
    (h : n ≤ m) : c.toDiagram.map (X := n) (Y := m) ⟨h⟩ = chainUp c.obj c.step h := rfl

/-- **A cocone under a chain as a cocone under its diagram** (blueprint `def:chain-diagram`): for a
chain `X_0 → X_1 → ⋯` in a category `C` with steps `x_n` and a cocone `γ` under it with vertex
`Z`, the cocone under the diagram of the chain with vertex `Z` and the same legs `γ_n`. The legs
are compatible with every composite of steps, `γ_m ∘ x_{n,m} = γ_n` for `n ≤ m`, by
`lem:chain-cocone-composite`. -/
def ChainFrom.CoconeAt.toCocone {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X} {Z : C.Obj}
    (d : c.CoconeAt Z) : Cocone c.toDiagram where
  pt := Z
  leg := d.leg
  leg_comp f := d.leg_chainUp f.down

/-- The vertex of the cocone under the diagram of a chain given by a cocone with vertex `Z` under
the chain is `Z`, by definition (`def:chain-diagram`; no blueprint node of its own). -/
theorem ChainFrom.CoconeAt.toCocone_pt {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z : C.Obj} (d : c.CoconeAt Z) : d.toCocone.pt = Z := rfl

/-- The leg at `n` of the cocone under the diagram of a chain given by a cocone `γ` under the chain
is `γ_n`, by definition (`def:chain-diagram`; no blueprint node of its own). -/
theorem ChainFrom.CoconeAt.toCocone_leg {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    {Z : C.Obj} (d : c.CoconeAt Z) (n : Nat) : d.toCocone.leg n = d.leg n := rfl

/-- **A cocone under the diagram of a chain as a cocone under the chain** (blueprint
`def:chain-diagram`): for a chain `X_0 → X_1 → ⋯` in a category `C` with steps `x_n` and a cocone
`γ` under its diagram with vertex `Z`, the cocone under the chain with vertex `Z` and the same
legs `γ_n`. The equation at the step `x_n` is the cocone equation of `γ` at the morphism
`n → n + 1`, since `x_{n,n+1} = x_n` (`lem:chain-composite`). -/
def ChainFrom.CoconeAt.ofCocone {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    (e : Cocone c.toDiagram) : c.CoconeAt e.pt where
  leg := e.leg
  leg_step n := by
    have h : C.comp (e.leg (n + 1)) (chainUp c.obj c.step (Nat.le_succ n)) = e.leg n :=
      e.leg_comp (X := (n : Nat)) (Y := (n + 1 : Nat)) (PLift.up (Nat.le_succ n))
    rw [chainUp_succ c.obj c.step n] at h
    exact h

/-- The leg at `n` of the cocone under a chain given by a cocone `γ` under the diagram of the chain
is `γ_n`, by definition (`def:chain-diagram`; no blueprint node of its own). -/
theorem ChainFrom.CoconeAt.ofCocone_leg {C : Category.{u}} {X : C.Obj} {c : ChainFrom C X}
    (e : Cocone c.toDiagram) (n : Nat) : (ChainFrom.CoconeAt.ofCocone e).leg n = e.leg n := rfl

/-- **A colimit cocone of a chain given by its stages and steps is a colimit of its diagram**
(blueprint `lem:chain-steps-diagram-colimit`): for a category `C`, objects `X_n`, morphisms
`x_n : X_n → X_{n+1}` and morphisms `λ_n : X_n → B` with `λ_{n+1} ∘ x_n = λ_n` for every `n`, the
legs `λ_n` are a colimit cocone of the chain (`def:chain-colimit-unbundled`) if and only if the
cocone with vertex `B` and legs `λ_n` under the diagram of the chain (`chainDiagram`,
`def:chain-steps-diagram`) is a colimit (`def:colimit`). Its legs are compatible with every
composite of steps by `lem:chain-steps-cocone-composite` (`leg_comp_chainUp`). Proof: a family of
legs is compatible with the steps exactly when it is compatible with all composites of steps, by
`lem:chain-steps-cocone-composite` in one direction and `x_{n,n+1} = x_n` in the other; so the two
universal properties quantify over the same families and ask the same equations of the mediating
morphism. -/
theorem isChainColimit_iff_isColimit_chainDiagram {C : Category.{u}} {obj : Nat → C.Obj}
    {step : (n : Nat) → C.Hom (obj n) (obj (n + 1))} {B : C.Obj}
    {ℓ : (n : Nat) → C.Hom (obj n) B} (hleg : ∀ n : Nat, C.comp (ℓ (n + 1)) (step n) = ℓ n) :
    IsChainColimit obj step ℓ ↔
      _root_.HomotopyHypothesis.CategoryTheory.IsColimit (F := chainDiagram obj step)
        { pt := B, leg := ℓ, leg_comp := fun f => leg_comp_chainUp hleg f.down } := by
  constructor
  · intro h d
    have hd : ∀ n : Nat, C.comp (d.leg (n + 1)) (step n) = d.leg n := by
      intro n
      have h' : C.comp (d.leg (n + 1)) (chainUp obj step (Nat.le_succ n)) = d.leg n :=
        d.leg_comp (X := (n : Nat)) (Y := (n + 1 : Nat)) (PLift.up (Nat.le_succ n))
      rw [chainUp_succ obj step n] at h'
      exact h'
    exact h.universal d.pt d.leg hd
  · intro hc
    exact ⟨hleg, fun W e he =>
      hc { pt := W, leg := e, leg_comp := fun f => leg_comp_chainUp he f.down }⟩

/-- **Colimits of chains are colimits of their diagrams** (blueprint `lem:chain-diagram-colimit`):
for a category `C`, a chain `X_0 → X_1 → ⋯` in `C` with steps `x_n` and a cocone `γ` under it with
vertex `Z`, `γ` is a colimit of the chain (`def:chain-colimit`) if and only if the cocone under the
diagram of the chain with the same vertex and the same legs (`ChainFrom.CoconeAt.toCocone`) is a
colimit (`def:colimit`). Proof: `γ` is a colimit exactly when its legs are a colimit cocone of the
stages and steps of the chain (`isChainColimit_iff`, `lem:chain-colimit-unbundled`), and that holds
exactly when the cocone under the diagram is a colimit
(`isChainColimit_iff_isColimit_chainDiagram`, `lem:chain-steps-diagram-colimit`). -/
theorem ChainFrom.CoconeAt.isColimit_iff_toCocone {C : Category.{u}} {X : C.Obj}
    {c : ChainFrom C X} {Z : C.Obj} (d : c.CoconeAt Z) :
    d.IsColimit ↔ _root_.HomotopyHypothesis.CategoryTheory.IsColimit d.toCocone :=
  -- The full name is needed: inside the namespace `ChainFrom.CoconeAt`, `IsColimit` is the colimit
  -- of a chain (`def:chain-colimit`).
  Iff.trans (isChainColimit_iff d) (isChainColimit_iff_isColimit_chainDiagram d.leg_step)

end HomotopyHypothesis.CategoryTheory
