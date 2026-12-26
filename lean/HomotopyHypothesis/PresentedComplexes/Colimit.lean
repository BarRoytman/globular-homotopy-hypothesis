import HomotopyHypothesis.PresentedComplexes.PresentsChain
import HomotopyHypothesis.PresentedComplexes.PresentedHom

/-!
# Colimits of chains of cellular morphisms of presented extensions

This file formalizes the subsection "Colimits of chains of cellular morphisms" of the blueprint
section `sec:presentedcomplexes-constructions`: def:presented-colimit-generators,
thm:presented-colimit, def:presented-colimit and lem:presented-colimit-steps.

Let `(ϖ_n, γ_n) : E_n → E_{n+1}`, for `n ≥ 0`, be cellular morphisms of presented extensions over
`Θ`, where `E_n` has base `λ_n`, and let `d` be a colimit cocone with legs `d_n` under the chain of
the stages and steps `(E_n, ϖ_n)` in the category `Ext` of globular extensions. The main
declarations are `PresentedExt.colim`, the presented extension `E_∞` on the vertex of `d` whose
generators are those of `E_0` and the new generators of every step (def:presented-colimit; its
presentation is thm:presented-colimit (a), `presents_colim`); `colimLeg`, the legs `(d_n, γ^∞_n)`
(def:presented-colimit), whose conditions (part (b)) are `colimLeg_base`, `colimLegGen_injective`,
`colimLegGen_output`; `colimLegGen_surjective` and `colimLeg_gen_surjective` (part (c)); and
lem:presented-colimit-steps.

In the declarations the steps are the argument `σ`: the step at `n` is `σ n`, with underlying
morphism `ϖ_n = (σ n).map` and map of generators `γ_n = (σ n).gen`. The map `γ^∞_n` of the leg at
`n` is `colimLegGen E σ n`, and the leg `(d_n, γ^∞_n)` is `colimLeg E σ d hd n`.

The proofs are those of the blueprint; part (a) is thm:presents-chain (`presents_chain`) applied to
the chain of the stages and steps. The formalization departs from the blueprint in two places,
recorded in rem:presented-colimit. The preimage of a generator under `γ_n` in the recursion defining
`γ^∞_{n+1}` is chosen (`Classical.choose`), although there is at most one. The leg `d_n` is read as
a morphism out of `E_n` through `ChainFrom.ofStepsLeg`, by cases on `n`.
The theorems `PresentedExt.colimLegGen_succ_of_image`, `PresentedExt.colimLegGen_succ_of_new` and
`PresentedExt.colimLegGen_index_lt` are steps of these proofs with no blueprint node of their own;
they also use `cellOfRestrict_repCompare_comp` of `PresentedHom.lean`.

## Background

A presented extension `E` over `Θ` (`PresentedExt Θ`, def:presented-extension, `Presented.lean`) is
a globular extension `E.ext` with a base `λ : Θ → E.ext`, sets `E.Gen T k` of generators of arity
table `T` and dimension `k`, and outputs `φ_X`, `(k+1)`-cells of the representable `D^T_E`
(`tableRep E.ext T`), that present `λ` over the identity of `Θ`. Cells `ψ_g` present `F : C → D`
over `λ : Θ → C` (`Presents`, def:outputs-present) if `F` has a presentation as a relative cellular
morphism whose generators correspond bijectively to the `g`, each filler, read in a representable
through a globular sum structure on an object `a` of `Θ` with `λ(a)` its arity, being the cell
`ψ_g`. A morphism of presented extensions `(σ, γ) : E → E'` (`PresentedExt.Hom`, def:presented-hom,
`PresentedHom.lean`) is a morphism `σ = map` of globular extensions with `σ ∘ λ = λ'`, with
injective maps `γ = gen` of generators such that `φ_{γ(X)} = ζ^σ_T(φ_X)`; it is cellular
(`PresentedExt.CellularHom`, def:presented-cellular-hom) if the outputs of its new generators, the
`X'` not of the form `γ(X)` (the subtype `{X' // ∀ X, γ X ≠ X'}`), present `σ` over `λ`.

The comparison morphism `ζ^σ_T : D^T_E → σ^* D^T_{E'}` is `repCompare σ T`
(def:representable-comparison, `BaseChange.lean`). Its values are read as cells of `D^T_{E'}`
through `Presheaf.cellOfRestrict` (def:cell-to-restrict), the identity on paper and a transport in
Lean (rem:cell-to-restrict-encoding); so `Presheaf.cellOfRestrict σ _ ((repCompare σ T).app _ x)` is
the cell written `ζ^σ_T(x)`. The chain `ChainFrom.ofSteps (C := extCat) _ _` (def:chain-of-steps,
`Prerequisites/ChainOfSteps.lean`) has stages `E_n` and steps `ϖ_n`; a cocone `d` under it
(`CoconeAt`, def:chain-cocone) has legs `d.leg n` with `d_{n+1} ∘ ϖ_n = d_n`, and `d.IsColimit`
(def:chain-colimit) says that every cocone factors through `d` by exactly one morphism.
The composite `τ ∘ σ` is `GlobularFunctor.comp τ σ`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- The generators of the colimit of a chain (def:presented-colimit-generators (1)). For cellular
morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented extensions over `Θ`, a table `T` and `k ≥ 0`,
`G^∞_{T,k} = Gen^0_{T,k} ⊔ {(n, X') | n ≥ 0, X' a new generator of ϖ_n}`, where a new generator of
`ϖ_n` is a generator of `E_{n+1}` of arity table `T` and dimension `k` not of the form `γ_n(X)`. -/
def PresentedExt.ColimGen (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (T : Table) (k : Nat) : Type :=
  Sum ((E 0).Gen T k) (Σ n : Nat, {X' : (E (n + 1)).Gen T k // ∀ X, (σ n).gen X ≠ X'})

/-- The outputs of the colimit of a chain (def:presented-colimit-generators (2)). For cellular
morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented extensions over `Θ` and a cocone `d` with vertex
`L` and legs `d_n` under the chain of the stages and steps `(E_n, ϖ_n)` in `Ext`, the `(k+1)`-cell
`χ_Y` of `D^T_L` for `Y ∈ G^∞_{T,k}` is `χ_X = ζ^{d_0}_T(φ_X)` for a generator `X` of `E_0`, and
`χ_{(n,X')} = ζ^{d_{n+1}}_T(φ_{X'})` for a new generator `X'` of `ϖ_n`. -/
noncomputable def PresentedExt.colimOutput (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L) :
    {T : Table} → {k : Nat} → ColimGen E σ T k → (tableRep L T).val.Cell (k + 1)
  | T, _, Sum.inl X =>
    Presheaf.cellOfRestrict (d.leg 0) (tableRep L T).val
      ((repCompare (d.leg 0) T).app _ ((E 0).output X))
  | T, _, Sum.inr ⟨n, X'⟩ =>
    Presheaf.cellOfRestrict (d.leg (n + 1)) (tableRep L T).val
      ((repCompare (d.leg (n + 1)) T).app _ ((E (n + 1)).output X'.val))

/-- Colimits of chains of cellular morphisms, part (a) (thm:presented-colimit (a)). Let
`(ϖ_n, γ_n) : E_n → E_{n+1}` be cellular morphisms of presented extensions over `Θ`, where `E_n` has
base `λ_n`, and let `d` be a colimit cocone with vertex `L` and legs `d_n` under the chain of the
stages and steps `(E_n, ϖ_n)` in `Ext`. Then the cells `χ_Y`, for `Y ∈ G^∞_{T,k}`, present
`d_0 ∘ λ_0` over the identity of `Θ`. -/
theorem PresentedExt.presents_colim (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) :
    Presents (GlobularFunctor.id Θ) (GlobularFunctor.comp (d.leg 0) (E 0).base)
      (ColimGen E σ) (colimOutput E σ d) := by
  -- Step 1: the bases `λ_n` by cases on `n`, with `ϖ_n ∘ λ_n = λ_{n+1}` (the base conditions).
  let c := ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)
  let base : (n : Nat) → GlobularFunctor Θ (c.obj n) := fun n => match n with
    | 0 => (E 0).base
    | m + 1 => (E (m + 1)).base
  have hstep : ∀ n : Nat, GlobularFunctor.comp (c.step n) (base n) = base (n + 1) := fun n =>
    match n with
    | 0 => (σ 0).base_comp
    | m + 1 => (σ (m + 1)).base_comp
  -- Step 2: the new generators of `ϖ_n` present `ϖ_n` over `λ_n`, since `(ϖ_n, γ_n)` is cellular.
  let G : Nat → Table → Nat → Type := fun n T k =>
    {X' : (E (n + 1)).Gen T k // ∀ X, (σ n).gen X ≠ X'}
  let out : (n : Nat) → {T : Table} → {k : Nat} → G n T k →
      (tableRep (c.obj (n + 1)) T).val.Cell (k + 1) := fun n _ _ X' => (E (n + 1)).output X'.val
  have hG : ∀ n : Nat, Presents (base n) (c.step n) (G n) (out n) := fun n =>
    match n with
    | 0 => (σ 0).presents_new
    | m + 1 => (σ (m + 1)).presents_new
  -- Step 3: thm:presents-chain; it produces the generators `G^∞` and the cells `χ`, by definition.
  have hchain : Presents (GlobularFunctor.id Θ) (GlobularFunctor.comp (d.leg 0) (E 0).base)
      (ColimGen E σ) (chainOutput (E 0) c G out d) :=
    presents_chain (E 0) c base rfl hstep G out hG d hd
  have hout : (@chainOutput Θ (E 0) c G out L d) = (@colimOutput Θ E σ L d) := by
    funext T k Y
    cases Y with
    | inl X => rfl
    | inr p => rfl
  exact Eq.subst (motive := fun f => Presents (GlobularFunctor.id Θ)
    (GlobularFunctor.comp (d.leg 0) (E 0).base) (ColimGen E σ) f) hout hchain

/-- The colimit of a chain of cellular morphisms of presented extensions (def:presented-colimit).
For cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented extensions over `Θ`, where `E_n`
has base `λ_n`, and a colimit cocone `d` with vertex `L` and legs `d_n` under the chain of the
stages and steps `(E_n, ϖ_n)` in `Ext`, the presented extension `E_∞` over `Θ` given by `L` with
base `d_0 ∘ λ_0`, generators `G^∞_{T,k}` and outputs `χ_Y`. -/
noncomputable def PresentedExt.colim (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) : PresentedExt Θ where
  ext := L
  base := GlobularFunctor.comp (d.leg 0) (E 0).base
  Gen := ColimGen E σ
  output := colimOutput E σ d
  presents := presents_colim E σ d hd

open Classical in
/-- The maps of generators into the colimit (def:presented-colimit-generators (3)). For cellular
morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented extensions over `Θ`, the map
`γ^∞_n : Gen^n_{T,k} → G^∞_{T,k}` by recursion on `n`: `γ^∞_0(X) = X`; `γ^∞_{n+1}(X') = γ^∞_n(X)` if
`X' = γ_n(X)` for a generator `X` of `E_n` (chosen; it is unique), and `(n, X')` otherwise. Neither
the sets `G^∞_{T,k}` nor the recursion involve a cocone. -/
noncomputable def PresentedExt.colimLegGen (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) : (n : Nat) → {T : Table} → {k : Nat} → (E n).Gen T k → ColimGen E σ T k
  | 0, _, _, X => Sum.inl X
  | n + 1, T, k, X' =>
    if h : ∃ X : (E n).Gen T k, (σ n).gen X = X' then
      colimLegGen E σ n (Classical.choose h)
    else Sum.inr ⟨n, ⟨X', fun X hX => h ⟨X, hX⟩⟩⟩

/-- The first case of the recursion defining `γ^∞_{n+1}`: if `X' = γ_n(X)` for some generator `X` of
`E_n`, then `γ^∞_{n+1}(X')` is `γ^∞_n` of the chosen preimage of `X'`. -/
theorem PresentedExt.colimLegGen_succ_of_image (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (n : Nat) {T : Table} {k : Nat} {X' : (E (n + 1)).Gen T k}
    (h : ∃ X : (E n).Gen T k, (σ n).gen X = X') :
    colimLegGen E σ (n + 1) X' = colimLegGen E σ n (Classical.choose h) := by
  rw [PresentedExt.colimLegGen]
  exact dite_eq_left h

/-- The second case of the recursion defining `γ^∞_{n+1}`: a new generator `X'` of `ϖ_n` is sent to
the generator `(n, X')` of the colimit. -/
theorem PresentedExt.colimLegGen_succ_of_new (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (n : Nat) {T : Table} {k : Nat} {X' : (E (n + 1)).Gen T k}
    (h : ¬ ∃ X : (E n).Gen T k, (σ n).gen X = X') :
    colimLegGen E σ (n + 1) X' = Sum.inr ⟨n, ⟨X', fun X hX => h ⟨X, hX⟩⟩⟩ := by
  rw [PresentedExt.colimLegGen]
  exact dite_eq_right h

/-- If `γ^∞_n(X)` is a pair `(m, X')` of the second summand of `G^∞_{T,k}`, then `m < n`. This is
the auxiliary statement in the blueprint's proof that `γ^∞_n` is injective (thm:presented-colimit
(b)). -/
theorem PresentedExt.colimLegGen_index_lt (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (n : Nat) {T : Table} {k : Nat} :
    ∀ (X : (E n).Gen T k) (p : Σ m : Nat, {X' : (E (m + 1)).Gen T k // ∀ X, (σ m).gen X ≠ X'}),
      colimLegGen E σ n X = Sum.inr p → p.1 < n := by
  induction n with
  | zero =>
    intro X p hp
    cases hp
  | succ n ih =>
    intro X' p hp
    cases Classical.em (∃ X : (E n).Gen T k, (σ n).gen X = X') with
    | inl h =>
      -- Step 1: `X' = γ_n(X)`; its value is a value of `γ^∞_n`.
      rw [PresentedExt.colimLegGen_succ_of_image E σ n h] at hp
      exact Nat.lt_succ_of_lt (ih (Classical.choose h) p hp)
    | inr h =>
      -- Step 2: a new generator; its value is `(n, X')`.
      rw [PresentedExt.colimLegGen_succ_of_new E σ n h] at hp
      cases hp
      exact Nat.lt_succ_self n

/-- The maps `γ^∞_n` of generators into the colimit are injective; this is the injectivity condition
of thm:presented-colimit (b). -/
theorem PresentedExt.colimLegGen_injective (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) (n : Nat) {T : Table} {k : Nat} :
    Function.Injective (@colimLegGen Θ E σ n T k) := by
  -- The blueprint's induction on `n`; at `n + 1`, four cases according to whether each of the two
  -- generators of `E_{n+1}` is of the form `γ_n(X)`.
  induction n with
  | zero =>
    intro X Y h
    cases h
    rfl
  | succ n ih =>
    intro X Y h
    cases Classical.em (∃ X₀ : (E n).Gen T k, (σ n).gen X₀ = X) with
    | inl hX =>
      cases Classical.em (∃ Y₀ : (E n).Gen T k, (σ n).gen Y₀ = Y) with
      | inl hY =>
        -- Step 1: both are values of `γ_n`; their chosen preimages agree by induction hypothesis.
        rw [PresentedExt.colimLegGen_succ_of_image E σ n hX,
          PresentedExt.colimLegGen_succ_of_image E σ n hY] at h
        have h₁ : Classical.choose hX = Classical.choose hY := ih h
        exact Eq.trans (Classical.choose_spec hX).symm
          (Eq.trans (congrArg (σ n).gen h₁) (Classical.choose_spec hY))
      | inr hY =>
        -- Step 2: only the first is of the form `γ_n(X)`; its value is a pair `(m, _)` with
        -- `m < n` by `colimLegGen_index_lt`, so it is not `(n, Y)`.
        rw [PresentedExt.colimLegGen_succ_of_image E σ n hX,
          PresentedExt.colimLegGen_succ_of_new E σ n hY] at h
        have hlt : n < n := PresentedExt.colimLegGen_index_lt E σ n _ _ h
        exact absurd hlt (Nat.lt_irrefl n)
    | inr hX =>
      cases Classical.em (∃ Y₀ : (E n).Gen T k, (σ n).gen Y₀ = Y) with
      | inl hY =>
        -- Step 3: only the second is of the form `γ_n(X)`; as in Step 2.
        rw [PresentedExt.colimLegGen_succ_of_new E σ n hX,
          PresentedExt.colimLegGen_succ_of_image E σ n hY] at h
        have hlt : n < n := PresentedExt.colimLegGen_index_lt E σ n _ _ h.symm
        exact absurd hlt (Nat.lt_irrefl n)
      | inr hY =>
        -- Step 4: neither is of the form `γ_n(X)`; their values are `(n, X)` and `(n, Y)`.
        rw [PresentedExt.colimLegGen_succ_of_new E σ n hX,
          PresentedExt.colimLegGen_succ_of_new E σ n hY] at h
        cases h
        rfl

/-- The legs of the colimit keep outputs: `χ_{γ^∞_n(X)} = ζ^{d_n}_T(φ_X)` for every generator `X` of
`E_n`. This is the output condition of thm:presented-colimit (b). -/
theorem PresentedExt.colimLegGen_output (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L) (n : Nat) {T : Table} {k : Nat} (X : (E n).Gen T k) :
    colimOutput E σ d (colimLegGen E σ n X)
      = Presheaf.cellOfRestrict (ChainFrom.ofStepsLeg d n) (tableRep L T).val
          ((repCompare (ChainFrom.ofStepsLeg d n) T).app _ ((E n).output X)) := by
  -- The blueprint's induction on `n`; at `0` it is the definition of `χ`.
  induction n with
  | zero => rfl
  | succ n ih =>
    cases Classical.em (∃ Y : (E n).Gen T k, (σ n).gen Y = X) with
    | inl h =>
      -- Step 1: `X = γ_n(Y)`; the induction hypothesis at `Y`.
      rw [PresentedExt.colimLegGen_succ_of_image E σ n h, ih (Classical.choose h)]
      -- Step 2: `φ_{γ_n(Y)} = ζ^{ϖ_n}_T(φ_Y)`, the output condition of `(ϖ_n, γ_n)`.
      have hout : (E (n + 1)).output X
          = Presheaf.cellOfRestrict (σ n).map (tableRep (E (n + 1)).ext T).val
              ((repCompare (σ n).map T).app _ ((E n).output (Classical.choose h))) :=
        Eq.trans (congrArg (E (n + 1)).output (Classical.choose_spec h)).symm
          ((σ n).output_gen (Classical.choose h))
      -- Step 3: `ζ^{d_{n+1}}_T ∘ ζ^{ϖ_n}_T = ζ^{d_{n+1} ∘ ϖ_n}_T` on cells
      -- (`cellOfRestrict_repCompare_comp`), and `d_{n+1} ∘ ϖ_n = d_n` is the cocone equation.
      have hleg : GlobularFunctor.comp (ChainFrom.ofStepsLeg d (n + 1)) (σ n).map
          = ChainFrom.ofStepsLeg d n := ChainFrom.ofStepsLeg_step (C := extCat) d n
      rw [hout]
      refine Eq.trans ?_ (cellOfRestrict_repCompare_comp (ChainFrom.ofStepsLeg d (n + 1)) (σ n).map
        T ((E n).output (Classical.choose h))).symm
      rw [hleg]
    | inr h =>
      -- Step 4: `X` is a new generator of `ϖ_n`; the equation is the definition of `χ_{(n,X)}`.
      rw [PresentedExt.colimLegGen_succ_of_new E σ n h]
      rfl

/-- The legs of a cocone under the chain of the stages and steps commute with the bases:
`d_n ∘ λ_n = d_0 ∘ λ_0` for every `n`. This is the base condition of thm:presented-colimit (b); it
holds for every cocone `d`, so the colimit property is not an argument. -/
theorem PresentedExt.colimLeg_base (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (n : Nat) :
    GlobularFunctor.comp (ChainFrom.ofStepsLeg d n) (E n).base
      = GlobularFunctor.comp (d.leg 0) (E 0).base := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    refine Eq.trans (congrArg (GlobularFunctor.comp (ChainFrom.ofStepsLeg d (n + 1)))
      (σ n).base_comp).symm ?_
    exact congrArg (fun G => GlobularFunctor.comp G (E n).base)
      (ChainFrom.ofStepsLeg_step (C := extCat) d n)

/-- The legs of the colimit (def:presented-colimit), morphisms of presented extensions by
thm:presented-colimit (b). Let `(ϖ_n, γ_n) : E_n → E_{n+1}` be cellular morphisms of presented
extensions over `Θ`, where `E_n` has base `λ_n`, and let `d` be a colimit cocone with legs `d_n`
under the chain of the stages and steps `(E_n, ϖ_n)` in `Ext`. Then for every `n ≥ 0` the pair
`(d_n, γ^∞_n)` is a morphism of presented extensions from `E_n` to the colimit `E_∞`:
`d_n ∘ λ_n = d_0 ∘ λ_0`, `γ^∞_n` is injective, and `χ_{γ^∞_n(X)} = ζ^{d_n}_T(φ_X)` for every
generator `X` of `E_n`. Here `d_n` is `ChainFrom.ofStepsLeg d n`, the `n`-th leg read as a morphism
out of `E_n`. -/
noncomputable def PresentedExt.colimLeg (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (n : Nat) : PresentedExt.Hom (E n) (colim E σ d hd) where
  map := ChainFrom.ofStepsLeg d n
  base_comp := colimLeg_base E σ d n
  gen := colimLegGen E σ n
  gen_injective h := colimLegGen_injective E σ n h
  output_gen := colimLegGen_output E σ d n

/-- Colimits of chains of cellular morphisms, part (c) (thm:presented-colimit (c)). For cellular
morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` of presented extensions over `Θ`, every element `Y` of
`G^∞_{T,k}` is `γ^∞_n(X)` for some `n ≥ 0` and some generator `X` of `E_n` of arity table `T` and
dimension `k`. No cocone is involved. -/
theorem PresentedExt.colimLegGen_surjective (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {T : Table} {k : Nat}
    (Y : ColimGen E σ T k) : ∃ (n : Nat) (X : (E n).Gen T k), colimLegGen E σ n X = Y := by
  cases Y with
  | inl X => exact ⟨0, X, rfl⟩
  | inr p =>
    -- A pair `(n, X')` is `γ^∞_{n+1}(X')`, since `X'` is not of the form `γ_n(X)`.
    refine ⟨p.1 + 1, p.2.val, ?_⟩
    have hn : ¬ ∃ X : (E p.1).Gen T k, (σ p.1).gen X = p.2.val :=
      fun hX => Exists.elim hX (fun X hX' => p.2.property X hX')
    rw [PresentedExt.colimLegGen]
    exact dite_eq_right hn

/-- Part (c) of thm:presented-colimit for the legs `(d_n, γ^∞_n)` of the colimit `E_∞`: every
generator `Y` of `E_∞` of arity table `T` and dimension `k` is `γ^∞_n(X)` for some `n ≥ 0` and some
generator `X` of `E_n` (`colimLegGen_surjective`). -/
theorem PresentedExt.colimLeg_gen_surjective (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) {T : Table} {k : Nat} (Y : (colim E σ d hd).Gen T k) :
    ∃ (n : Nat) (X : (E n).Gen T k), (colimLeg E σ d hd n).gen X = Y :=
  colimLegGen_surjective E σ Y

/-- The legs of the colimit are compatible with the steps on generators
(lem:presented-colimit-steps, first equation). For cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}`
of presented extensions over `Θ` and a colimit cocone `d` under the chain of the stages and steps
`(E_n, ϖ_n)` in `Ext`, with legs `(d_n, γ^∞_n)` of the colimit `E_∞`, `γ^∞_{n+1}(γ_n(X)) = γ^∞_n(X)`
for every `n ≥ 0` and every generator `X` of `E_n`. -/
theorem PresentedExt.colimLeg_gen_succ (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (n : Nat) {T : Table} {k : Nat} (X : (E n).Gen T k) :
    (colimLeg E σ d hd (n + 1)).gen ((σ n).gen X) = (colimLeg E σ d hd n).gen X := by
  show colimLegGen E σ (n + 1) ((σ n).gen X) = colimLegGen E σ n X
  have hex : ∃ X' : (E n).Gen T k, (σ n).gen X' = (σ n).gen X := ⟨X, rfl⟩
  rw [PresentedExt.colimLegGen]
  -- The chosen preimage of `γ_n(X)` is `X`, because `γ_n` is injective.
  exact Eq.trans (dite_eq_left hex)
    (congrArg (colimLegGen E σ n) ((σ n).gen_injective (Classical.choose_spec hex)))

/-- The legs of the colimit are compatible with the steps on underlying morphisms
(lem:presented-colimit-steps, second equation). For cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}`
of presented extensions over `Θ` and a colimit cocone `d` under the chain of the stages and steps
`(E_n, ϖ_n)` in `Ext`, with legs `(d_n, γ^∞_n)` of the colimit `E_∞`, `d_{n+1} ∘ ϖ_n = d_n` for
every `n ≥ 0`: the cocone equation of `d` at the step `ϖ_n`. -/
theorem PresentedExt.colimLeg_map_succ (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (n : Nat) :
    GlobularFunctor.comp (colimLeg E σ d hd (n + 1)).map (σ n).map = (colimLeg E σ d hd n).map := by
  show extCat.comp (ChainFrom.ofStepsLeg d (n + 1)) (σ n).map = ChainFrom.ofStepsLeg d n
  exact ChainFrom.ofStepsLeg_step (C := extCat) d n

end HomotopyHypothesis.Globular
