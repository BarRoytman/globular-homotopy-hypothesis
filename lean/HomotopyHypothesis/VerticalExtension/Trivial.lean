import HomotopyHypothesis.VerticalExtension.WellDefined
import HomotopyHypothesis.Prerequisites.ChainIso

/-!
# The vertical extension when no generator is adjoined

This file proves the proposition on the vertical extension when no generator is adjoined (blueprint
`prop:vertical-extension-trivial`, in the section `sec:verticalext-totality`). Let `Θ` be a globular completion, `𝓐` a
presented extension over `Θ` whose generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a
presentation of a morphism of globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower
whose filler data `K_n = (I_n, p_n, h_n)` satisfy `I_n = ∅` for every `n ≥ 0`, and `s` an assignment of a globular sum
structure to the arity of every generator of `P`. The proposition has three parts: (a) every generator of the vertical
extension `𝓝(𝓜)` is `υ_∞(X₀)` for a generator `X₀` of `𝓐` (`fromCoherator_gen_surjective`); (b) the filler set of the
vertical extension is the filler set `Φ^𝓐` of `𝓐` read along `υ_∞`, `Φ_∞ = (υ_∞)_!Φ^𝓐` (`fillers_eq_read`); (c) the
morphism of globular extensions underlying `υ_∞` is an isomorphism `𝓐 → 𝓝(𝓜)` in the category `Ext`
(`isIso_fromCoherator`).

The proof follows the blueprint. Three of its steps are separate theorems without blueprint nodes
of their own. `stage_gen_formal` is the induction on `r` in the proof of part (a): every generator
of every stage `𝓝_r` is a formal coherence along `υ_r`; part (c) uses it again to show that no
marked generator of a stage is due for a vertical filler. `isIso_of_isFillingBy_empty` is the first
paragraph of the proof of part (c): a morphism that adjoins exactly the fillers of filler data with
an empty set of indices is an isomorphism. `isIso_leg_zero` is the second paragraph, for an
arbitrary chain in `Ext`: the leg at `0` of a colimit cocone under a chain whose steps are
isomorphisms is an isomorphism; `isIso_chosenColimLeg_zero` applies it to a chosen colimit. As in
the blueprint proof, `isIso_leg_zero` builds the composites `x_{0,k}` of the steps as isomorphisms
by recursion on `k`; it does not invoke `lem:chain-composite-iso`.

## Background

The variables are those of `VerticalExtension/WellDefined.lean`: `hΘ : IsCompletion Θ` says that
`Θ` is a globular completion (`def:completion`), `P : RelCellular base` is a presentation of
`λ = base` as a relative cellular morphism by a cellular tower (`def:rel-cellular`), and `s r` is a
globular sum structure on the arity of the generator `r` of `P`. The filler data `K_n` of the tower
are `P.tower.fillers n`, and their sets of indices `I_n` are `(P.tower.fillers n).Index`.

The construction is recalled from `VerticalExtension/ExtendedStages.lean`, `VerticalExtension/ExtendedCoherator.lean`
and `VerticalExtension/Stages.lean`. The presented extension `𝓐` extended by `𝓜` is the chosen colimit `𝓝₀(𝓜)` of the
stages `𝓝_{0,n}` (`extendedStage 𝓐 P s n`, with `𝓝_{0,0} = 𝓐`) along the steps `ϖ⁰_n` (`extendedStep 𝓐 P s n`), with
legs `ϖ⁰_{n,∞}` (`extendedLeg 𝓐 P s n`); the step `ϖ⁰_n` adjoins exactly the fillers of filler data indexed by `I_n`
(`def:extended-stages`, `def:extended-step-filling`, `def:extended-coherator`, `lem:extended-steps`). The stage
`stage hΘ hA χ P s r` is the stage for vertical fillers `(𝓝_r, υ_r, Φ_r, V_r)`, with presented extension
`(stage hΘ hA χ P s r).ext` and morphism from `𝓐` `(stage hΘ hA χ P s r).fromCoherator`; stage `0` has `𝓝_0 = 𝓝₀(𝓜)` and
`υ_0 = ϖ⁰_{0,∞}`, and `stageStep hΘ hA χ P s r` is the step `ϖ_r : 𝓝_r → 𝓝_{r+1}` (`def:vertical-stages`). The vertical
extension `extension hΘ hA χ P s` is the chosen colimit `𝓝(𝓜)` of the stages along the steps, with legs `ϖ_{r,∞}`
(`stageLeg hΘ hA χ P s r`), and `fromCoherator hΘ hA χ P s` is `υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞}` (`def:vertical-extension`,
`def:vertical-extension-morphisms`). The filler set `fillers hΘ hA χ P s` is `Φ_∞` (`def:vertical-fillers`), and
`AraCoherator.coheratorFillerSet hΘ hA χ` is the filler set `Φ^𝓐` of `𝓐` (`def:coherator-filler-set`).

A generator `X` of a presented extension `E` is a formal coherence along a morphism of presented extensions
`υ : 𝓐 → E` (`AraCoherator.FormalGen υ T n X`, `AraCoherator/Generators.lean`, `def:formal-coherences-of-extension`)
if `X = υ(X₀)` for a generator `X₀` of `𝓐` of the same arity table `T` and dimension `n`. For a morphism of presented
extensions `σ : E → E'` and a filler set `Φ` on `E`, the reading `Φ.read σ hO` is the filler set `σ_!Φ` on `E'` that
is defined at a marked generator `(X', S)` exactly when `X' = σX` for a generator `X` at which `Φ` is defined, with
the value `ζ̄^σ_S(Φ(X, S))` there (`RelativeCylinder/FillerSets.lean`, `def:filler-set-read` (1)); the argument `hO`
is the equation between the operations of the two filler sets, here `fromCoherator_ops hΘ hA χ P s`, the equation
`(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}`.

Filler data `K : FillerData F` over a morphism of globular extensions `F : E → E'`
(`Cellular/Filling.lean`, `def:filler-data`) is a family, indexed by the set `K.Index`, of parallel
pairs of `E` with a filler in `E'` of the image of each. The morphism `F` adjoins exactly the fillers
of `K` (`IsFillingBy K`, `def:is-filling-by`) if for every morphism `G : E → D` and every family of
fillers in `D` of the images under `G` of the pairs of `K` there is exactly one morphism
`U : E' → D` that extends `G` along `F` carrying the fillers of `K` to the given ones
(`def:extends`). A chain `c : ChainFrom extCat X` starts at `X = c_0` and has steps
`c.step n : c_n → c_{n+1}`; a cocone `d : c.CoconeAt Z` has legs `d.leg n : c_n → Z` commuting
with the steps, and it is a colimit (`d.IsColimit`) when every cocone is reached from `d` by exactly
one morphism compatible with the legs (`Prerequisites/Chain.lean`, `def:chain`, `def:chain-cocone`,
`def:chain-colimit`). For presented extensions `E_n` and cellular morphisms `ϖ_n : E_n → E_{n+1}`
(the argument `σ`), `PresentedExt.chosenColim E σ` is the chosen colimit of the chain and
`PresentedExt.chosenColimLeg E σ n` its leg at `n` (`PresentedComplexes/AdjoinPairs.lean`,
`def:chosen-chain-colimit`); its cocone is a colimit in `Ext` (`lem:chosen-chain-cocone`). The
category `Ext` of globular extensions is `extCat` (`def:ext-cat`), and a morphism `f` of `Ext` is
an isomorphism when `∃ e : Iso (C := extCat) A B, e.hom = f` (`def:iso`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- Every generator of every stage is a formal coherence when the tower adjoins no generators: if `I_n = ∅` for
every `n`, then for every `r ≥ 0` every generator of `𝓝_r` is `υ_r(X₀)` for a generator `X₀` of `𝓐` of the same arity
table and dimension. This is the induction on `r` in the blueprint proof of `prop:vertical-extension-trivial` (a); the
proof of part (c) also uses it, to show that no marked generator of a stage is due for a vertical filler. -/
theorem stage_gen_formal (hP : ∀ n : Nat, (P.tower.fillers n).Index → False) :
    ∀ (r : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n),
      AraCoherator.FormalGen (stage hΘ hA χ P s r).fromCoherator T n X
  -- Stage `0` is `𝓝₀(𝓜)` with `υ_0 = ϖ⁰_{0,∞}`. By `lem:extended-coherator` (b), a generator is `ϖ⁰_{0,∞}(X₀)`
  -- or `i(g)` for a generator `g = (n, j)` of `P` with `j ∈ I_n`, and the second case does not occur.
  | 0, _, _, X => by
    cases extended_gen_cases 𝓐 P s X with
    | inl h => exact h
    | inr h =>
      obtain ⟨g, _⟩ := h
      cases g with
      | mk r' => exact (hP r'.1 r'.2).elim
  -- Stage `r + 1`: a generator `ϖ_r(W)` is `υ_{r+1}(X₀)` when `W = υ_r(X₀)`, since
  -- `υ_{r+1} = ϖ_r ∘ υ_r`. A new generator is adjoined for a due marked generator `(X, S)` of `𝓝_r`,
  -- and `X` is not a formal coherence (`def:vertical-due` (1)), against the induction hypothesis.
  | r + 1, _, _, X => by
    cases X with
    | old W =>
      obtain ⟨X₀, hX₀⟩ := stage_gen_formal hP r W
      exact ⟨X₀, congrArg PresentedExt.AdjoinGen.old hX₀⟩
    | new i => exact (i.due.1 (stage_gen_formal hP r i.gen)).elim

/-- **The generators of the vertical extension when no generator is adjoined** (blueprint
`prop:vertical-extension-trivial` (a)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of
globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower whose filler data
`K_n = (I_n, p_n, h_n)` satisfy `I_n = ∅` for every `n ≥ 0`, and `s` an assignment of a globular sum structure to the
arity of every generator of `P`. Then every generator `X` of `𝓝(𝓜)`, of arity table `T` and dimension `n`, is
`υ_∞(X₀)` for a generator `X₀` of `𝓐` of arity table `T` and dimension `n`. The hypothesis `hP` states `I_n = ∅` as a
map from `I_n` to `False` (`rem:vertical-extension-trivial`). -/
theorem fromCoherator_gen_surjective (hP : ∀ n : Nat, (P.tower.fillers n).Index → False) {T : Table} {n : Nat}
    (X : (extension hΘ hA χ P s).Gen T n) : ∃ X₀ : 𝓐.Gen T n, (fromCoherator hΘ hA χ P s).gen X₀ = X := by
  -- `X = ϖ_{r,∞}(X₁)` for a stage `r` (`thm:presented-colimit` (c)), `X₁ = υ_r(X₀)` by `stage_gen_formal`,
  -- and `ϖ_{r,∞} ∘ υ_r = υ_∞` (`lem:vertical-legs` (c)).
  obtain ⟨r, X₁, hX₁⟩ := exists_stageLeg_gen hΘ hA χ P s X
  obtain ⟨X₀, hX₀⟩ := stage_gen_formal hΘ hA χ P s hP r X₁
  refine ⟨X₀, ?_⟩
  have h := congrArg (fun σ : PresentedExt.Hom 𝓐 (extension hΘ hA χ P s) => σ.gen X₀)
    (stageLeg_comp_fromCoherator hΘ hA χ P s r)
  refine Eq.trans h.symm ?_
  show (stageLeg hΘ hA χ P s r).gen ((stage hΘ hA χ P s r).fromCoherator.gen X₀) = X
  rw [hX₀]
  exact hX₁

/-- **The filler set of the vertical extension when no generator is adjoined** (blueprint
`prop:vertical-extension-trivial` (b)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of
globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower whose filler data
`K_n = (I_n, p_n, h_n)` satisfy `I_n = ∅` for every `n ≥ 0`, and `s` an assignment of a globular sum structure to the
arity of every generator of `P`. Then the filler set of the vertical extension is the filler set `Φ^𝓐` of `𝓐` read
along `υ_∞`:

  `Φ_∞ = (υ_∞)_!Φ^𝓐`.

The argument `fromCoherator_ops hΘ hA χ P s` of the reading is the equation `(υ_∞)_♯𝒪^id = 𝒪^{υ_∞}`. -/
theorem fillers_eq_read (hP : ∀ n : Nat, (P.tower.fillers n).Index → False) :
    fillers hΘ hA χ P s = (AraCoherator.coheratorFillerSet hΘ hA χ).read (fromCoherator hΘ hA χ P s) (fromCoherator_ops
        hΘ hA χ P s) := by
  -- By part (a), every marked generator of `𝓝(𝓜)` is `(υ_∞X₀, S)`. The filler set `Φ^𝓐` is defined at
  -- `(X₀, S)` (`thm:coherator-filler-set` (a)), and both `Φ_∞` (`thm:vertical-extension` (b)) and
  -- `(υ_∞)_!Φ^𝓐` (`lem:filler-set-read-extends`) extend `Φ^𝓐` along `υ_∞`, so both take the value
  -- `ζ̄^{υ_∞}_S(Φ^𝓐(X₀, S))` at `(υ_∞X₀, S)`.
  refine FillerSet.ext (fun X S => ?_)
  obtain ⟨X₀, hX₀⟩ := fromCoherator_gen_surjective hΘ hA χ P s hP X
  subst hX₀
  obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome (AraCoherator.coheratorFillerSet_isSome hΘ hA χ X₀ S)
  exact Eq.trans (fillers_extends_coherator hΘ hA χ P s X₀ S x hx)
    (FillerSet.read_extends _ (fromCoherator hΘ hA χ P s) (fromCoherator_ops hΘ hA χ P s) X₀ S x hx).symm

/-- A morphism that adjoins exactly the fillers of filler data with no indices is an isomorphism: if
`F : E → E'` adjoins exactly the fillers of filler data `K` over `F` (`def:is-filling-by`) and the
set of indices of `K` is empty, then `F` is an isomorphism in `Ext`. This is the first paragraph of
the blueprint proof of `prop:vertical-extension-trivial` (c); its statement uses no notion of the
present chapter. -/
theorem isIso_of_isFillingBy_empty {E E' : GlobularExtension} {F : GlobularFunctor E E'} {K : FillerData F}
    (hK : IsFillingBy K) (hI : K.Index → False) : ∃ e : Iso (C := extCat) E E', e.hom = F := by
  -- Step 1: a morphism `V` with `V ∘ F = G` extends `G` along `F`, the family of fillers being empty.
  have hext : ∀ {D : GlobularExtension} (G : GlobularFunctor E D) (V : GlobularFunctor E' D),
      GlobularFunctor.comp V F = G → Extends K (G := G) (fun i => (hI i).elim) V :=
    fun _ V hV => ⟨congrArg GlobularFunctor.functor hV, fun i => (hI i).elim⟩
  -- Step 2: the morphism `U : E' → E` extending the identity of `E` along `F`, with `U ∘ F = id`.
  obtain ⟨U, hU⟩ := (hK E (GlobularFunctor.id E) (fun i => (hI i).elim)).left
  have hUF : GlobularFunctor.comp U F = GlobularFunctor.id E := GlobularFunctor.ext hU.1
  -- Step 3: `F ∘ U` and the identity of `E'` both extend `F` along `F`, so `F ∘ U = id`.
  have hFUF : GlobularFunctor.comp (GlobularFunctor.comp F U) F = F :=
    congrArg (GlobularFunctor.comp F) hUF
  have hFU : GlobularFunctor.comp F U = GlobularFunctor.id E' :=
    (hK E' F (fun i => (hI i).elim)).right _ _ (hext F _ hFUF) (hext F _ rfl)
  exact ⟨⟨F, U, hUF, hFU⟩, rfl⟩

/-- The leg at `0` of a colimit cocone under a chain of isomorphisms is an isomorphism: for a chain
`X = X_0 → X_1 → ⋯` in `Ext` whose steps `x_n` are all isomorphisms, and a colimit cocone `d` under
it with vertex `Z`, the leg `d_0 : X → Z` is an isomorphism. This is the second paragraph of the
blueprint proof of `prop:vertical-extension-trivial` (c), stated for an arbitrary chain. The
composites `ψ_n = x_{0,n}` of the steps are built here as isomorphisms by recursion on `n`, in place
of `lem:chain-composite-iso`. -/
theorem isIso_leg_zero {X : GlobularExtension} {c : ChainFrom extCat X} {Z : GlobularExtension}
    {d : c.CoconeAt Z} (hd : d.IsColimit)
    (hs : ∀ n : Nat, ∃ e : Iso (C := extCat) (c.obj n) (c.obj (n + 1)), e.hom = c.step n) :
    ∃ e : Iso (C := extCat) X Z, e.hom = d.leg 0 := by
  -- Step 1: the steps as isomorphisms `s_n`, and their composites `ψ_n = x_{0,n} : X ≅ X_n`.
  let s : (n : Nat) → Iso (C := extCat) (c.obj n) (c.obj (n + 1)) := fun n => Classical.choose (hs n)
  have hsn : ∀ n : Nat, (s n).hom = c.step n := fun n => Classical.choose_spec (hs n)
  let ψ : (n : Nat) → Iso (C := extCat) X (c.obj n) := fun n =>
    Nat.rec (motive := fun n => Iso (C := extCat) X (c.obj n)) (Iso.refl (C := extCat) X) (fun k ψk => ψk.trans (s k)) n
  -- Step 2: `d_n ∘ ψ_n = d_0`, by induction on `n`.
  have hdψ : ∀ n : Nat, extCat.comp (d.leg n) (ψ n).hom = d.leg 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show extCat.comp (d.leg (k + 1)) (extCat.comp (s k).hom (ψ k).hom) = d.leg 0
      rw [hsn k]
      exact Eq.trans (congrArg (fun t => extCat.comp t (ψ k).hom) (d.leg_step k)) ih
  -- Step 3: the inverses `ψ_n⁻¹` form a cocone with vertex `X`.
  let e : c.CoconeAt X :=
    { leg := fun n => (ψ n).inv
      leg_step := fun n => by
        show extCat.comp (extCat.comp (ψ n).inv (s n).inv) (c.step n) = (ψ n).inv
        rw [← hsn n]
        exact congrArg (fun t => extCat.comp (ψ n).inv t) (s n).inv_hom }
  -- Step 4: the morphism `m : Z → X` it gives is an inverse of `d_0`: `m ∘ d_0 = ψ_0⁻¹ = id`, and
  -- `d_0 ∘ m ∘ d_n = d_0 ∘ ψ_n⁻¹ = d_n` for every `n`, so `d_0 ∘ m = id` by the uniqueness in
  -- `def:chain-colimit`.
  obtain ⟨m, hm, _⟩ := hd X e
  have hmd : extCat.comp m (d.leg 0) = extCat.id X := hm 0
  have hdm : extCat.comp (d.leg 0) m = extCat.id Z := by
    refine hd.hom_ext _ _ (fun n => ?_)
    show extCat.comp (d.leg 0) (extCat.comp m (d.leg n)) = d.leg n
    have h₁ : extCat.comp (d.leg 0) (extCat.comp m (d.leg n)) = extCat.comp (d.leg 0) (ψ n).inv :=
      congrArg (fun t => extCat.comp (d.leg 0) t) (hm n)
    have h₂ : extCat.comp (d.leg 0) (ψ n).inv = extCat.comp (extCat.comp (d.leg n) (ψ n).hom) (ψ n).inv :=
      (congrArg (fun t => extCat.comp t (ψ n).inv) (hdψ n)).symm
    have h₃ : extCat.comp (d.leg n) (extCat.comp (ψ n).hom (ψ n).inv) = d.leg n :=
      congrArg (fun t => extCat.comp (d.leg n) t) (ψ n).hom_inv
    exact Eq.trans h₁ (Eq.trans h₂ h₃)
  exact ⟨⟨d.leg 0, m, hmd, hdm⟩, rfl⟩

/-- The leg at `0` of a chosen colimit of a chain of isomorphisms is an isomorphism: for presented
extensions `E_n` over `Θ` and cellular morphisms `ϖ_n : E_n → E_{n+1}` (the argument `σ`) whose
underlying morphisms of globular extensions are isomorphisms in `Ext`, the morphism of globular extensions underlying
the leg `E_0 → E_∞` of the chosen colimit (`def:chosen-chain-colimit`) is an isomorphism. It is
`isIso_leg_zero` for the chosen colimit cocone (`lem:chosen-chain-cocone`), and serves the proof of
`isIso_fromCoherator`. -/
theorem isIso_chosenColimLeg_zero (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1)))
    (hσ : ∀ n : Nat, ∃ e : Iso (C := extCat) (E n).ext (E (n + 1)).ext, e.hom = (σ n).map) :
    ∃ e : Iso (C := extCat) (E 0).ext (PresentedExt.chosenColim E σ).ext,
      e.hom = (PresentedExt.chosenColimLeg E σ 0).map := by
  refine isIso_leg_zero (PresentedExt.chosenColimCocone_isColimit E σ) (fun n => ?_)
  -- The chain of the chosen colimit (`ChainFrom.ofSteps`) defines its steps by cases on `n`, so the
  -- steps are matched with the `ϖ_n` (the argument `σ`) case by case.
  cases n with
  | zero => exact hσ 0
  | succ k => exact hσ (k + 1)

/-- **The morphism from `𝓐` is an isomorphism when no generator is adjoined** (blueprint
`prop:vertical-extension-trivial` (c)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ` whose
generators have the dimension property, `χ` an admissible contraction of `𝓐`, `P` a presentation of a morphism of
globular extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower whose filler data
`K_n = (I_n, p_n, h_n)` satisfy `I_n = ∅` for every `n ≥ 0`, and `s` an assignment of a globular sum structure to the
arity of every generator of `P`. Then there is an isomorphism `𝓐 → 𝓝(𝓜)` in the category `Ext` of globular extensions
whose forward morphism is the morphism of globular extensions underlying `υ_∞`. -/
theorem isIso_fromCoherator (hP : ∀ n : Nat, (P.tower.fillers n).Index → False) :
    ∃ e : Iso (C := extCat) 𝓐.ext (extension hΘ hA χ P s).ext, e.hom = (fromCoherator hΘ hA χ P s).map := by
  -- Step 1: every step `ϖ⁰_n` of `𝓝₀(𝓜)` adjoins exactly the fillers of filler data indexed by
  -- `I_n = ∅` (`lem:extended-steps` (a)), so it is an isomorphism.
  have h₁ : ∀ n : Nat, ∃ e : Iso (C := extCat) (extendedStage 𝓐 P s n).ext (extendedStage 𝓐 P s (n + 1)).ext,
      e.hom = (extendedStep 𝓐 P s n).map :=
    fun n => isIso_of_isFillingBy_empty (isFillingBy_extendedFillerData 𝓐 P s n) (hP n)
  -- Step 2: every step `ϖ_r` adjoins exactly the fillers of the due vertical pairs of `𝓝_r`
  -- (`def:vertical-step`, `lem:adjoin-pairs-map`), and these are indexed by the empty set: a due marked
  -- generator `(X, S)` has `X` not a formal coherence, against `stage_gen_formal`.
  have h₂ : ∀ r : Nat, ∃ e : Iso (C := extCat) (stage hΘ hA χ P s r).ext.ext (stage hΘ hA χ P s (r + 1)).ext.ext,
      e.hom = (stageStep hΘ hA χ P s r).map :=
    fun r => isIso_of_isFillingBy_empty
      ((stage hΘ hA χ P s r).ext.isFillingBy_adjoinPairsData ((stage hΘ hA χ P s r).duePairs hΘ hA))
      (fun (i : ((stage hΘ hA χ P s r).DueIndex hΘ)) => i.due.1 (stage_gen_formal hΘ hA χ P s hP r i.gen))
  -- Step 3: the legs `ϖ⁰_{0,∞}` and `ϖ_{0,∞}` are isomorphisms (`isIso_chosenColimLeg_zero`), and so is
  -- their composite `υ_∞ = ϖ_{0,∞} ∘ ϖ⁰_{0,∞}` (`def:vertical-extension-morphisms` (1)).
  obtain ⟨e₁, he₁⟩ := isIso_chosenColimLeg_zero (extendedStage 𝓐 P s) (extendedStep 𝓐 P s) h₁
  obtain ⟨e₂, he₂⟩ := isIso_chosenColimLeg_zero (fun r => (stage hΘ hA χ P s r).ext) (stageStep hΘ hA χ P s) h₂
  refine ⟨Iso.trans (C := extCat) e₁ e₂, ?_⟩
  show GlobularFunctor.comp e₂.hom e₁.hom = GlobularFunctor.comp (stageLeg hΘ hA χ P s 0).map (extendedLeg 𝓐 P s 0).map
  rw [he₁, he₂]
  rfl

end VerticalExt

end HomotopyHypothesis.Globular
