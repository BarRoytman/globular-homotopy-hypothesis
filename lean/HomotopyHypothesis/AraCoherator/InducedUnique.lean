import HomotopyHypothesis.AraCoherator.Induced

/-!
# The uniqueness half of the universal property of the standard Ara coherator

Let `Θ` and `C` be globular extensions, `β : Θ → C` a morphism of globular extensions and `χ` an
admissible contraction of `C`. This file proves that every morphism of globular extensions
`τ : 𝓕 → C` induced by `χ` over `β` is the induced morphism `ind_{β,χ}` (blueprint
`thm:std-ara-universal`, uniqueness half). On the way it proves `lem:induced-restrictions`: for
every `k ≥ 0`, the morphism `τ ∘ d_{k+1}` extends `τ ∘ d_k` along the step `σ_k`, carrying the
fillers `h` of the chosen filling to the prescribed fillers `ψ^{τ ∘ d_k}` (part (a)), and
`τ ∘ d_k = τ_k` (part (b)). Both labels belong to the section "The universal property of the
standard Ara coherator and the operations of a global contraction" (`sec:aracoherators-universal`).
The existence half of the theorem is `isInducedBy_induced`, in `Induced.lean`.

The proofs follow the blueprint, with two differences. First, the blueprint proof of
`lem:induced-restrictions` computes both sides of the condition of `def:induced-by` at a generator
`γ^∞_{k+1}(X_Q)` for an arbitrary morphism `𝓕 → C`, and shows that the condition implies that the
image of the filler `h_Q` is the prescribed filler. The formalization proves this implication at the
stage `𝓕_{k+1}` rather than at `𝓕`: the theorem `extends_of_output_stageNew` (Steps 2 and 3 of the
blueprint proof) takes an arbitrary morphism `𝓕_{k+1} → C` that sends the output of each generator
adjoined at stage `k + 1` to the value of `χ` at the image of its pair. The theorem
`extends_comp_stageLeg` then carries the condition of `def:induced-by` from `𝓕` to `𝓕_{k+1}` along
`d_{k+1}` (Step 1 and part (a)). The converse implication, which the existence half of the blueprint
proof of `thm:std-ara-universal` proves, is `repCompareCell_output_stageNew` in `Induced.lean`. The
sentence of Step 3 saying that the image of a cocone along a composite morphism is the iterated
image is the theorem `mapCocone_comp_mapCocone`. Second, condition (ii) of `def:extends` composes
the image of each filler with a transport morphism (`rem:extends-transport`). In this file every
such transport comes from an equation of objects that holds by definition, and the proofs remove it.

The main declarations are `eq_induced`, `comp_stageLeg_eq_inducedStage` and `extends_comp_stageLeg`.

## Background

The stages `𝓕_k` of the standard Ara coherator over `Θ` (`stage Θ k`, `def:std-ara-stages`) are
presented extensions over `Θ` with `𝓕_0 = Θ` and `𝓕_{k+1} = 𝓕_k⟦Adm(𝓕_k)⟧`. The step
`(σ_k, γ_k) : 𝓕_k → 𝓕_{k+1}` (`stageHom Θ k`) adjoins one generator `X_Q` (`stageNew Θ k Q`) for
each admissible pair `Q = (U, n, y, y')` of `𝓕_k` (`AdmissiblePair`, `def:admissible-pair`): a table
`U`, a number `n ≥ 0` and parallel `n`-cells `y`, `y'` of `D^U_{𝓕_k}` with `dim U ≤ n + 1`. The
standard Ara coherator `𝓕` (`standard Θ`, `def:std-ara-coherator`) is the chosen colimit of the
stages, with legs `(d_k, γ^∞_k) : 𝓕_k → 𝓕` (`stageLeg Θ k`) and base `λ = d_0`. All of these are
defined in `AraCoherator/Stages.lean`. A generator `X` of arity table `U` and dimension `n` of a
presented extension `E` has an output `φ_X` (`E.output X`), an `(n + 1)`-cell of `D^U_E`.

The step `σ_k` carries filler data (`PresentedExt.adjoinPairsData`, in
`PresentedComplexes/AdjoinPairs.lean`, `def:adjoin-pairs-map`) whose filler at `Q` is an `(n + 1)`-cell
`h_Q` of `𝓕_{k+1}`. For a morphism `G : 𝓕_k → D` and a family `ψ` of fillers along `G` for these
data, a morphism `ρ : 𝓕_{k+1} → D` extends `G` along `σ_k`, carrying `h` to `ψ` (`Extends`, in
`Cellular/Filling.lean`, `def:extends`), if `ρ ∘ σ_k = G` and `ρ(h_Q) = ψ_Q` for every `Q`.

For a morphism of globular extensions `σ : E → E'`, a table `U` and a cell `z` of `D^U_E`, the image
`σ(z)` is a cell of `D^U_{E'}` (`repCompareCell σ U z`, in `PresentedComplexes/RepCellImage.lean`,
`def:repcell-image`). The image `σ_* c` of a cocone `c` under `ι ∘ Δ_U` with vertex `Z`
(`GlobularFunctor.mapCocone`, `def:image-cocone`) has vertex `σ(Z)` and legs `σ(c_X)`. Write `c^E_U`
for the chosen globular sum of `U` in `E` and `ζ_{c,c'}` for the comparison of globular sums
(`sumCompare`, `def:globular-sum-comparison`).

An admissible contraction `χ` of `C` (`AdmissibleContraction`, `def:admissible-contraction`) assigns
to every table `U`, every `n ≥ 0` and every admissible pair `(y, y')` of `n`-cells of `D^U_C` a
filler `χ_U(y, y')`; in Lean the value also takes the proof of admissibility as an argument. The
following are defined in `AraCoherator/Induced.lean`. A morphism `τ : 𝓕 → C` is induced by `χ` over
`β` (`IsInducedBy β χ τ`, `def:induced-by`) if `τ ∘ λ = β` and `τ(φ_X) = χ_U(τ(s φ_X), τ(t φ_X))`
for every generator `X` of `𝓕` of arity table `U`. For a morphism `τ : 𝓕_k → C`, the prescribed
fillers along `τ` (`inducedFillers χ k τ`, `def:induced-stage-morphisms` (1)) are

  `ψ^τ_Q = ζ_{c^C_U, τ_*(λ_{k*} c^Θ_U)}(χ_U(τ(y), τ(y')))`.

The morphisms `τ_k : 𝓕_k → C` (`inducedStage β χ k`) are defined by recursion on `k`: `τ_0 = β`, and
`τ_{k+1}` extends `τ_k` along `σ_k`, carrying `h` to `ψ^{τ_k}`. The induced morphism `ind_{β,χ}`
(`induced β χ`) is the morphism out of the chosen colimit whose composite with each leg `d_k` is
`τ_k`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ C : GlobularExtension}

namespace AraCoherator

/-- Images of cocones along composites. For morphisms of globular extensions `λ : Θ → E`,
`ρ : E → E'` and `σ : E' → D` (the arguments `base`, `𝓕` and `σ`) and a cocone `s` under
`ι ∘ Δ_T` in `Θ`, the image cocones `(σ ∘ ρ)_*(λ_* s)` and `σ_*((ρ ∘ λ)_* s)` are equal. Both have
the vertex `σ(ρ(λ(Z)))`, and their legs agree by `lem:image-cell-composite` (2), applied twice. It
is the sentence of Step 3 of the proof of `lem:induced-restrictions` saying that the image of a
cocone along a composite morphism is the iterated image. It has no blueprint node of its
own. -/
theorem mapCocone_comp_mapCocone {E E' D : GlobularExtension} (σ : GlobularFunctor E' D)
    (F : GlobularFunctor E E') (base : GlobularFunctor Θ E) {T : Table}
    (s : Cocone (Functor.comp Θ.incl T.functor)) :
    (GlobularFunctor.comp σ F).mapCocone (base.mapCocone s)
      = σ.mapCocone ((GlobularFunctor.comp F base).mapCocone s) := by
  refine Cocone.ext _ _ rfl (fun X => ?_)
  have h1 : (GlobularFunctor.comp σ F).cell (base.cell (s.leg X))
      = σ.cell (F.cell (base.cell (s.leg X))) :=
    GlobularFunctor.comp_cell σ F (base.cell (s.leg X))
  have h2 : (GlobularFunctor.comp F base).cell (s.leg X) = F.cell (base.cell (s.leg X)) :=
    GlobularFunctor.comp_cell F base (s.leg X)
  refine Eq.trans (D.cat.id_comp _) ?_
  exact Eq.trans h1 (congrArg σ.cell h2).symm

/-- Extensions from the outputs of the generators adjoined at one stage. Let `χ` be an
admissible contraction of `C`, `k ≥ 0`, and `τ' : 𝓕_{k+1} → C` and `G : 𝓕_k → C` morphisms of
globular extensions with `τ' ∘ σ_k = G`. Suppose that for every admissible pair
`Q = (U, n, y, y')` of `𝓕_k`, the output of the generator `X_Q` adjoined at stage `k + 1`
satisfies `τ'(φ_{X_Q}) = χ_U(G(y), G(y'))` in `D^U_C`. Then `τ'` extends `G` along `σ_k`, carrying
the fillers `h` of the chosen filling to the prescribed fillers `ψ^G`.

It is the direction of Steps 2 and 3 of the proof of `lem:induced-restrictions` that the uniqueness
half needs, stated at the stage `𝓕_{k+1}`. The morphism `τ'` is the argument `σ` and the pair `Q`
is the argument `P`; the letter `σ` is kept for the steps `σ_k`. It has no blueprint node of its
own. -/
theorem extends_of_output_stageNew (χ : AdmissibleContraction C) (k : Nat)
    (σ : GlobularFunctor (stage Θ (k + 1)).ext C) (G : GlobularFunctor (stage Θ k).ext C)
    (hG : GlobularFunctor.comp σ (stageHom Θ k).map = G)
    (hout : ∀ P : AdmissiblePair (stage Θ k).ext,
      repCompareCell σ P.table ((stage Θ (k + 1)).output (stageNew Θ k P))
        = (χ P.table P.dim (repCompareCell G P.table P.src) (repCompareCell G P.table P.tgt)
            (P.admissible.repCompareCell G)).cell) :
    Extends ((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs) (inducedFillers χ k G) σ := by
  subst hG
  refine ⟨rfl, fun P => ?_⟩
  -- Step 1: condition (ii) of def:extends composes `τ'(h_Q)` with the transport morphism of an
  -- equation of objects that holds by definition (rem:extends-transport); remove it.
  have h1 : C.cat.comp (eqToHom (Functor.obj_eq_of_eq (rfl : Functor.comp σ.functor
        (stageHom Θ k).map.functor = (GlobularFunctor.comp σ (stageHom Θ k).map).functor)
        (((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).pair P).obj))
      (σ.cell (((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell)
      = σ.cell (((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell :=
    Eq.trans (congrArg (fun t => C.cat.comp t _) (eqToHom_of_refl _)) (C.cat.id_comp _)
  refine Eq.trans h1 ?_
  -- Step 2: by the hypothesis on outputs, `ψ^G_Q = ζ_{c^C_U, G_*(λ_{k*} c^Θ_U)}(τ'(φ_{X_Q}))`.
  have h2 : (inducedFillers χ k (GlobularFunctor.comp σ (stageHom Θ k).map) P).cell
      = (sumCompare (chosenCocone_isColimit C P.table)
          ((GlobularFunctor.comp σ (stageHom Θ k).map).mapCocone
            ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone))).app _
          (repCompareCell σ P.table ((stage Θ (k + 1)).output (stageNew Θ k P))) :=
    congrArg (fun t => (sumCompare (chosenCocone_isColimit C P.table)
          ((GlobularFunctor.comp σ (stageHom Θ k).map).mapCocone
            ((stage Θ k).base.mapCocone (GlobularSumOn.chosen Θ P.table).cocone))).app _ t)
      (hout P).symm
  refine Eq.trans ?_ h2.symm
  -- Step 3: since `G = τ' ∘ σ_k`, the cocone `G_*(λ_{k*} c^Θ_U)` is `τ'_* c` with
  -- `c = (σ_k ∘ λ_k)_* c^Θ_U`, a globular sum of `U` in `𝓕_{k+1}` (`mapCocone_comp_mapCocone`).
  have hcomp : ∀ c c' : Cocone (Functor.comp C.incl P.table.functor), c = c' →
      ∀ x : (tableRep C P.table).val.Cell (P.dim + 1),
        HEq ((sumCompare (chosenCocone_isColimit C P.table) c).app _ x)
          ((sumCompare (chosenCocone_isColimit C P.table) c').app _ x) := by
    intro c c' h x
    subst h
    rfl
  have h3 := hcomp _ _ (mapCocone_comp_mapCocone σ (stageHom Θ k).map (stage Θ k).base
      (GlobularSumOn.chosen Θ P.table).cocone)
    (repCompareCell σ P.table ((stage Θ (k + 1)).output (stageNew Θ k P)))
  refine Eq.trans ?_ (eq_of_heq h3).symm
  -- Step 4 (Step 2 of the blueprint proof): by lem:repcell-image-sum-comparison,
  -- `ζ_{c^C_U, τ'_* c}(τ'(φ_{X_Q}))` is the image under `τ'` of `ζ_{c̄, c}(φ_{X_Q})`, with
  -- `c̄ = c^{𝓕_{k+1}}_U`. It remains to show `h_Q = ζ_{c̄, c}(φ_{X_Q})`.
  refine Eq.trans ?_ (sumCompare_repCompareCell σ
    ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
      (GlobularSumOn.chosen Θ P.table).isColimit) _).symm
  refine congrArg σ.cell ?_
  -- Step 5: the output is `φ_{X_Q} = ζ_{c, c̄}(h_Q)` (def:presented-adjoin-generators (2)), and
  -- `ζ_{c̄, c} ∘ ζ_{c, c̄} = ζ_{c, c}` is the identity (lem:globular-sum-comparison (b)).
  have hback : ∀ x : (stage Θ (k + 1)).ext.Cell (P.dim + 1)
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).obj
        (GlobularSumOn.chosen Θ P.table).cocone.pt),
      (sumCompare (chosenCocone_isColimit (stage Θ (k + 1)).ext P.table)
          ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone
            (GlobularSumOn.chosen Θ P.table).cocone)).app _
        ((sumCompare ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
            (GlobularSumOn.chosen Θ P.table).isColimit)
          (chosenCocone (stage Θ (k + 1)).ext P.table)).app _ x) = x := by
    intro x
    have h := PresheafHom.congr_app (sumCompare_comp
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
        (GlobularSumOn.chosen Θ P.table).isColimit)
      (chosenCocone_isColimit (stage Θ (k + 1)).ext P.table)
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone
        (GlobularSumOn.chosen Θ P.table).cocone)) _ x
    exact Eq.trans h (PresheafHom.congr_app (sumCompare_self
      ((GlobularFunctor.comp (stageHom Θ k).map (stage Θ k).base).mapCocone_isColimit
        (GlobularSumOn.chosen Θ P.table).isColimit)) _ x)
  refine Eq.trans ?_ (hback _).symm
  -- Step 6: the description of `φ_{X_Q}` composes `h_Q` with the transport morphism of an equation
  -- of objects that holds by definition; remove it.
  exact (Eq.trans (congrArg (fun t => (stage Θ (k + 1)).ext.cat.comp t
      (((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs).filler P).cell)
      (eqToHom_of_refl _)) ((stage Θ (k + 1)).ext.cat.id_comp _)).symm

/-- **The restrictions of an induced morphism to the stages**, part (a) (blueprint
`lem:induced-restrictions` (a)). Let `Θ` and `C` be globular extensions, `χ` an admissible
contraction of `C` and `τ : 𝓕 → C` a morphism of globular extensions that satisfies the second
condition of `def:induced-by`: `τ(φ_X) = χ_U(τ(s(φ_X)), τ(t(φ_X)))` for every table `U`, every
`m ≥ 0` and every generator `X ∈ Gen^𝓕_{U,m}`. For every `k ≥ 0`, the morphism `τ ∘ d_{k+1}`
extends `τ ∘ d_k` along the step `σ_k`, carrying the fillers `h` of the chosen filling to the
prescribed fillers `ψ^{τ ∘ d_k}`. -/
theorem extends_comp_stageLeg (χ : AdmissibleContraction C)
    {τ : GlobularFunctor (standard Θ).ext C}
    (hτ : ∀ (U : Table) (m : Nat) (X : (standard Θ).Gen U m),
      repCompareCell τ U ((standard Θ).output X)
        = (χ U m (repCompareCell τ U ((tableRep (standard Θ).ext U).val.src ((standard Θ).output X)))
            (repCompareCell τ U ((tableRep (standard Θ).ext U).val.tgt ((standard Θ).output X)))
            ((isAdmissiblePair_src_tgt_output X).repCompareCell τ)).cell)
    (k : Nat) :
    Extends ((stage Θ k).adjoinPairsData (stage Θ k).admissiblePairs)
      (inducedFillers χ k (GlobularFunctor.comp τ (stageLeg Θ k).map))
      (GlobularFunctor.comp τ (stageLeg Θ (k + 1)).map) := by
  -- Condition (i) of def:extends: `τ ∘ d_{k+1} ∘ σ_k = τ ∘ d_k`, since `d_{k+1} ∘ σ_k = d_k`
  -- (lem:presented-colimit-steps). It remains to check the hypothesis of
  -- `extends_of_output_stageNew` at each admissible pair `Q = (U, n, y, y')` of `𝓕_k`.
  have hG : GlobularFunctor.comp (GlobularFunctor.comp τ (stageLeg Θ (k + 1)).map) (stageHom Θ k).map
      = GlobularFunctor.comp τ (stageLeg Θ k).map :=
    congrArg (GlobularFunctor.comp τ) (stageLeg_map_succ k)
  refine extends_of_output_stageNew χ k _ _ hG (fun P => ?_)
  -- Step 1 of the blueprint proof: the generator `X = γ^∞_{k+1}(X_Q)` of `𝓕` has the output
  -- `φ_X = d_{k+1}(φ_{X_Q})` (def:presented-hom), with source `d_k(y)` and target `d_k(y')`
  -- (lem:std-ara-stage-generators (a), lem:repcell-image-faces (a), lem:repcell-image-compose (b)).
  have hout : (standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k P))
      = repCompareCell (stageLeg Θ (k + 1)).map P.table ((stage Θ (k + 1)).output (stageNew Θ k P)) :=
    PresentedExt.Hom.output_gen_eq (stageLeg Θ (k + 1)) (stageNew Θ k P)
  have hface : ∀ z : (tableRep (stage Θ k).ext P.table).val.Cell P.dim,
      repCompareCell (stageLeg Θ (k + 1)).map P.table (repCompareCell (stageHom Θ k).map P.table z)
        = repCompareCell (stageLeg Θ k).map P.table z := by
    intro z
    refine Eq.trans (repCompareCell_comp (stageHom Θ k).map (stageLeg Θ (k + 1)).map P.table z).symm ?_
    exact congrArg (fun G => repCompareCell G P.table z) (stageLeg_map_succ k)
  have hsrc : (tableRep (standard Θ).ext P.table).val.src
        ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k P)))
      = repCompareCell (stageLeg Θ k).map P.table P.src := by
    rw [hout]
    refine Eq.trans (repCompareCell_src (stageLeg Θ (k + 1)).map P.table _).symm ?_
    rw [src_output_stageNew k P]
    exact hface P.src
  have htgt : (tableRep (standard Θ).ext P.table).val.tgt
        ((standard Θ).output ((stageLeg Θ (k + 1)).gen (stageNew Θ k P)))
      = repCompareCell (stageLeg Θ k).map P.table P.tgt := by
    rw [hout]
    refine Eq.trans (repCompareCell_tgt (stageLeg Θ (k + 1)).map P.table _).symm ?_
    rw [tgt_output_stageNew k P]
    exact hface P.tgt
  -- Part (a) of the blueprint proof: the condition of def:induced-by at `X`, read along `d_{k+1}`
  -- by lem:repcell-image-compose (b). The two values of `χ` agree because their pairs of cells are
  -- equal: the value does not depend on the proof of admissibility
  -- (`AdmissibleContraction.cell_congr`).
  have hX := hτ P.table P.dim ((stageLeg Θ (k + 1)).gen (stageNew Θ k P))
  refine Eq.trans (repCompareCell_comp (stageLeg Θ (k + 1)).map τ P.table _) ?_
  refine Eq.trans (congrArg (repCompareCell τ P.table) hout.symm) ?_
  refine Eq.trans hX (χ.cell_congr P.table P.dim ?_ ?_ _ _)
  · refine Eq.trans (congrArg (repCompareCell τ P.table) hsrc) ?_
    exact (repCompareCell_comp (stageLeg Θ k).map τ P.table P.src).symm
  · refine Eq.trans (congrArg (repCompareCell τ P.table) htgt) ?_
    exact (repCompareCell_comp (stageLeg Θ k).map τ P.table P.tgt).symm

/-- **The restrictions of an induced morphism to the stages**, part (b) (blueprint
`lem:induced-restrictions` (b)). Let `Θ` and `C` be globular extensions, `β : Θ → C` a morphism of
globular extensions, `χ` an admissible contraction of `C` with morphisms `τ_k : 𝓕_k → C`, and
`τ : 𝓕 → C` a morphism of globular extensions induced by `χ` over `β`. Then `τ ∘ d_k = τ_k` for
every `k ≥ 0`. The proof is by induction on `k`. -/
theorem comp_stageLeg_eq_inducedStage (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C)
    {τ : GlobularFunctor (standard Θ).ext C} (hτ : IsInducedBy β χ τ) :
    ∀ k : Nat, GlobularFunctor.comp τ (stageLeg Θ k).map = inducedStage β χ k
  -- The base case: `λ = d_0` by definition, so this is the first condition of def:induced-by.
  | 0 => hτ.left
  | k + 1 => by
    -- The induction step: by part (a) and the induction hypothesis, `τ ∘ d_{k+1}` extends `τ_k`
    -- along `σ_k`, carrying `h` to `ψ^{τ_k}`; so does `τ_{k+1}` (lem:induced-stages (a)), and the
    -- uniqueness clause of def:is-filling-by for `σ_k` (lem:adjoin-pairs-map) identifies the two.
    have ih := comp_stageLeg_eq_inducedStage β χ hτ k
    have hext := extends_comp_stageLeg χ hτ.right k
    rw [ih] at hext
    exact (((stage Θ k).isFillingBy_adjoinPairsData (stage Θ k).admissiblePairs) C
      (inducedStage β χ k) (inducedFillers χ k (inducedStage β χ k))).right _ _ hext
      (inducedStage_extends β χ k)

/-- **The universal property of the standard Ara coherator**, uniqueness half (blueprint
`thm:std-ara-universal`). Let `Θ` and `C` be globular extensions, `β : Θ → C` a morphism of globular
extensions and `χ` an admissible contraction of `C`. Every morphism of globular extensions
`τ : 𝓕 → C` induced by `χ` over `β` is equal to `ind_{β,χ}`. The existence half is
`isInducedBy_induced`, in `Induced.lean`. -/
theorem eq_induced (β : GlobularFunctor Θ C) (χ : AdmissibleContraction C)
    {τ : GlobularFunctor (standard Θ).ext C} (hτ : IsInducedBy β χ τ) : τ = induced β χ := by
  -- Morphisms out of the chosen colimit of the stages are determined by their composites with
  -- the legs (lem:chosen-chain-cocone, lem:chain-colimit-hom-ext), and
  -- `τ ∘ d_n = τ_n = ind_{β,χ} ∘ d_n` by lem:induced-restrictions (b) and lem:induced-stages (b).
  refine (PresentedExt.chosenColimCocone_isColimit (stage Θ) (stageHom Θ)).hom_ext _ _ (fun n => ?_)
  cases n with
  | zero =>
    exact Eq.trans (comp_stageLeg_eq_inducedStage β χ hτ 0) (induced_comp_stageLeg β χ 0).symm
  | succ n =>
    exact Eq.trans (comp_stageLeg_eq_inducedStage β χ hτ (n + 1))
      (induced_comp_stageLeg β χ (n + 1)).symm

end AraCoherator

end HomotopyHypothesis.Globular
