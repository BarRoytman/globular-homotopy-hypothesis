import HomotopyHypothesis.VerticalExtension.ExtendedCoherator
import HomotopyHypothesis.PresentedComplexes.Steps
import HomotopyHypothesis.PresentedComplexes.Injective
import HomotopyHypothesis.AraCoherator.ChosenPersist

/-!
# The proper faces of the outputs of the generators of `M`

Let `λ : Θ → M` be a morphism of globular extensions, `P` a presentation of `λ` as a relative cellular morphism, with
stages `M_ℓ`, steps `F_ℓ` and filler data `K_ℓ = (I_ℓ, p_ℓ, h_ℓ)`, and let `s` be a family of globular sum structures
`s_g`, of tables `T_g`, on the arities `a_g` of the generators `g` of `P`. As in the blueprint, `M` also denotes the
presented extension of `(P, s)` and `M_ℓ` its stage `ℓ`. This file proves `lem:extended-generator-faces` (section
`sec:verticalext-extended`). Let `Θ` be a globular completion and `g` a generator of `M`. Every proper face of the
output `φ_g` is over the generators of `M` of level less than `lev(g)` (part (a), `isOver_face_output_relCellular`), and
every proper face of the output `φ_{i g}` of the image of `g` in the extension `N_0(M)` of a presented extension `𝓐`
over `Θ` by `M` is over the generators `i g'` with `g'` a generator of `M` of level less than `lev(g)` (part (b),
`isOver_face_output_inclusion`). Part (b) is the case of the stage `0` in the proof of `prop:vertical-bounds`.

The proof follows the blueprint. Step 2 of the proof of part (a), which writes the source and the target of the output
`ψ^{ℓ+1}_j` of the new generator `j` of `M_{ℓ+1}` as values of the comparison morphism `ζ^{F_ℓ}_T`, is the separate
theorem `towerStage_restrictCell_output_new`. It is a fact about the stages of a presentation alone, the argument of
`thm:presented-adjoin` (c) carried out for the steps of `P`, and has no blueprint node of its own.

## Background

The presented extension of `(P, s)` is `PresentedExt.ofRelCellular base P s` (`def:presented-of-relcellular`, in
`PresentedComplexes/Presented.lean`): the globular extension `M` with the base `λ` and one generator for each generator
`g` of `P`, of arity table `T_g`. Its set of generators of arity table `T` and dimension `n` is
`PresentedExt.RelCellularGen P s T n`, and `g.level` (`PresentedExt.RelCellularGen.level`, in `ExtendedStages.lean`) is
the level `lev(g)` of the generator of `P` that `g` comes from (`def:generator-level`). The presented extension `𝓐`
extended by `M`, written `N_0(M)`, is `extendedCoherator 𝓐 P s`, and the inclusion `i : M → N_0(M)` is
`extendedInclusion 𝓐 P s` (`def:extended-coherator`, `def:extended-inclusion`, in `ExtendedCoherator.lean`). A globular
extension `Θ` is a globular completion (`IsCompletion Θ`, `def:completion`) if for every globular extension `E` there is
a morphism `Θ → E` and every two such morphisms are joined by exactly one two-cell.

In the code, `base` is `λ`; `P.tower.chain.obj ℓ` and `P.tower.chain.step ℓ` are the globular extension of `M_ℓ` and
the step `F_ℓ`; `P.tower.fillers ℓ` is `K_ℓ`, with `.pair j` the pair `p_{ℓ,j}` and `.filler j` the filler `h_{ℓ,j}`.
For `j ∈ I_ℓ`, the new generator `j` of `M_{ℓ+1}` is `PresentedExt.TowerStageGen.new j`, and its output `ψ^{ℓ+1}_j`,
the filler `h_{ℓ,j}` read in `D^{T_{(ℓ,j)}}_{M_{ℓ+1}}` through the image of `s_{(ℓ,j)}`, is
`PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j)` (`def:tower-stage-generators`, in
`PresentedComplexes/TowerStageGen.lean`).

A cell `x` of a model of a presented extension `E` is over a set `H` of generators of `E` (`PresentedExt.IsOver`,
`def:subterm` (3), in `PresentedComplexes/Subterms.lean`) if `X ∈ H` for every generator `X` of `E` and every morphism
`f` such that the generated cell `X[f]` is a subterm of `x`; the set `H` is given as a predicate on each set of
generators, and a `k`-cell `x` is passed as the pair `⟨k, x⟩`. For an `(n+1)`-cell `x` of a presheaf `Y` and `k < n + 1`
(the proof `hk`), `gsFace (globCells Y) hk ε x` is the face of `x` with label `ε` in dimension `k` (`def:gs-faces`), so
a statement for every such `k` and both labels is a statement about every proper face of `x`. The comparison morphism
`ζ^σ_T : D^T_E → σ^* D^T_{E'}` along a morphism of globular extensions `σ` is `repCompare σ T`
(`def:representable-comparison`), and `Presheaf.cellOfRestrict σ Y` reads a cell of the restriction `σ^* Y` as a cell of
`Y` (`def:cell-to-restrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (𝓐 : PresentedExt Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- The source and the target of the output of a new generator of a stage, as values of the comparison morphism of
the step. Let `ℓ ≥ 0`, `j ∈ I_ℓ` and `e` a label, let `T = T_{(ℓ,j)}` and let `n` be the dimension of the pair
`p_{ℓ,j}`. The face with label `e` in dimension `n` of the output `ψ^{ℓ+1}_j` of the new generator `j` of `M_{ℓ+1}`
is `ζ^{F_ℓ}_T(z)`, read in `D^T_{M_{ℓ+1}}`, for some `n`-cell `z` of `D^T_{M_ℓ}`. This is Step 2 of the proof of
`lem:extended-generator-faces` (a), with no blueprint node of its own. The cell `z` is the source of `p_{ℓ,j}` for
`e = σ` and its target for `e = τ`, moved to the object `F_{<ℓ}(a_{(ℓ,j)})` and read in `D^T_{M_ℓ}` through the image
of `s_{(ℓ,j)}` under `F_{<ℓ}`. In the statement, `restrictCell e x` is the face with label `e` in dimension `n` of an
`(n+1)`-cell `x`. -/
theorem towerStage_restrictCell_output_new (ℓ : Nat) (j : (P.tower.fillers ℓ).Index) (e : Globe.Face) :
    ∃ z : (tableRep (P.tower.chain.obj ℓ) (s ⟨ℓ, j⟩).table).val.Cell ((P.tower.fillers ℓ).pair j).dim,
      (tableRep (P.tower.chain.obj (ℓ + 1)) (s ⟨ℓ, j⟩).table).val.restrictCell e
          (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))
        = Presheaf.cellOfRestrict (P.tower.chain.step ℓ) _
            ((repCompare (P.tower.chain.step ℓ) (s ⟨ℓ, j⟩).table).app _ z) := by
  have ha : ∀ i, ((P.tower.fillers ℓ).pair i).obj
      = (PresentedExt.towerStage P s ℓ).base.obj (P.genArity ⟨ℓ, i⟩) :=
    PresentedExt.towerStage_pair_obj P ℓ
  -- Step 1: let `c` be an `n`-cell at the object of `p_{ℓ,j}` whose image under `F_ℓ` is the face with label `e` of
  -- the filler `h_{ℓ,j}`. Then `z` is `c` moved to `F_{<ℓ}(a_{(ℓ,j)})` (the cell `w`) and read in `D^T_{M_ℓ}`.
  have hface : ∀ c : (P.tower.chain.obj ℓ).Cell ((P.tower.fillers ℓ).pair j).dim
        ((P.tower.fillers ℓ).pair j).obj,
      (P.tower.chain.obj (ℓ + 1)).cellT
          ((P.tower.chain.obj (ℓ + 1)).restrict ((P.tower.fillers ℓ).filler j).cell e)
        = (P.tower.chain.obj (ℓ + 1)).cellT ((P.tower.chain.step ℓ).cell c) →
      ∃ z : (tableRep (P.tower.chain.obj ℓ) (s ⟨ℓ, j⟩).table).val.Cell ((P.tower.fillers ℓ).pair j).dim,
        (tableRep (P.tower.chain.obj (ℓ + 1)) (s ⟨ℓ, j⟩).table).val.restrictCell e
            (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))
          = Presheaf.cellOfRestrict (P.tower.chain.step ℓ) _
              ((repCompare (P.tower.chain.step ℓ) (s ⟨ℓ, j⟩).table).app _ z) := by
    intro c hc
    let w := (P.tower.chain.obj ℓ).cat.comp (eqToHom (ha j)) c
    let z := (sumCompare ((PresentedExt.towerStage P s ℓ).base.mapCocone_isColimit (s ⟨ℓ, j⟩).isColimit)
      (chosenCocone (P.tower.chain.obj ℓ) (s ⟨ℓ, j⟩).table)).app _ w
    -- Step 2: the comparisons between the image of `s_{(ℓ,j)}` under `F_{<ℓ}` and the chosen cocone of `T` in `M_ℓ`
    -- are inverse to each other (`lem:globular-sum-comparison` (b)), so the comparison back carries `z` to `w`.
    have hcomp : (sumCompare (chosenCocone_isColimit (P.tower.chain.obj ℓ) (s ⟨ℓ, j⟩).table)
        ((PresentedExt.towerStage P s ℓ).base.mapCocone (s ⟨ℓ, j⟩).cocone)).app _ z = w :=
      Eq.trans (PresheafHom.congr_app (sumCompare_comp
          ((PresentedExt.towerStage P s ℓ).base.mapCocone_isColimit (s ⟨ℓ, j⟩).isColimit)
          (chosenCocone_isColimit (P.tower.chain.obj ℓ) (s ⟨ℓ, j⟩).table)
          ((PresentedExt.towerStage P s ℓ).base.mapCocone (s ⟨ℓ, j⟩).cocone)) _ w)
        (PresheafHom.congr_app (sumCompare_self
          ((PresentedExt.towerStage P s ℓ).base.mapCocone_isColimit (s ⟨ℓ, j⟩).isColimit)) _ w)
    -- Step 3: the face of `h_{ℓ,j}` is the image of `w` under `F_ℓ`, as cells packaged with their objects
    -- (`rem:packaged-cells`).
    have hw : (P.tower.chain.obj ℓ).cellT c = (P.tower.chain.obj ℓ).cellT w :=
      cellT_eq_of_eqToHom (ha j) c w rfl
    have hz : (P.tower.chain.obj (ℓ + 1)).cellT
          ((P.tower.chain.obj (ℓ + 1)).restrict ((P.tower.fillers ℓ).filler j).cell e)
        = (P.tower.chain.obj (ℓ + 1)).cellT ((P.tower.chain.step ℓ).cell
            ((sumCompare (chosenCocone_isColimit (P.tower.chain.obj ℓ) (s ⟨ℓ, j⟩).table)
              ((PresentedExt.towerStage P s ℓ).base.mapCocone (s ⟨ℓ, j⟩).cocone)).app _ z)) := by
      refine Eq.trans hc (Eq.trans ((P.tower.chain.step ℓ).cellT_congr hw) ?_)
      exact congrArg (fun t => (P.tower.chain.obj (ℓ + 1)).cellT ((P.tower.chain.step ℓ).cell t)) hcomp.symm
    -- Step 4: the output `ψ^{ℓ+1}_j` is the output of `j` in the extension of `M_ℓ` by `K_ℓ`
    -- (`def:presented-adjoin-generators`), whose faces `adjoinOutput_restrictCell` computes.
    exact ⟨z, (PresentedExt.towerStage P s ℓ).adjoinOutput_restrictCell (P.tower.fillers ℓ)
      (fun i => P.genArity ⟨ℓ, i⟩) (fun i => s ⟨ℓ, i⟩) ha j e z hz⟩
  -- Step 5: `h_{ℓ,j}` fills the image pair `F_ℓ(p_{ℓ,j})`, so its source and target are the images under `F_ℓ` of
  -- the source and the target of `p_{ℓ,j}`.
  cases e with
  | sigma =>
    exact hface ((P.tower.fillers ℓ).pair j).src
      (congrArg (fun t => (P.tower.chain.obj (ℓ + 1)).cellT t) ((P.tower.fillers ℓ).filler j).is_filler.left)
  | tau =>
    exact hface ((P.tower.fillers ℓ).pair j).tgt
      (congrArg (fun t => (P.tower.chain.obj (ℓ + 1)).cellT t) ((P.tower.fillers ℓ).filler j).is_filler.right)

/-- **The proper faces of the outputs of the generators of `M`**, part (a) (blueprint `lem:extended-generator-faces`
(a)). Let `Θ` be a globular completion, `λ : Θ → M` a morphism of globular extensions, `P` a presentation of `λ` as a
relative cellular morphism and `s` a family of globular sum structures on the arities of the generators of `P`. Let `g`
be a generator of `M` of arity table `T` and dimension `n`. Then for every `k < n + 1` and every label `ε`, the face
with label `ε` in dimension `k` of the output `φ_g`, an `(n+1)`-cell of `D^T_M`, is over the set of the generators `g'`
of `M` with `lev(g') < lev(g)`. -/
theorem isOver_face_output_relCellular (hΘ : IsCompletion Θ) {T : Table} {n : Nat}
    (g : PresentedExt.RelCellularGen P s T n) {k : Nat} (hk : k < n + 1) (ε : Globe.Face) :
    (PresentedExt.ofRelCellular base P s).IsOver (fun _ _ g' => g'.level < g.level)
      (⟨k, gsFace (globCells (tableRep M T).val) hk ε ((PresentedExt.ofRelCellular base P s).output g)⟩ :
        Σ i : Nat, (tableRep M T).val.Cell i) := by
  -- Step 1 of the blueprint proof: `g` comes from the generator `(a, j)` of `P`, of level `a`, and the leg
  -- `λ_{a+1}` (here `μ`) sends the new generator `j` of `M_{a+1}` to `g`. The step `F_a` is `σ`.
  cases g with
  | mk r =>
  cases r with
  | mk a j =>
  let μ := PresentedExt.towerStageLeg P s (a + 1)
  let σ := (PresentedExt.towerStageStep P s a).toHom
  -- So `φ_g = ζ^{λ_{a+1}}_T(ψ^{a+1}_j)` (`lem:tower-stage-leg` (2)), and the face of `φ_g` is the value of
  -- `ζ^{λ_{a+1}}_T` at the face of `ψ^{a+1}_j` of the same dimension and label (`lem:cell-to-restrict-globe`).
  have hout : (PresentedExt.ofRelCellular base P s).output (PresentedExt.RelCellularGen.mk ⟨a, j⟩)
      = Presheaf.cellOfRestrict μ.map (tableRep M (s ⟨a, j⟩).table).val
          ((repCompare μ.map (s ⟨a, j⟩).table).app _
            (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))) :=
    μ.output_gen (PresentedExt.TowerStageGen.new j)
  have hface : gsFace (globCells (tableRep M (s ⟨a, j⟩).table).val) hk ε
        ((PresentedExt.ofRelCellular base P s).output (PresentedExt.RelCellularGen.mk ⟨a, j⟩))
      = Presheaf.cellOfRestrict μ.map (tableRep M (s ⟨a, j⟩).table).val
          ((repCompare μ.map (s ⟨a, j⟩).table).app _
            (gsFace (globCells (tableRep (P.tower.chain.obj (a + 1)) (s ⟨a, j⟩).table).val) hk ε
              (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j)))) := by
    rw [hout]
    exact gsFace_cellOfRestrict_app μ.map (repCompare μ.map (s ⟨a, j⟩).table) hk ε _
  rw [hface]
  -- Step 5: `ζ^{λ_{a+1}}_T` sends attached cells of the representable complex to attached cells, so by
  -- `thm:subterms-injective` (a) it suffices that the face of `ψ^{a+1}_j` be over the generators of `M_{a+1}` that
  -- `λ_{a+1}` sends to generators of level less than `a`.
  refine (μ.isOver_map_iff hΘ (tableRepComplex (P.tower.chain.obj (a + 1)) (s ⟨a, j⟩).table)
    (tableRepComplex M (s ⟨a, j⟩).table) (repCompare μ.map (s ⟨a, j⟩).table)
    (exists_cellOf_repCompare μ.map (s ⟨a, j⟩).table) _
    (⟨k, gsFace (globCells (tableRep (P.tower.chain.obj (a + 1)) (s ⟨a, j⟩).table).val) hk ε
      (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))⟩ :
      Σ i : Nat, (tableRep (P.tower.chain.obj (a + 1)) (s ⟨a, j⟩).table).val.Cell i)).2 ?_
  -- Step 2: the source and the target of `ψ^{a+1}_j` are values of `ζ^{F_a}_T`.
  have hs : ∃ y : (tableRep (P.tower.chain.obj a) (s ⟨a, j⟩).table).val.Cell ((P.tower.fillers a).pair j).dim,
      (tableRep (P.tower.chain.obj (a + 1)) (s ⟨a, j⟩).table).val.src
          (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))
        = Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map (s ⟨a, j⟩).table).app _ y) :=
    towerStage_restrictCell_output_new P s a j Globe.Face.sigma
  have ht : ∃ y : (tableRep (P.tower.chain.obj a) (s ⟨a, j⟩).table).val.Cell ((P.tower.fillers a).pair j).dim,
      (tableRep (P.tower.chain.obj (a + 1)) (s ⟨a, j⟩).table).val.tgt
          (PresentedExt.towerStageOutput P s (PresentedExt.TowerStageGen.new j))
        = Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map (s ⟨a, j⟩).table).app _ y) :=
    towerStage_restrictCell_output_new P s a j Globe.Face.tau
  -- Step 3: every proper face of `ψ^{a+1}_j` is over the old generators of `M_{a+1}` (`lem:faces-over-image` (b)).
  -- Step 4: `λ_{a+1}` sends an old generator to a generator of level less than `a` (`towerStageToGen_level`).
  have hover := PresentedExt.Hom.isOver_face_output hΘ σ (PresentedExt.TowerStageGen.new j) hs ht hk ε
  refine hover.mono (fun _ _ _ hX => Exists.elim hX (fun X hX' => ?_))
  subst hX'
  exact PresentedExt.towerStageToGen_level P s X

/-- **The proper faces of the outputs of the generators of `M`**, part (b) (blueprint
`lem:extended-generator-faces` (b)). Let `Θ` be a globular completion, `𝓐` a presented extension over `Θ`, `λ : Θ → M` a
morphism of globular extensions, `P` a presentation of `λ` as a relative cellular morphism and `s` a family of
globular sum structures on the arities of the generators of `P`. Let `g` be a generator of `M` of arity table `T` and
dimension `n`. Then for every `k < n + 1` and every label `ε`, the face with label `ε` in dimension `k` of the output
`φ_{i g}`, an `(n+1)`-cell of `D^T_{N_0(M)}`, is over the set of the generators `i g'` of `N_0(M)` with `g'` a
generator of `M` and `lev(g') < lev(g)`. Here `(extendedInclusion 𝓐 P s).gen` is the map of generators of `i`. -/
theorem isOver_face_output_inclusion (hΘ : IsCompletion Θ) {T : Table} {n : Nat}
    (g : PresentedExt.RelCellularGen P s T n) {k : Nat} (hk : k < n + 1) (ε : Globe.Face) :
    (extendedCoherator 𝓐 P s).IsOver
      (fun T' n' W => ∃ g' : PresentedExt.RelCellularGen P s T' n',
        g'.level < g.level ∧ (extendedInclusion 𝓐 P s).gen g' = W)
      (⟨k, gsFace (globCells (tableRep (extendedCoherator 𝓐 P s).ext T).val) hk ε
        ((extendedCoherator 𝓐 P s).output ((extendedInclusion 𝓐 P s).gen g))⟩ :
        Σ i : Nat, (tableRep (extendedCoherator 𝓐 P s).ext T).val.Cell i) := by
  -- `φ_{i g} = ζ^i_T(φ_g)`, and the face of `φ_{i g}` is the value of `ζ^i_T` at the face of `φ_g` of the same
  -- dimension and label; by `thm:subterms-injective` (a) for `ζ^i_T`, it suffices that this face of `φ_g` be over the
  -- generators that `i` sends into the set of the conclusion, which part (a) gives.
  rw [(extendedInclusion 𝓐 P s).output_gen g, gsFace_cellOfRestrict_app]
  refine ((extendedInclusion 𝓐 P s).isOver_map_iff hΘ (tableRepComplex M T)
    (tableRepComplex (extendedCoherator 𝓐 P s).ext T) (repCompare (extendedInclusion 𝓐 P s).map T)
    (exists_cellOf_repCompare (extendedInclusion 𝓐 P s).map T) _
    (⟨k, gsFace (globCells (tableRep M T).val) hk ε ((PresentedExt.ofRelCellular base P s).output g)⟩ :
      Σ i : Nat, (tableRep M T).val.Cell i)).2 ?_
  exact PresentedExt.IsOver.mono (isOver_face_output_relCellular P s hΘ g hk ε)
    (fun _ _ g' hg' => ⟨g', hg', rfl⟩)

end VerticalExt

end HomotopyHypothesis.Globular
