import HomotopyHypothesis.PresentedComplexes.TowerStages
import HomotopyHypothesis.PresentedComplexes.Adjoin
import HomotopyHypothesis.AraCoherator.Stages
import HomotopyHypothesis.Globular.FillerCast

/-!
# The stages of a presented extension extended by `𝓜`

Let `𝓐` be a presented extension over `Θ`, `λ : Θ → 𝓜` (`base`) a
morphism of globular extensions with a presentation `P` as a relative cellular morphism, with stages `𝓜_n`, steps
`F_n` and filler data `K_n = (I_n, p_n, h_n)`, and `s` a family of globular sum structures `s_g`, of tables `T_g`, on
the arities `a_g` of the generators `g` of `P`. This file formalizes the first half of the blueprint section
`sec:verticalext-extended`: the level of a generator of `𝓜` (`def:generator-level`), the step of the recursion at a
morphism out of a stage of `𝓜` (`def:extended-filling`, `def:extended-next-extension`, `def:extended-next`), the
stages `𝓝_{0,n}` (`extendedStage`), starting from `𝓝_{0,0} = 𝓐`, with the inclusions `i_n : 𝓜_n → 𝓝_{0,n}`
(`extendedStageInclusion`) (`def:extended-stages`), the filler data, the steps `ϖ⁰_n` (`extendedStep`) and the new
generators `ν_g` (`def:extended-step-filling`), and `lem:extended-steps` (`isFillingBy_extendedFillerData`,
`extendedStageInclusion_extends`). No property of `𝓐` is used.

As recorded in `rem:extended-stages`, the first section defines one step for every presented extension `𝓔` (`E`)
over `Θ` and every morphism of presented extensions `ι : 𝓜_n → 𝓔` (`i`): the chosen filling `σ : 𝓔 → 𝓔'` of the pairs
`ι(p_{n,j})` (`def:extended-filling`, `def:chosen-filling`), the next extension `𝓔[L]`
(`def:extended-next-extension`) and the next morphism `ι' : 𝓜_{n+1} → 𝓔[L]` (`def:extended-next`), with the claims
of the proofs of the last two definitions as separate lemmas. The pairs `(𝓝_{0,n}, i_n)` are defined by recursion on `n`, written with the recursor
of `Nat`.

## Background

The presentation `P` (`def:rel-cellular`) has stages `P.tower.chain.obj n`, steps `P.tower.chain.step n`, filler data
`P.tower.fillers n` and arities `P.genArity g`; the field `P.tower.free n` says that `F_n` adjoins exactly the fillers
of `K_n` (`def:is-filling-by`, as `IsFillingBy`). A structure `GlobularSumOn Θ a` is a table with a colimit cocone of
vertex `a` under its diagram. The stage `𝓜_n` as a presented extension is `PresentedExt.towerStage P s n`, with old
generators `old X` and new generators `new j`, `j ∈ I_n` (`def:presented-tower-stage`). For filler data `L` over
`σ : 𝓔 → 𝓔'`, the extension `𝓔[L]` with generators `AdjoinGen.old X`, `AdjoinGen.new j` is `𝓔.adjoin`, and
`𝓔.adjoinHom` is the step `𝓔 → 𝓔[L]` (`def:presented-adjoin`). The comparison `ζ^σ_T : D^T_𝓔 → σ^* D^T_{𝓔'}` is
`repCompare σ T`, and `Presheaf.cellOfRestrict` reads a cell of `σ^* Y` as a cell of `Y` (`def:cell-to-restrict`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

/-- **The level of a generator of `𝓜`** (blueprint `def:generator-level`). The level `lev(g)` of a generator `g` of
`𝓜` is the level `n` of the generator `(n, j)` of `P` it is made from (`def:tower-generator`). -/
def PresentedExt.RelCellularGen.level {P : RelCellular base}
    {s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)} {T : Table} {n : Nat}
    (g : PresentedExt.RelCellularGen P s T n) : Nat :=
  g.gen.level

/-- The generator of `𝓜` made from the generator `r = (n, j)` of `P` has level `n`, by definition. -/
theorem PresentedExt.RelCellularGen.level_mk {P : RelCellular base}
    {s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)} (r : P.tower.Gen) :
    (PresentedExt.RelCellularGen.mk (s := s) r).level = r.1 := rfl

namespace VerticalExt

variable (𝓐 : PresentedExt Θ) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-! ### One step of the recursion, for every morphism out of a stage of `𝓜` -/

/-- The pairs `ι(p_{n,j})`, for `j ∈ I_n`, filled by the step of the recursion at a presented extension `𝓔` and a
morphism of presented extensions `ι : 𝓜_n → 𝓔` (blueprint `def:extended-filling` (1)). -/
noncomputable def extendedPairs (n : Nat) (E : PresentedExt Θ) (i : PresentedExt.Hom (PresentedExt.towerStage P s n)
    E) :
    (P.tower.fillers n).Index → ParallelPair E.ext :=
  fun j => ParallelPair.map i.map ((P.tower.fillers n).pair j)

/-- The globular extension `𝓔'` of the chosen filling at `(n, 𝓔, ι)` (blueprint `def:extended-filling` (2)): the chosen
filling extension of the pairs `ι(p_{n,j})` (`def:chosen-filling`). -/
noncomputable def extendedFillingTarget (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) : GlobularExtension :=
  chosenFillExt (extendedPairs P s n E i)

/-- The morphism `σ : 𝓔 → 𝓔'` of the chosen filling at `(n, 𝓔, ι)` (blueprint `def:extended-filling` (2)): the chosen
filling morphism of the pairs `ι(p_{n,j})` (`def:chosen-filling`). -/
noncomputable def extendedFillingMap (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    GlobularFunctor E.ext (extendedFillingTarget P s n E i) :=
  chosenFillGlobular (extendedPairs P s n E i)

/-- The filler data `L = (I_n, (ι(p_{n,j}))_j, η)` over `σ` of the chosen filling at `(n, 𝓔, ι)` (blueprint
`def:extended-filling` (2)), with the chosen fillers `η_j` of `def:chosen-filling`. -/
noncomputable def extendedFillingData (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    FillerData (extendedFillingMap P s n E i) :=
  ⟨(P.tower.fillers n).Index, extendedPairs P s n E i, chosenFillFiller (extendedPairs P s n E i)⟩

/-- The first claim of the proof of `def:extended-next-extension`: the pair `ι(p_{n,j})` lies at `λ_𝓔(a_{(n,j)})` for
the base `λ_𝓔` of `𝓔`, since `p_{n,j}` lies at `F_{<n}(a_{(n,j)})` (`lem:presentation-generator-arity` (2)) and
`ι ∘ F_{<n} = λ_𝓔`. -/
theorem extendedPairs_obj (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) (j : (P.tower.fillers n).Index) :
    ((extendedFillingData P s n E i).pair j).obj = E.base.obj (P.genArity ⟨n, j⟩) :=
  Eq.trans (congrArg i.map.obj (PresentedExt.towerStage_pair_obj P n j))
    (congrArg (fun G : GlobularFunctor Θ E.ext => G.obj (P.genArity ⟨n, j⟩)) i.base_comp)

/-- The presented extension `𝓔[L]` of `def:presented-adjoin` (1), formed with the objects `a_{(n,j)}` and the
structures `s_{(n,j)}`: the next extension (blueprint `def:extended-next-extension` (1)). At `(𝓝_{0,n}, i_n)` it is
`𝓝_{0,n+1}`. -/
noncomputable def extendedNextExt (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) : PresentedExt Θ :=
  E.adjoin (extendedFillingData P s n E i) (isFillingBy_chosenFillGlobular (extendedPairs P s n E i))
    (fun j => P.genArity ⟨n, j⟩) (fun j => s ⟨n, j⟩) (extendedPairs_obj P s n E i)

/-- The fillers `η_j` as fillers for `K_n` along `σ ∘ ι` (blueprint `def:extended-next-extension` (2);
`def:filler-family`, `lem:image-cell-composite`). -/
noncomputable def extendedNextFillers (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    FillerFamily (P.tower.fillers n) (GlobularFunctor.comp (extendedFillingMap P s n E i) i.map) :=
  fun j => Filler.toComp ((extendedFillingData P s n E i).filler j)

/-- The next morphism of globular extensions (blueprint `def:extended-next-extension` (3)): the morphism
`ι' : 𝓜_{n+1} → 𝓔'` that extends `σ ∘ ι` along `F_n`, carrying `h_n` to `η`, chosen by `def:is-filling-by` (i) for
`F_n`. It is the only one, by `def:is-filling-by` (ii). -/
noncomputable def extendedNextMap (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    GlobularFunctor (P.tower.chain.obj (n + 1)) (extendedFillingTarget P s n E i) :=
  Classical.choose ((P.tower.free n) _ _ (extendedNextFillers P s n E i)).1

/-- The morphism `ι'` extends `σ ∘ ι` along `F_n`, carrying `h_n` to `η` (`def:extends`). -/
theorem extendedNextMap_extends (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    Extends (P.tower.fillers n) (extendedNextFillers P s n E i) (extendedNextMap P s n E i) :=
  Classical.choose_spec ((P.tower.free n) _ _ (extendedNextFillers P s n E i)).1

/-- The equation `ι' ∘ F_n = σ ∘ ι` of morphisms of globular extensions, from condition (i) of `def:extends`. -/
theorem extendedNextMap_step (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    GlobularFunctor.comp (extendedNextMap P s n E i) (P.tower.chain.step n)
      = GlobularFunctor.comp (extendedFillingMap P s n E i) i.map :=
  Exists.elim (extendedNextMap_extends P s n E i) (fun h _ => GlobularFunctor.ext h)

/-- The proof of `def:extended-next`, the bases: `ι' ∘ F_{<n+1} = σ ∘ λ_𝓔`, the base of `𝓔[L]`, because
`F_{<n+1} = F_n ∘ F_{<n}` (`def:tower-composite`), `ι' ∘ F_n = σ ∘ ι` and `ι ∘ F_{<n} = λ_𝓔`. -/
theorem extendedNextMap_base (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    GlobularFunctor.comp (extendedNextMap P s n E i) (PresentedExt.towerStage P s (n + 1)).base
      = (extendedNextExt P s n E i).base := by
  show GlobularFunctor.comp (GlobularFunctor.comp (extendedNextMap P s n E i) (P.tower.chain.step n))
      (chainUpTo P.tower.chain n) = GlobularFunctor.comp (extendedFillingMap P s n E i) E.base
  rw [extendedNextMap_step P s n E i]
  exact congrArg (GlobularFunctor.comp (extendedFillingMap P s n E i)) i.base_comp

/-- The map of generators of `ι'` (blueprint `def:extended-next` (1)): `old X` goes to `old (ι X)` and `new j` to
`new j`. -/
def extendedNextGen (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    {T : Table} → {m : Nat} → PresentedExt.TowerStageGen P s (n + 1) T m → (extendedNextExt P s n E i).Gen T m
  | _, _, PresentedExt.TowerStageGen.old X => PresentedExt.AdjoinGen.old (i.gen X)
  | _, _, PresentedExt.TowerStageGen.new j =>
    PresentedExt.AdjoinGen.new (E := E) (K := extendedFillingData P s n E i)
      (a := fun j => P.genArity ⟨n, j⟩) (s := fun j => s ⟨n, j⟩) j

/-- The generator `X` of `𝓔` behind `old X`, with its table and dimension, and none for `new j` (for injectivity). -/
def adjoinOldPart (n : Nat) (E : PresentedExt Θ) (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    {T : Table} → {m : Nat} → (extendedNextExt P s n E i).Gen T m → Option (Σ T : Table, Σ m : Nat, E.Gen T m)
  | T, m, PresentedExt.AdjoinGen.old X => some ⟨T, m, X⟩
  | _, _, PresentedExt.AdjoinGen.new _ => none

/-- The proof of `def:extended-next`, injectivity, for generators of possibly different tables and
dimensions: the map of generators of `ι` is injective, `old` and `new` are disjoint, and `new` is injective. -/
theorem extendedNextGen_sigma_injective (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) {T T' : Table} {m m' : Nat}
    (X : PresentedExt.TowerStageGen P s (n + 1) T m) (Y : PresentedExt.TowerStageGen P s (n + 1) T' m')
    (h : (⟨T, m, extendedNextGen P s n E i X⟩ : Σ T : Table, Σ m : Nat, (extendedNextExt P s n E i).Gen T m)
      = ⟨T', m', extendedNextGen P s n E i Y⟩) :
    (⟨T, m, X⟩ : Σ T : Table, Σ m : Nat, PresentedExt.TowerStageGen P s (n + 1) T m) = ⟨T', m', Y⟩ := by
  have hold := congrArg (fun z : Σ T : Table, Σ m : Nat, (extendedNextExt P s n E i).Gen T m =>
    adjoinOldPart P s n E i z.2.2) h
  cases X with
  | old X =>
    cases Y with
    | old Y =>
      have h1 : (⟨T, m, i.gen X⟩ : Σ T : Table, Σ m : Nat, E.Gen T m) = ⟨T', m', i.gen Y⟩ :=
        Option.some.inj hold
      have hT : T = T' := congrArg Sigma.fst h1
      subst hT
      have h2 : (⟨m, i.gen X⟩ : Σ m : Nat, E.Gen T m) = ⟨m', i.gen Y⟩ := eq_of_heq (Sigma.mk.inj h1).2
      have hm : m = m' := congrArg Sigma.fst h2
      subst hm
      have h3 : i.gen X = i.gen Y := eq_of_heq (Sigma.mk.inj h2).2
      have h4 : X = Y := i.gen_injective h3
      subst h4
      rfl
    | new j => exact absurd hold (fun hc => Option.some_ne_none _ hc)
  | new j =>
    cases Y with
    | old Y => exact absurd hold (fun hc => Option.some_ne_none _ hc.symm)
    | new j' =>
      have hidx := congrArg (fun z : Σ T : Table, Σ m : Nat, (extendedNextExt P s n E i).Gen T m =>
        E.adjoinIndex (extendedFillingData P s n E i) (fun j => s ⟨n, j⟩) z.2.2) h
      have hj : j = j' := Option.some.inj hidx
      subst hj
      rfl

/-- The map of generators of `ι'` is injective for each table `T` and dimension `m`. -/
theorem extendedNextGen_injective (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) {T : Table} {m : Nat} :
    Function.Injective (@extendedNextGen Θ M base P s n E i T m) := by
  intro X Y h
  have h1 := extendedNextGen_sigma_injective P s n E i X Y
    (congrArg (fun g => (⟨T, m, g⟩ : Σ T : Table, Σ m : Nat, (extendedNextExt P s n E i).Gen T m)) h)
  have h2 : (⟨m, X⟩ : Σ m : Nat, PresentedExt.TowerStageGen P s (n + 1) T m) = ⟨m, Y⟩ :=
    eq_of_heq (Sigma.mk.inj h1).2
  exact eq_of_heq (Sigma.mk.inj h2).2

/-- The proof of `def:extended-next`, the outputs: for every generator `X` of `𝓜_{n+1}` of arity table
`T`, the output of `ι' X` in `𝓔[L]` is `ζ^{ι'}_T(ψ^{n+1}_X)`, read as a cell of `D^T_{𝓔'}`. -/
theorem extendedNextGen_output (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) {T : Table} {m : Nat}
    (X : PresentedExt.TowerStageGen P s (n + 1) T m) :
    (extendedNextExt P s n E i).output (extendedNextGen P s n E i X)
      = Presheaf.cellOfRestrict (extendedNextMap P s n E i) (tableRep (extendedFillingTarget P s n E i) T).val
          ((repCompare (extendedNextMap P s n E i) T).app _ ((PresentedExt.towerStage P s (n + 1)).output X)) := by
  cases X with
  | old X =>
    -- An old generator: the output of `old (ι X)` is `ζ^σ_T(φ_{ιX})` and `φ_{ιX} = ζ^ι_T(ψ^n_X)`. Comparison
    -- morphisms compose (lem:representable-comparison-compose (b)), and `σ ∘ ι = ι' ∘ F_n`.
    show Presheaf.cellOfRestrict (extendedFillingMap P s n E i) _
        ((repCompare (extendedFillingMap P s n E i) T).app _ (E.output (i.gen X)))
      = Presheaf.cellOfRestrict (extendedNextMap P s n E i) _
          ((repCompare (extendedNextMap P s n E i) T).app _
            (Presheaf.cellOfRestrict (P.tower.chain.step n) _
              ((repCompare (P.tower.chain.step n) T).app _
                ((PresentedExt.towerStage P s n).output X))))
    rw [i.output_gen X, cellOfRestrict_repCompare_comp]
    refine Eq.trans ?_ (cellOfRestrict_repCompare_comp (extendedNextMap P s n E i) (P.tower.chain.step n) T
      ((PresentedExt.towerStage P s n).output X)).symm
    exact congrArg (fun G : GlobularFunctor (PresentedExt.towerStage P s n).ext (extendedFillingTarget P s n E i) =>
      Presheaf.cellOfRestrict G (tableRep (extendedFillingTarget P s n E i) T).val
        ((repCompare G T).app _ ((PresentedExt.towerStage P s n).output X)))
      (extendedNextMap_step P s n E i).symm
  | new j =>
    -- The new generator `j`: by lem:representable-comparison-image-cell for `ι'` (`towerStage_new_output`), it
    -- remains to see `ι'(h_{n,j}) = η_j`, condition (ii) of def:extends, up to transports that agree (rem:transport).
    obtain ⟨hfun, hfill⟩ := extendedNextMap_extends P s n E i
    have e : (extendedNextMap P s n E i).obj ((P.tower.chain.step n).obj ((P.tower.fillers n).pair j).obj)
        = (extendedNextExt P s n E i).base.obj (P.genArity ⟨n, j⟩) :=
      Eq.trans (Functor.obj_eq_of_eq hfun ((P.tower.fillers n).pair j).obj)
        (congrArg (extendedFillingMap P s n E i).obj (extendedPairs_obj P s n E i j))
    refine Eq.trans ?_ (PresentedExt.towerStage_new_output P s j (extendedNextMap P s n E i)
      (extendedNextMap_base P s n E i) e).symm
    refine congrArg ((sumCompare ((extendedNextExt P s n E i).base.mapCocone_isColimit
      (s ⟨n, j⟩).isColimit) (chosenCocone (extendedFillingTarget P s n E i) (s ⟨n, j⟩).table)).app _) ?_
    have hj := hfill j
    refine Eq.trans (congrArg (fun t => (extendedFillingTarget P s n E i).cat.comp
      (eqToHom (congrArg (extendedFillingMap P s n E i).obj (extendedPairs_obj P s n E i j))) t) hj.symm) ?_
    refine Eq.trans ((extendedFillingTarget P s n E i).cat.assoc _ _ _).symm ?_
    exact congrArg (fun t => (extendedFillingTarget P s n E i).cat.comp t _)
      (eqToHom_trans (Functor.obj_eq_of_eq hfun ((P.tower.fillers n).pair j).obj)
        (congrArg (extendedFillingMap P s n E i).obj (extendedPairs_obj P s n E i j)))

/-- The next morphism `ι' : 𝓜_{n+1} → 𝓔[L]`, a morphism of presented extensions (blueprint `def:extended-next` (2));
at `(𝓝_{0,n}, i_n)` it is `i_{n+1}`. -/
noncomputable def extendedNextHom (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    PresentedExt.Hom (PresentedExt.towerStage P s (n + 1)) (extendedNextExt P s n E i) where
  map := extendedNextMap P s n E i
  base_comp := extendedNextMap_base P s n E i
  gen := extendedNextGen P s n E i
  gen_injective h := extendedNextGen_injective P s n E i h
  output_gen := extendedNextGen_output P s n E i

/-- The next pair `(𝓔[L], ι')` at `(n, 𝓔, ι)` (blueprint `def:extended-next` (3)), the step of the recursion of
`def:extended-stages`. -/
noncomputable def extendedNext (n : Nat) (E : PresentedExt Θ)
    (i : PresentedExt.Hom (PresentedExt.towerStage P s n) E) :
    Σ E' : PresentedExt Θ, PresentedExt.Hom (PresentedExt.towerStage P s (n + 1)) E' :=
  ⟨extendedNextExt P s n E i, extendedNextHom P s n E i⟩

/-! ### The stages -/

/-- The morphism `i_0 : 𝓜_0 → 𝓐` (blueprint `def:extended-stages` (1)): the base `Θ → 𝓐` of the presented extension
`𝓐`, with the empty map of generators, since `𝓜_0` has no generators. -/
noncomputable def extendedStartHom : PresentedExt.Hom (PresentedExt.towerStage P s 0) 𝓐 where
  map := 𝓐.base
  base_comp := rfl
  gen X := nomatch X
  gen_injective {_ _} X := nomatch X
  output_gen X := nomatch X

/-- The pairs `(𝓝_{0,n}, i_n)` (blueprint `def:extended-stages` (2)), by primitive recursion on `n`: `(𝓐, i_0)` at `0`,
then the step `extendedNext`. The recursion is written with the recursor of `Nat`, so that the value names the first
pair and the step; the unfolding equations `extendedStage_zero`, `extendedStage_succ` hold by definition. -/
noncomputable def extendedData (n : Nat) : Σ E : PresentedExt Θ, PresentedExt.Hom (PresentedExt.towerStage P s n) E :=
  Nat.rec (motive := fun n => Σ E : PresentedExt Θ, PresentedExt.Hom (PresentedExt.towerStage P s n) E)
    ⟨𝓐, extendedStartHom 𝓐 P s⟩ (fun n d => extendedNext P s n d.1 d.2) n

/-- **The stage `𝓝_{0,n}` of `𝓐` extended by `𝓜`** (blueprint `def:extended-stages` (2)). Let `Θ` be a
globular extension, `𝓐` a presented extension over `Θ`, `λ : Θ → 𝓜` a morphism of globular extensions, `P` a
presentation of `λ` as a relative cellular morphism, and `s` a family of globular sum structures `s_g`, of tables
`T_g`, on the arities of its generators `g`. By recursion on `n`, the stage `𝓝_{0,0} = 𝓐`, and
`𝓝_{0,n+1} = 𝓝_{0,n}[L_n]` adds a generator `ν_{(n,j)}` of arity table `T_{(n,j)}` for each `j ∈ I_n`, with output a
chosen filler `η^n_j` of the image of the pair `i_n(p_{n,j})`. -/
noncomputable def extendedStage (n : Nat) : PresentedExt Θ := (extendedData 𝓐 P s n).1

/-- **The inclusion `i_n : 𝓜_n → 𝓝_{0,n}`** (blueprint `def:extended-stages` (2)), a morphism of presented
extensions, for `Θ`, `𝓐`, `λ`, `P` and `s` as in `extendedStage`: `i_0` is the base `Θ → 𝓐`, and `i_{n+1}` is the
chosen extension of `ϖ⁰_n ∘ i_n` along `F_n` carrying `h_n` to `η^n`, sending `old X` to `old (i_n X)` and `new j` to
`ν_{(n,j)}`. -/
noncomputable def extendedStageInclusion (n : Nat) :
    PresentedExt.Hom (PresentedExt.towerStage P s n) (extendedStage 𝓐 P s n) :=
  (extendedData 𝓐 P s n).2

/-- The stage `0` is `𝓐`, `𝓝_{0,0} = 𝓐`, by definition (`def:extended-stages` (2)). -/
theorem extendedStage_zero : extendedStage 𝓐 P s 0 = 𝓐 := rfl

/-- The stage `n + 1` is `𝓝_{0,n}[L_n]`, the step of the recursion at `(𝓝_{0,n}, i_n)`, by definition. -/
theorem extendedStage_succ (n : Nat) :
    extendedStage 𝓐 P s (n + 1)
      = extendedNextExt P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n) := rfl

/-- The inclusion `i_{n+1}` is the morphism of the step of the recursion at `(𝓝_{0,n}, i_n)`, by definition. -/
theorem extendedStageInclusion_succ (n : Nat) :
    extendedStageInclusion 𝓐 P s (n + 1)
      = extendedNextHom P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n) := rfl

/-- The filler data `L_n = (I_n, (i_n(p_{n,j}))_j, η^n)` over the step `ϖ⁰_n` (blueprint `def:extended-step-filling`
(1)). -/
noncomputable def extendedFillerData (n : Nat) :
    FillerData (extendedFillingMap P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n)) :=
  extendedFillingData P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n)

/-- **The step `ϖ⁰_n : 𝓝_{0,n} → 𝓝_{0,n+1}`** (blueprint `def:extended-step-filling` (2)), for `Θ`, `λ`, `P` and `s` as
in `extendedStage`: the cellular morphism of `def:presented-adjoin` (2) for `L_n`, with map of generators `X ↦ old X`.
-/
noncomputable def extendedStep (n : Nat) :
    PresentedExt.CellularHom (extendedStage 𝓐 P s n) (extendedStage 𝓐 P s (n + 1)) :=
  (extendedStage 𝓐 P s n).adjoinHom (extendedFillerData 𝓐 P s n)
    (isFillingBy_chosenFillGlobular (extendedPairs P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s
      n))) (fun j => P.genArity ⟨n, j⟩) (fun j => s ⟨n, j⟩)
    (extendedPairs_obj P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n))

/-- The morphism of globular extensions of `ϖ⁰_n` is that of the chosen filling, by definition. -/
theorem extendedStep_map (n : Nat) :
    (extendedStep 𝓐 P s n).map
      = extendedFillingMap P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n) := rfl

/-- The step `ϖ⁰_n` sends a generator `X` of `𝓝_{0,n}` to the old generator `X` of `𝓝_{0,n+1}`, by definition. -/
theorem extendedStep_gen (n : Nat) {T : Table} {m : Nat} (X : (extendedStage 𝓐 P s n).Gen T m) :
    (extendedStep 𝓐 P s n).gen X = PresentedExt.AdjoinGen.old X := rfl

/-- The fillers `η^n_j` as a family of fillers for `K_n` along `ϖ⁰_n ∘ i_n` (blueprint `def:extended-step-filling` (3)).
-/
noncomputable def extendedFillers (n : Nat) :
    FillerFamily (P.tower.fillers n)
      (GlobularFunctor.comp (extendedStep 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map) :=
  extendedNextFillers P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n)

/-! ### The steps of `𝓐` extended by `𝓜` (lem:extended-steps) -/

/-- **The steps of `𝓐` extended by `𝓜`**, part (a) (blueprint `lem:extended-steps`). For `Θ`, `𝓐`, `λ`, `P`
and `s` as in `extendedStage` and every `n ≥ 0`, the step `ϖ⁰_n` adjoins exactly the fillers of the filler data
`L_n`, whose pairs are the pairs `i_n(p_{n,j})` and whose fillers are the cells `η^n_j`, for `j ∈ I_n`. -/
theorem isFillingBy_extendedFillerData (n : Nat) : IsFillingBy (extendedFillerData 𝓐 P s n) :=
  isFillingBy_chosenFillGlobular (extendedPairs P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n))

/-- The pairs of `L_n` are the images `i_n(p_{n,j})` of the pairs of `K_n`, by definition. -/
theorem extendedFillerData_pair (n : Nat) (j : (P.tower.fillers n).Index) :
    (extendedFillerData 𝓐 P s n).pair j
      = ParallelPair.map (extendedStageInclusion 𝓐 P s n).map ((P.tower.fillers n).pair j) := rfl

/-- **The steps of `𝓐` extended by `𝓜`**, part (b) (blueprint `lem:extended-steps`). For `Θ`, `𝓐`, `λ`, `P`
and `s` as in `extendedStage` and every `n ≥ 0`, the inclusion `i_{n+1}` extends `ϖ⁰_n ∘ i_n` along `F_n`, carrying
`h_n` to `η^n` (`def:extends`): `i_{n+1} ∘ F_n = ϖ⁰_n ∘ i_n` on functors, and `i_{n+1}(h_{n,j}) = η^n_j`. -/
theorem extendedStageInclusion_extends (n : Nat) :
    Extends (P.tower.fillers n) (extendedFillers 𝓐 P s n) (extendedStageInclusion 𝓐 P s (n + 1)).map :=
  extendedNextMap_extends P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n)

/-- The first equation of `lem:extended-steps` (b): for `Θ`, `λ`, `P` and `s` as in `extendedStage` and every
`n ≥ 0`, the equation `i_{n+1} ∘ F_n = ϖ⁰_n ∘ i_n` holds as an equation of morphisms of globular extensions. -/
theorem extendedStageInclusion_step (n : Nat) :
    GlobularFunctor.comp (extendedStageInclusion 𝓐 P s (n + 1)).map (P.tower.chain.step n)
      = GlobularFunctor.comp (extendedStep 𝓐 P s n).map (extendedStageInclusion 𝓐 P s n).map :=
  extendedNextMap_step P s n (extendedStage 𝓐 P s n) (extendedStageInclusion 𝓐 P s n)

/-- The inclusion `i_{n+1}` sends `old X` to `old (i_n X)`, by definition (`def:extended-next` (1)). -/
theorem extendedStageInclusion_gen_old (n : Nat) {T : Table} {m : Nat}
    (X : PresentedExt.TowerStageGen P s n T m) :
    (extendedStageInclusion 𝓐 P s (n + 1)).gen (PresentedExt.TowerStageGen.old X)
      = PresentedExt.AdjoinGen.old ((extendedStageInclusion 𝓐 P s n).gen X) := rfl

/-- The new generator `ν_{(n,j)}` of `𝓝_{0,n+1}` adjoined for the generator `(n, j)` of `P`, of arity table
`T_{(n,j)}` and of the dimension of the pair `p_{n,j}` (blueprint `def:extended-step-filling` (4)). -/
noncomputable def extendedNewGen (n : Nat) (j : (P.tower.fillers n).Index) :
    (extendedStage 𝓐 P s (n + 1)).Gen (s ⟨n, j⟩).table ((P.tower.fillers n).pair j).dim :=
  PresentedExt.AdjoinGen.new (E := extendedStage 𝓐 P s n) (K := extendedFillerData 𝓐 P s n)
    (a := fun j => P.genArity ⟨n, j⟩) (s := fun j => s ⟨n, j⟩) j

/-- The inclusion `i_{n+1}` sends `new j` to `ν_{(n,j)}`, by definition (`def:extended-next` (1)). -/
theorem extendedStageInclusion_gen_new (n : Nat) (j : (P.tower.fillers n).Index) :
    (extendedStageInclusion 𝓐 P s (n + 1)).gen (PresentedExt.TowerStageGen.new j) = extendedNewGen 𝓐 P s n j := rfl

end VerticalExt

end HomotopyHypothesis.Globular
