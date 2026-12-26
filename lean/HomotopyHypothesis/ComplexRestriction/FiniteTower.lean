import HomotopyHypothesis.ComplexRestriction.Compose
import HomotopyHypothesis.ComplexRestriction.StepComplex
import HomotopyHypothesis.Restriction.ReceivesGlobe

/-!
# Restriction along the finite composites of a cellular tower

This file formalizes the rest of the subsection "Finite towers" (`sec:restriction-towers-finite`) of
the blueprint section "Towers": `thm:restriction-finite-tower`, `cor:tower-step-injective` and
`lem:generator-arity-receives-globe`.

Let `t` be a cellular tower `C = C_0 → C_1 → ⋯` with steps `F_ℓ` adjoining exactly the fillers of
filler data `K_ℓ`, composites `F_{<ℓ} : C → C_ℓ` and inverses on objects `F_{<ℓ}^{-1}`, and suppose
that attaching cells to models of `C` is injective at the objects receiving a globe. Then for every
`ℓ`, `F_{<ℓ}` restricts relative cell complexes with the generator system `Γ_{<ℓ}`, and attaching
cells to models of `C_ℓ` is injective at the objects receiving a globe
(`CellularTower.restrictsComplexes_upTo`). The proof is by induction on `ℓ`, as in the blueprint.
* For `ℓ = 0`, `F_{<0}` is the identity and `Γ_{<0}` has no generators; a presentation is a
  presentation of its own restriction (`CellularTower.restrictsComplexes_zero`).
* For `ℓ + 1`, the objects `S_{ℓ,j}` of the pairs of `K_ℓ` receive globes, so attaching cells to
  models of `C_ℓ` is injective there, and `F_ℓ` restricts attachments and relative cell complexes
  with the generator system of `K_ℓ` (`thm:restriction-filling`). Restriction along
  `F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}` follows by `thm:restriction-compose`, through `F_{<ℓ}^{-1}`. The
  injectivity passes to `C_{ℓ+1}` by `lem:invariant-propagates`: every object of `C_{ℓ+1}` receiving
  a globe is `F_ℓ(b)` for an object `b` of `C_ℓ` (`lem:filling-bijective`), which receives a globe
  because its image does (`thm:receives-globe`), and the restriction along `F_ℓ` of every attachment
  is a relative cell complex.

In particular attaching cells to models of `C_ℓ` is injective at the object `S_{ℓ,j}` of every pair
of `K_ℓ` (`CellularTower.stepInjective`). For a presentation `P` of a relative cellular morphism
`F : C → D`, the arity `a_g` of every generator `g = (k, j)` receives a globe
(`RelCellular.genArity_receivesGlobe`): its image `F(a_g)` is the image of `S_{k,j}`, which receives
a globe, and `F` reflects receiving a globe (`thm:receives-globe`). Hence so does
`F_{<k}^{-1}(S_{k,j})`, which is that arity (`RelCellular.objSect_pair_receivesGlobe`).

## Background

The generator system `Γ_{<ℓ}` of `F_{<ℓ}` (`CellularTower.genUpTo`, `def:finite-tower-generators`)
is in `GeneratorsUpTo.lean`: no generators for `ℓ = 0`, and for `ℓ + 1` the composite generator
system of `Γ_{<ℓ}` and the generator system of `K_ℓ`, through `F_{<ℓ}^{-1}`. The inverses on objects
`F_{<ℓ}^{-1}` (`CellularTower.objSect`, `def:object-sections`) are in
`Cellular/CompositeObjects.lean`, and the arity `a_g` in `C` of a generator of a presentation
(`RelCellular.genArity`, `def:presentation-generators`) is in `Cellular/Generators.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- The identity `F_{<0}` restricts relative cell complexes with `Γ_{<0}`, which has no generators:
the case `ℓ = 0` of blueprint `thm:restriction-finite-tower` (1). A presentation `Q` is a
presentation of its own restriction along the identity, with the same indices and cells, since
reading a cell in the restriction along the identity does not change it (`lem:cell-to-restrict-comp`
(1)); a dependency `(b, x)` of an index `(n, a)` is an element of stage `n`, so `λ^Q_n(x)` lies in
stage `n` of `Q`. -/
theorem _root_.HomotopyHypothesis.Globular.CellularTower.restrictsComplexes_zero
    {C : GlobularExtension} (t : CellularTower C) : RestrictsComplexes (t.genUpTo 0) := by
  intro X Y i Q dep
  refine ⟨Q, Sum.inl, fun a a' h => Sum.inl.inj h, fun s => ?_, fun a => ⟨?_, ?_⟩⟩
  · match s with
    | Sum.inl a => exact ⟨a, rfl⟩
    | Sum.inr ⟨g, _⟩ => exact Empty.elim g
  · exact congrArg (Sigma.mk _) (Presheaf.cellToRestrict_id C Y.val _)
  · exact fun δ _ => ⟨δ.2, rfl⟩

/-- **Restriction along the finite composites of a cellular tower** (blueprint
`thm:restriction-finite-tower`). Let `C` be a globular extension such that attaching cells to models
of `C` is injective at the objects receiving a globe (`def:attach-injective`), and let `t` be a
cellular tower from `C` (`def:cellular-tower`), with stages `C_ℓ`. Then for every `ℓ`, (1) the
composite `F_{<ℓ} : C → C_ℓ` restricts relative cell complexes with `Γ_{<ℓ}`
(`def:restricts-complexes`, `def:finite-tower-generators`), and (2) attaching cells to models of
`C_ℓ` is injective at the objects receiving a globe. The proof is by induction on `ℓ`, by
`thm:restriction-filling`, `thm:restriction-compose` and `lem:invariant-propagates`, with
`lem:filling-bijective` and `thm:receives-globe` for the step `F_ℓ`. -/
theorem _root_.HomotopyHypothesis.Globular.CellularTower.restrictsComplexes_upTo
    {C : GlobularExtension} (hC : AttachInjectiveAtGlobes C) (t : CellularTower C) :
    ∀ ℓ : Nat, RestrictsComplexes (t.genUpTo ℓ) ∧ AttachInjectiveAtGlobes (t.chain.obj ℓ) := by
  intro ℓ
  induction ℓ with
  | zero => exact ⟨t.restrictsComplexes_zero, hC⟩
  | succ ℓ ih =>
    -- Attaching cells to models of `C_ℓ` is injective at the objects of the pairs of `K_ℓ`, which
    -- receive globes; part (1) for `ℓ + 1` follows by `thm:restriction-compose`.
    have hinj : ∀ j : (t.fillers ℓ).Index,
        AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj :=
      fun j => ih.right _ (ParallelPair.receivesGlobe_obj _)
    have hF : IsFilling (t.chain.step ℓ) := ⟨t.fillers ℓ, t.free ℓ⟩
    refine ⟨restrictsComplexes_comp ih.left (restrictsComplexes_ofFiller (t.free ℓ) hinj)
      (t.objSect.r ℓ) (t.objSect.upTo_r ℓ), ?_⟩
    -- Part (2) for `ℓ + 1`: the injectivity passes along `F_ℓ` (`lem:invariant-propagates`).
    exact attachInjectiveAtGlobes_of_restrictsComplexes ih.right
      (fun d hd => Exists.elim (IsFilling.obj_surjective hF d) (fun b hb =>
        ⟨b, hb, (IsFilling.receivesGlobe_iff hF b).mpr
          (Eq.subst (motive := fun d => ReceivesGlobe (t.chain.obj (ℓ + 1)) d) hb.symm hd)⟩))
      (fun X X' i L c hi => Exists.elim
        (restrictsAttachments_ofFiller (t.free ℓ) hinj X X' i L c hi) (fun Q _ => ⟨Q⟩))

/-- **Attaching cells to models of every stage is injective at the objects receiving a globe**
(blueprint `thm:restriction-finite-tower` (2)). Let attaching cells to models of `C` be injective at
the objects receiving a globe (`def:attach-injective`), and let `t` be a cellular tower from `C`
(`def:cellular-tower`), with stages `C_ℓ`. Then for every `ℓ`, attaching cells to models of `C_ℓ` is
injective at the objects receiving a globe. This is the second half of
`CellularTower.restrictsComplexes_upTo`. -/
theorem _root_.HomotopyHypothesis.Globular.CellularTower.attachInjective_upTo
    {C : GlobularExtension} (hC : AttachInjectiveAtGlobes C) (t : CellularTower C) (ℓ : Nat) :
    AttachInjectiveAtGlobes (t.chain.obj ℓ) :=
  (t.restrictsComplexes_upTo hC ℓ).right

/-- **Attaching cells is injective at the objects of the pairs of every step** (blueprint
`cor:tower-step-injective`). Let attaching cells to models of `C` be injective at the objects
receiving a globe (`def:attach-injective`), and let `t` be a cellular tower from `C` with stages
`C_ℓ` and filler data `K_ℓ`. Then for every `ℓ` and every index `j` of `K_ℓ`, attaching cells to
models of `C_ℓ` is injective at the object `S_{ℓ,j}` of the pair `p_{ℓ,j}`. The object `S_{ℓ,j}`
receives a globe (`lem:receives-globe-image` (1)), so `thm:restriction-finite-tower` (2) applies. -/
theorem _root_.HomotopyHypothesis.Globular.CellularTower.stepInjective {C : GlobularExtension}
    (hC : AttachInjectiveAtGlobes C) (t : CellularTower C) (ℓ : Nat)
    (j : (t.fillers ℓ).Index) : AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj :=
  (t.restrictsComplexes_upTo hC ℓ).right _ (ParallelPair.receivesGlobe_obj _)

section Presentation

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The arities receive globes** (blueprint `lem:generator-arity-receives-globe` (1)). For a
presentation `P` of a relative cellular morphism `F : C → D` (`def:rel-cellular`) and a generator
`g = (k, j)` of its tower, the arity `a_g` of `g` in `C` (`def:presentation-generators`) receives a
globe (`def:receives-globe`). The object `S_g` receives a globe (`lem:receives-globe-image` (1)),
hence so does its image `λ_{k+1}(F_k(S_g)) = F(a_g)` (`lem:receives-globe-image` (2),
`lem:presentation-generator-arity` (1)), and since `F` is relative cellular, `a_g` receives a globe
(`thm:receives-globe` (2)). -/
theorem _root_.HomotopyHypothesis.Globular.RelCellular.genArity_receivesGlobe
    (P : RelCellular F) (g : P.tower.Gen) : ReceivesGlobe C (P.genArity g) :=
  (IsRelativeCellular.receivesGlobe_iff ⟨P⟩ _).mpr
    (Eq.subst (motive := fun d => ReceivesGlobe D d) (P.genArity_spec g)
      (GlobularFunctor.receivesGlobe_obj _ (GlobularFunctor.receivesGlobe_obj _
        (ParallelPair.receivesGlobe_obj g.pair))))

/-- **The inverses on objects of the objects of the pairs receive globes** (blueprint
`lem:generator-arity-receives-globe` (2)). For a presentation `P` of a relative cellular morphism
`F : C → D`, every `k` and every index `j` of the filler data `K_k`, the object
`F_{<k}^{-1}(S_{k,j})` of `C` (`def:object-sections`) receives a globe, since it is the arity of the
generator `(k, j)` (`lem:presentation-generator-arity` (2)). -/
theorem _root_.HomotopyHypothesis.Globular.RelCellular.objSect_pair_receivesGlobe
    (P : RelCellular F) (k : Nat) (j : (P.tower.fillers k).Index) :
    ReceivesGlobe C (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj) :=
  Eq.subst (motive := fun c => ReceivesGlobe C c) (P.genArity_eq k j)
    (P.genArity_receivesGlobe ⟨k, j⟩)

end Presentation

end HomotopyHypothesis.Model
