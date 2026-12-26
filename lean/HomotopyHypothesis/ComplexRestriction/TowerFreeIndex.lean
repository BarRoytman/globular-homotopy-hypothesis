import HomotopyHypothesis.ComplexRestriction.TowerFree
import HomotopyHypothesis.ComplexRestriction.TowerCounting
import HomotopyHypothesis.ComplexRestriction.TowerRestrict
import HomotopyHypothesis.ComplexRestriction.FiniteTower

/-!
# The units of free models along a tower, part 1: dependencies and reindexing

This file formalizes the dependencies of Step 2 and the reindexing of Step 3 of the proof of the
blueprint theorem `thm:free-unit-tower` (subsection "The free tower",
`sec:restriction-towers-free`), and the injectivity facts of its Step 4. The proof continues in
`TowerFreeCells.lean`, `TowerFreeInjective.lean` and `TowerFreeComplex.lean`.

Let `P = (t, λ)` present a relative cellular morphism `F : C → D`, with stages `C_ℓ`, steps `F_ℓ`
adjoining the fillers `h_{ℓ,j}` of filler data `K_ℓ` at pairs `p_{ℓ,j}` with objects `S_{ℓ,j}`,
composites `F_{<ℓ}`, inverses on objects `F_{<ℓ}^{-1}` and legs `λ_ℓ : C_ℓ → D`. Let `X^{⟨ℓ⟩}` be
the free tower of a model `X` of `C`, and `v_ℓ : X^{⟨ℓ⟩} → λ_ℓ^* Z` morphisms whose restrictions
`F_{<ℓ}^* v_ℓ` form a colimit cocone of the restriction of the free tower to the bottom. Restricting
the presentations of the units `η_ℓ` along the `F_{<ℓ}` and flattening
(`thm:restriction-lax-system`) gives a presentation of `F_{<0}^* v_0 : X → F^* Z` that attaches the
cells of the tower index set (`def:tower-index`). This file compares that index set with the set
`E_{Γ_P}(Z)` of the free-unit theorem (`def:free-index`). A generator `g = (k, j)` of the tower has
the arity `a_g = F_{<k}^{-1}(S_{k,j})` (`lem:presentation-generator-arity` (2)), and its generated
cells `φ_g^* w`, for `w ∈ Z(F(a_g))`, come from two kinds of indices.
* The cell of a pair `(j, w')` of the operation complex of level `k`, with the dependency
  (`freeTowerDep`) given by `w'` moved along `F_{<k}(F_{<k}^{-1}(S_{k,j})) = S_{k,j}`; its element
  `w` is `w'` carried to `Z` by `v_{k+1}` at `F_k(S_{k,j})` and read at `F(a_g)` along
  `λ_{k+1}(F_k(S_{k,j})) = F(a_g)` (`freePairElt`).
* A generated index `(g', w')` of the restriction of a level `ℓ > k` with `gen_ℓ(g') = g`
  (`lem:finite-tower-generators`); its element is `w'` carried to `Z` by the restricted leg
  `F_{<ℓ+1}^* v_{ℓ+1}` and read at the arity of `g` (`freeGenElt`).

The reindexing `freeTowerReindex` sends the first to `((k, j), w)` and the second to `(g, w)`.

For the counting, the restricted step `F_{<n}^* η_n` is injective at an object `b` of `C` at which
attaching cells to models of `C_n` is injective at `F_{<n}(b)`, since `η_n` is the unit of an
operation model (`freeTower_restrictStep_injective`, `opUnit_injective`). If attaching cells to
models of `C` is injective at the objects receiving a globe, this holds at every `b` receiving a
globe (`thm:restriction-finite-tower` (2), `lem:receives-globe-image` (2)); in particular `v_{k+1}`
is injective at `F_k(S_{k,j})` (`freeTower_v_injective`), since `F_{<k}^{-1}(S_{k,j})` receives a
globe (`lem:generator-arity-receives-globe` (2)).

## Background

From `TowerRestrict.lean`: the tower index set `S.towerIdx P Q` of a lax system with presentations
`Q_ℓ` (`def:tower-index`), the pairs `(ℓ, s)` of a level and an index of `R_{Γ_{<ℓ}}(Q_ℓ)`
(`restrictIdx (P.tower.genUpTo ℓ) (Q ℓ)`, `def:restriction-index`), that is, an index of `Q_ℓ` or a
generated index `(g', w')` of a generator of `Γ_{<ℓ}`. From `RestrictComplexes.lean`: the index set
`E_Γ(Z)` (`freeIdx Γ Z`) of the pairs `(g, w)` of a generator and an element `w ∈ Z(G(a_g))`
(`def:free-index`), and dependencies `Q.Deps G` (`def:cell-dependencies`). From
`GeneratorsUpTo.lean`: the map `gen_ℓ` from the generators of `Γ_{<ℓ}` to those of the tower
(`CellularTower.genUpToEquiv`, `lem:finite-tower-generators`). From `Cellular/Generators.lean`: the
arity `a_g` of a generator (`RelCellular.genArity`, `def:presentation-generators`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Index

variable {C D : GlobularExtension} {G : GlobularFunctor C D} {Γ : GenSystem G} {Z : Mod D}

/-- Two indices `(g, w)` and `(g', w')` of `E_Γ(Z)` are equal if `g = g'` and `w` is `w'` moved
along the induced equation of the objects `G(a_g) = G(a_{g'})` (`def:free-index`, `rem:transport`).
-/
theorem freeIdx_eq {g g' : Γ.Gen} (h : g = g') {w : Z.val.obj (G.obj (Γ.arity g))}
    {w' : Z.val.obj (G.obj (Γ.arity g'))}
    (hww : Z.val.restrict (eqToHom (congrArg (fun g => G.obj (Γ.arity g)) h)) w' = w) :
    @Eq (freeIdx Γ Z) ⟨g, w⟩ ⟨g', w'⟩ := by
  subst h
  have hww' : w' = w := Eq.trans (Presheaf.restrict_eqToHom_self _ _ w').symm hww
  subst hww'
  rfl

/-- Conversely, if two indices `(g, w)` and `(g', w')` of `E_Γ(Z)` are equal, then `g = g'` and `w`
is `w'` moved along the induced equation of objects. -/
theorem freeIdx_inj {g g' : Γ.Gen} {w : Z.val.obj (G.obj (Γ.arity g))}
    {w' : Z.val.obj (G.obj (Γ.arity g'))} (h : @Eq (freeIdx Γ Z) ⟨g, w⟩ ⟨g', w'⟩) :
    ∃ hg : g = g',
      Z.val.restrict (eqToHom (congrArg (fun g => G.obj (Γ.arity g)) hg)) w' = w := by
  have h₁ := Sigma.mk.inj h
  have hg : g = g' := h₁.left
  subst hg
  exact ⟨rfl, Eq.trans (Presheaf.restrict_eqToHom_self _ _ w') (eq_of_heq h₁.right).symm⟩

end Index

section Tower

variable {C : GlobularExtension}

/-- **The dependencies of the cells of the free tower** through the composites `F_{<ℓ}`
(`def:cell-dependencies`), from Step 2 of the proof of blueprint `thm:free-unit-tower`: the cell of
a pair `(j, w)` in the presentation of `η_ℓ` has the dependency `(F_{<ℓ}^{-1}(S_{ℓ,j}), w')`, with
`w'` the element `w` moved along `F_{<ℓ}(F_{<ℓ}^{-1}(S_{ℓ,j})) = S_{ℓ,j}`; the free base has no
other cells. -/
noncomputable def freeTowerDep (t : CellularTower C)
    (hinj : ∀ (ℓ : Nat) (j : (t.fillers ℓ).Index),
      AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj) (X : Mod C) (ℓ : Nat) :
    (freeTowerComplex t hinj X ℓ).Deps (chainUpTo t.chain ℓ) := fun a =>
  match a with
  | ⟨0, Sum.inl _⟩ => none
  | ⟨0, Sum.inr ⟨j, w⟩⟩ => some ⟨t.objSect.r ℓ ((t.fillers ℓ).pair j).obj,
      (freeStage t hinj X ℓ).val.restrict
        (eqToHom (t.objSect.upTo_r ℓ ((t.fillers ℓ).pair j).obj)) w.val⟩
  | ⟨m + 1, ⟨j, w⟩⟩ => some ⟨t.objSect.r ℓ ((t.fillers ℓ).pair j).obj,
      ((opChain (t.fillers ℓ) (freeBase (t.fillers ℓ)
          (freeStage t hinj X ℓ))).obj (m + 1)).val.restrict
        (eqToHom (t.objSect.upTo_r ℓ ((t.fillers ℓ).pair j).obj)) w.val⟩

/-- The step `F_{<n}^* η_n` of the restriction of the free tower to the bottom is injective at an
object `b` of `C` if attaching cells to models of `C_n` is injective at `F_{<n}(b)`: it is the unit
of an operation model at `F_{<n}(b)` (`opUnit_injective`). Step 4 of the proof of blueprint
`thm:free-unit-tower`. -/
theorem freeTower_restrictStep_injective (t : CellularTower C)
    (hinj : ∀ (ℓ : Nat) (j : (t.fillers ℓ).Index),
      AttachInjectiveAt (t.chain.obj ℓ) ((t.fillers ℓ).pair j).obj) (X : Mod C) (n : Nat)
    {b : C.cat.Obj} (hb : AttachInjectiveAt (t.chain.obj n) ((chainUpTo t.chain n).obj b)) :
    Function.Injective (((freeTower t hinj X).restrictStep n).app b) :=
  opUnit_injective (t.fillers n) (freeBase (t.fillers n) (freeStage t hinj X n)) (t.free n)
    (freeTower_opSteps_injective t hinj X n) hb

end Tower

section FreeCount

variable {C D : GlobularExtension} {F : GlobularFunctor C D} (P : RelCellular F)
  (hinj : ∀ (ℓ : Nat) (j : (P.tower.fillers ℓ).Index),
    AttachInjectiveAt (P.tower.chain.obj ℓ) ((P.tower.fillers ℓ).pair j).obj)
  (X : Mod C) {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((freeTower P.tower hinj X).obj ℓ)
    (restrictModel (P.cocone.leg ℓ) Z))

/-- The element of the cell of a pair `(j, w)` at step `m` of level `k`, read in `Z` at the object
`F(a_g)` of its generator `g = (k, j)`, from Step 3 of the proof of blueprint `thm:free-unit-tower`:
the image of `w` in the target `F_k^* X^{⟨k+1⟩}` of the presentation, carried by `v_{k+1}` and moved
along `λ_{k+1}(F_k(S_{k,j})) = F(a_g)` (`lem:presentation-generator-arity` (1)). -/
noncomputable def freePairElt (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj) :
    Z.val.obj (F.obj (P.genArity ⟨k, j⟩)) :=
  Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩).symm)
    ((v (k + 1)).app ((P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj)
      (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _ w))

/-- Moved back to `λ_{k+1}(F_k(S_{k,j}))`, the element `freePairElt` of a pair cell is the image
under `v_{k+1}` of the image of `w` in the target of the presentation. -/
theorem freePairElt_spec (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k))).obj m).val.obj
      ((P.tower.fillers k).pair j).obj) :
    Z.val.restrict (eqToHom (P.genArity_spec ⟨k, j⟩)) (freePairElt P hinj X v k m j w)
      = (v (k + 1)).app _ (((freeTowerComplex P.tower hinj X k).cocone.leg m).app _ w) :=
  Presheaf.restrict_eqToHom_symm Z.val (P.genArity_spec ⟨k, j⟩) _

/-- The element of a generated index `(g', w)` of the restriction of level `ℓ`, read in `Z` at the
object of the generator `gen_ℓ(g')` of the tower, from Step 3 of the proof of blueprint
`thm:free-unit-tower`: the image of `w` under the restricted leg `F_{<ℓ+1}^* v_{ℓ+1}`, moved along
the equation of the arity of `g'` in `Γ_{<ℓ}` with that of `gen_ℓ(g')`
(`lem:finite-tower-generator-fillers` (1)). -/
noncomputable def freeGenElt (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w : (restrictModel (P.tower.chain.step ℓ) ((freeTower P.tower hinj X).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g'))) :
    Z.val.obj (F.obj (P.genArity (P.tower.genUpToEquiv ℓ g'))) :=
  (restrictModel F Z).val.restrict
    (eqToHom (Eq.trans (P.genArity_eq _ _) (P.tower.genUpToEquiv_arity ℓ g').symm))
    (((freeTower P.tower hinj X).restrictLeg P v (ℓ + 1)).app _ w)

/-- The reindexing of the cells of the presentation of `η_k`, from Step 3 of the proof of blueprint
`thm:free-unit-tower`: the cell of a pair `(j, w)` goes to the index `((k, j), w'')` of
`E_{Γ_P}(Z)`, with `w''` the element `freePairElt`; the free base has no extra cells. -/
noncomputable def freeCellReindex (k : Nat) :
    (freeTowerComplex P.tower hinj X k).Idx → freeIdx P.genSystem Z := fun a =>
  match a with
  | ⟨0, Sum.inl e⟩ => Empty.elim e
  | ⟨0, Sum.inr ⟨j, ⟨w, _⟩⟩⟩ => ⟨⟨k, j⟩, freePairElt P hinj X v k 0 j w⟩
  | ⟨m + 1, ⟨j, ⟨w, _⟩⟩⟩ => ⟨⟨k, j⟩, freePairElt P hinj X v k (m + 1) j w⟩

/-- **The reindexing of the tower index set onto `E_{Γ_P}(Z)`**, from Step 3 of the proof of
blueprint `thm:free-unit-tower`: the cells of the presentations of the `η_k` by `freeCellReindex`,
and a generated index `(g', w)` of level `ℓ` to `(gen_ℓ(g'), w'')`, with `w''` the element
`freeGenElt`. -/
noncomputable def freeTowerReindex :
    (freeTower P.tower hinj X).towerIdx P (freeTowerComplex P.tower hinj X)
      → freeIdx P.genSystem Z := fun s =>
  match s with
  | ⟨k, Sum.inl a⟩ => freeCellReindex P hinj X v k a
  | ⟨ℓ, Sum.inr ⟨g', ⟨w, _⟩⟩⟩ => ⟨P.tower.genUpToEquiv ℓ g', freeGenElt P hinj X v ℓ g' w⟩

/-- The reindexing at a pair cell attached at step `0`; this holds by definition. -/
theorem freeTowerReindex_pair_zero (k : Nat) (j : (P.tower.fillers k).Index)
    (w : (freeStage P.tower hinj X k).val.obj ((P.tower.fillers k).pair j).obj) (hw : ¬ False) :
    freeTowerReindex P hinj X v ⟨k, Sum.inl ⟨0, Sum.inr ⟨j, ⟨w, hw⟩⟩⟩⟩
      = ⟨⟨k, j⟩, freePairElt P hinj X v k 0 j w⟩ := rfl

/-- The reindexing at a pair cell attached at a later step; this holds by definition. -/
theorem freeTowerReindex_pair_succ (k m : Nat) (j : (P.tower.fillers k).Index)
    (w : ((opChain (P.tower.fillers k) (freeBase (P.tower.fillers k)
        (freeStage P.tower hinj X k))).obj (m + 1)).val.obj
      ((P.tower.fillers k).pair j).obj)
    (hw : ¬ imageAt (P.tower.fillers k)
      (opStep (P.tower.fillers k) (freeBase (P.tower.fillers k)
          (freeStage P.tower hinj X k)) m).map j w) :
    freeTowerReindex P hinj X v ⟨k, Sum.inl ⟨m + 1, ⟨j, ⟨w, hw⟩⟩⟩⟩
      = ⟨⟨k, j⟩, freePairElt P hinj X v k (m + 1) j w⟩ := rfl

/-- The reindexing at a generated index; this holds by definition. -/
theorem freeTowerReindex_gen (ℓ : Nat) (g' : (P.tower.genUpTo ℓ).Gen)
    (w : (restrictModel (P.tower.chain.step ℓ) ((freeTower P.tower hinj X).obj (ℓ + 1))).val.obj
      ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g')))
    (hw : ¬ ∃ x, ((freeTower P.tower hinj X).map ℓ).app _ x = w) :
    freeTowerReindex P hinj X v ⟨ℓ, Sum.inr ⟨g', ⟨w, hw⟩⟩⟩
      = ⟨P.tower.genUpToEquiv ℓ g', freeGenElt P hinj X v ℓ g' w⟩ := rfl

end FreeCount

section FreeInjective

variable {C D : GlobularExtension} {F : GlobularFunctor C D} (hC : AttachInjectiveAtGlobes C)
  (P : RelCellular F) (X : Mod C) {Z : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom
    ((freeTower P.tower (P.tower.stepInjective hC) X).obj ℓ) (restrictModel (P.cocone.leg ℓ) Z))

/-- **The morphism `v_{k+1}` is injective at `F_k(S_{k,j})`**, from Step 4 of the proof of blueprint
`thm:free-unit-tower`. Suppose that attaching cells to models of `C` is injective at the objects
receiving a globe and that the `F_{<ℓ}^* v_ℓ` form a colimit cocone. Then attaching cells to models
of every stage is injective at the objects receiving a globe (`thm:restriction-finite-tower` (2));
at `F_{<k}^{-1}(S_{k,j})`, which receives a globe (`lem:generator-arity-receives-globe` (2)), the
restricted steps are therefore injective, hence so is the restricted leg at `k + 1`
(`lem:model-chain-steps-injective`), which is `v_{k+1}` after moving along
`F_{<k+1}(F_{<k}^{-1}(S_{k,j})) = F_k(S_{k,j})`. -/
theorem freeTower_v_injective
    (hZ : IsChainColimit (freeTower P.tower (P.tower.stepInjective hC) X).restrictObj
      (freeTower P.tower (P.tower.stepInjective hC) X).restrictStep
      ((freeTower P.tower (P.tower.stepInjective hC) X).restrictLeg P v)) (k : Nat)
    (j : (P.tower.fillers k).Index) :
    Function.Injective
      ((v (k + 1)).app ((P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj)) := by
  -- The hypotheses on the stages, from the hypothesis on `C` (`cor:tower-step-injective`,
  -- `thm:restriction-finite-tower`).
  have hinj := P.tower.stepInjective hC
  have hD : ∀ n : Nat, AttachInjectiveAtGlobes (P.tower.chain.obj n) :=
    fun n => (P.tower.restrictsComplexes_upTo hC n).right
  intro y y' hyy
  have hT : (chainUpTo P.tower.chain (k + 1)).obj
      (P.tower.objSect.r k ((P.tower.fillers k).pair j).obj)
        = (P.tower.chain.step k).obj ((P.tower.fillers k).pair j).obj :=
    congrArg (P.tower.chain.step k).functor.obj
      (P.tower.objSect.upTo_r k ((P.tower.fillers k).pair j).obj)
  have h1 : ((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _
        (((freeTower P.tower hinj X).obj (k + 1)).val.restrict (eqToHom hT) y)
      = ((freeTower P.tower hinj X).restrictLeg P v (k + 1)).app _
        (((freeTower P.tower hinj X).obj (k + 1)).val.restrict (eqToHom hT) y') := by
    refine Eq.trans
      (LaxSystem.restrictLeg_restrict_eqToHom P (freeTower P.tower hinj X) v (k + 1) hT y) ?_
    refine Eq.trans (congrArg (Z.val.restrict _) hyy) ?_
    exact (LaxSystem.restrictLeg_restrict_eqToHom P (freeTower P.tower hinj X) v (k + 1) hT
      y').symm
  have h2 := hZ.leg_injective _ (k + 1)
    (fun n _ => freeTower_restrictStep_injective P.tower hinj X n
      (hD n _ (GlobularFunctor.receivesGlobe_obj _ (P.objSect_pair_receivesGlobe k j)))) h1
  exact Eq.trans (Presheaf.restrict_eqToHom_symm _ hT.symm y).symm
    (Eq.trans (congrArg _ h2) (Presheaf.restrict_eqToHom_symm _ hT.symm y'))

end FreeInjective

end HomotopyHypothesis.Model
