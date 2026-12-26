import HomotopyHypothesis.Cellular.Generators

/-!
# The composite generator system; the generators of the first steps of a tower

This file formalizes the composite generator system (`def:composite-generators`, in the blueprint
section "Restricting complexes", `sec:restricting-complexes`) and the generators of the first steps
of a cellular tower (`def:finite-tower-generators`, `lem:finite-tower-generators`,
`lem:finite-tower-generator-fillers`, in the subsection "Finite towers",
`sec:restriction-towers-finite`).

Let `G₁ : C → D₁` and `G₂ : D₁ → D₂` be morphisms of globular extensions with generator systems `Γ₁`
and `Γ₂`, and let `π` be a function from the objects of `D₁` to those of `C` with `G₁(π(d)) = d` for
every object `d` of `D₁`. The composite generator system `Γ₂ ∘_π Γ₁` of `G₂ ∘ G₁` (`GenSystem.comp`)
has the generators of `Γ₁` and those of `Γ₂`. A generator `g` of `Γ₁` keeps its arity `a_g` and its
number `d_g` and has the cell `G₂(φ_g)`; a generator `g` of `Γ₂` has the arity `π(a_g)`, the number
`d_g`, and the cell `φ_g` moved from `G₂(a_g)` to `G₂(G₁(π(a_g)))` along the equation
`G₁(π(a_g)) = a_g`. Restriction along a composite is described with this generator system
(`thm:restriction-compose`, in `Compose.lean`).

Let `t` be a cellular tower from `C`, with stages `C_ℓ`, steps `F_ℓ : C_ℓ → C_{ℓ+1}`, filler data
`K_ℓ`, composites `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps and inverses on objects `F_{<ℓ}^{-1}`
(`CellularTower.objSect`, `def:object-sections`). The generator system `Γ_{<ℓ}` of `F_{<ℓ}`
(`CellularTower.genUpTo`) has no generators for `ℓ = 0`, and `Γ_{<ℓ+1}` is the composite generator
system of `Γ_{<ℓ}` and the generator system of `K_ℓ` (`GenSystem.ofFiller`) through `F_{<ℓ}^{-1}`.
The map `gen_ℓ` (`CellularTower.genUpToEquiv`) sends each generator of `Γ_{<ℓ}` to the generator of
the tower that it is. It is a bijection onto the generators of the tower of level less than `ℓ`
(`genUpToEquiv_level`, `genUpToEquiv_injective`, `genUpToEquiv_surjective`); a generator `g` with
`gen_ℓ(g) = (k, j)` has the arity `F_{<k}^{-1}(S_{k,j})` (`genUpToEquiv_arity`); and for a
presentation `P = (t, λ)` of a relative cellular morphism `F : C → D`, the cell `φ_g` of `g`,
carried into `D` by `λ_ℓ`, is the cell of `gen_ℓ(g)` in the generator system of `P`
(`RelCellular.genUpTo_fill`).

The last equation compares cells whose dimensions and objects are equal only by a proof, so it is
stated between triples of a dimension, an object and a cell (`rem:transport`). Such equations are
proved with `cell_triple_congr` (cells along equal morphisms) and `cell_triple_eqToHom` (a cell
moved along two equations of its object), in `Globular/Cell.lean`, and `gen_elt_of_triple`, in
`Globular/PresheafCell.lean`, turns one into an equation between the cells `φ^* w` generated from an
element `w` of a presheaf.

## Background

* Generator systems (`GenSystem`, `def:generator-system`), the generator system of filler data
  (`GenSystem.ofFiller`), and the arities `a_g` and the generator system `Γ_P` of a presentation
  (`RelCellular.genArity`, `RelCellular.genSystem`, `def:presentation-generators`), with the
  equation `λ_{k+1}(F_k(S_g)) = F(a_g)` (`RelCellular.genArity_spec`,
  `lem:presentation-generator-arity`), are in `Cellular/Generators.lean`.
* The composite of the first `ℓ` steps (`chainUpTo`, `def:tower-composite`, in
  `Cellular/Composite.lean`) satisfies `F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}` by definition; its inverses on
  objects (`ObjSect`, `CellularTower.objSect`, `def:object-sections`) are in
  `Cellular/CompositeObjects.lean`.
* The generators of a tower are the pairs `(k, j)` of a level `k` and an index `j` of the filler
  data `K_k` (`CellularTower.Gen`, `def:tower-generator`, in `Cellular/Tower.lean`). The image of a
  cell `φ` under a morphism `G` is `G.cell φ` (`def:image-cell`, in `Globular/Cell.lean`).
* For a presheaf `Y` on `D`, an `n`-cell `φ : ι(Dₙ) → x` of `D` and an element `w ∈ Y(x)`,
  `Y.restrict φ w` is the `n`-cell `φ^* w` of `Y` (`Presheaf.Cell`, `def:presheaf-cell`, in
  `Globular/PresheafCell.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- **The composite generator system** `Γ₂ ∘_π Γ₁` (blueprint `def:composite-generators`). For
morphisms of globular extensions `G₁ : C → D₁` and `G₂ : D₁ → D₂` with generator systems `Γ₁` and
`Γ₂`, and a function `π` from the objects of `D₁` to those of `C` with `G₁(π(d)) = d` for every
object `d` (`hπ`), the generator system of `G₂ ∘ G₁` whose generators are those of `Γ₁` and those of
`Γ₂`. A generator `g` of `Γ₁` keeps its arity and its number `d_g` and has the cell `G₂(φ_g)`; a
generator `g` of `Γ₂` has the arity `π(a_g)`, the number `d_g`, and the cell `φ_g` followed by the
transport morphism `G₂(a_g) → G₂(G₁(π(a_g)))` of the equation `G₂(a_g) = G₂(G₁(π(a_g)))`, the image
under `G₂` of the reverse of the equation `G₁(π(a_g)) = a_g`. -/
def GenSystem.comp {C D₁ D₂ : GlobularExtension} {G₁ : GlobularFunctor C D₁}
    {G₂ : GlobularFunctor D₁ D₂} (Γ₁ : GenSystem G₁) (Γ₂ : GenSystem G₂)
    (π : D₁.cat.Obj → C.cat.Obj) (hπ : ∀ d : D₁.cat.Obj, G₁.obj (π d) = d) :
    GenSystem (GlobularFunctor.comp G₂ G₁) where
  Gen := Sum Γ₁.Gen Γ₂.Gen
  arity
    | Sum.inl g => Γ₁.arity g
    | Sum.inr g => π (Γ₂.arity g)
  pairDim
    | Sum.inl g => Γ₁.pairDim g
    | Sum.inr g => Γ₂.pairDim g
  fill
    | Sum.inl g => G₂.cell (Γ₁.fill g)
    | Sum.inr g => D₂.cat.comp (eqToHom (congrArg G₂.obj (hπ (Γ₂.arity g))).symm) (Γ₂.fill g)

variable {C : GlobularExtension}

/-- The recursion step of `def:finite-tower-generators` (1): for a generator system `Γ` of the
composite `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps of a cellular tower `t`, the composite generator
system of `Γ` and the generator system of the filler data `K_ℓ` (`GenSystem.ofFiller`) through the
inverse on objects `F_{<ℓ}^{-1}` (`CellularTower.objSect`, `def:object-sections`), a generator
system for `F_ℓ ∘ F_{<ℓ} = F_{<ℓ+1}`. It is an abbreviation, so that the generators of the result
unfold to those of the composite generator system. -/
noncomputable abbrev CellularTower.genUpToSucc (t : CellularTower C) (ℓ : Nat)
    (Γ : GenSystem (chainUpTo t.chain ℓ)) : GenSystem (chainUpTo t.chain (ℓ + 1)) :=
  GenSystem.comp Γ (GenSystem.ofFiller (t.fillers ℓ)) (t.objSect.r ℓ) (t.objSect.upTo_r ℓ)

/-- **The generator system `Γ_{<ℓ}` of the composite of the first `ℓ` steps** of a cellular tower
(blueprint `def:finite-tower-generators` (1)), by recursion on `ℓ`: no generators for `ℓ = 0`, and
`CellularTower.genUpToSucc` applied to `Γ_{<ℓ}` for `ℓ + 1`. -/
noncomputable def CellularTower.genUpTo (t : CellularTower C) :
    (ℓ : Nat) → GenSystem (chainUpTo t.chain ℓ)
  | 0 => ⟨Empty, fun g => Empty.elim g, fun g => Empty.elim g, fun g => Empty.elim g⟩
  | ℓ + 1 => t.genUpToSucc ℓ (t.genUpTo ℓ)

/-- **The map `gen_ℓ` from the generators of `Γ_{<ℓ}` to the generators of the tower** (blueprint
`def:finite-tower-generators` (2)), by recursion on `ℓ`: at `ℓ + 1`, a generator of `Γ_{<ℓ}` is sent
by `gen_ℓ`, and the generator `j` of the filler data `K_ℓ` to the generator `(ℓ, j)` of the tower.
-/
def CellularTower.genUpToEquiv (t : CellularTower C) : (ℓ : Nat) → (t.genUpTo ℓ).Gen → t.Gen
  | 0, g => Empty.elim g
  | ℓ + 1, Sum.inl g => t.genUpToEquiv ℓ g
  | ℓ + 1, Sum.inr j => ⟨ℓ, j⟩

/-- **The generators of the first steps have lower level** (blueprint `lem:finite-tower-generators`
(1)): for every generator `g` of `Γ_{<ℓ}`, the level of `gen_ℓ(g)` is less than `ℓ`. The proof is by
induction on `ℓ`. -/
theorem CellularTower.genUpToEquiv_level (t : CellularTower C) :
    ∀ (ℓ : Nat) (g : (t.genUpTo ℓ).Gen), (t.genUpToEquiv ℓ g).1 < ℓ
  | 0, g => Empty.elim g
  | ℓ + 1, Sum.inl g => Nat.lt_succ_of_lt (t.genUpToEquiv_level ℓ g)
  | ℓ + 1, Sum.inr _ => Nat.lt_succ_self ℓ

/-- **The map `gen_ℓ` is injective** (blueprint `lem:finite-tower-generators` (2)). By induction on
`ℓ`: at `ℓ + 1`, a generator of `Γ_{<ℓ}` has level less than `ℓ`, so it is not sent to a generator
`(ℓ, j)`. -/
theorem CellularTower.genUpToEquiv_injective (t : CellularTower C) :
    ∀ ℓ : Nat, Function.Injective (t.genUpToEquiv ℓ)
  | 0 => fun g => Empty.elim g
  | ℓ + 1 => fun g g' h => by
    match g, g', h with
    | Sum.inl g, Sum.inl g', h' => exact congrArg Sum.inl (t.genUpToEquiv_injective ℓ h')
    | Sum.inl g, Sum.inr _, h' =>
      exact absurd (Eq.subst (motive := fun s : t.Gen => s.1 < ℓ) h' (t.genUpToEquiv_level ℓ g))
        (Nat.lt_irrefl ℓ)
    | Sum.inr _, Sum.inl g', h' =>
      exact absurd (Eq.subst (motive := fun s : t.Gen => s.1 < ℓ) h'.symm
        (t.genUpToEquiv_level ℓ g')) (Nat.lt_irrefl ℓ)
    | Sum.inr j, Sum.inr j', h' =>
      have h₁ := Sigma.mk.inj h'
      exact congrArg Sum.inr (eq_of_heq h₁.right)

/-- **Every generator of lower level comes from the first steps** (blueprint
`lem:finite-tower-generators` (3)): every generator of the tower of level less than `ℓ` is
`gen_ℓ(g)` for a generator `g` of `Γ_{<ℓ}`. By induction on `ℓ`: a generator `(k, j)` with
`k < ℓ + 1` has `k < ℓ`, and comes from `Γ_{<ℓ}`, or `k = ℓ`, and is the image of `j`. -/
theorem CellularTower.genUpToEquiv_surjective (t : CellularTower C) :
    ∀ (ℓ : Nat) (g : t.Gen), g.1 < ℓ → ∃ g' : (t.genUpTo ℓ).Gen, t.genUpToEquiv ℓ g' = g
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | ℓ + 1, ⟨k, j⟩, h => by
    cases Nat.lt_or_ge k ℓ with
    | inl hk =>
      exact Exists.elim (t.genUpToEquiv_surjective ℓ ⟨k, j⟩ hk) (fun g' hg' => ⟨Sum.inl g', hg'⟩)
    | inr hk =>
      have hkℓ : k = ℓ := Nat.le_antisymm (Nat.le_of_lt_succ h) hk
      subst hkℓ
      exact ⟨Sum.inr j, rfl⟩

/-- **The arities of the generators of the first steps** (blueprint
`lem:finite-tower-generator-fillers` (1)): a generator `g` of `Γ_{<ℓ}` with `gen_ℓ(g) = (k, j)` has
the arity `F_{<k}^{-1}(S_{k,j})`, where `S_{k,j}` is the object of the pair `p_{k,j}` of `K_k`. By
induction on `ℓ`; for the generator `j` of `K_ℓ` both sides are `F_{<ℓ}^{-1}(S_{ℓ,j})` by
definition. -/
theorem CellularTower.genUpToEquiv_arity (t : CellularTower C) :
    ∀ (ℓ : Nat) (g : (t.genUpTo ℓ).Gen),
      (t.genUpTo ℓ).arity g = t.objSect.r (t.genUpToEquiv ℓ g).1 (t.genUpToEquiv ℓ g).pair.obj
  | 0, g => Empty.elim g
  | ℓ + 1, Sum.inl g => t.genUpToEquiv_arity ℓ g
  | _ + 1, Sum.inr _ => rfl

variable {D : GlobularExtension} {F : GlobularFunctor C D}

/-- **The cells of the generators of the first steps** (blueprint
`lem:finite-tower-generator-fillers` (2)). Let `P = (t, λ)` be a presentation of a relative cellular
morphism `F : C → D`, with legs `λ_ℓ : C_ℓ → D`, and let `g` be a generator of `Γ_{<ℓ}` with
`g' = gen_ℓ(g)`. Then the triple of the dimension `d_g + 1`, the object `λ_ℓ(F_{<ℓ}(a_g))` and the
cell `λ_ℓ(φ_g)` equals the triple of the dimension `d_{g'} + 1`, the object `F(a_{g'})` and the cell
`φ_{g'}` of `g'` in the generator system `Γ_P` of `P` (`def:presentation-generators`).

The proof is by induction on `ℓ`. A generator of `Γ_{<ℓ}` has at `ℓ + 1` the cell `F_ℓ(φ_g)`, and
`λ_{ℓ+1}(F_ℓ(φ_g)) = λ_ℓ(φ_g)` by the cocone equation `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`, which reduces the claim
to the case `ℓ`. The generator `j` of `K_ℓ` has as cell the filler `h_{ℓ,j}` composed with a
transport morphism; the image of a composite cell is the composite of the images
(`GlobularFunctor.cell_postcomp`, `lem:cell-postcomp`), so both cells are the image
`λ_{ℓ+1}(h_{ℓ,j})` moved along two equations between the same objects. -/
theorem RelCellular.genUpTo_fill (P : RelCellular F) :
    ∀ (ℓ : Nat) (g : (P.tower.genUpTo ℓ).Gen),
      (⟨(P.tower.genUpTo ℓ).pairDim g + 1,
          (P.cocone.leg ℓ).obj ((chainUpTo P.tower.chain ℓ).obj ((P.tower.genUpTo ℓ).arity g)),
          (P.cocone.leg ℓ).cell ((P.tower.genUpTo ℓ).fill g)⟩ :
          Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y)
        = ⟨(P.tower.genUpToEquiv ℓ g).pair.dim + 1,
            F.obj (P.genArity (P.tower.genUpToEquiv ℓ g)),
            P.genSystem.fill (P.tower.genUpToEquiv ℓ g)⟩
  | 0, g => Empty.elim g
  | ℓ + 1, Sum.inl g => by
    -- A generator of `Γ_{<ℓ}`: `λ_{ℓ+1}(F_ℓ(φ_g)) = λ_ℓ(φ_g)`, and the induction hypothesis.
    refine Eq.trans ?_ (RelCellular.genUpTo_fill P ℓ g)
    show (⟨_, (P.cocone.leg (ℓ + 1)).obj ((P.tower.chain.step ℓ).obj _),
        (P.cocone.leg (ℓ + 1)).cell ((P.tower.chain.step ℓ).cell ((P.tower.genUpTo ℓ).fill g))⟩ :
        Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y) = _
    refine Eq.trans (congrArg (fun c => (⟨_, _, c⟩ : Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y))
      (GlobularFunctor.comp_cell (P.cocone.leg (ℓ + 1)) (P.tower.chain.step ℓ) _).symm) ?_
    exact cell_triple_congr (P.cocone.leg_step ℓ) _
  | ℓ + 1, Sum.inr j => by
    -- The generator `j` of `K_ℓ`: both cells are the image `λ_{ℓ+1}(h_{ℓ,j})` of the filler, moved
    -- along an equation of objects.
    show (⟨_, _, (P.cocone.leg (ℓ + 1)).cell ((P.tower.chain.next ℓ).cat.comp
        (eqToHom (congrArg (P.tower.chain.step ℓ).obj (P.tower.objSect.upTo_r ℓ _)).symm)
        ((P.tower.fillers ℓ).filler j).cell)⟩ : Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y)
      = ⟨_, _, D.cat.comp (eqToHom (P.genArity_spec ⟨ℓ, j⟩))
          ((P.cocone.leg (ℓ + 1)).cell ((P.tower.fillers ℓ).filler j).cell)⟩
    refine Eq.trans (congrArg (fun c => (⟨_, _, c⟩ : Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y))
      (GlobularFunctor.cell_postcomp (P.cocone.leg (ℓ + 1)) _ _)) ?_
    refine Eq.trans (congrArg (fun c => (⟨_, _, D.cat.comp c _⟩ :
      Σ n : Nat, Σ y : D.cat.Obj, D.Cell n y)) ((P.cocone.leg (ℓ + 1)).functor.map_eqToHom _)) ?_
    exact cell_triple_eqToHom _ _ _

end HomotopyHypothesis.Globular
