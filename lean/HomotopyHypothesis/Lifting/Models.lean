import HomotopyHypothesis.Lifting.Cocomplete
import HomotopyHypothesis.Models.BoundaryExists
import HomotopyHypothesis.Models.Complex
import HomotopyHypothesis.Models.Presentable
import HomotopyHypothesis.Models.Colimits

/-!
# The boundary inclusions of models as a family

This file formalizes the section "Boundary inclusions of models" (`sec:lifting-models`) of the
blueprint chapter "Lifting properties and the small object argument" (`ch:lifting`): the family
`I` of the boundary inclusions `b_n : ∂D^n → D^n` of the constructed boundary models
(`boundaryInclusionFamily`, `def:boundary-inclusion-family`); the comparison of attachments of
cells along cell data with attachments of `I`-cells (`isAttachment_iff_isCellAttachment`,
`isAttachment_of_isCellAttachment`, `lem:attachment-is-family-attachment`, through the squares on
a boundary inclusion, `lem:boundary-inclusion-square`), with the consequence that relative cell
complexes are relative `I`-cell complexes (`isRelCellComplex_iff_isCellComplex`,
`cor:rel-cell-complex-family`); the smallness of the globe models and of the boundary models
relative to every cell chain, with the colimits of cell chains (`isSmallRel_globeModel`,
`isSmallRel_bdryModel`, `hasCellChainColimits`, `lem:model-small`); and the attachments of the cells
of every family of morphisms of models (`hasAttachments`, `lem:model-attachments`).

The formalization follows the blueprint. The equation `z̃ ∘ b_n = φ ∘ g` holds exactly when `∂z =
φ(g(u_n))` (`homOfCell_comp_bdryIncl_eq_iff`, `lem:boundary-inclusion-square`). The lemmas
`comp_homOfCell`, `homOfCell_injective`, `bdryModel_hom_ext` and `bdryMap_homOfCell_comp_bdryIncl`
have no blueprint node: they are the computations of the proofs; so has
`bdryOf_cellOfHom_of_comp_eq`, which reads a square from `b_n` in cells for later chapters. For a
morphism `g` and a cell `x`, `g ∘ x̃ = (g x)~`; two cells named by the same morphism are equal;
morphisms out of `∂D^n` are determined by their value at `u_n`; and `(z̃ ∘ b_n)(u_n) = ∂z`.

## Background

For an `n`-cell `x` of a presheaf, `homOfCell x : D^n → X` is the morphism `x̃` naming `x`, and
`cellOfHom g = g(γ_n)` is the cell named by `g : D^n → X` (`Models/Boundary.lean`,
`def:globe-model-maps`); the two are inverse (`lem:globe-model-represents`). The boundary model
`bdryModel E n` (`∂D^n`) with its universal boundary datum `bdryModelBdry E n` (`u_n`) is
constructed in `Models/BoundaryExists.lean` (`def:boundary-model-construction`), and
`isBoundaryModel_bdryModel` says that every boundary datum `β` of dimension `n` of a model `Y` is
`g(u_n)` for exactly one morphism of models `g : ∂D^n → Y` (`thm:boundary-model-exists`). Its
boundary inclusion `bdryIncl` is the morphism `∂D^n → D^n` carrying `u_n` to the boundary of the
generic cell (`def:boundary-inclusion`). `IsAttachment i K c` (`Models/Attach.lean`,
`def:is-attachment`) says that `i` attaches the cells `c_a` along the cell data `K`, and
`IsRelCellComplex f` (`Models/Complex.lean`, `def:rel-cell-complex`) that `f` has a presentation
as a relative cell complex.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-- `g ∘ x̃ = (g x)~` for a morphism of models `g : X → Y` and an `n`-cell `x` of `X`: both send
the generic `n`-cell to `g(x)` (no blueprint node; the naturality of the Yoneda bijection of
`lem:globe-model-represents`, used in the proofs of `lem:attachment-is-family-attachment` and
`lem:source-attachment-pushout`). -/
theorem comp_homOfCell {X Y : Mod E} (g : (modelCat E).Hom X Y) {n : Nat} (x : X.val.Cell n) :
    (modelCat E).comp g (homOfCell x) = homOfCell (g.app _ x) := by
  refine Eq.trans (homOfCell_cellOfHom _).symm ?_
  refine congrArg homOfCell ?_
  show g.app _ ((homOfCell x).app _ (globeCell E n)) = g.app _ x
  exact congrArg (g.app _) (homOfCell_globeCell x)

/-- Two `n`-cells named by the same morphism out of `D^n` are equal (no blueprint node; the
injectivity half of `lem:globe-model-represents`). -/
theorem homOfCell_injective {X : Presheaf E.cat} {n : Nat} {x y : X.Cell n}
    (h : homOfCell (E := E) x = homOfCell y) : x = y :=
  Eq.trans (cellOfHom_homOfCell x).symm (Eq.trans (congrArg cellOfHom h) (cellOfHom_homOfCell y))

/-- **The family `I` of the boundary inclusions** (blueprint `def:boundary-inclusion-family`): the
family of morphisms of models indexed by the natural numbers whose member at `n` is the boundary
inclusion `b_n : ∂D^n → D^n` of the boundary model `(∂D^n, u_n)` of
`def:boundary-model-construction`, a boundary model by `thm:boundary-model-exists`. -/
noncomputable def boundaryInclusionFamily (E : GlobularExtension) :
    MorphismFamily (modelCat E) where
  Index := Nat
  src := bdryModel E
  tgt := globeModel E
  map n := bdryIncl (isBoundaryModel_bdryModel E n)

/-- Two morphisms of models out of `∂D^n` with the same value at `u_n` are equal (no blueprint
node; the uniqueness clause of `thm:boundary-model-exists`). -/
theorem bdryModel_hom_ext {Y : Mod E} {n : Nat} (g₁ g₂ : (modelCat E).Hom (bdryModel E n) Y)
    (h : Presheaf.Bdry.map g₁ n (bdryModelBdry E n) = Presheaf.Bdry.map g₂ n (bdryModelBdry E n)) :
    g₁ = g₂ :=
  Exists.elim ((isBoundaryModel_bdryModel E n).universal Y
      (Presheaf.Bdry.map g₂ n (bdryModelBdry E n)))
    (fun _ hg => Eq.trans (hg.right g₁ h) (hg.right g₂ rfl).symm)

/-- The value of `z̃ ∘ b_n` at `u_n` is the boundary of `z`: for an `n`-cell `z` of a model `Y`,
`(z̃ ∘ b_n)(u_n) = z̃(∂γ_n) = ∂z` (no blueprint node; a computation of the proofs of
`lem:boundary-inclusion-square` and `lem:injective-cells`). -/
theorem bdryMap_homOfCell_comp_bdryIncl {Y : Mod E} {n : Nat} (z : Y.val.Cell n) :
    Presheaf.Bdry.map ((modelCat E).comp (homOfCell z) ((boundaryInclusionFamily E).map n))
      n (bdryModelBdry E n) = Y.val.bdryOf n z := by
  refine Eq.trans (Presheaf.Bdry.map_comp (homOfCell z) (bdryIncl (isBoundaryModel_bdryModel E n))
    n (bdryModelBdry E n)) ?_
  refine Eq.trans (congrArg (Presheaf.Bdry.map (homOfCell z) n)
    (bdryIncl_bdry (isBoundaryModel_bdryModel E n))) ?_
  refine Eq.trans (Presheaf.bdryOf_map (homOfCell z) n (globeCell E n)) ?_
  exact congrArg (Y.val.bdryOf n) (homOfCell_globeCell z)

/-- **Squares on a boundary inclusion** (blueprint `lem:boundary-inclusion-square`): for an
`n`-cell `z` of a model `Y` and morphisms of models `φ : Z → Y` and `g : ∂D^n → Z`, the equation
`z̃ ∘ b_n = φ ∘ g` holds exactly when `∂z = φ(g(u_n))`. Both sides are morphisms out of `∂D^n`,
determined by their values at `u_n` (`bdryModel_hom_ext`), which are `∂z`
(`bdryMap_homOfCell_comp_bdryIncl`) and `φ(g(u_n))`. -/
theorem homOfCell_comp_bdryIncl_eq_iff {Y Z : Mod E} {n : Nat} (z : Y.val.Cell n)
    (φ : (modelCat E).Hom Z Y) (g : (modelCat E).Hom (bdryModel E n) Z) :
    (modelCat E).comp (homOfCell z) ((boundaryInclusionFamily E).map n) = (modelCat E).comp φ g ↔
      Y.val.bdryOf n z = Presheaf.Bdry.map φ n (Presheaf.Bdry.map g n (bdryModelBdry E n)) := by
  have key := bdryMap_homOfCell_comp_bdryIncl (E := E) z
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Eq.trans key.symm ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t n (bdryModelBdry E n)) h) ?_
    exact Presheaf.Bdry.map_comp φ g n (bdryModelBdry E n)
  · refine bdryModel_hom_ext _ _ (Eq.trans key (Eq.trans h ?_))
    exact (Presheaf.Bdry.map_comp φ g n (bdryModelBdry E n)).symm

/-- A square from `b_n` to a morphism of models `f : X → Y`, read in cells: if `b ∘ b_n = f ∘ u`
for `u : ∂D^n → X` and `b : D^n → Y`, then the cell `b(γ_n)` has boundary `f(u(u_n))` (no
blueprint node; `lem:boundary-inclusion-square` for the cell `b(γ_n)`, whose morphism `D^n → Y` is
`b`). It translates a lifting problem into cells in `lem:injective-cells` and in
`lem:weq-is-ball-lifting`. -/
theorem bdryOf_cellOfHom_of_comp_eq {X Y : Mod E} (f : (modelCat E).Hom X Y) {n : Nat}
    (u : (modelCat E).Hom (bdryModel E n) X) (b : (modelCat E).Hom (globeModel E n) Y)
    (hb : (modelCat E).comp b ((boundaryInclusionFamily E).map n) = (modelCat E).comp f u) :
    Y.val.bdryOf n (cellOfHom b)
      = Presheaf.Bdry.map f n (Presheaf.Bdry.map u n (bdryModelBdry E n)) :=
  (homOfCell_comp_bdryIncl_eq_iff (cellOfHom b) f u).mp
    (Eq.trans (congrArg (fun t => (modelCat E).comp t ((boundaryInclusionFamily E).map n))
      (homOfCell_cellOfHom b)) hb)

/-- **Attachments along cell data are attachments of `I`-cells** (blueprint
`lem:attachment-is-family-attachment` (a)). Let `i : X → X'` be a morphism of models, `K` cell
data on `X` with set `A`, dimensions `n_a` and boundary data `β_a`, `g_a : ∂D^{n_a} → X` morphisms
of models with `g_a(u_{n_a}) = β_a`, and `c_a` cells of `X'` of dimension `n_a`. Then `i` attaches
the cells `c` to `X` along `K` if and only if `i` attaches `I`-cells to `X` along the attaching
maps `(n_a, g_a)_{a ∈ A}` with characteristic maps `c̃_a : D^{n_a} → X'`. -/
theorem isAttachment_iff_isCellAttachment {X X' : Mod E} (i : (modelCat E).Hom X X')
    (K : CellData X.val) (g : (a : K.Index) → (modelCat E).Hom (bdryModel E (K.dim a)) X)
    (hg : ∀ a : K.Index,
      Presheaf.Bdry.map (g a) (K.dim a) (bdryModelBdry E (K.dim a)) = K.bdry a)
    (c : (a : K.Index) → X'.val.Cell (K.dim a)) :
    IsAttachment i K c ↔ (boundaryInclusionFamily E).IsCellAttachment ⟨K.Index, K.dim, g⟩ i
      (fun a => homOfCell (c a)) := by
  -- For a cell `z` of dimension `n_a`, `z̃ ∘ b_{n_a} = φ ∘ g_a` exactly when `∂z = φ(β_a)`.
  have hsq : ∀ {Y : Mod E} (φ : (modelCat E).Hom X Y) (a : K.Index) (z : Y.val.Cell (K.dim a)),
      (modelCat E).comp (homOfCell z) ((boundaryInclusionFamily E).map (K.dim a))
        = (modelCat E).comp φ (g a) ↔ Y.val.bdryOf (K.dim a) z = Presheaf.Bdry.map φ (K.dim a) (K.bdry a) := by
    intro Y φ a z
    rw [← hg a]
    exact homOfCell_comp_bdryIncl_eq_iff z φ (g a)
  refine ⟨fun h => ⟨fun a => ?_, fun Y φ ψ hψ => ?_⟩, fun p => ⟨fun a => ?_, fun Y φ z hz => ?_⟩⟩
  · -- "Only if", condition (1): `∂c_a = i(β_a)`.
    exact (hsq i a (c a)).mpr (h.bdry_cell a)
  · -- "Only if", condition (2): the cells `z_a = ψ_a(γ)` have boundary `φ(β_a)`, since
    -- `z̃_a = ψ_a`.
    have hz : ∀ a : K.Index, Y.val.bdryOf (K.dim a) (cellOfHom (ψ a))
        = Presheaf.Bdry.map φ (K.dim a) (K.bdry a) := by
      intro a
      refine (hsq φ a (cellOfHom (ψ a))).mp ?_
      rw [homOfCell_cellOfHom (ψ a)]
      exact hψ a
    refine Exists.elim (h.universal Y φ (fun a => cellOfHom (ψ a)) hz)
      (fun χ hχ => ⟨χ, ⟨hχ.left.left, fun a => ?_⟩, fun χ' hχ' => hχ.right χ' ⟨hχ'.left, fun a => ?_⟩⟩)
    · -- `χ ∘ c̃_a = (χ c_a)~ = (ψ_a γ)~ = ψ_a`.
      refine Eq.trans (comp_homOfCell χ (c a)) ?_
      refine Eq.trans (congrArg homOfCell (hχ.left.right a)) ?_
      exact homOfCell_cellOfHom (ψ a)
    · -- `χ'(c_a) = (χ' ∘ c̃_a)(γ) = ψ_a(γ)`.
      refine homOfCell_injective ?_
      exact Eq.trans (comp_homOfCell χ' (c a)).symm (Eq.trans (hχ'.right a) (homOfCell_cellOfHom (ψ a)).symm)
  · -- "If", condition (1): `∂c_a = i(β_a)`, from `c̃_a ∘ b = i ∘ g_a`.
    exact (hsq i a (c a)).mp (p.comm a)
  · -- "If", condition (2): the morphisms `z̃_a` satisfy `z̃_a ∘ b = φ ∘ g_a`.
    refine Exists.elim (p.universal Y φ (fun a => homOfCell (z a)) (fun a => (hsq φ a (z a)).mpr (hz a)))
      (fun χ hχ => ⟨χ, ⟨hχ.left.left, fun a => ?_⟩, fun χ' hχ' => hχ.right χ' ⟨hχ'.left, fun a => ?_⟩⟩)
    · -- `χ(c_a)` is the value at `γ` of `χ ∘ c̃_a = z̃_a`.
      exact homOfCell_injective (Eq.trans (comp_homOfCell χ (c a)).symm (hχ.left.right a))
    · -- `χ' ∘ c̃_a = (χ' c_a)~ = z̃_a`.
      exact Eq.trans (comp_homOfCell χ' (c a)) (congrArg homOfCell (hχ'.right a))

/-- **Attachments of `I`-cells are attachments along cell data** (blueprint
`lem:attachment-is-family-attachment` (b)). Let `g` be attaching maps for `I` on a model `X`, with
set `K`, members `n_k` and morphisms `g_k : ∂D^{n_k} → X`, and let `i : X → X'` attach `I`-cells to
`X` along `g` with characteristic maps `h_k : D^{n_k} → X'`. Then `i` attaches the cells
`h_k(γ_{n_k})` to `X` along the cell data with set `K`, dimensions `n_k` and boundary data
`g_k(u_{n_k})`. -/
theorem isAttachment_of_isCellAttachment {X X' : Mod E}
    {g : (boundaryInclusionFamily E).AttachingMaps X} {i : (modelCat E).Hom X X'}
    {h : (k : g.Index) → (modelCat E).Hom (globeModel E (g.label k)) X'}
    (p : (boundaryInclusionFamily E).IsCellAttachment g i h) :
    IsAttachment i ⟨g.Index, g.label,
        fun k => Presheaf.Bdry.map (g.map k) (g.label k) (bdryModelBdry E (g.label k))⟩
      (fun k => cellOfHom (h k)) := by
  -- The morphism naming `h_k(γ)` is `h_k` (`lem:globe-model-represents`), so part (a) applies.
  have hh : (fun k => homOfCell (cellOfHom (h k))) = h := funext (fun k => homOfCell_cellOfHom (h k))
  refine (isAttachment_iff_isCellAttachment i _ g.map (fun _ => rfl) _).mpr ?_
  rw [hh]
  exact p

/-- **Relative cell complexes are the relative `I`-cell complexes** (blueprint
`cor:rel-cell-complex-family`): a morphism of models `f` is a relative cell complex
(`def:rel-cell-complex`) if and only if it is a relative `I`-cell complex
(`def:family-cell-complex`). The two notions have the same chain and the same colimit cocone, and
their steps correspond by `lem:attachment-is-family-attachment`; the morphisms `g_a` with
`g_a(u) = β_a` are chosen by `thm:boundary-model-exists`. -/
theorem isRelCellComplex_iff_isCellComplex {X Y : Mod E} (f : (modelCat E).Hom X Y) :
    IsRelCellComplex f ↔ (boundaryInclusionFamily E).IsCellComplex f := by
  refine ⟨fun ⟨P⟩ => ?_, fun hf => ?_⟩
  · -- From a presentation: each step attaches `I`-cells along chosen morphisms `g_a`.
    have hg : ∀ (n : Nat) (a : (P.cells n).Index), ∃ g : (modelCat E).Hom
        (bdryModel E ((P.cells n).dim a)) (P.chain.obj n),
        Presheaf.Bdry.map g ((P.cells n).dim a) (bdryModelBdry E ((P.cells n).dim a))
          = (P.cells n).bdry a :=
      fun n a => Exists.elim ((isBoundaryModel_bdryModel E ((P.cells n).dim a)).universal
        (P.chain.obj n) ((P.cells n).bdry a)) (fun g hg => ⟨g, hg.left⟩)
    refine ⟨P.chain, P.cocone, fun n => ?_, P.isColimit, P.leg_zero⟩
    exact ⟨⟨(P.cells n).Index, (P.cells n).dim, fun a => (hg n a).choose⟩,
      fun a => homOfCell (P.newCell n a),
      (isAttachment_iff_isCellAttachment (P.chain.step n) (P.cells n) (fun a => (hg n a).choose)
        (fun a => (hg n a).choose_spec) (P.newCell n)).mp (P.attach n)⟩
  · -- From an `I`-cell chain: each step attaches cells along chosen attaching maps (part (b)).
    obtain ⟨c, d, hc, hd, h0⟩ := hf
    exact ⟨{ chain := c
             cells := fun n => ⟨(hc n).choose.Index, (hc n).choose.label,
               fun k => Presheaf.Bdry.map ((hc n).choose.map k) ((hc n).choose.label k)
                 (bdryModelBdry E ((hc n).choose.label k))⟩
             newCell := fun n k => cellOfHom ((hc n).choose_spec.choose k)
             attach := fun n => isAttachment_of_isCellAttachment (hc n).choose_spec.choose_spec
             cocone := d
             leg_zero := h0
             isColimit := hd }⟩

/-- **Globe models are small** (blueprint `lem:model-small` (1)): for every family `A` of morphisms
of models and every `n`, the globe model `D^n` is small relative to `A`-cell chains. It is finitely
presentable (`isFinitelyPresentable_globeModel`, `lem:globe-boundary-finitely-presentable`), and
finitely presentable objects are small (`lem:finitely-presentable-small`). -/
theorem isSmallRel_globeModel (A : MorphismFamily (modelCat E)) (n : Nat) :
    A.IsSmallRel (globeModel E n) :=
  A.isSmallRel_of_isFinitelyPresentable (isFinitelyPresentable_globeModel E n)

/-- **Boundary models are small** (blueprint `lem:model-small` (2)): for every family `A` of
morphisms of models and every `n`, the boundary model `∂D^n` is small relative to `A`-cell chains.
It is a boundary model (`isBoundaryModel_bdryModel`), hence finitely presentable
(`isFinitelyPresentable_of_isBoundaryModel`, `lem:globe-boundary-finitely-presentable`), and finitely
presentable objects are small (`lem:finitely-presentable-small`). -/
theorem isSmallRel_bdryModel (A : MorphismFamily (modelCat E)) (n : Nat) :
    A.IsSmallRel (bdryModel E n) :=
  A.isSmallRel_of_isFinitelyPresentable
    (isFinitelyPresentable_of_isBoundaryModel (isBoundaryModel_bdryModel E n))

/-- **Cell chains of models have colimits** (blueprint `lem:model-small` (3)): for every family
`A` of morphisms of models, every `A`-cell chain has a colimit cocone, the objectwise colimit
(`thm:model-chain-colimit`); every chain of models has one. -/
theorem hasCellChainColimits (A : MorphismFamily (modelCat E)) : A.HasCellChainColimits :=
  fun _ c _ => ⟨_, modelChainCocone c, modelChainCocone_isColimit c⟩

/-- **Families of morphisms of models have attachments** (blueprint `lem:model-attachments`): for
every globular extension `E`, every family `A` of morphisms of the category of models of `E` has
attachments. The category of models is cocomplete (`isCocomplete_modelCat`, `thm:model-colimits`),
and `lem:cocomplete-attachments` applies. -/
theorem hasAttachments (A : MorphismFamily (modelCat E)) : A.HasAttachments :=
  A.hasAttachments_of_isCocomplete (isCocomplete_modelCat E)

end HomotopyHypothesis.Model
