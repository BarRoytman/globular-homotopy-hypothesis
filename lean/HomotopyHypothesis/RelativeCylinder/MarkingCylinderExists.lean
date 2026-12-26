import HomotopyHypothesis.RelativeCylinder.MarkingCylinder
import HomotopyHypothesis.RelativeCylinder.SetCylinderExists
import HomotopyHypothesis.RelativeCylinder.TwoStepComplex

/-!
# Existence of relative cylinders of markings

For a globular extension `E` with composition operations `O`, a table `T` and a marking `S` of
`T`, this file proves that `S` has a relative cylinder over `E` and `O` (blueprint
`thm:marking-relative-cylinder-exists`, `nonempty_relCylinder`) and fixes one, the relative
cylinder `J_S` of `S` (`def:chosen-relative-cylinder`, `relCyl`); these two are used elsewhere.
The proof is that of the blueprint; three of its points are as follows. The composition of two
presentations is the separate statement `exists_relCellComplex_twoStep` of TwoStepComplex.lean,
which has no blueprint node. The stage clauses of the two presentations are discarded,
since property (ii) of a relative cylinder has every stage clause true, so `lem:depth-empty` is
not used. For the free model `F_S` on `S` and the morphism `j` from it to a relative cylinder
`Z` of `S ⊆ [T]`, the composite presents `j ∘ (∅ → F_S)`, which is `∅ → Z` because only one
morphism leaves the empty model (`eq_emptyHom`). The section `Cells` (no blueprint node) matches
the indices of the two presentations with the cylinder cells of `S`.

## Background

A presentation `P` of a morphism of models `i : X → X'` (`RelCellComplex i`, `Models/Complex.lean`,
`def:rel-cell-complex`) has indices `P.Idx`, the pairs of a step and a cell attached at it, and
`P.cellOf a` is the attached cell of `a`, read in `X'`, with its dimension
(`def:presentation-index`); the trivial presentation `trivialComplex X` of the identity of `X`
attaches no cells (`Models/Enlargement.lean`, `def:trivial-presentation`). The predicate
`IsChainColimit obj step leg` (`Prerequisites/ChainSteps.lean`, `def:chain-colimit-unbundled`)
says that the `leg n` form a colimit cocone of the chain with stages `obj n` and steps `step n`. A
cylinder datum `(β, θ, μ)` for `S ⊆ [T]` (`CylDatum O T.cellSet S.cells Y`,
`def:set-cylinder-datum`) has a bottom and a top `β, θ : [T] → ι^*Y` agreeing on `S` and middle
cells `μ_v` at the marks `v`; its cells at the cylinder generators `b(v)`, `t(v)`, `m(v)`
(`SetCylCell`, `def:set-cylinder-generators`) are `β(v)`, `θ(v)`, `μ_v`. A cylinder datum for the
marking `S` (`MarkingCylDatum O S Y`, `def:marking-cylinder-datum`) has instead a bottom and a top
`D^T → Y`; `MarkingCylDatum.ofCylDatum` sends `(β, θ, μ)` to `(β̄, θ̄, μ)`, where `β̄ : D^T → Y` is
the morphism of models with `β̄(e) = β(e)` for every cell `e` of `[T]`
(`def:marking-cylinder-datum-set`). The cylinder cells of `S` are the symbols `βe`, `θv`, `μ_v`
(`CylinderCell S`, `def:marking-cylinder-cells`), and `d.cellOf` gives the cell of a datum `d` at
each. A relative cylinder of `S` (`RelCylinder O S`, `def:marking-relative-cylinder`) is a complex
with a cylinder datum for `S` that (i) every cylinder datum for `S` receives from exactly one
morphism of models, and (ii) whose presentation attaches exactly the cells of the datum at the
cylinder cells. These four notions are defined in `RelativeCylinder/SetCylinder.lean`,
`MarkingDatum.lean` and `MarkingCylinder.lean`. In the statements, `S.cells.toPresheaf` is `S` as
a globular set, `emptySub W` the empty sub-presheaf of `W`, and `(modelCat E).comp g f` is `g ∘ f`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### The attached cells of the relative cylinder -/

section Cells

variable {O : CompositionOps E} {T : Table} {S : T.Marking}

variable (S) in
/-- Sends an index of the standard presentation of `∅ → F_S`, a cell `e` of `S` (outside the empty
sub-presheaf), to the cylinder cell `βe`. -/
def baseCylinderCell :
    (Σ n : Nat, {w : S.cells.toPresheaf.obj n // ¬ (emptySub S.cells.toPresheaf).mem n w}) →
      CylinderCell S :=
  fun c => CylinderCell.bot c.2.val.val

/-- Sends the cylinder generators `b(v)`, `t(v)` and `m(v)` of `S ⊆ [T]`, for a mark `v` of `S`, to
the cylinder cells `βv`, `θv` and `μ_v` of the marking `S`. -/
def markCylinderCell : SetCylCell T.cellSet S.cells → CylinderCell S
  | SetCylCell.bot _ w _ => CylinderCell.bot w
  | SetCylCell.top _ w hw => CylinderCell.top w hw
  | SetCylCell.mid _ w hw => CylinderCell.mid w hw

/-- The map `baseCylinderCell` is injective. -/
theorem baseCylinderCell_injective : Function.Injective (baseCylinderCell S) := by
  intro c c' h
  cases c with
  | mk n w =>
    cases w with
    | mk w hw =>
      cases w with
      | mk w hm =>
        cases c' with
        | mk n' w' =>
          cases w' with
          | mk w' hw' =>
            cases w' with
            | mk w' hm' =>
              cases h
              rfl

/-- The map `markCylinderCell` is injective. -/
theorem markCylinderCell_injective : Function.Injective (markCylinderCell (S := S)) := by
  intro x y h
  cases x with
  | bot n w hw =>
    cases y with
    | bot n' w' hw' => cases h; rfl
    | top n' w' hw' => cases h
    | mid n' w' hw' => cases h
  | top n w hw =>
    cases y with
    | bot n' w' hw' => cases h
    | top n' w' hw' => cases h; rfl
    | mid n' w' hw' => cases h
  | mid n w hw =>
    cases y with
    | bot n' w' hw' => cases h
    | top n' w' hw' => cases h
    | mid n' w' hw' => cases h; rfl

/-- The maps `baseCylinderCell` and `markCylinderCell` have disjoint images: for a cell `e` of
`S`, the cylinder cell `βe` is not a cylinder cell over a mark. -/
theorem baseCylinderCell_ne_markCylinderCell
    (c : Σ n : Nat, {w : S.cells.toPresheaf.obj n // ¬ (emptySub S.cells.toPresheaf).mem n w})
    (x : SetCylCell T.cellSet S.cells) : baseCylinderCell S c ≠ markCylinderCell x := by
  intro h
  cases c with
  | mk n w =>
    cases w with
    | mk w hw =>
      cases w with
      | mk w hm =>
        cases x with
        | bot n' w' hw' =>
          cases h
          exact hw' hm
        | top n' w' hw' => cases h
        | mid n' w' hw' => cases h

/-- For a cylinder datum `d = (β, θ, μ)` for `S ⊆ [T]` and a cell `e` of `S`, the cell of the
corresponding datum `(β̄, θ̄, μ)` for the marking at `βe` is `β̄(e) = β(e)`. -/
theorem cellOf_baseCylinderCell {Y : Mod E} (d : CylDatum O T.cellSet S.cells Y)
    (c : Σ n : Nat, {w : S.cells.toPresheaf.obj n // ¬ (emptySub S.cells.toPresheaf).mem n w}) :
    (MarkingCylDatum.ofCylDatum (S := S) d).cellOf (baseCylinderCell S c)
      = ⟨c.1, d.bot.app c.1 c.2.val.val⟩ :=
  congrArg (Sigma.mk c.1)
    (PresheafHom.congr_app ((isFreeOn_tableRep E T).lift_spec Y d.bot) c.1 c.2.val.val)

/-- For a cylinder datum `d` for `S ⊆ [T]` and a cylinder generator `c` of `S ⊆ [T]`, the cell of
the corresponding datum for the marking at the image of `c` under `markCylinderCell` is `d(c)`. -/
theorem cellOf_markCylinderCell {Y : Mod E} (d : CylDatum O T.cellSet S.cells Y)
    (x : SetCylCell T.cellSet S.cells) :
    (MarkingCylDatum.ofCylDatum (S := S) d).cellOf (markCylinderCell x) = d.cellOf x := by
  cases x with
  | bot n w hw =>
    exact congrArg (Sigma.mk n)
      (PresheafHom.congr_app ((isFreeOn_tableRep E T).lift_spec Y d.bot) n w)
  | top n w hw =>
    exact congrArg (Sigma.mk n)
      (PresheafHom.congr_app ((isFreeOn_tableRep E T).lift_spec Y d.top) n w)
  | mid n w hw => rfl

end Cells

/-- **Every marking has a relative cylinder** (blueprint `thm:marking-relative-cylinder-exists`).
Let `E` be a globular extension with composition operations `O`, `T` a table and `S` a marking of
`T`. Then there is a relative cylinder of `S` over `E` and `O`. A relative cylinder is data (a
complex and a datum), so its existence is stated with `Nonempty`. -/
theorem nonempty_relCylinder (O : CompositionOps E) {T : Table} (S : T.Marking) :
    Nonempty (RelCylinder O S) := by
  -- Step 1: a model `F_S` free on `S`, and the presentation of `∅ → F_S` attaching the cells
  -- `η_S(e)` (`thm:free-on-relative-complex` for the empty sub-presheaf of `S`).
  refine Exists.elim (exists_isFreeOn E S.cells.toPresheaf) (fun FS hFS => ?_)
  refine Exists.elim hFS (fun ηS hS => ?_)
  refine Exists.elim (exists_standard_presentation (emptySub S.cells.toPresheaf)
    (isFreeOn_emptySub E S.cells.toPresheaf) hS (emptyHom FS)
    (PresheafHom.ext (fun _ x => False.elim x.property))) (fun P₁ hP₁ => ?_)
  refine Exists.elim hP₁ (fun e₁ he₁ => ?_)
  -- Step 2: a relative cylinder `(Z, d)` of `S ⊆ [T]`, the morphism `j : F_S → Z` with
  -- `j(η_S(e)) = β(e)`, and its presentation attaching the cells over the marks
  -- (`thm:set-relative-cylinder-exists`).
  refine Exists.elim (exists_relCylinder O T.cellSet S.cells) (fun Z hZ => ?_)
  refine Exists.elim hZ (fun d hd => ?_)
  refine Exists.elim (hS Z (PresheafHom.comp d.bot S.cells.incl)) (fun j hj => ?_)
  refine Exists.elim (hd.exists_presentation hS j hj.1) (fun P₂ hP₂ => ?_)
  refine Exists.elim hP₂ (fun e₂ he₂ => ?_)
  -- Step 3: the composite presentation of `j ∘ (∅ → F_S)`, which is the morphism `∅ → Z`.
  refine Exists.elim (exists_relCellComplex_twoStep P₁ P₂) (fun R hR => ?_)
  refine Exists.elim hR (fun ε hε => ?_)
  have hR₀ : (modelCat E).comp j (emptyHom FS) = emptyHom Z := eq_emptyHom _
  -- Step 4: property (i) for the datum `(β̄, θ̄, μ)`, from that of `(β, θ, μ)` by
  -- `lem:marking-cylinder-datum-set` (1) and (3).
  have huniv : ∀ (Y : Mod E) (d' : MarkingCylDatum O S Y),
      ∃ g : (modelCat E).Hom Z Y, (MarkingCylDatum.ofCylDatum (S := S) d).Carries d' g ∧
        ∀ g' : (modelCat E).Hom Z Y,
          (MarkingCylDatum.ofCylDatum (S := S) d).Carries d' g' → g' = g := by
    intro Y d'
    refine Exists.elim (hd Y d'.toCylDatum) (fun g hg => ⟨g, ?_, fun g' hg' => ?_⟩)
    · refine ((MarkingCylDatum.ofCylDatum (S := S) d).carries_toCylDatum_iff d' g).mpr ?_
      rw [MarkingCylDatum.toCylDatum_ofCylDatum d]
      exact hg.1
    · have h₁ := ((MarkingCylDatum.ofCylDatum (S := S) d).carries_toCylDatum_iff d' g').mp hg'
      rw [MarkingCylDatum.toCylDatum_ofCylDatum d] at h₁
      exact hg.2 g' h₁
  -- Step 5: property (ii). The bijection `χ` sends the indices of the first presentation to the
  -- cylinder cells `βe`, `e` in `S`, and those of the second to the cylinder cells over the marks.
  let χ : Sum P₁.Idx P₂.Idx → CylinderCell S :=
    fun x => Sum.elim (fun a => baseCylinderCell S (e₁ a)) (fun a => markCylinderCell (e₂ a)) x
  have hχinj : Function.Injective χ := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (he₁.1 (baseCylinderCell_injective h))
      | inr b => exact False.elim (baseCylinderCell_ne_markCylinderCell (e₁ a) (e₂ b) h)
    | inr a =>
      cases y with
      | inl b => exact False.elim (baseCylinderCell_ne_markCylinderCell (e₁ b) (e₂ a) h.symm)
      | inr b => exact congrArg Sum.inr (he₂.1 (markCylinderCell_injective h))
  have hχsurj : Function.Surjective χ := by
    intro y
    cases y with
    | bot e =>
      refine Classical.byCases (fun hm : S.cells.mem _ e => ?_) (fun hm => ?_)
      · refine Exists.elim (he₁.2.1 ⟨_, ⟨⟨e, hm⟩, fun h => h⟩⟩) (fun a ha => ⟨Sum.inl a, ?_⟩)
        exact congrArg (baseCylinderCell S) ha
      · refine Exists.elim (he₂.2.1 (SetCylCell.bot _ e hm)) (fun a ha => ⟨Sum.inr a, ?_⟩)
        exact congrArg markCylinderCell ha
    | top v hv =>
      refine Exists.elim (he₂.2.1 (SetCylCell.top _ v hv)) (fun a ha => ⟨Sum.inr a, ?_⟩)
      exact congrArg markCylinderCell ha
    | mid v hv =>
      refine Exists.elim (he₂.2.1 (SetCylCell.mid _ v hv)) (fun a ha => ⟨Sum.inr a, ?_⟩)
      exact congrArg markCylinderCell ha
  have hχcell : ∀ x : Sum P₁.Idx P₂.Idx,
      (MarkingCylDatum.ofCylDatum (S := S) d).cellOf (χ x) = twoStepCell P₁ P₂ x := by
    intro x
    cases x with
    | inl a =>
      have h₁ : (⟨(e₁ a).1, j.app _ (ηS.app _ (e₁ a).2.val)⟩ : Σ k : Nat, Z.val.Cell k)
          = ⟨(P₁.cellOf a).1, j.app _ (P₁.cellOf a).2⟩ :=
        congrArg (fun t : Σ k : Nat, FS.val.Cell k => (⟨t.1, j.app _ t.2⟩ : Σ k : Nat, Z.val.Cell k))
          (he₁.2.2 a).1
      have h₂ : j.app _ (ηS.app _ (e₁ a).2.val) = d.bot.app _ (e₁ a).2.val.val :=
        PresheafHom.congr_app hj.1 _ (e₁ a).2.val
      refine Eq.trans (cellOf_baseCylinderCell d (e₁ a)) ?_
      exact Eq.trans (congrArg (Sigma.mk (e₁ a).1) h₂.symm) h₁
    | inr a => exact Eq.trans (cellOf_markCylinderCell d (e₂ a)) (he₂.2.2 a).1
  refine ⟨RelCylinder.mk ⟨Z, emptyHom Z, R.ofEq hR₀⟩ (MarkingCylDatum.ofCylDatum d) huniv ?_⟩
  -- Step 6: the bijection of (ii) is the composite bijection followed by `χ`.
  refine ⟨fun r => χ (ε r), fun r r' h => hε.1 (hχinj h), fun y => ?_, fun r => ⟨?_, trivial⟩⟩
  · refine Exists.elim (hχsurj y) (fun x hx => Exists.elim (hε.2.1 x) (fun r hr => ⟨r, ?_⟩))
    exact Eq.trans (congrArg χ hr) hx
  · exact Eq.trans (hχcell (ε r)) (hε.2.2 r).symm

/-- **The relative cylinder of a marking** (blueprint `def:chosen-relative-cylinder`). For a
globular extension `E` with composition operations `O`, a table `T` and a marking `S` of `T`, the
relative cylinder `J_S = J_{T,S}` of `S` over `E` and `O` is a relative cylinder of `S`, chosen by
the axiom of choice among those given by `nonempty_relCylinder`. Its datum `(β, θ, μ)` is
`(relCyl O S).datum`. -/
noncomputable def relCyl (O : CompositionOps E) {T : Table} (S : T.Marking) : RelCylinder O S :=
  Classical.choice (nonempty_relCylinder O S)

/-- The definition of `relCyl` as an equation, for rewriting. -/
theorem relCyl_def (O : CompositionOps E) {T : Table} (S : T.Marking) :
    relCyl O S = Classical.choice (nonempty_relCylinder O S) := rfl

/-- **Homotopies fixing a marking** (blueprint `def:homotopy-fixing-marking`). Let `E` be a
globular extension with composition operations `O`, `T` a table, `S` a marking of `T`, `Y` a model of
`E` and `f₀, f₁ : D^T → Y` morphisms of models. A homotopy from `f₀` to `f₁` fixing `S` is a morphism
of models `H : J_S → Y` with `H ∘ β = f₀` and `H ∘ θ = f₁`, where `(β, θ, μ)` is the datum of the
relative cylinder `J_S` of `S` (`relCyl`). Such a homotopy exists only if `f₀` and `f₁` agree on the
cells of `S`, since `β` and `θ` do. -/
def IsHomotopyFixing (O : CompositionOps E) {T : Table} (S : T.Marking) {Y : Mod E}
    (f₀ f₁ : (modelCat E).Hom (tableRep E T) Y) (H : (modelCat E).Hom (relCyl O S).cx.model Y) :
    Prop :=
  (modelCat E).comp H (relCyl O S).datum.bot = f₀ ∧ (modelCat E).comp H (relCyl O S).datum.top = f₁

end HomotopyHypothesis.Model
