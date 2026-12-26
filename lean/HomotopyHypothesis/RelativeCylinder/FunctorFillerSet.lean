import HomotopyHypothesis.RelativeCylinder.FunctorFillers

/-!
# The filler set of a relative cylinder functor is consistent

This file formalizes the second part of the subsection "The filler set of a relative cylinder
functor" of the section "Relative cylinder functors" (`sec:relcylinders-functors`) of the blueprint
chapter "Relative cylinders". Over a presented extension `E` on a globular completion `Θ`, with
composition operations `O`, it defines the filler set `Φ_F` of a relative cylinder functor `F` for
the chosen relative cylinders, `Φ_F(X, S) = ν^F_{φ_X}` (`RelCylFunctor.fillerSet`,
`def:functor-filler-set` (3)). It proves that the datum `δ_{J_S}` of the chosen relative cylinder,
read as a cylinder datum for the pair `(D^T, ⟨⟨S⟩⟩)`, is compatible at a cell `ψ` when the canonical
cells at `ψ` and at its proper faces outside `⟨⟨S⟩⟩` are the cells `ν^F`, for every filler set
(`isCompatibleAt_of_cells`, `lem:functor-cells-compatible`), and proves `prop:functor-filler-set`:
the canonical cells relative to `Φ_F` are the cells `ν^F_ψ` (`canonicalCell_fillerSet`, part (a)),
and `Φ_F` is consistent and defined at every marked generator (`isConsistent_fillerSet`, part (b),
restated in `Main.lean`).

The formalization follows the blueprint. Part (a) is proved by induction on a natural number `N`
bounding the rank of the cell in the complex `D^T` (`value_fillerSet_aux`, no node of its own), with
the two cases of the blueprint proof: attached cells, the generating cells of the marks, and
generated cells `W[u]`. The compatibility at every cell outside `⟨⟨S⟩⟩` (`isCompatibleAt_fillerSet`,
no node of its own) is the first step of the proof of part (b).

## Background

A filler set `Φ : FillerSet E O` (`FillerSets.lean`, `def:filler-set`) assigns to some marked
generators `(X, S)` a cell `Φ.val X S`, an optional cell of `J_{T,S}`; `Φ` is defined at `(X, S)`
when the value is a cell (`isSome`). Its consistency `FillerSet.IsConsistent hΘ Φ`
(`def:consistent-filler-set`) says that every value `Φ(X, S)` is a filler of `(X, S)` relative to
`Φ` (`FillerSet.IsFiller`, `def:filler-relative`). `FillerSet.value hΘ Φ d` are the values of a
cylinder datum `d` for a pair (`def:pair-values`), and `FillerSet.canonicalCell hΘ Φ S ψ` is the
canonical cell `μ^S_ψ`, the value of `δ_{J_S} = (relCyl O S).pairDatum` at `ψ`
(`def:canonical-cells`). `d.IsCompatibleAt O V ψ hψ` is compatibility of a family `V` with `d` at
`ψ` (`def:family-compatible-at`). `tableSubmodelPair E.ext T S.cells` is the pair `(D^T, ⟨⟨S⟩⟩)`
(`def:table-submodel-pair`). `E.relRank hΘ (tableRepComplex E.ext T).pres` is the rank of the cells
of the complex `D^T` relative to the base (`def:relative-rank`). The cells `ν^F_ψ = F.cell S ψ hψ`
and the markings `S_ψ` are recalled in FunctorFillers.lean. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The filler set of a relative cylinder functor** (blueprint `def:functor-filler-set` (3)). Let
`Θ` be a globular completion (`hΘ`), `E` a presented extension over `Θ`, `O` composition operations
on `E` and `F` a relative cylinder functor for the chosen relative cylinders over `E` and `O`. The
filler set `Φ_F` on `E` for `O` has the value `Φ_F(X, S) = ν^F_{φ_X} = F(⟨φ_X⟩)(μ_ι)` at every
generator `X ∈ Gen_{T,n}` and every marking `S` of `T`; it is defined at every marked generator.
The output `φ_X` lies outside `⟨⟨S⟩⟩` since `S` misses a cell of `[T]`
(`cor:output-not-in-generated-submodel`). -/
noncomputable def RelCylFunctor.fillerSet (E : PresentedExt Θ) {O : CompositionOps E.ext}
    (hΘ : IsCompletion Θ) (F : RelCylFunctor O (fun _ S => relCyl O S)) : FillerSet E O :=
  ⟨fun X S => some (F.cell S (E.output X) (E.output_not_mem_tableSubmodel hΘ X S.cells S.exists_mark))⟩

/-- **Compatibility at a cell whose canonical cells are cells of the functor** (blueprint
`lem:functor-cells-compatible`). Let `Θ` be a globular completion (`hΘ`), `E` a presented extension
over `Θ`, `O` composition operations on `E`, `F` a relative cylinder functor for the chosen relative
cylinders over `E` and `O`, and `Φ` a filler set on `E` for `O`. Let `S` be a marking of a table `T`
and `ψ` a `k`-cell of `D^T` outside `⟨⟨S⟩⟩` (`hψ`). If the canonical cell `μ^S_ψ` relative to `Φ` is
defined and equals `ν^F_ψ` (`h₀`), and for every `j < k` and every face `ψ'` of `ψ` in dimension `j`
outside `⟨⟨S⟩⟩` the canonical cell `μ^S_{ψ'}` is defined and equals `ν^F_{ψ'}` (`hf`), then the
canonical cells are compatible with `δ_{J_S}` at `ψ`. -/
theorem RelCylFunctor.isCompatibleAt_of_cells (hΘ : IsCompletion Θ)
    (F : RelCylFunctor O (fun _ S => relCyl O S)) (Φ : FillerSet E O) {T : Table} (S : T.Marking)
    {k : Nat} (ψ : (tableRep E.ext T).val.Cell k)
    (hψ : ¬ (tableSubmodelPair E.ext T S.cells).Mem ψ)
    (h₀ : FillerSet.canonicalCell hΘ Φ S ψ = some (F.cell S ψ hψ))
    (hf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (hn : ¬ (tableSubmodelPair E.ext T S.cells).Mem (cellFace _ hi ε ψ)),
      FillerSet.canonicalCell hΘ Φ S (cellFace _ hi ε ψ) = some (F.cell S _ hn)) :
    (relCyl O S).pairDatum.IsCompatibleAt O (FillerSet.value hΘ Φ (relCyl O S).pairDatum) ψ hψ := by
  have hι := pointMarking_isMark S ψ hψ
  -- Step 1: `δ_{J_{S_ψ}}` is compatible at the main disk `ι` and at its faces
  -- (`lem:canonical-cell-output` (b), through `isCompatibleAt_tableGen`).
  have hg : ¬ (tableSubmodelPair E.ext (Table.point k) (pointMarking S ψ hψ).cells).Mem
      ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k)) :=
    fun hm => hι ((tableGen_mem_tableSubmodel_iff (E.isCellular hΘ) _ _ _).mp hm)
  have h₁ := FillerSet.isCompatibleAt_tableGen hΘ Φ (pointMarking S ψ hψ) (Table.pointDisk k) hι hg
  have hface : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face),
      cellFace (tableRep E.ext (Table.point k)).val hi ε
          ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k))
        = (tableGen E.ext (Table.point k)).app i
            (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k)) :=
    fun i hi ε => ((tableGen E.ext (Table.point k)).naturality (Globe.face i k hi ε)
      (Table.pointDisk k)).symm
  have hfc : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (hn : ¬ (tableSubmodelPair E.ext (Table.point k) (pointMarking S ψ hψ).cells).Mem
        (cellFace _ hi ε ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k)))),
      (relCyl O (pointMarking S ψ hψ)).pairDatum.IsCompatibleAt O
        (FillerSet.value hΘ Φ (relCyl O (pointMarking S ψ hψ)).pairDatum) _ hn := by
    intro i hi ε hn
    have hn' : ¬ (tableSubmodelPair E.ext (Table.point k) (pointMarking S ψ hψ).cells).Mem
        ((tableGen E.ext (Table.point k)).app i
          (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k))) :=
      fun hm => hn (Eq.mpr (congrArg _ (hface i hi ε)) hm)
    have hmark : (pointMarking S ψ hψ).IsMark (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k)) :=
      fun hm => hn' (mem_tableSubmodel_of_mem E.ext (Table.point k) _ _ hm)
    exact PairCylDatum.isCompatibleAt_of_eq O _ _ (hface i hi ε) hn hn'
      (FillerSet.isCompatibleAt_tableGen hΘ Φ _ _ hmark hn')
  -- Step 2: the image under `F(⟨ψ⟩)` (`lem:family-compatible-natural`): the family
  -- `z ↦ value(⟨ψ⟩(z))` is compatible at `ι` with the image datum. At `ι` the canonical cell of
  -- `J_{S_ψ}` is `μ_ι`, sent to `ν^F_ψ`; at a face `e` of `ι` that is a mark it is `μ_e`, sent to
  -- `ν^F_{⟨ψ⟩(e)}` (`lem:functor-cells-along` (b)).
  have hm₀ : ∀ w, FillerSet.value hΘ Φ (relCyl O (pointMarking S ψ hψ)).pairDatum
        ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k)) = some w →
      FillerSet.value hΘ Φ (relCyl O S).pairDatum ((globeMap (tableRep E.ext T) ψ).app _
        ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k)))
        = some ((F.map S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ)
            (fun _ _ => Iff.rfl)).app _ w) := by
    intro w hw
    have hw' : w = (relCyl O (pointMarking S ψ hψ)).datum.mid (Table.pointDisk k) hι :=
      Option.some.inj (Eq.trans hw.symm
        (FillerSet.canonicalCell_tableGen hΘ Φ (pointMarking S ψ hψ) (Table.pointDisk k) hι))
    subst hw'
    rw [globeMap_pointDisk]
    exact h₀
  have hmf : ∀ (i : Nat) (hi : i < k) (ε : Globe.Face)
      (w : (relCyl O (pointMarking S ψ hψ)).cx.model.val.Cell (i + 1)),
      FillerSet.value hΘ Φ (relCyl O (pointMarking S ψ hψ)).pairDatum
          (cellFace _ hi ε ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k))) = some w →
        FillerSet.value hΘ Φ (relCyl O S).pairDatum ((globeMap (tableRep E.ext T) ψ).app _
            (cellFace _ hi ε ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k))))
          = some ((F.map S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ)
              (fun _ _ => Iff.rfl)).app _ w) := by
    intro i hi ε w hw₀
    have hw : FillerSet.value hΘ Φ (relCyl O (pointMarking S ψ hψ)).pairDatum
        ((tableGen E.ext (Table.point k)).app i
          (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k))) = some w :=
      Eq.trans (congrArg (FillerSet.value hΘ Φ (relCyl O (pointMarking S ψ hψ)).pairDatum)
        (hface i hi ε)).symm hw₀
    refine Eq.trans (congrArg (fun x => FillerSet.value hΘ Φ (relCyl O S).pairDatum
      ((globeMap (tableRep E.ext T) ψ).app _ x)) (hface i hi ε)) ?_
    by_cases he : (pointMarking S ψ hψ).IsMark (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k))
    · -- A mark: the canonical cell there is the middle cell `μ_e`.
      have hw' : w = (relCyl O (pointMarking S ψ hψ)).datum.mid _ he :=
        Option.some.inj (Eq.trans hw.symm
          (FillerSet.canonicalCell_tableGen hΘ Φ (pointMarking S ψ hψ) _ he))
      subst hw'
      -- The face `⟨ψ⟩(e)` of `⟨ψ⟩(ι) = ψ` is the face of `ψ`.
      have hfψ : (globeMap (tableRep E.ext T) ψ).app _ ((tableGen E.ext (Table.point k)).app i
            (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k)))
          = cellFace (tableRep E.ext T).val hi ε ψ :=
        Eq.trans (congrArg ((globeMap (tableRep E.ext T) ψ).app _) (hface i hi ε).symm)
          (Eq.trans (cellFace_map (globeMap (tableRep E.ext T) ψ) hi ε _)
            (congrArg (cellFace _ hi ε) (globeMap_pointDisk _ ψ)))
      have hn : ¬ (tableSubmodelPair E.ext T S.cells).Mem (cellFace (tableRep E.ext T).val hi ε ψ) :=
        fun hm => he (Eq.mpr (congrArg (fun x => (tableSubmodel E.ext T S.cells).mem _ x) hfψ) hm)
      refine Eq.trans (congrArg (FillerSet.value hΘ Φ (relCyl O S).pairDatum) hfψ) ?_
      refine Eq.trans (hf i hi ε hn) (congrArg some ?_)
      refine Eq.trans ?_ (F.map_mid_eq hΘ S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ)
        (fun _ _ => Iff.rfl) _ he).symm
      exact F.cell_congr S hfψ.symm hn _
    · -- Not a mark: the face lies in `⟨⟨S_ψ⟩⟩`, where there is no value.
      have hm : (tableSubmodelPair E.ext (Table.point k) (pointMarking S ψ hψ).cells).Mem
          ((tableGen E.ext (Table.point k)).app i
            (gsFace (Table.point k).cellSet hi ε (Table.pointDisk k))) :=
        mem_tableSubmodel_of_mem E.ext (Table.point k) _ _ (Classical.byContradiction he)
      exact absurd (Eq.trans (FillerSet.value_of_mem hΘ Φ _ hm).symm hw)
        (fun h => Option.some_ne_none w h.symm)
  have h₂ := FillerSet.isCompatibleAt_map_of (relCyl O (pointMarking S ψ hψ)).pairDatum
    (F.map S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ) (fun _ _ => Iff.rfl))
    (V' := fun z => FillerSet.value hΘ Φ (relCyl O S).pairDatum
      ((globeMap (tableRep E.ext T) ψ).app _ z)) _ hg h₁ hfc hm₀ hmf
  -- Step 3: `cor:family-compatible-transport` along `⟨ψ⟩`: `F(⟨ψ⟩) ∘ β' = β ∘ ⟨ψ⟩` and
  -- `F(⟨ψ⟩) ∘ θ' = θ ∘ ⟨ψ⟩` (condition (i)), and `⟨ψ⟩(ι) = ψ`.
  have hy : ¬ (tableSubmodelPair E.ext T S.cells).Mem ((globeMap (tableRep E.ext T) ψ).app _
      ((tableGen E.ext (Table.point k)).app k (Table.pointDisk k))) := by
    rw [globeMap_pointDisk]
    exact hψ
  have h₃ := (PairCylDatum.isCompatibleAt_along_iff O
    ((relCyl O (pointMarking S ψ hψ)).pairDatum.map
      (F.map S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ) (fun _ _ => Iff.rfl)))
    (relCyl O S).pairDatum (globeMap (tableRep E.ext T) ψ)
    (fun _ z => FillerSet.mem_iff_app_of hΘ (P := tableSubmodelPair E.ext T S.cells)
      (globeMap (tableRep E.ext T) ψ) (pointMarking S ψ hψ) (fun _ _ => Iff.rfl) z)
    (F.map_bot S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ) (fun _ _ => Iff.rfl)).symm
    (F.map_top S (pointMarking S ψ hψ) (globeMap (tableRep E.ext T) ψ) (fun _ _ => Iff.rfl)).symm
    (V' := FillerSet.value hΘ Φ (relCyl O S).pairDatum) _ hg rfl (fun _ _ _ _ => rfl)).mp h₂
  exact PairCylDatum.isCompatibleAt_of_eq O _ _ (globeMap_pointDisk _ ψ).symm hψ hy h₃

/-- The induction of the proof of `prop:functor-filler-set` (a), on a natural number `N` above the
rank of the cell in the complex `D^T`: for every cell `s` of `D^T` of rank below `N` outside
`⟨⟨S⟩⟩`, the canonical cell relative to `Φ_F` is defined and equals `ν^F` (no node of its own). -/
theorem RelCylFunctor.value_fillerSet_aux (hΘ : IsCompletion Θ)
    (F : RelCylFunctor O (fun _ S => relCyl O S)) {T : Table} (S : T.Marking) :
    ∀ (N : Nat) (s : Σ k : Nat, (tableRep E.ext T).val.Cell k),
      E.relRank hΘ (tableRepComplex E.ext T).pres s < N →
      ∀ hs : ¬ (tableSubmodelPair E.ext T S.cells).Mem s.2,
        FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum s.2 = some (F.cell S s.2 hs) := by
  intro N
  induction N with
  | zero => exact fun _ hs => absurd hs (Nat.not_lt_zero _)
  | succ N ih =>
    intro s hsN hs
    -- Compatibility at the cells of rank below `N`, by `lem:functor-cells-compatible` and the
    -- induction hypothesis at the cell and at its faces (`lem:relative-rank-faces`).
    have hcomp : ∀ {k : Nat} (y : (tableRep E.ext T).val.Cell k),
        E.relRank hΘ (tableRepComplex E.ext T).pres ⟨k, y⟩ < N →
        ∀ hy : ¬ (tableSubmodelPair E.ext T S.cells).Mem y,
          (relCyl O S).pairDatum.IsCompatibleAt O
            (FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum) y hy :=
      fun y hyN hy => F.isCompatibleAt_of_cells hΘ (F.fillerSet E hΘ) S y hy (ih ⟨_, y⟩ hyN hy)
        (fun i hi ε hn => ih ⟨i, cellFace _ hi ε y⟩
          (Nat.lt_trans (E.relRank_cellFace_lt hΘ (tableRepComplex E.ext T).pres y
            (fun h => Exists.elim h (fun x _ => Empty.elim x)) hi ε) hyN) hn)
    refine Exists.elim ((E.nfMap_bijective hΘ (tableRepComplex E.ext T)).2 s) (fun c hc => ?_)
    subst hc
    cases c with
    | inl a =>
      -- An attached cell: the generating cell of a mark `v`; its canonical cell is `μ_v`
      -- (`lem:canonical-cell-output` (a)), which is `ν^F` there (`lem:functor-cell-mark`).
      have key : ∀ s' : Σ k : Nat, (tableRep E.ext T).val.Cell k,
          s' = ⟨(tableRepCell E.ext T a).1, (tableGen E.ext T).app _ (tableRepCell E.ext T a).2⟩ →
          ∀ hs' : ¬ (tableSubmodelPair E.ext T S.cells).Mem s'.2,
            FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum s'.2
              = some (F.cell S s'.2 hs') := by
        intro s' hs' hs''
        subst hs'
        have hv : S.IsMark (tableRepCell E.ext T a).2 :=
          fun hm => hs'' (mem_tableSubmodel_of_mem E.ext T S.cells _ hm)
        refine Eq.trans (FillerSet.canonicalCell_tableGen hΘ (F.fillerSet E hΘ) S _ hv) ?_
        exact congrArg some (F.cell_tableGen S _ hv hs'').symm
      exact key _ ((tableRepCell_spec E.ext T).2.2 a).1 hs
    | inr t =>
      cases t with
      | mk T' t =>
        cases t with
        | mk n t =>
          cases t with
          | mk W u =>
            -- A generated cell `W[u]`, `S'' = u^{-1}⟨⟨S⟩⟩`: its value is `Cyl(u)(Φ_F(W, S''))`
            -- (`lem:pair-values-unfold` (c)), the members being compatible by `hcomp`.
            have hs' : ¬ (tableSubmodelPair E.ext T S.cells).Mem (E.generated W u) := hs
            have hrank := (E.relRank_spec hΘ (tableRepComplex E.ext T).pres).2.2 T' n W u
              (CellComplex.not_factors (tableRepComplex E.ext T) u)
            have hV : ∀ {k : Nat} (e : T'.Cells k)
                (he : (E.preimageMarking hΘ (tableSubmodelPair E.ext T S.cells) W u hs').IsMark e),
                (relCyl O S).pairDatum.IsCompatibleAt O
                  (FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum)
                  (u.app _ ((tableGen E.ext T').app k e)) he :=
              fun e he => hcomp _ (Nat.lt_of_lt_of_le (hrank.1 _ e) (Nat.le_of_lt_succ hsN)) he
            refine (FillerSet.value_generated hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum W u hs'
              _).mpr ⟨_, rfl, @hV, ?_⟩
            -- The lift `Cyl(u)` formed with the values is `F(u)`: both carry the datum of
            -- `J_{S''}` to the pulled-back datum, the middle cells by `lem:functor-cells-along` (b)
            -- and the induction hypothesis at the members (`lem:marking-relative-cylinder` (2)).
            have hlift : F.map S (E.preimageMarking hΘ (tableSubmodelPair E.ext T S.cells) W u hs')
                u (fun _ _ => Iff.rfl)
                = (relCyl O S).pairDatum.pullMor O u _ (fun _ _ => Iff.rfl)
                    (FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum) @hV := by
              refine (relCyl O _).lift_unique _ _ ⟨F.map_bot _ _ u _, F.map_top _ _ u _,
                fun e he => ?_⟩
              refine Eq.trans (F.map_mid_eq hΘ S _ u (fun _ _ => Iff.rfl) e he) ?_
              exact (congrArg (fun t => Option.getD t _) (ih ⟨_, u.app _ ((tableGen E.ext T').app _ e)⟩
                (Nat.lt_of_lt_of_le (hrank.1 _ e) (Nat.le_of_lt_succ hsN)) he)).symm
            rw [← hlift]
            -- Finally `F(u)(ν^F_{φ_W}) = ν^F_{u(φ_W)}` and `u(φ_W) = W[u]`
            -- (`lem:functor-cells-along` (a)).
            exact (F.map_cell hΘ S _ u (fun _ _ => Iff.rfl) (E.output W) _).symm

/-- **Relative cylinder functors give consistent filler sets**, part (a) (blueprint
`prop:functor-filler-set` (a)). Let `Θ` be a globular completion (`hΘ`), `E` a presented extension
over `Θ`, `O` composition operations on `E` and `F` a relative cylinder functor for the chosen
relative cylinders over `E` and `O`. For every marking `S` of a table `T` and every `k`-cell `ψ` of
`D^T` outside `⟨⟨S⟩⟩` (`hψ`), the canonical cell `μ^S_ψ` relative to `Φ_F` is defined and equals
`ν^F_ψ = F(⟨ψ⟩)(μ_ι)`. -/
theorem RelCylFunctor.canonicalCell_fillerSet (hΘ : IsCompletion Θ)
    (F : RelCylFunctor O (fun _ S => relCyl O S)) {T : Table} (S : T.Marking) {k : Nat}
    (ψ : (tableRep E.ext T).val.Cell k) (hψ : ¬ (tableSubmodelPair E.ext T S.cells).Mem ψ) :
    FillerSet.canonicalCell hΘ (F.fillerSet E hΘ) S ψ = some (F.cell S ψ hψ) :=
  F.value_fillerSet_aux hΘ S _ ⟨k, ψ⟩ (Nat.lt_succ_self _) hψ

/-- The canonical cells relative to `Φ_F` are compatible with `δ_{J_S}` at every cell outside
`⟨⟨S⟩⟩`, by part (a) and `lem:functor-cells-compatible` (the first step of the proof of
`prop:functor-filler-set` (b); no node of its own). -/
theorem RelCylFunctor.isCompatibleAt_fillerSet (hΘ : IsCompletion Θ)
    (F : RelCylFunctor O (fun _ S => relCyl O S)) {T : Table} (S : T.Marking) {k : Nat}
    (ψ : (tableRep E.ext T).val.Cell k) (hψ : ¬ (tableSubmodelPair E.ext T S.cells).Mem ψ) :
    (relCyl O S).pairDatum.IsCompatibleAt O
      (FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum) ψ hψ :=
  F.isCompatibleAt_of_cells hΘ (F.fillerSet E hΘ) S ψ hψ (F.canonicalCell_fillerSet hΘ S ψ hψ)
    (fun _ hi ε hn => F.canonicalCell_fillerSet hΘ S (cellFace _ hi ε ψ) hn)

/-- **Relative cylinder functors give consistent filler sets**, part (b) (blueprint
`prop:functor-filler-set` (b); restated in `Main.lean`). Let `Θ` be a globular completion (`hΘ`),
`E` a presented extension over `Θ`, `O` composition operations on `E` and `F` a relative cylinder
functor for the chosen relative cylinders over `E` and `O`. Then the filler set `Φ_F` is consistent
and defined at every marked generator of `E`. -/
theorem RelCylFunctor.isConsistent_fillerSet (hΘ : IsCompletion Θ)
    (F : RelCylFunctor O (fun _ S => relCyl O S)) :
    FillerSet.IsConsistent hΘ (F.fillerSet E hΘ) ∧ (F.fillerSet E hΘ).IsTotal := by
  -- `Φ_F` is defined at every marked generator by its definition.
  refine ⟨?_, fun _ _ => rfl⟩
  intro T n X S x hx
  have hout := E.output_not_mem_tableSubmodel hΘ X S.cells S.exists_mark
  have hxe : F.cell S (E.output X) hout = x := Option.some.inj hx
  subst hxe
  -- Clause (i): compatibility at the faces of `φ_X` outside `⟨⟨S⟩⟩` and their faces.
  refine ⟨fun _ _ _ _ => ⟨fun hz => F.isCompatibleAt_fillerSet hΘ S _ hz,
    fun _ _ _ hy => F.isCompatibleAt_fillerSet hΘ S _ hy⟩, ?_⟩
  -- Clause (ii): the value at `φ_X` is `ν^F_{φ_X}` by (a), and it is compatible at `φ_X`.
  refine Exists.elim (F.isCompatibleAt_fillerSet hΘ S (E.output X) hout) (fun v hv => ?_)
  have hve : v = F.cell S (E.output X) hout :=
    Option.some.inj (Eq.trans hv.1.symm (F.canonicalCell_fillerSet hΘ S (E.output X) hout))
  subst hve
  have hget : (FillerSet.value hΘ (F.fillerSet E hΘ) (relCyl O S).pairDatum (E.output X)).getD
      (O.identity _ ((relCyl O S).pairDatum.bot.app _ (E.output X))) = F.cell S (E.output X) hout :=
    congrArg (fun t => Option.getD t _) hv.1
  exact ⟨Eq.trans (congrArg (relCyl O S).cx.model.val.src hget).symm hv.2.1,
    Eq.trans (congrArg (relCyl O S).cx.model.val.tgt hget).symm hv.2.2⟩

end HomotopyHypothesis.Model
