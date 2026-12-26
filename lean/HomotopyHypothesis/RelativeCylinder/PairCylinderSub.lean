import HomotopyHypothesis.RelativeCylinder.PairCylinderExists
import HomotopyHypothesis.RelativeCylinder.PairCylinderMap
import HomotopyHypothesis.RelativeCylinder.SubPairSubterms

/-!
# Cylinders of sub-pairs

Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`
with attached cells `z_a`, and `G` a closed set of indices of `Z` with `A ⊆ G`. The sub-pair on `G`
is `(Z_G, A|_G)`, with the inclusion `j_G : Z_G → Z`. This file, the subsection "Sub-pairs" of
`sec:relcylinders-paircylinders`, compares cylinders `C` of `(Z, A)` and `C̃` of the sub-pair.

For a generator `W` and a morphism of models `u` into `Z_G`, the cell `W[u]` is a subterm of a cell
`z̃` of `Z_G` if and only if `W[j_G ∘ u]` is a subterm of `j_G(z̃)` (`isSubterm_subPairIncl_iff`,
blueprint `lem:sub-pair-subterms`, in SubPairSubterms.lean). If `Φ` is defined at the faces of
`(Z, A)`, then it is defined at the faces of the sub-pair (`definedAtFaces_subPair`,
`lem:pair-cylinder-sub-condition`). The morphism `m : C̃ → C` is the map `(j_G)_♯` along the
inclusion, a morphism of pairs (`PairCylinder.subMor`, `def:pair-cylinder-sub-morphism`, the
instance of `def:pair-cylinder-map` in PairCylinderMap.lean). Where the canonical cell of `C̃` at `z̃`
is defined, `m` carries it to the canonical cell of `C` at `j_G(z̃)` (`PairCylinder.value_subMor`,
`lem:pair-cylinder-sub` (a), the instance of `lem:pair-cylinder-map` (b)); if `Φ` is consistent, the
first is
defined if and only if the second is (`PairCylinder.isSome_value_subMor_iff`,
`lem:pair-cylinder-sub` (b)).

The proofs follow the blueprint. Both results on occurrences rest on `lem:sub-pair-occurrences`
(`definedAtOccurrences_subPair_iff`, SubPairSubterms.lean): for a cell `z̃` of `Z_G`, the filler set
`Φ` is defined at the occurrences of `z̃` relative to the sub-pair if and only if it is defined at
the occurrences of `j_G(z̃)` relative to `(Z, A)`. The inclusion `j_G` preserves and reflects
membership in the subcomplexes (`mem_subPair_iff`, SubPairRestrict.lean).

The main declarations are `definedAtFaces_subPair`, `PairCylinder.subMor`,
`PairCylinder.value_subMor` and `PairCylinder.isSome_value_subMor_iff`.

## Background

In Lean, `(modelCat E.ext).Hom Y Y'` is the type of morphisms of models `Y → Y'`,
`(modelCat E.ext).comp g f` is the composite `g ∘ f`, `g.app _ x` is the cell `g(x)`, and
`tableRep E.ext T` is the representable model `D^T`. A cell given with its dimension is a pair
`⟨k, z⟩`. The relation `E.IsSubterm y x` says that `y` is a subterm of `x`
(`PresentedComplexes/Subterms.lean`, `def:subterm`). For a generator `W ∈ Gen_{T,n}` (the type
`E.Gen T n`) and a morphism of models `u : D^T → Y`, the generated cell `W[u]` is `E.generated W u`
(`def:generated-cell`), and `(W, u)` is an occurrence of `x` when `W[u]` is a subterm of `x`.

`hΘ : IsCompletion Θ` says that `Θ` is a globular completion (`Globular/Completion.lean`,
`def:completion`), and `E.isCellular hΘ` is the proof that the globular extension `E.ext` is
cellular (`lem:presented-cellular`). A pair `P : ComplexPair E.ext B` over `E` relative to a model
`B` (`PresentedComplexes/Pairs.lean`, `def:complex-pair`) is the pair `(Z, A)`: `P.cx` is the
complex `Z` relative to `B`, with base map `i_Z : B → Z` and presentation `P.cx.pres` of `i_Z`, type
of indices `P.cx.pres.Idx` and attached cells `P.cx.pres.cellOf a = ⟨k, z_a⟩`; `P.sub` is the closed
set `A`; and `P.Mem z` says that the cell `z` lies in `Z_A`. `P.cx.pres.IsClosedSet G` says that the
set `G` of indices is closed (`def:closed-index-set`). `P.subPair hE G hG` is the sub-pair
`(Z_G, A|_G)` on `G`, and `P.subPairIncl hE G hG` is its inclusion `j_G`
(`RelativeCylinder/PairDatum.lean`, `def:sub-pair`). Here `A|_G` is the set of indices `t` of `Z_G`
with `k_G(t) ∈ A`, where `k_G` is the index map of the subcomplex, with `j_G(z_t) = z_{k_G(t)}`
(`ComplexPair.subcomplexIdx`, `def:complex-subcomplex`). For a cylinder datum `d` for `(Z, A)`,
`d.restrict hE G hG` is its restriction `d|_G` to the sub-pair (`def:sub-pair`).

For a generated cell `W[u]` of `Z` outside `Z_A`, `E.preimageMarking hΘ P W u hout` is the preimage
`u⁻¹(Z_A)` read as a marking of `T` (`RelativeCylinder/Values.lean`, the paragraph before
`def:pair-values`); the proof `hout` that `W[u]` lies outside `Z_A` provides a mark. A filler set
`Φ : FillerSet E O` (`def:filler-set`) is defined at a marked generator `(W, S)` when `Φ.val W S` is
`some x` for a cell `x`. `DefinedAtFaces hΘ Φ P` (`RelativeCylinder/PairCylinderStages.lean`,
`def:defined-at-faces`) says that `Φ` is defined at the faces of `(Z, A)`: for every index `a ∉ A`,
every proper face `y` of `z_a` and every occurrence `(W, u)` of `y` with `W[u]` outside `Z_A`, the
filler set `Φ` is defined at `(W, u⁻¹(Z_A))`. `IsConsistent hΘ Φ` (`RelativeCylinder/Fillers.lean`,
`def:consistent-filler-set`) says that `Φ(W, S)` is a filler of `(W, S)` relative to `Φ` at every
marked generator `(W, S)` at which `Φ` is defined.

A cylinder `C : PairCylinder hΘ Φ P` of `(Z, A)` relative to `Φ`
(`RelativeCylinder/PairCylinder.lean`, `def:pair-cylinder`) consists of a complex `C.cx`, whose
model `C.cx.model` is also written `C`, and a cylinder datum `C.datum = d_C` for `(Z, A)` in `C`;
the field `C.compatible` says that `d_C` is compatible relative to `Φ`, and `C.lift d hd` is the
lift `C → Y` of a compatible cylinder datum `d` for `(Z, A)` in a model `Y`
(`def:pair-cylinder-lift`). For a `k`-cell `z` of `Z` and a cylinder datum `d` in `Y`,
`value hΘ Φ d z` is the value `d̂(z)` relative to `Φ` (`RelativeCylinder/Values.lean`,
`def:pair-values`): it is `some v` when the value is defined and equals the `(k+1)`-cell `v` of `Y`,
and `none` when it is undefined. The canonical cell of `C` at `z` is the value `d̂_C(z)`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}

/-- **The condition on faces passes to sub-pairs** (blueprint `lem:pair-cylinder-sub-condition`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`
and `G` a closed set of indices of `Z` with `A ⊆ G`. If `Φ` is defined at the faces of `(Z, A)`,
then `Φ` is defined at the faces of the sub-pair `(Z_G, A|_G)`. -/
theorem definedAtFaces_subPair (hΘ : IsCompletion Θ) (Φ : FillerSet E O) (P : ComplexPair E.ext B)
    (G : P.cx.pres.Idx → Prop) (hG : P.cx.pres.IsClosedSet G) (hle : ∀ a, P.sub a → G a)
    (h : DefinedAtFaces hΘ Φ P) : DefinedAtFaces hΘ Φ (P.subPair (E.isCellular hΘ) G hG) := by
  intro a' ha' i hi ε
  -- Step 1: for an index `a'` of `Z_G` outside `A|_G`, the index `k_G(a')` of `Z` lies outside `A`,
  -- and its attached cell is `j_G(z_{a'})` (lem:complex-subcomplex-indices (3)); both hold by
  -- definition.
  have ha : ¬ P.sub (ComplexPair.subcomplexIdx (E.isCellular hΘ) ⟨P.cx, G, hG⟩ a') := ha'
  -- Step 2: `j_G` commutes with faces (lem:iterated-face-face), so the image of the face of `z_{a'}`
  -- is the corresponding face of `z_{k_G(a')}`.
  have hface : (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨P.cx, G, hG⟩).app _
        (cellFace (P.subPair (E.isCellular hΘ) G hG).cx.model.val hi ε
          ((P.subPair (E.isCellular hΘ) G hG).cx.pres.cellOf a').2)
      = cellFace P.cx.model.val hi ε ((ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨P.cx, G, hG⟩).app _
          ((P.subPair (E.isCellular hΘ) G hG).cx.pres.cellOf a').2) :=
    cellFace_map (ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨P.cx, G, hG⟩) hi ε _
  -- Step 3: `Φ` is defined at the occurrences of the face of `z_{k_G(a')}` by hypothesis, hence at
  -- those of the face of `z_{a'}` relative to the sub-pair (lem:sub-pair-occurrences).
  have h' : DefinedAtOccurrences hΘ Φ P (cellFace P.cx.model.val hi ε
      ((ComplexPair.subcomplexIncl (E.isCellular hΘ) ⟨P.cx, G, hG⟩).app _
        ((P.subPair (E.isCellular hΘ) G hG).cx.pres.cellOf a').2)) := h _ ha i hi ε
  rw [← hface] at h'
  exact @Iff.mpr _ _ (definedAtOccurrences_subPair_iff hΘ Φ P G hG hle _) h'

/-- The datum of a cylinder `C` of `(Z, A)` relative to `Φ` is compatible at the image
`j_G(z_t) = z_{k_G(t)}` of every attached cell of the sub-pair on a closed set `G` whose index `t`
lies outside `A|_G`, and at its faces: `k_G(t) ∉ A` and `j_G(z_t) = z_{k_G(t)}`
(`lem:complex-subcomplex-indices` (3)), and `d_C` is compatible. It is the hypothesis of
`def:pair-cylinder-map` for `j_G` in `def:pair-cylinder-sub-morphism`; no blueprint node of its
own. -/
theorem PairCylinder.compatible_subPairIncl {hΘ : IsCompletion Θ} {Φ : FillerSet E O}
    {P : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P) {G : P.cx.pres.Idx → Prop}
    {hG : P.cx.pres.IsClosedSet G} (t : (P.subPair (E.isCellular hΘ) G hG).cx.pres.Idx)
    (ht : ¬ (P.subPair (E.isCellular hΘ) G hG).sub t) :
    IsCompatibleAtFaces hΘ Φ C.datum ((P.subPairIncl (E.isCellular hΘ) G hG).app _
      ((P.subPair (E.isCellular hΘ) G hG).cx.pres.cellOf t).2) :=
  isCompatibleAtFaces_of_sigma_eq hΘ Φ C.datum
    (ComplexPair.subcomplexIncl_cellOf (E.isCellular hΘ) ⟨P.cx, G, hG⟩ t) (C.compatible _ ht)

/-- **The morphism from the cylinder of a sub-pair** (blueprint `def:pair-cylinder-sub-morphism`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`
and `G` a closed set of indices of `Z` with `A ⊆ G`. Let `C` be a cylinder of `(Z, A)` relative to
`Φ`, with datum `d_C`, and `C̃` a cylinder of the sub-pair `(Z_G, A|_G)` relative to `Φ` (`C'` in
Lean). The morphism `m : C̃ → C` is the map `(j_G)_♯` along the inclusion `j_G : Z_G → Z`
(`def:pair-cylinder-map`). The inclusion is a morphism of pairs under `B`: `j_G ∘ i_G = i_Z` by
definition, and a cell of `Z_G` lies in the subcomplex of the sub-pair if and only if its image lies
in `Z_A` (`mem_subPair_iff`, which uses `A ⊆ G`). The datum `d_C` is compatible at the cells
`j_G(z_t) = z_{k_G(t)}`, `t ∉ A|_G`, and their faces, since it is compatible and `k_G(t) ∉ A`
(`lem:complex-subcomplex-indices` (3)). -/
noncomputable def PairCylinder.subMor {hΘ : IsCompletion Θ} {Φ : FillerSet E O}
    {P : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P) {G : P.cx.pres.Idx → Prop}
    {hG : P.cx.pres.IsClosedSet G} (hle : ∀ a, P.sub a → G a)
    (C' : PairCylinder hΘ Φ (P.subPair (E.isCellular hΘ) G hG)) :
    (modelCat E.ext).Hom C'.cx.model C.cx.model :=
  C'.mapAlong C (P.subPairIncl (E.isCellular hΘ) G hG)
    ⟨P.subPairIncl_comp_base _ G hG, mem_subPair_iff hΘ P G hG hle⟩ C.compatible_subPairIncl

/-- **Canonical cells of the cylinder of a sub-pair**, part (a) (blueprint `lem:pair-cylinder-sub`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a filler set on `E`, `(Z, A)` a pair over `E` relative to a model `B`
and `G` a closed set of indices of `Z` with `A ⊆ G`, with inclusion `j_G : Z_G → Z`. Let `C` be a
cylinder of `(Z, A)` relative to `Φ`, with datum `d_C`, `C̃` a cylinder of the sub-pair
`(Z_G, A|_G)` relative to `Φ`, with datum `d_C̃`, and `m : C̃ → C` the morphism of
`def:pair-cylinder-sub-morphism`. Let `z̃` be a `k`-cell of `Z_G` and `c` a `(k+1)`-cell of `C̃`
with `d̂_C̃(z̃) = c`. Then the canonical cell of `C` at `j_G(z̃)` is defined and
`d̂_C(j_G(z̃)) = m(c)`.

In Lean `C̃` is `C'`, `z̃` is `z` and `c` is `ν`; the hypothesis `value hΘ Φ C'.datum z = some ν`
says that the canonical cell of `C̃` at `z̃` is defined and equals `c`. The statement is
`lem:pair-cylinder-map` (b) for the morphism of pairs `j_G`. -/
theorem PairCylinder.value_subMor {hΘ : IsCompletion Θ} {Φ : FillerSet E O}
    {P : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P) {G : P.cx.pres.Idx → Prop}
    {hG : P.cx.pres.IsClosedSet G} (hle : ∀ a, P.sub a → G a)
    (C' : PairCylinder hΘ Φ (P.subPair (E.isCellular hΘ) G hG)) {k : Nat}
    (z : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k) {ν : C'.cx.model.val.Cell (k + 1)}
    (h : value hΘ Φ C'.datum z = some ν) :
    value hΘ Φ C.datum ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z)
      = some ((C.subMor hle C').app _ ν) :=
  C'.value_mapAlong C (P.subPairIncl (E.isCellular hΘ) G hG)
    ⟨P.subPairIncl_comp_base _ G hG, mem_subPair_iff hΘ P G hG hle⟩ C.compatible_subPairIncl h

/-- **Canonical cells of the cylinder of a sub-pair**, part (b) (blueprint `lem:pair-cylinder-sub`).
Let `Θ` be a globular completion, `E` a presented extension over `Θ` with composition operations `O`
on its globular extension, `Φ` a consistent filler set on `E`, `(Z, A)` a pair over `E` relative to
a model `B` and `G` a closed set of indices of `Z` with `A ⊆ G`, with inclusion `j_G : Z_G → Z`. Let
`C` be a cylinder of `(Z, A)` relative to `Φ`, with datum `d_C`, and `C̃` a cylinder of the sub-pair
`(Z_G, A|_G)` relative to `Φ`, with datum `d_C̃`. For every `k`-cell `z̃` of `Z_G`, the canonical
cell of `C̃` at `z̃` is defined if and only if the canonical cell of `C` at `j_G(z̃)` is defined.

In Lean `C̃` is `C'` and `z̃` is `z`; `(value hΘ Φ d z).isSome` says that the value `d̂(z)` is
defined. -/
theorem PairCylinder.isSome_value_subMor_iff {hΘ : IsCompletion Θ} {Φ : FillerSet E O}
    (hΦ : IsConsistent hΘ Φ) {P : ComplexPair E.ext B} (C : PairCylinder hΘ Φ P)
    {G : P.cx.pres.Idx → Prop} {hG : P.cx.pres.IsClosedSet G} (hle : ∀ a, P.sub a → G a)
    (C' : PairCylinder hΘ Φ (P.subPair (E.isCellular hΘ) G hG)) {k : Nat}
    (z : (P.subPair (E.isCellular hΘ) G hG).cx.model.val.Cell k) :
    (value hΘ Φ C'.datum z).isSome ↔
      (value hΘ Φ C.datum ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z)).isSome := by
  -- Case split on whether `z̃` lies in the subcomplex of the sub-pair. The hypothesis `A ⊆ G` is
  -- used through `mem_subPair_iff` and `preimageMarking_subPair` (lem:complex-subcomplex-closed (2)).
  refine Classical.byCases (p := (P.subPair (E.isCellular hΘ) G hG).Mem z) (fun hz => ?_) (fun hz => ?_)
  · -- Step 1: if `z̃` lies in the subcomplex of the sub-pair, then `j_G(z̃)` lies in `Z_A`, and
    -- neither canonical cell is defined (lem:pair-values-unfold (a)).
    have hz' : P.Mem ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z) :=
      (mem_subPair_iff hΘ P G hG hle z).mp hz
    rw [value_of_mem hΘ Φ C'.datum hz, value_of_mem hΘ Φ C.datum hz']
    exact Iff.rfl
  · -- Step 2: otherwise `j_G(z̃)` lies outside `Z_A`. Both data are compatible and `Φ` is consistent,
    -- so thm:values-defined (a) turns each side into the condition that `Φ` is defined at the
    -- occurrences of the cell, and the two conditions agree (lem:sub-pair-occurrences).
    have hz' : ¬ P.Mem ((P.subPairIncl (E.isCellular hΘ) G hG).app _ z) :=
      fun hm => hz ((mem_subPair_iff hΘ P G hG hle z).mpr hm)
    rw [isSome_value_iff hΘ Φ hΦ C'.datum C'.compatible z hz,
      isSome_value_iff hΘ Φ hΦ C.datum C.compatible _ hz']
    exact definedAtOccurrences_subPair_iff hΘ Φ P G hG hle z

end HomotopyHypothesis.Globular.FillerSet
