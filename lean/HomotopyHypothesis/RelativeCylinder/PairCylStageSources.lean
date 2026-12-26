import HomotopyHypothesis.RelativeCylinder.PairCylStageStepFaces

/-!
# The sources of step `i` in a cylinder stage

Let `Θ` be a globular completion, `E` a presented extension over `Θ`, `O` composition operations on
its globular extension, `Φ` a filler set on `E` for `O`, and `(Z, A)` a pair over `E` relative to a
model `B`. Let `(C, ι, d)`, with `d = (ι ∘ j_{G_i}, θ, ν)`, be a cylinder stage at `i` of the
construction of the cylinder of `(Z, A)` (`def:cylinder-stage`), and `a ∈ N_i` an index of step `i`
outside `A`. This file formalizes the sources of step `i` (`PairCylStage.source`,
`def:cylinder-stage-sources`) and their two properties (`lem:cylinder-stage-sources`), in the
subsection "Existence" of `sec:relcylinders-paircylinders`.

The source `w_a` is the conjugate, formed in `C`, of `ι(z_a)` along `z_a` by the values of `d` at
the proper faces of `z_a`, which lie in `Z_{G_i}`. The datum `d` is defined on `Z_{G_i}` only, and
`z_a` does not lie there, so the conjugate is formed for the globular set of `Z_{G_{i+1}}` with the
family of middle cells `PairCylStage.srcFamily`: the value of `d` at a cell of `Z_{G_i}` (the identity
cell where it is undefined) and an identity cell elsewhere. For `Φ` consistent and defined at the
faces of `(Z, A)`:
(a) the boundary of `w_a` is the image under `θ` of the boundary of `z_a`
(`PairCylStage.bdryOf_source`);
(b) a morphism of models `g : C → Y` carries `w_a` to the conjugate of `D.bot(z_a)` by the values of
every cylinder datum `D` for the sub-pair on `G_{i+1}` in `Y` with bottom `g ∘ ι ∘ j_{G_{i+1}}` such
that `g` carries `d` to `D|_{G_i}` (`PairCylStage.map_source`).

The face formula and the naturality of conjugates (`lem:conjugate-faces`, `lem:conjugate-natural`)
are stated for graded maps `f₀`, `f₁`, which need not be morphisms of globular sets; here `f₀` is
`ι ∘ j_{G_{i+1}}` and `f₁` is `θ` on `Z_{G_i}` and `ι ∘ j_{G_{i+1}}` elsewhere (`srcBot`,
`srcTop`). The compatibility of the family at the proper faces of `z_a`
(`isCompatibleAt_srcFamily`) is that of `d` at the same cells read in `Z_{G_i}`
(`PairCylStage.isCompatibleAtFaces_face_new`), carried along the inclusion `j_{i,i+1}` by
`lem:compatible-transport`. The declarations other than `srcFamily`, `source`, `bdryOf_source` and
`map_source` have no blueprint node.

## Background

From `RelativeCylinder/ConjugateDefs.lean`: for a globular set `W` and a sub-presheaf `A`,
`MiddleCells W A Y` is a family of middle cells, `GradedMap W Y` a map from the cells of `W` to the
cells of `Y` of the same dimension, `Model.conjugate O W A Y w x h` the conjugate of `x` along `w`
by `h` (`def:conjugate-along`) and `Model.IsCompatibleAt O W A f₀ f₁ h v hv` the compatibility of
`h` with `f₀`, `f₁` at `v` (`def:compatible-at`). `globCells X` is the globular set of cells of a
presheaf `X`, and `globSub S` the sub-globular set of the cells in a sub-presheaf `S`. From
`RelativeCylinder/PairCylStage.lean`: a cylinder stage `U : PairCylStage hΘ Φ P i` has the model
`U.model`, the morphism `U.incl` (`ι`) and the datum `U.datum`. `conjByValues hΘ Φ D hkb z y j hj`
is the partial conjugate of `y` along `z` by the values of `D` (`def:pair-values` (2)).
`stageNewCells hΘ P i` are the cell data of `lem:stage-new-cells`, whose boundary datum at `a` is the
boundary of `z_a` read in `Z_{G_i}`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext} {B : Mod E.ext}
variable {hΘ : IsCompletion Θ} {Φ : FillerSet E O} {P : ComplexPair E.ext B} {i : Nat}

open Classical in
/-- The family of middle cells of a cylinder stage `(C, ι, d)` at `i`, for the subcomplex of the
sub-pair on `G_{i+1}` in its globular set: the value of `d` at a cell `v` of `Z_{G_i}` (the identity cell of
`d.bot(v)` where no value is defined), and the identity cell of `ι(v)` at a cell outside
`Z_{G_i}`. -/
noncomputable def PairCylStage.srcFamily (U : PairCylStage hΘ Φ P i) :
    MiddleCells (globCells (stagePair hΘ P (i + 1)).cx.model.val)
      (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
      U.model :=
  fun _ v _ => if hm : (P.cx.pres.submodelOn (stageSet P i)).mem _ v.val then
      (value hΘ Φ U.datum ⟨v.val, hm⟩).getD (O.identity U.model (U.datum.bot.app _ ⟨v.val, hm⟩))
    else O.identity U.model (U.incl.app _ v.val)

/-- The bottom graded map of a cylinder stage `(C, ι, d)` at `i` on the cells of `Z_{G_{i+1}}`:
`v ↦ ι(v)`. -/
def PairCylStage.srcBot (U : PairCylStage hΘ Φ P i) :
    GradedMap (globCells (stagePair hΘ P (i + 1)).cx.model.val) U.model :=
  fun _ v => U.incl.app _ v.val

open Classical in
/-- The top graded map of a cylinder stage `(C, ι, (β, θ, ν))` at `i` on the cells of
`Z_{G_{i+1}}`: `θ(v)` for a cell `v` of `Z_{G_i}`, and `ι(v)` elsewhere. -/
noncomputable def PairCylStage.srcTop (U : PairCylStage hΘ Φ P i) :
    GradedMap (globCells (stagePair hΘ P (i + 1)).cx.model.val) U.model :=
  fun _ v => if hm : (P.cx.pres.submodelOn (stageSet P i)).mem _ v.val then
      U.datum.top.app _ ⟨v.val, hm⟩
    else U.incl.app _ v.val

/-- **The sources of step `i`** (blueprint `def:cylinder-stage-sources`). Let `(C, ι, d)` be a
cylinder stage at `i` and `a ∈ N_i`. The source `w_a` is the conjugate of `ι(z_a)` along `z_a`, a
cell of `Z_{G_{i+1}}`, by the family `srcFamily`, relative to the subcomplex of the sub-pair on
`G_{i+1}` (`def:conjugate-along`). -/
noncomputable def PairCylStage.source (U : PairCylStage hΘ Φ P i) (a : PairStepIdx P i) :
    U.model.val.Cell (P.cx.pres.cellOf a.val).1 :=
  Model.conjugate O (globCells (stagePair hΘ P (i + 1)).cx.model.val)
    (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub)) U.model
    (newStageCell hΘ P a) (U.incl.app _ (P.cx.pres.cellOf a.val).2) (fun k _ => U.srcFamily k)

/-- On the cells `j_{i,i+1}(y)`, `y` a cell of `Z_{G_i}`, the family `srcFamily` is the value of `d`
at `y`, extended by the identity cell of `d.bot(y)`. -/
theorem PairCylStage.srcFamily_stagePairIncl (U : PairCylStage hΘ Φ P i) {k : Nat}
    (y : (stagePair hΘ P i).cx.model.val.Cell k)
    (hv : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub)).mem
      k ((stagePairIncl hΘ P i).app _ y)) :
    U.srcFamily k ((stagePairIncl hΘ P i).app _ y) hv
      = (value hΘ Φ U.datum y).getD (O.identity U.model (U.datum.bot.app _ y)) :=
  dite_eq_left y.property

/-- On the cells `j_{i,i+1}(y)` the top graded map is `θ(y)`. -/
theorem PairCylStage.srcTop_stagePairIncl (U : PairCylStage hΘ Φ P i) {k : Nat}
    (y : (stagePair hΘ P i).cx.model.val.Cell k) :
    U.srcTop k ((stagePairIncl hΘ P i).app _ y) = U.datum.top.app _ y :=
  dite_eq_left y.property

/-- On the cells `j_{i,i+1}(y)` the bottom graded map is `d.bot(y) = ι(j_{G_i}(y))`. -/
theorem PairCylStage.srcBot_stagePairIncl (U : PairCylStage hΘ Φ P i) {k : Nat}
    (y : (stagePair hΘ P i).cx.model.val.Cell k) :
    U.srcBot k ((stagePairIncl hΘ P i).app _ y) = U.datum.bot.app _ y :=
  (PresheafHom.congr_app U.bot_eq _ y).symm

/-- The bottom and the top graded maps agree on the subcomplex `Z_A` of the sub-pair on `G_{i+1}`:
such a cell lies in `Z_A ⊆ Z_{G_i}`, where the bottom and the top of `d` agree. -/
theorem PairCylStage.srcBot_eq_srcTop (U : PairCylStage hΘ Φ P i) (k : Nat)
    (v : (globCells (stagePair hΘ P (i + 1)).cx.model.val).obj k)
    (hv : (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub)).mem
      k v) :
    U.srcBot k v = U.srcTop k v := by
  -- The cell lies in `Z_A` (`lem:complex-subcomplex-closed` (2)), hence in `Z_{G_i}`.
  have hA : (P.cx.pres.submodelOn P.sub).mem _ v.val :=
    (ComplexPair.mem_subcomplexSet_iff (E.isCellular hΘ)
      ⟨P.cx, stageSet P (i + 1), isClosedSet_stageSet P (i + 1)⟩ (S' := P.sub)
      (sub_stageSet P (i + 1)) v).mp hv
  have hG : (P.cx.pres.submodelOn (stageSet P i)).mem _ v.val :=
    P.cx.pres.submodelOn_mono (fun a ha => sub_stageSet P i a ha) _ _ hA
  -- Read in `Z_{G_i}`, it lies in the subcomplex of the sub-pair on `G_i`.
  have hy : (stagePair hΘ P i).Mem (⟨v.val, hG⟩ : (stagePair hΘ P i).cx.model.val.Cell k) :=
    (ComplexPair.mem_subcomplexSet_iff (E.isCellular hΘ)
      ⟨P.cx, stageSet P i, isClosedSet_stageSet P i⟩ (S' := P.sub) (sub_stageSet P i) _).mpr hA
  have h₁ : U.srcTop k v = U.datum.top.app _ ⟨v.val, hG⟩ := dite_eq_left hG
  have h₂ : U.datum.bot.app _ ⟨v.val, hG⟩ = U.srcBot k v :=
    (PresheafHom.congr_app U.bot_eq _ ⟨v.val, hG⟩)
  exact Eq.trans h₂.symm (Eq.trans (U.datum.agree_mem hy) h₁.symm)

/-- The family `srcFamily` is compatible with the bottom and the top graded maps at every proper face
of `z_a`, `a ∈ N_i`, outside the subcomplex: the face is `j_{i,i+1}(y)` for a cell `y` of `Z_{G_i}`
at which `d` is compatible (`isCompatibleAtFaces_face_new`), and `lem:compatible-transport` along
`j_{i,i+1}` carries that compatibility to `j_{i,i+1}(y)`. -/
theorem PairCylStage.isCompatibleAt_srcFamily (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) (a : PairStepIdx P i) {m : Nat}
    (hm : m < (P.cx.pres.cellOf a.val).1) (ε : Globe.Face)
    (hv : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub)).mem
      m (cellFace _ hm ε (newStageCell hΘ P a))) :
    Model.IsCompatibleAt O (globCells (stagePair hΘ P (i + 1)).cx.model.val)
      (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
      U.srcBot U.srcTop U.srcFamily (cellFace _ hm ε (newStageCell hΘ P a)) hv := by
  refine Exists.elim (U.isCompatibleAtFaces_face_new hΦ h a hm ε) (fun y hy => ?_)
  -- The statement for the cell `j_{i,i+1}(y)`, which is the face.
  suffices key : ∀ hv' : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn
        (stagePair hΘ P (i + 1)).sub)).mem m ((stagePairIncl hΘ P i).app _ y),
      Model.IsCompatibleAt O (globCells (stagePair hΘ P (i + 1)).cx.model.val)
        (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
        U.srcBot U.srcTop U.srcFamily ((stagePairIncl hΘ P i).app _ y) hv' by
    exact Eq.subst (motive := fun z => ∀ hz : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn
        (stagePair hΘ P (i + 1)).sub)).mem m z, Model.IsCompatibleAt O
          (globCells (stagePair hΘ P (i + 1)).cx.model.val)
          (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
          U.srcBot U.srcTop U.srcFamily z hz) hy.1 key hv
  intro hv'
  have hy₀ : ¬ (stagePair hΘ P i).Mem y := fun hmem => hv' ((mem_stagePairIncl_iff hΘ P i y).mp hmem)
  refine Exists.elim (hy.2.1 hy₀) (fun w hw => ?_)
  -- `lem:compatible-transport` along the inclusion `j_{i,i+1}`, which preserves and reflects the
  -- subcomplexes: along it `srcBot`, `srcTop` and `srcFamily` are the bottom, the top and the values of
  -- `d`, extended by identity cells.
  exact (Model.isCompatibleAt_transport_iff (O := O)
    (PresheafHom.restrictAlong E.ext.incl (stagePairIncl hΘ P i))
    (fun _ v => mem_stagePairIncl_iff hΘ P i v)
    (f₀ := U.srcBot) (f₁ := U.srcTop) (h := U.srcFamily)
    (f'₀ := fun _ z => U.datum.bot.app _ z) (f'₁ := fun _ z => U.datum.top.app _ z)
    (h' := fun _ v _ => (value hΘ Φ U.datum v).getD (O.identity U.model (U.datum.bot.app _ v)))
    y hy₀ (U.srcBot_stagePairIncl y).symm (U.srcTop_stagePairIncl y).symm
    (U.srcFamily_stagePairIncl y _).symm
    (fun _ _ _ _ => (U.srcFamily_stagePairIncl _ _).symm)).mp hw.2

/-- **The boundary of a conjugate by `srcFamily`** (`lem:conjugate-faces`). For a cylinder
stage `(C, ι, (β, θ, ν))` at `i`, an `n`-cell `w` of `Z_{G_{i+1}}` at whose proper faces outside the
subcomplex `srcFamily` is compatible, and whose boundary lies in `Z_{G_i}` (`hmem`), the boundary of
the conjugate of `ι(w)` along `w` by `srcFamily` is the image under `θ` of the boundary of `w`, read
in `Z_{G_i}`. -/
theorem PairCylStage.bdryOf_conjugate_srcFamily (U : PairCylStage hΘ Φ P i) :
    ∀ (n : Nat) (w : (stagePair hΘ P (i + 1)).cx.model.val.Cell n)
      (_ : ∀ (k : Nat) (hk : k < n) (ε : Globe.Face)
        (hv : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn
          (stagePair hΘ P (i + 1)).sub)).mem k (gsFace _ hk ε w)),
        Model.IsCompatibleAt O (globCells (stagePair hΘ P (i + 1)).cx.model.val)
          (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
          U.srcBot U.srcTop U.srcFamily (gsFace _ hk ε w) hv)
      (hmem : Presheaf.Bdry.MemIn (P.cx.pres.submodelOn (stageSet P i)) n
        (P.cx.model.val.bdryOf n w.val)),
      U.model.val.bdryOf n (Model.conjugate O (globCells (stagePair hΘ P (i + 1)).cx.model.val)
          (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
          U.model w (U.incl.app _ w.val) (fun k _ => U.srcFamily k))
        = Presheaf.Bdry.map U.datum.top n (Presheaf.Bdry.corestrict
            (P.cx.pres.submodelOn (stageSet P i)) n (P.cx.model.val.bdryOf n w.val) hmem)
  | 0, _, _, _ => rfl
  | m + 1, w, hc, hmem => by
    -- The faces of the conjugate are the values of the top graded map at the faces of `w`
    -- (`cellFace_conjugateUpTo_below`), which lie in `Z_{G_i}`, where it is `θ`.
    have hx : ∀ (k : Nat) (hk : k < m + 1) (ε : Globe.Face),
        cellFace U.model.val (Nat.lt_of_lt_of_le hk (Nat.le_refl (m + 1))) ε (U.incl.app _ w.val)
          = U.srcBot k (gsFace _ hk ε w) :=
      fun k hk ε => (cellFace_map U.incl hk ε w.val).symm
    have hface : ∀ ε : Globe.Face, cellFace U.model.val (Nat.lt_succ_self m) ε
        (Model.conjugate O (globCells (stagePair hΘ P (i + 1)).cx.model.val)
          (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn (stagePair hΘ P (i + 1)).sub))
          U.model w (U.incl.app _ w.val) (fun k _ => U.srcFamily k))
        = U.srcTop m (gsFace _ (Nat.lt_succ_self m) ε w) :=
      fun ε => cellFace_conjugateUpTo_below (O := O) U.model U.srcBot_eq_srcTop (Nat.le_refl _)
        (Nat.le_refl _) w hc (U.incl.app _ w.val) hx (Nat.le_refl _) (Nat.lt_succ_self m) ε
    have hσ : U.srcTop m (gsFace _ (Nat.lt_succ_self m) Globe.Face.sigma w)
        = U.datum.top.app _ ⟨P.cx.model.val.src w.val, hmem.left⟩ := dite_eq_left hmem.left
    have hτ : U.srcTop m (gsFace _ (Nat.lt_succ_self m) Globe.Face.tau w)
        = U.datum.top.app _ ⟨P.cx.model.val.tgt w.val, hmem.right⟩ := dite_eq_left hmem.right
    exact Presheaf.PairOf.ext (Eq.trans (hface Globe.Face.sigma) hσ)
      (Eq.trans (hface Globe.Face.tau) hτ)

/-- **The boundary of a source** (blueprint `lem:cylinder-stage-sources` (a)). Let `Φ` be consistent
and defined at the faces of `(Z, A)`, `(C, ι, (β, θ, ν))` a cylinder stage at `i` and `a ∈ N_i`.
Then the boundary of the source `w_a` is the image under `θ` of the boundary of `z_a`, read in
`Z_{G_i}` (the boundary datum of `lem:stage-new-cells`). -/
theorem PairCylStage.bdryOf_source (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) (a : PairStepIdx P i) :
    U.model.val.bdryOf _ (U.source a)
      = Presheaf.Bdry.map U.datum.top _ ((stageNewCells hΘ P i).bdry a) :=
  U.bdryOf_conjugate_srcFamily _ (newStageCell hΘ P a)
    (fun _ hk ε hv => U.isCompatibleAt_srcFamily hΦ h a hk ε hv)
    (Presheaf.memIn_bdryOf _ _ (mem_stageSet_src_tgt_pairStepIdx P a))

/-- **Morphisms carry a source to the conjugate** (blueprint `lem:cylinder-stage-sources` (b), by
`lem:conjugate-natural`). Let `Φ` be consistent and defined at the faces of `(Z, A)`, `(C, ι, d)` a
cylinder stage at `i`, `g : C → Y` a morphism of models,
and `D` a cylinder datum for the sub-pair on `G_{i+1}` in `Y` with bottom `g ∘ ι ∘ j_{G_{i+1}}` such
that `g` carries `d` to `D|_{G_i}`. Then for every `a ∈ N_i`, `g(w_a)` is the conjugate of
`D.bot(z_a)` along `z_a` by the values of `D`: at a proper face `j_{i,i+1}(y)` of `z_a` outside the
subcomplex, the value of `D` is `g` of the value of `d` at `y` (`cor:stage-restriction`,
`lem:values-natural`). -/
theorem PairCylStage.map_source (hΦ : IsConsistent hΘ Φ) (h : DefinedAtFaces hΘ Φ P)
    (U : PairCylStage hΘ Φ P i) {Y : Mod E.ext} (g : (modelCat E.ext).Hom U.model Y)
    (D : PairCylDatum (stagePair hΘ P (i + 1)) Y)
    (hb : D.bot = (modelCat E.ext).comp g ((modelCat E.ext).comp U.incl
      (P.subPairIncl (E.isCellular hΘ) (stageSet P (i + 1)) (isClosedSet_stageSet P (i + 1)))))
    (hg : U.datum.Carries (D.stageRestrict hΘ) g) (a : PairStepIdx P i) :
    g.app _ (U.source a)
      = conjByValues hΘ Φ D (Nat.le_refl _) (newStageCell hΘ P a)
          (D.bot.app _ (newStageCell hΘ P a)) _ (Nat.le_refl _) := by
  -- Step 1: at a proper face `j_{i,i+1}(y)` of `z_a` outside the subcomplex, `d` has a value `w` at
  -- `y`, and the values of `D` there and the family `srcFamily` are `g(w)` and `w`.
  have key : ∀ (k : Nat) (hk : k < (P.cx.pres.cellOf a.val).1) (ε : Globe.Face)
      (hv : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn
        (stagePair hΘ P (i + 1)).sub)).mem k (cellFace _ hk ε (newStageCell hΘ P a))),
      (value hΘ Φ D (cellFace _ hk ε (newStageCell hΘ P a))).getD
          (O.identity Y (D.bot.app _ (cellFace _ hk ε (newStageCell hΘ P a))))
        = g.app _ (U.srcFamily k (cellFace _ hk ε (newStageCell hΘ P a)) hv) := by
    intro k hk ε hv
    refine Exists.elim (U.isCompatibleAtFaces_face_new hΦ h a hk ε) (fun y hy => ?_)
    suffices hy' : ∀ hv' : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn
          (stagePair hΘ P (i + 1)).sub)).mem k ((stagePairIncl hΘ P i).app _ y),
        (value hΘ Φ D ((stagePairIncl hΘ P i).app _ y)).getD
            (O.identity Y (D.bot.app _ ((stagePairIncl hΘ P i).app _ y)))
          = g.app _ (U.srcFamily k ((stagePairIncl hΘ P i).app _ y) hv') by
      exact Eq.subst (motive := fun z => ∀ hz : ¬ (globSub ((stagePair hΘ P (i + 1)).cx.pres.submodelOn
          (stagePair hΘ P (i + 1)).sub)).mem k z,
          (value hΘ Φ D z).getD (O.identity Y (D.bot.app _ z)) = g.app _ (U.srcFamily k z hz))
        hy.1 hy' hv
    intro hv'
    have hy₀ : ¬ (stagePair hΘ P i).Mem y :=
      fun hmem => hv' ((mem_stagePairIncl_iff hΘ P i y).mp hmem)
    refine Exists.elim (hy.2.1 hy₀) (fun w hw => ?_)
    have hvD : value hΘ Φ D ((stagePairIncl hΘ P i).app _ y) = some (g.app _ w) :=
      Eq.trans (U.value_stagePairIncl_of_carries D g hg y) (value_map hΘ Φ U.datum g hw.1)
    have hw₁ : value hΘ Φ U.datum y = some w := hw.1
    rw [hvD, U.srcFamily_stagePairIncl y hv', hw₁]
    rfl
  -- Step 2: `g` carries the conjugate in `C` to the conjugate in `Y` by the values of `D`
  -- (`lem:conjugate-natural`), and `g(ι(z_a)) = D.bot(z_a)`.
  have hmap := map_conjugateUpTo (O := O) g U.srcBot_eq_srcTop (Nat.le_refl _) (Nat.le_refl _)
    (newStageCell hΘ P a) (fun k hk ε hv => U.isCompatibleAt_srcFamily hΦ h a hk ε hv)
    (U.incl.app _ (P.cx.pres.cellOf a.val).2)
    (fun k hk ε => (cellFace_map U.incl hk ε (P.cx.pres.cellOf a.val).2).symm)
    (h' := fun _ _ v _ => (value hΘ Φ D v).getD (O.identity Y (D.bot.app _ v)))
    (fun k hk ε hv => key k hk ε hv) _ (Nat.le_refl _)
  have hbz : g.app _ (U.incl.app _ (P.cx.pres.cellOf a.val).2) = D.bot.app _ (newStageCell hΘ P a) :=
    (PresheafHom.congr_app hb _ (newStageCell hΘ P a)).symm
  rw [hbz] at hmap
  exact hmap

end HomotopyHypothesis.Globular.FillerSet
