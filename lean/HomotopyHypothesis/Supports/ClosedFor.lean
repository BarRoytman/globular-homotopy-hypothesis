import HomotopyHypothesis.Supports.BuiltElements
import HomotopyHypothesis.Supports.Closed

/-!
# Closed sets read off the normal form

The submodel on a set closed for the presentation of the extension consists of elements built
from it, and the closed sets are exactly the sets closed for the presentation. Blueprint chapter
"Supports and subcomplexes" (`ch:supports`), section "Closed sets read off the normal form"
(`sec:supports-closed-for`): `lem:closed-for-faces`, `thm:submodel-on-built`,
`thm:closed-iff-closed-for`, and the remark `rem:built-closed`.

Let `Θ` be a globular completion, `F : Θ → D` a morphism of globular extensions with a
presentation `P` as a relative cellular morphism, and `Q` a presentation of a morphism of models
`i : X → Y` of `D` as a relative cell complex, with index set `A_Q`. For a set `S ⊆ A_Q` closed for
`P` (`def:closed-for`), the source and the target of a cell built from `S` are built from `S`, and a
cell built from `S` is built from `S` as an element (`IsCompletion.cellBuiltFrom_src_tgt`,
`IsCompletion.mem_builtSub_of_cellBuiltFrom`); so every element of the submodel `Y_S` is built
from `S` (`IsCompletion.submodelOn_le_builtSub`, `thm:submodel-on-built`). A set is closed
(`def:closed-index-set`) if and only if it is closed for `P`
(`IsCompletion.isClosedSet_iff_isClosedFor`, `thm:closed-iff-closed-for`, whose two directions are
`IsCompletion.isClosedFor_of_isClosedSet` and `IsCompletion.isClosedSet_of_isClosedFor`). So
closedness, defined from `Q` alone, can be read off the normal form of cells over `Θ`.

Built from a closed set (`rem:built-closed`). For a closed set `S`, an element of `Y` lies in
`Y_S` if and only if all its cells are built from `S`, by `thm:submodel-on-built`,
`thm:closed-iff-closed-for` and `lem:built-in-submodel`, part (2); so `Y^P_S` does not depend on
`Θ` and `P`. Since `D` is cellular, an element lies in `Y_S` if and only if its support lies in
`S` (`thm:supports`, part (3), Supports/Support.lean).

## Background

Recall from Supports/Built.lean and Supports/BuiltElements.lean: the cells of `Y` built from `S`
(`CellBuiltFrom P Q S`, `def:built-cells`); the sub-presheaf `Y^P_S` of the elements of `Y` all of
whose cells are built from `S` (`builtSub P Q S`, `def:built-elements`); and the sets closed for
`P` (`IsClosedFor P Q S`, `def:closed-for`), those `S` such that the source and the target of every
`z_s`, `s ∈ S`, of positive dimension are built from `S`. From Supports/Closed.lean: closed sets
(`Q.IsClosedSet S`, `def:closed-index-set`) and the truncations `S_{<n}` (`Q.below S n`) and
`A_{<n}` (`Q.stepsBelow n`) (`def:index-truncation`). From Globular/GlobeFace.lean and
Globular/Globe.lean: a morphism of globes into `D_{m+1}` is the identity or factors through one of
the two faces `σ`, `τ` of `D_{m+1}` (`Globe.eq_id_or_face_comp`, `lem:globe-top-face-factor`);
every endomorphism of a globe is the identity (`Globe.eq_id`, `lem:globe-hom`); and there is no
morphism of globes `D_m → D_n` for `n < m` (`Globe.hom_elim_of_lt`, `lem:globe-hom-descend`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section ClosedFor

variable {Θ D : GlobularExtension} {F : GlobularFunctor Θ D} (P : RelCellular F)
  {X Y : Mod D} {i : (modelCat D).Hom X Y} (Q : RelCellComplex i)

/-- The faces of a built cell (`lem:closed-for-faces`, part (1)). Let `Θ` be a globular
completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative
cell complex, and `S ⊆ A_Q` closed for `P`. If an `(m + 1)`-cell `y` of `Y` is built from `S`, so
are its source and its target. By cases on the last rule of the derivation: the faces of an old
cell `i(x)` are the old cells `i(src x)`, `i(tgt x)` (`lem:presheaf-map-src-tgt`); those of `z_s`,
`s ∈ S`, are built from `S` since `S` is closed for `P`; and those of a generated cell `φ_g^* w`
are the cells `(φ_g ∘ σ)^* w` and `(φ_g ∘ τ)^* w` of `w`, built since `w` is built
(`lem:built-components`). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.cellBuiltFrom_src_tgt
    (hΘ : IsCompletion Θ) {S : Q.Idx → Prop} (hS : IsClosedFor P Q S) {m : Nat}
    {y : Y.val.Cell (m + 1)} (hy : CellBuiltFrom P Q S ⟨m + 1, y⟩) :
    CellBuiltFrom P Q S ⟨m, Y.val.src y⟩ ∧ CellBuiltFrom P Q S ⟨m, Y.val.tgt y⟩ := by
  have key : ∀ t : Σ k : Nat, Y.val.Cell k, CellBuiltFrom P Q S t →
      ∀ (m : Nat) (y : Y.val.Cell (m + 1)), t = ⟨m + 1, y⟩ →
        CellBuiltFrom P Q S ⟨m, Y.val.src y⟩ ∧ CellBuiltFrom P Q S ⟨m, Y.val.tgt y⟩ := by
    intro t ht
    cases ht with
    | old k x =>
      intro m y h
      cases h
      exact ⟨Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨m, s⟩) (Presheaf.map_src i x)
          (CellBuiltFrom.old m (X.val.src x)),
        Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨m, s⟩) (Presheaf.map_tgt i x)
          (CellBuiltFrom.old m (X.val.tgt x))⟩
    | attached a ha => exact fun m y h => hS a ha m y h
    | generated g w hw =>
      intro m y h
      cases h
      have hwb := (hΘ.mem_builtSub_iff P Q S _ w).mpr hw
      exact ⟨Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨_, s⟩)
          (Y.val.restrict_comp (P.genSystem.fill g) (D.globeFace _ Globe.Face.sigma) w)
          (hwb _ (D.cat.comp (P.genSystem.fill g) (D.globeFace _ Globe.Face.sigma))),
        Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨_, s⟩)
          (Y.val.restrict_comp (P.genSystem.fill g) (D.globeFace _ Globe.Face.tau) w)
          (hwb _ (D.cat.comp (P.genSystem.fill g) (D.globeFace _ Globe.Face.tau)))⟩
  exact key _ hy m y rfl

/-- Built cells are built elements (`lem:closed-for-faces`, part (2)). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `S ⊆ A_Q` closed for `P`. Every `m`-cell of `Y` built from `S` is, as
an element of `Y(ι(D_m))`, built from `S`. By induction on `m`, through `lem:built-globe`: the only
morphism of globes into `D_0` is the identity (`lem:globe-hom`, `lem:globe-hom-descend`); a morphism
of globes into `D_{m+1}` is the identity or factors through a face of `D_{m+1}`
(`lem:globe-top-face-factor`), and the faces of the cell are built, as elements, by part (1) and the
induction hypothesis. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.mem_builtSub_of_cellBuiltFrom
    (hΘ : IsCompletion Θ) {S : Q.Idx → Prop} (hS : IsClosedFor P Q S) :
    ∀ {m : Nat} {y : Y.val.Cell m}, CellBuiltFrom P Q S ⟨m, y⟩ → (builtSub P Q S).mem _ y := by
  intro m
  induction m with
  | zero =>
    intro y hy
    refine (hΘ.mem_builtSub_globe_iff P Q S 0 y).mpr (fun k γ => ?_)
    match k with
    | 0 =>
      have hγ : γ = Globe.id 0 := Globe.eq_id 0 γ
      subst hγ
      refine Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨0, s⟩) ?_ hy
      exact Eq.trans (Y.val.restrict_id _ y).symm
        (congrArg (fun t => Y.val.restrict t y) (D.incl.map_id (0 : Nat)).symm)
    | k + 1 => exact False.elim (Globe.hom_elim_of_lt (Nat.succ_pos k) γ)
  | succ m ih =>
    intro y hy
    have hf := hΘ.cellBuiltFrom_src_tgt P Q hS hy
    have hs := ih hf.left
    have ht := ih hf.right
    refine (hΘ.mem_builtSub_globe_iff P Q S (m + 1) y).mpr (fun k γ => ?_)
    rcases Globe.eq_id_or_face_comp γ with hid | ⟨e, ψ, hψ⟩
    · cases hid
      refine Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨m + 1, s⟩) ?_ hy
      exact Eq.trans (Y.val.restrict_id _ y).symm
        (congrArg (fun t => Y.val.restrict t y) (D.incl.map_id ((m + 1 : Nat))).symm)
    · subst hψ
      have hc : Y.val.restrict
          (D.incl.map (Globe.comp (Globe.face m (m + 1) (Nat.lt_succ_self m) e) ψ)) y
          = Y.val.restrict (D.incl.map ψ) (Y.val.restrictCell e y) :=
        Eq.trans (congrArg (fun t => Y.val.restrict t y) (D.incl.map_comp _ ψ))
          (Y.val.restrict_comp _ (D.incl.map ψ) y)
      refine Eq.subst (motive := fun s => CellBuiltFrom P Q S ⟨k, s⟩) hc.symm ?_
      cases e with
      | sigma => exact hs k (D.incl.map ψ)
      | tau => exact ht k (D.incl.map ψ)

/-- The submodel on a set closed for `P` (`thm:submodel-on-built`). Let `Θ` be a globular
completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a relative
cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a relative
cell complex, and `S ⊆ A_Q` closed for `P`. Then `Y_S ⊆ Y^P_S`: every element of `Y_S` is built
from `S`. The sub-presheaf `Y^P_S` is closed under amalgamation (`lem:built-amalgamation`),
contains the base (`lem:built-base`, part (1)) and contains every `z_s`, `s ∈ S`
(`lem:closed-for-faces`, part (2)), so it contains `Y_S` (`lem:submodel-on-least`). With
`lem:built-in-submodel`, part (2), this gives `Y_S = Y^P_S` (`rem:built-closed`). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.submodelOn_le_builtSub (hΘ : IsCompletion Θ)
    {S : Q.Idx → Prop} (hS : IsClosedFor P Q S) : (Q.submodelOn S).Le (builtSub P Q S) :=
  Q.submodelOn_le (hΘ.isClosedUnderAmalgamation_builtSub P Q S)
    (fun _ x => base_mem_builtSub P Q S x)
    (fun a ha => hΘ.mem_builtSub_of_cellBuiltFrom P Q hS (CellBuiltFrom.attached a ha))

/-- Closed sets are closed for `P` (`thm:closed-iff-closed-for`, "only if"). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as
a relative cell complex. Every closed set `S ⊆ A_Q` is closed for `P`. First, by
induction on `n`, every truncation `S_{<n}` is closed for `P`: for `s ∈ S` of step `n`, the faces
of `z_s` lie in `Y_{S_{<n}}` since `S` is closed, and `Y_{S_{<n}}` consists of elements built
from `S_{<n}` (`thm:submodel-on-built`, with the induction hypothesis), whose cells are built from
`S_{<n}` and so from `S_{<n+1}` (`lem:built-base`, `lem:built-mono`); an index of `S_{<n+1}` of step
less than `n` is handled by the induction hypothesis and `lem:built-mono`. Then `S` is closed for
`P` at `s ∈ S` by the case `n = step(s) + 1`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.isClosedFor_of_isClosedSet
    (hΘ : IsCompletion Θ) {S : Q.Idx → Prop} (hS : Q.IsClosedSet S) : IsClosedFor P Q S := by
  have key : ∀ n : Nat, IsClosedFor P Q (Q.below S n) := by
    intro n
    induction n with
    | zero => exact fun a ha => absurd ha.right (Nat.not_lt_zero _)
    | succ n ih =>
      intro a ha m y h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha.right) with hlt | heq
      · have h1 := ih a ⟨ha.left, hlt⟩ m y h
        exact ⟨h1.left.mono (fun b hb => ⟨hb.left, Nat.lt_succ_of_lt hb.right⟩),
          h1.right.mono (fun b hb => ⟨hb.left, Nat.lt_succ_of_lt hb.right⟩)⟩
      · have h1 := hS a ha.left m y h
        rw [heq] at h1
        have hle := hΘ.submodelOn_le_builtSub P Q ih
        exact ⟨(cellBuiltFrom_of_mem_builtSub P Q (y := ⟨m, Y.val.src y⟩)
            (hle _ _ h1.left)).mono (fun b hb => ⟨hb.left, Nat.lt_succ_of_lt hb.right⟩),
          (cellBuiltFrom_of_mem_builtSub P Q (y := ⟨m, Y.val.tgt y⟩)
            (hle _ _ h1.right)).mono (fun b hb => ⟨hb.left, Nat.lt_succ_of_lt hb.right⟩)⟩
  intro a ha m y h
  have h1 := key (a.1 + 1) a ⟨ha, Nat.lt_succ_self _⟩ m y h
  exact ⟨h1.left.mono (fun b hb => hb.left), h1.right.mono (fun b hb => hb.left)⟩

/-- Sets closed for `P` are closed (`thm:closed-iff-closed-for`, "if"). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, and `Q` a presentation of a morphism of models `i : X → Y` of `D` as
a relative cell complex. Every set `S ⊆ A_Q` closed for `P` is closed. A face `y'` of
`z_s`, `s ∈ S`, is built from `S`. It lies in stage `step(s)` (`lem:attached-cell-boundary`), hence
in `Y_{A_{<step(s)}}` (`lem:stages-submodels`), whose elements are built from the closed set
`A_{<step(s)}` (the "only if" direction and `thm:submodel-on-built`). So `y'` is built from the
intersection of `S` and `A_{<step(s)}`, which is `S_{<step(s)}` (`lem:built-intersection`, for the
family of these two sets, indexed by the booleans), and lies in `Y_{S_{<step(s)}}`
(`lem:built-in-submodel`, part (1)). -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.isClosedSet_of_isClosedFor
    (hΘ : IsCompletion Θ) {S : Q.Idx → Prop} (hS : IsClosedFor P Q S) : Q.IsClosedSet S := by
  intro a ha m y h
  have hb : IsClosedFor P Q (Q.stepsBelow a.1) :=
    hΘ.isClosedFor_of_isClosedSet P Q (Q.isClosedSet_stepsBelow a.1)
  have hst := Q.inStage_src_tgt a m y h
  have hle := hΘ.submodelOn_le_builtSub P Q hb
  -- A face of `z_a` is built from `S` and from `A_{<step(a)}`, hence from their intersection
  -- `S_{<step(a)}` (`lem:built-intersection`).
  have both : ∀ y' : Y.val.Cell m, CellBuiltFrom P Q S ⟨m, y'⟩ →
      Q.InStage a.1 y' → (Q.submodelOn (Q.below S a.1)).mem _ y' := by
    intro y' h1 h2
    have h3 : CellBuiltFrom P Q (Q.stepsBelow a.1) ⟨m, y'⟩ :=
      cellBuiltFrom_of_mem_builtSub P Q (y := ⟨m, y'⟩)
        (hle _ _ (Q.mem_submodelOn_stepsBelow_of_inStage a.1 h2))
    have h4 := hΘ.cellBuiltFrom_iInter P Q (fun j : Bool => cond j S (Q.stepsBelow a.1)) ⟨m, y'⟩
      (fun j => match j with
        | true => h1
        | false => h3)
    exact hΘ.isTabular.cellBuiltFrom_mem_submodelOn P Q
      (h4.mono (fun b hb => ⟨hb true, hb false⟩))
  exact ⟨both _ (hS a ha m y h).left hst.left, both _ (hS a ha m y h).right hst.right⟩

/-- Closed sets are the sets closed for `P` (`thm:closed-iff-closed-for`). Let `Θ` be a
globular completion, `F : Θ → D` a morphism of globular extensions with a presentation `P` as a
relative cellular morphism, `Q` a presentation of a morphism of models `i : X → Y` of `D` as a
relative cell complex, and `S ⊆ A_Q`. Then `S` is closed (`def:closed-index-set`) if and only if
`S` is closed for `P` (`def:closed-for`). The two directions are `isClosedFor_of_isClosedSet` and
`isClosedSet_of_isClosedFor`. -/
theorem _root_.HomotopyHypothesis.Globular.IsCompletion.isClosedSet_iff_isClosedFor
    (hΘ : IsCompletion Θ) (S : Q.Idx → Prop) : Q.IsClosedSet S ↔ IsClosedFor P Q S :=
  ⟨hΘ.isClosedFor_of_isClosedSet P Q, hΘ.isClosedSet_of_isClosedFor P Q⟩

end ClosedFor

end HomotopyHypothesis.Model
