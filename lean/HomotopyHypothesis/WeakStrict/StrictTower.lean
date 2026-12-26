import HomotopyHypothesis.WeakStrict.WeakIso
import HomotopyHypothesis.WeakStrict.StrictWeak
import HomotopyHypothesis.Cellular.ChosenFilling

/-!
# The strict tower over a chain of weak filling extensions

This file formalizes Step 1 of the proof of `thm:weak-strict`, in the blueprint section "Weak is
essentially strict" (`sec:weak-essential`, chapter/weakstrict/essential.tex) of the chapter
"Weak and strict", as described in `rem:weak-strict-tower`: the strict tower over an omega-chain
of weak filling extensions, with comparisons to the chain that are isomorphisms up to
two-cells. None of its declarations has a blueprint node of its own.

Let `E` be a globular extension and `c` an omega-chain of the category of globular extensions up
to two-cells starting at `E`, whose step `c_n → c_{n+1}` is, for every `n`, the class `[G]` of a
morphism `G` that adjoins up to two-cells the fillers of some filler data (`def:weak-filling`).
Choose such a morphism `G_n : c_n → c_{n+1}` and such filler data `K_n`, with pairs `p_j` of `c_n`
(`weakStep`, `weakData`, `weakData_spec`). The strict tower (`strictTower`) is a cellular tower
`D_0 → D_1 → ⋯` from `E`, built by recursion on `n` together with morphisms `W_n : D_n → c_n` and
`V_n : c_n → D_n` and two-cells `V_n ∘ W_n ⇒ id_{D_n}` and `W_n ∘ V_n ⇒ id_{c_n}` (`StrictStage`,
`strictStage`). At `0` it is `E`, with `W_0 = V_0 = id_E` and identity two-cells. At `n + 1`
(`nextStage`): the step `H_n : D_n → D_{n+1}` (`strictStep`) adjoins exactly fillers `ψ_j` of the
pairs `V_n(p_j)` of `D_n` (`StrictStage.pairs`; a filling extension chosen from
`thm:filling-exists`). Then `H_n` adjoins the fillers `ψ_j` up to two-cells
(`thm:strict-weak-filling`), and `G_n ∘ W_n` adjoins up to two-cells fillers of the same pairs
`V_n(p_j)`, the fillers of `K_n` moved back along the two-cell `W_n ∘ V_n ⇒ id`
(`lem:weak-filling-precomp`). The uniqueness of weak filling extensions (`lem:weak-filling-unique`)
gives `W_{n+1} : D_{n+1} → c_{n+1}` with `W_{n+1} ∘ H_n` joined to `G_n ∘ W_n`, and
`V_{n+1} : c_{n+1} → D_{n+1}` with two-cells `V_{n+1} ∘ W_{n+1} ⇒ id` and
`W_{n+1} ∘ V_{n+1} ⇒ id`. There is no hypothesis on `E`.

The classes `[W_n]` are isomorphisms, in the category of globular extensions up to two-cells,
from the stages of the chain of classes of the strict tower to the stages of `c`, the identity of
`E` at `0`, with inverses `[V_n]` (`strictIso`); and they commute with the steps:
`[W_{n+1}] ∘ [H_n] = [c_n → c_{n+1}] ∘ [W_n]` (`strictIso_step`), since the step of `c` is
`[G_n]` and `W_{n+1} ∘ H_n` is joined to `G_n ∘ W_n`. So they form an isomorphism of chains.

The strict tower is a construction, used only in the proof of `thm:weak-strict`
(WeakStrict/Strictify.lean), through `strictTower`, `strictIso` and `strictIso_step`. Its
filling extensions are the chosen filling extensions of Cellular/ChosenFilling.lean
(`def:chosen-filling`, chosen from `thm:filling-exists`), used only through the universal property
of `def:is-filling-by`.

## Background

Recall from Cellular/Tower.lean that a cellular tower from `E` (`CellularTower E`,
`def:cellular-tower`) is a chain of globular extensions starting at `E` (field `chain`) with filler
data over each step (field `fillers`) that the step adjoins exactly (field `free`,
`def:is-filling-by`); and from Cellular/Filling.lean the filler data (`FillerData`,
`def:filler-data`), the image pairs (`ParallelPair.map`, `def:image-pair`) and the fillers
(`Filler`,
`def:filler`). The category of globular extensions up to two-cells (`extClassCat`, `def:ext-up-to`),
the classes `[F]` (`F.cls`), "joined" (`Joined`, `def:joined`) and the chain of classes `c.cls` of a
chain of globular extensions (`def:class-functor`) are those of Globular/Whisker.lean and
Globular/ClassCat.lean; an isomorphism of that category (`Iso`, `def:iso`) has fields `hom`, `inv`,
`inv_hom : inv ∘ hom = id` and `hom_inv : hom ∘ inv = id`. Two-cells (`TwoCell`, `def:two-cell`)
are those of Globular/TwoCell.lean, and the weak notions (`IsWeakFillingBy`, `def:weak-filling`)
those of WeakStrict/Notions.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Strictify

variable {E : GlobularExtension} (c : ChainFrom extClassCat E)
  (hsteps : ∀ n : Nat, ∃ (G : GlobularFunctor (c.obj n) (c.next n)) (K : FillerData G),
    IsWeakFillingBy K ∧ c.step n = G.cls)

/-! ### The stages and the chosen weak steps -/

/-- A stage of the strict tower at `n`: a globular extension `D` with morphisms `W : D → c_n` and
`V : c_n → D` and two-cells `η : V ∘ W ⇒ id_D` and `ε : W ∘ V ⇒ id_{c_n}`, that is, with an
equivalence of globular extensions from `D` to the stage `c_n` (`def:globular-equiv`). These are
the values of the recursion of `rem:weak-strict-tower`. -/
structure StrictStage (n : Nat) : Type 1 where
  D : GlobularExtension
  W : GlobularFunctor D (c.obj n)
  V : GlobularFunctor (c.obj n) D
  η : TwoCell (GlobularFunctor.comp V W) (GlobularFunctor.id D)
  ε : TwoCell (GlobularFunctor.comp W V) (GlobularFunctor.id (c.obj n))

/-- The chosen weak step: when every step `c_n → c_{n+1}` of `c` is the class `[G]` of a
morphism `G` that adjoins the fillers of some filler data up to two-cells (`def:weak-filling`), a
morphism `G_n : c_n → c_{n+1}` chosen with this property. -/
noncomputable def weakStep (n : Nat) : GlobularFunctor (c.obj n) (c.next n) :=
  Classical.choose (hsteps n)

/-- The chosen filler data `K_n` over the chosen weak step `G_n : c_n → c_{n+1}` (`weakStep`),
chosen so that `G_n` adjoins its fillers up to two-cells and the step `c_n → c_{n+1}` is
`[G_n]`. -/
noncomputable def weakData (n : Nat) : FillerData (weakStep c hsteps n) :=
  Classical.choose (Classical.choose_spec (hsteps n))

/-- The chosen weak step `G_n : c_n → c_{n+1}` adjoins the fillers of the chosen filler data
`K_n` up to two-cells, and the step `c_n → c_{n+1}` of `c` is the class `[G_n]`. -/
theorem weakData_spec (n : Nat) :
    IsWeakFillingBy (weakData c hsteps n) ∧ c.step n = (weakStep c hsteps n).cls :=
  Classical.choose_spec (Classical.choose_spec (hsteps n))

/-- The pairs adjoined at the next strict step: for a stage of the strict tower at `n`, with
`V : c_n → D`, and filler data `K` over a morphism `G : c_n → Y`, with pairs `p_j` of `c_n`, the
family of the image pairs `V(p_j)` of `D` (`def:image-pair`). It is used for the chosen filler
data `K_n` over the chosen weak step `G_n : c_n → c_{n+1}`. -/
def StrictStage.pairs {n : Nat} (s : StrictStage c n) {Y : GlobularExtension}
    {G : GlobularFunctor (c.obj n) Y} (K : FillerData G) : K.Index → ParallelPair s.D :=
  fun j => ParallelPair.map s.V (K.pair j)

/-! ### The recursion -/

/-- The next stage of the strict tower, with the strict step and its fillers: the step of the
recursion of `rem:weak-strict-tower`. Given a stage at `n` (a globular extension `D_n` with
`W_n : D_n → c_n`, `V_n : c_n → D_n` and two-cells `V_n ∘ W_n ⇒ id` and `W_n ∘ V_n ⇒ id`), it
gives a stage at `n + 1`, with `W_{n+1} : D_{n+1} → c_{n+1}`, a morphism `H : D_n → D_{n+1}` and
fillers `ψ_j` of the image pairs `H(V_n(p_j))`, for the pairs `p_j` of the chosen filler data
`K_n` over the chosen weak step `G_n`, such that `H` adjoins exactly the fillers `ψ_j`
(`def:is-filling-by`) and `W_{n+1} ∘ H` is joined to `G_n ∘ W_n`. The morphism `H` is the chosen
filling extension of the pairs `V_n(p_j)` (`def:chosen-filling`). Both `H` and `G_n ∘ W_n` adjoin
fillers of the pairs `V_n(p_j)` up to two-cells (`thm:strict-weak-filling`,
`lem:weak-filling-precomp`), and `W_{n+1}`, `V_{n+1}` and their two-cells are chosen from the
uniqueness of weak filling extensions (`lem:weak-filling-unique`). -/
noncomputable def nextStage {n : Nat} (s : StrictStage c n) :
    Σ' (s' : StrictStage c (n + 1)) (H : GlobularFunctor s.D s'.D)
      (ψ : (j : (weakData c hsteps n).Index) →
        Filler s'.D (ParallelPair.map H (s.pairs c (weakData c hsteps n) j))),
      IsFillingBy (⟨_, s.pairs c (weakData c hsteps n), ψ⟩ : FillerData H) ∧
        Joined (GlobularFunctor.comp s'.W H) (GlobularFunctor.comp (weakStep c hsteps n) s.W) :=
  let K := weakData c hsteps n
  let Y := chosenFillExt (s.pairs c K)
  let H := chosenFillGlobular (s.pairs c K)
  let ψ := chosenFillFiller (s.pairs c K)
  let hH : IsFillingBy (⟨_, s.pairs c K, ψ⟩ : FillerData H) := isFillingBy_chosenFillGlobular (s.pairs c K)
  let hU := weakFilling_unique ψ ((K.precomp s.W s.V s.ε).filler)
    (isWeakFillingBy_of_isFillingBy hH)
    (IsWeakFillingBy.precomp K s.W s.V (weakData_spec c hsteps n).left s.η s.ε)
  let w := Classical.choose hU
  let w' := Classical.choose (Classical.choose_spec hU)
  let hw := Classical.choose_spec (Classical.choose_spec hU)
  ⟨{ D := Y, W := w, V := w', η := Classical.choice hw.right.left,
     ε := Classical.choice hw.right.right },
   H, ψ, hH, hw.left⟩

/-- The stages of the strict tower, by recursion on `n`: at `0` the globular extension `E` with
`W_0 = V_0 = id_E` and identity two-cells; at `n + 1` the next stage after the stage at `n`
(`nextStage`). -/
noncomputable def strictStage : (n : Nat) → StrictStage c n
  | 0 => { D := E, W := GlobularFunctor.id E, V := GlobularFunctor.id E,
           η := TwoCell.refl _, ε := TwoCell.refl _ }
  | n + 1 => (nextStage c hsteps (strictStage n)).1

/-- The steps of the strict tower: the morphism `H_n : D_n → D_{n+1}` given by the recursion
(`nextStage`), which adjoins exactly fillers of the pairs `V_n(p_j)` of `D_n`, for the pairs `p_j`
of the chosen filler data over the chosen weak step `G_n`. -/
noncomputable def strictStep (n : Nat) :
    GlobularFunctor (strictStage c hsteps n).D (strictStage c hsteps (n + 1)).D :=
  (nextStage c hsteps (strictStage c hsteps n)).2.1

/-! ### The strict tower and its comparisons -/

/-- **The strict tower** (`rem:weak-strict-tower`; Step 1 of the proof of `thm:weak-strict`).
For a globular extension `E` and an omega-chain `c` of the category of globular extensions up to
two-cells starting at `E` whose every step `c_n → c_{n+1}` is the class `[G]` of a morphism `G`
that adjoins the fillers of some filler data up to two-cells (`def:weak-filling`), the cellular
tower from `E` (`def:cellular-tower`) whose stages are the `D_n` and whose step
`H_n : D_n → D_{n+1}` adjoins exactly the fillers `ψ_j` of the pairs `V_n(p_j)` of `D_n`, for the
pairs `p_j` of the chosen filler data over the chosen weak step `G_n`. There is no hypothesis on
`E`. -/
noncomputable def strictTower : CellularTower E where
  chain :=
    { next := fun n => (strictStage c hsteps (n + 1)).D
      step := fun n => match n with
        | 0 => strictStep c hsteps 0
        | k + 1 => strictStep c hsteps (k + 1) }
  fillers n := match n with
    | 0 => ⟨_, _, (nextStage c hsteps (strictStage c hsteps 0)).2.2.1⟩
    | k + 1 => ⟨_, _, (nextStage c hsteps (strictStage c hsteps (k + 1))).2.2.1⟩
  free n := match n with
    | 0 => (nextStage c hsteps (strictStage c hsteps 0)).2.2.2.left
    | k + 1 => (nextStage c hsteps (strictStage c hsteps (k + 1))).2.2.2.left

/-- **The comparisons from the strict tower to the chain** (`rem:weak-strict-tower`; Step 1 of
the proof of `thm:weak-strict`). The isomorphism, in the category of globular extensions up to
two-cells, from the stage `D_n` of the chain of classes of the strict tower (`def:class-functor`)
to the stage `c_n`: the identity of `E` at `0`, and at `n + 1` the class `[W_{n+1}]` with inverse
`[V_{n+1}]`, the two inverse laws coming from the two-cells `V_{n+1} ∘ W_{n+1} ⇒ id` and
`W_{n+1} ∘ V_{n+1} ⇒ id`. -/
noncomputable def strictIso (n : Nat) :
    Iso (C := extClassCat) ((ChainFrom.cls (strictTower c hsteps).chain).obj n) (c.obj n) :=
  match n with
  | 0 => Iso.refl (C := extClassCat) E
  | k + 1 =>
    { hom := (strictStage c hsteps (k + 1)).W.cls
      inv := (strictStage c hsteps (k + 1)).V.cls
      inv_hom := Quotient.sound ⟨(strictStage c hsteps (k + 1)).η⟩
      hom_inv := Quotient.sound ⟨(strictStage c hsteps (k + 1)).ε⟩ }

/-- **The comparisons commute with the steps** (`rem:weak-strict-tower`; Step 1 of the proof of
`thm:weak-strict`). In the category of globular extensions up to two-cells,
`[W_{n+1}] ∘ [H_n] = [c_n → c_{n+1}] ∘ [W_n]`: the step of `c` is the class `[G_n]` of the chosen
weak step, and `W_{n+1} ∘ H_n` is joined to `G_n ∘ W_n`. So the comparisons form an isomorphism
of chains. -/
theorem strictIso_step (n : Nat) :
    extClassCat.comp (strictIso c hsteps (n + 1)).hom
        ((ChainFrom.cls (strictTower c hsteps).chain).step n)
      = extClassCat.comp (c.step n) (strictIso c hsteps n).hom := by
  match n with
  | 0 =>
    show (GlobularFunctor.comp (strictStage c hsteps 1).W (strictStep c hsteps 0)).cls
      = extClassCat.comp (c.step 0) (GlobularFunctor.id E).cls
    rw [(weakData_spec c hsteps 0).right]
    exact Quotient.sound (nextStage c hsteps (strictStage c hsteps 0)).2.2.2.right
  | k + 1 =>
    show (GlobularFunctor.comp (strictStage c hsteps (k + 2)).W
        (strictStep c hsteps (k + 1))).cls
      = extClassCat.comp (c.step (k + 1)) (strictStage c hsteps (k + 1)).W.cls
    rw [(weakData_spec c hsteps (k + 1)).right]
    exact Quotient.sound (nextStage c hsteps (strictStage c hsteps (k + 1))).2.2.2.right

end Strictify

end HomotopyHypothesis.Globular
