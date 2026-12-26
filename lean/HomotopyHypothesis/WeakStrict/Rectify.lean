import HomotopyHypothesis.WeakStrict.StrictWeak
import HomotopyHypothesis.Globular.FillerCast

/-!
# Rectification

This file formalizes `def:reflects-fillers` and `lem:rectify` of the blueprint section "Strict
implies weak" (`sec:strict-weak`, chapter/weakstrict/strictweak.tex) of the chapter "Weak and
strict": a cocone up to two-cells over a cellular tower is the class of a cocone of globular
extensions, with values in any globular extension that reflects fillers to the vertex.

A morphism `P : L → W` of globular extensions reflects fillers (`ReflectsFillers P`) when, for
every parallel pair `q` of `L`, every filler of the image pair `P(q)` is the image under `P` of a
filler of `q`, the two being compared by their cells. The identity of `W` reflects fillers
(`reflectsFillers_id`).

Let `t` be a cellular tower from a globular extension `E`, with stages `t_n` and steps
`F_n : t_n → t_{n+1}` adjoining exactly fillers `φ^n_j` of pairs `p^n_j` of `t_n`; let
`P : L → W` reflect fillers; let `e` be a cocone up to two-cells over `t` with vertex `W`, that is,
a cocone over the chain of the classes `[F_n]`; and let `ℓ₀ : E → L` be a morphism with
`[P ∘ ℓ₀] = e_0`. Then there is a cocone `ℓ` over `t` in the category of globular extensions, with
vertex `L`, leg `ℓ₀` at `0` and `[P ∘ ℓ_n] = e_n` for every `n` (`exists_rectified`). There is no
hypothesis on `E`.

The legs are built by recursion on `n` (`rectLegIn`). Choose a representative `e'_n : t_n → W` of
every leg `e_n` (`repLeg`). Given `ℓ_n` with `[P ∘ ℓ_n] = e_n = [e'_{n+1} ∘ F_n]`, choose a
two-cell `γ : P ∘ ℓ_n ⇒ e'_{n+1} ∘ F_n` (`rectGamma`); move the images `e'_{n+1}(φ^n_j)` of the
adjoined fillers back along `γ`, to fillers of the image pairs `(P ∘ ℓ_n)(p^n_j)` (`rectKW`), and
lift these through `P` to fillers of the image pairs `ℓ_n(p^n_j)` (`rectKL`). The leg `ℓ_{n+1}`
is the strict extension of `ℓ_n` along `F_n` carrying the fillers `φ^n_j` to the lifted ones
(`rectNext`). Then `P ∘ ℓ_{n+1}`, with the two-cell of its equation, and `e'_{n+1}`, with `γ⁻¹`,
both extend `P ∘ ℓ_n` along `F_n` up to two-cells, carrying the fillers `φ^n_j` to the moved
ones. Since `F_n` adjoins exactly these fillers, it adjoins them up to two-cells
(`thm:strict-weak-filling`), so the two are joined, and `[P ∘ ℓ_{n+1}] = e_{n+1}`
(`rectNext_cls`).

The declarations other than `ReflectsFillers` and `exists_rectified` are the steps of this
construction and have no blueprint node of their own. In all of them `t` is a cellular tower
from `E` with steps `F_n`, `e` a cocone with vertex `W` over the chain of the classes of the
steps of `t`, `P : L → W` a morphism of globular extensions (reflecting fillers where the
lifting step needs it), and `ℓ : t_n → L` a morphism with `[P ∘ ℓ] = e_n`.

## Background

Recall from Cellular/Tower.lean that a cellular tower `t` from `E` (`CellularTower E`,
`def:cellular-tower`) is a chain `t.chain` of globular extensions starting at `E` together with,
for every `n`, filler data `t.fillers n` over the step `t.chain.step n` that the step adjoins
exactly (`t.free n`, `def:is-filling-by`). The chain of the classes of its steps is `t.chain.cls`
(`ChainFrom.cls`, `def:class-functor`, Globular/ClassCat.lean), and a cocone `e` over it with vertex
`W` (`def:chain-cocone`) has legs `e.leg n`, classes of morphisms `t_n → W` up to two-cells, with
`e_{n+1} ∘ [F_n] = e_n`. A filler `ψ` of a parallel pair `q` (`Filler`, `def:filler`) has a cell
`ψ.cell`, `ParallelPair.map P q` is the image pair (`def:image-pair`), and `Filler.map P ψ` is the
image filler of the image pair (`lem:image-filler`), whose cell is the image cell of `ψ.cell`. The
fillers carried along a morphism (`Filler.mapAlong`, `FillerFamily.mapAlong`, `def:carried-fillers`)
and the extension condition (`Extends`, `def:extends`) are those of Cellular/Lift.lean and
Cellular/Filling.lean; the moves of fillers back along two-cells and through composites
(`Filler.backAlong`, `Filler.ofComp`, `rem:filler-moves`) are those of Globular/FillerCast.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section RepLeg

variable {E W : GlobularExtension} (t : CellularTower E) (e : (ChainFrom.cls t.chain).CoconeAt W)

/-- The chosen representative `e'_n : t_n → W` of the leg `e_n` of a cocone up to two-cells: a
morphism of globular extensions whose class is `e_n`, chosen once. No blueprint node of its own:
it is a choice in the proofs of `lem:rectify` and `thm:strict-weak-colimit`. -/
noncomputable def repLeg (n : Nat) : GlobularFunctor (t.chain.obj n) W :=
  Classical.choose (ExtClass.exists_rep (e.leg n))

/-- The class of the chosen representative `e'_n` of the leg `e_n` (`repLeg`) is `e_n` (no
blueprint node of its own). -/
theorem repLeg_cls (n : Nat) : (repLeg t e n).cls = e.leg n :=
  Classical.choose_spec (ExtClass.exists_rep (e.leg n))

end RepLeg

/-- **Reflecting fillers** (blueprint `def:reflects-fillers`). A morphism `P : L → W` of
globular extensions reflects fillers when, for every parallel pair `q` of `L` and every filler
`φ` of the image pair `P(q)`, there is a filler `ψ` of `q` whose image filler `P(ψ)` has the cell
of `φ`. -/
def ReflectsFillers {L W : GlobularExtension} (P : GlobularFunctor L W) : Prop :=
  ∀ (q : ParallelPair L) (φ : Filler W (ParallelPair.map P q)),
    ∃ ψ : Filler L q, (Filler.map P ψ).cell = φ.cell

/-- The identity morphism of a globular extension `W` reflects fillers: a filler of the image
of a pair under the identity is, with the same cell, a filler of the pair. No blueprint node of
its own: it is the case used in the proof of `thm:strict-weak-colimit`. -/
theorem reflectsFillers_id (W : GlobularExtension) : ReflectsFillers (GlobularFunctor.id W) :=
  fun q φ => ⟨⟨φ.cell, ⟨Eq.trans φ.is_filler.left (GlobularFunctor.id_cell W q.src),
    Eq.trans φ.is_filler.right (GlobularFunctor.id_cell W q.tgt)⟩⟩,
    GlobularFunctor.id_cell W φ.cell⟩

section Rect

variable {E L W : GlobularExtension} (t : CellularTower E) (P : GlobularFunctor L W)
  (hP : ReflectsFillers P) (e : (ChainFrom.cls t.chain).CoconeAt W)

/-- A chosen two-cell `γ : P ∘ ℓ ⇒ e'_{n+1} ∘ F_n`, where `e'_{n+1}` is the chosen
representative of `e_{n+1}` (`repLeg`). It exists because
`[P ∘ ℓ] = e_n = e_{n+1} ∘ [F_n] = [e'_{n+1} ∘ F_n]`. A step of the proof of `lem:rectify`. -/
noncomputable def rectGamma (n : Nat)
    (ℓ : {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}) :
    TwoCell (GlobularFunctor.comp P ℓ.val)
      (GlobularFunctor.comp (repLeg t e (n + 1)) (t.chain.step n)) :=
  Classical.choice (Quotient.exact (Eq.trans ℓ.property (Eq.trans (e.leg_step n).symm
    (congrArg (fun f => extClassCat.comp f ((ChainFrom.cls t.chain).step n))
      (repLeg_cls t e (n + 1)).symm))))

/-- The adjoined fillers, moved back to the current leg. If the step `F_n` adjoins fillers
`φ_j` of pairs `p_j` of `t_n`, this is the family of fillers of the image pairs `(P ∘ ℓ)(p_j)` in
`W` obtained from the images `e'_{n+1}(φ_j)` by moving them back along the chosen two-cell
`γ : P ∘ ℓ ⇒ e'_{n+1} ∘ F_n` (`rectGamma`, `rem:filler-moves`). A step of the proof of
`lem:rectify`. -/
noncomputable def rectKW (n : Nat)
    (ℓ : {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}) :
    FillerFamily (t.fillers n) (GlobularFunctor.comp P ℓ.val) := fun j =>
  Filler.backAlong (rectGamma t P e n ℓ)
    (Filler.mapAlong (repLeg t e (n + 1)) (t.chain.step n) ((t.fillers n).filler j))

/-- The moved fillers, lifted to `L`: for `P` reflecting fillers, a chosen family of fillers of
the image pairs `ℓ(p_j)` in `L` whose images under `P` have the cells of the moved fillers
(`rectKW`). A step of the proof of `lem:rectify`. -/
noncomputable def rectKL (n : Nat)
    (ℓ : {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}) :
    FillerFamily (t.fillers n) ℓ.val := fun j =>
  Classical.choose (hP _ (Filler.ofComp (A := P) (B := ℓ.val) (rectKW t P e n ℓ j)))

/-- The next leg: the chosen morphism `t_{n+1} → L` that extends `ℓ` along `F_n`, carrying the
adjoined fillers to the lifted fillers of the pairs `ℓ(p_j)` (`rectKL`). It exists because `F_n`
adjoins exactly these fillers (`def:is-filling-by`). A step of the proof of `lem:rectify`. -/
noncomputable def rectNext (n : Nat)
    (ℓ : {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}) :
    GlobularFunctor (t.chain.next n) L :=
  Classical.choose ((t.free n) L ℓ.val (rectKL t P hP e n ℓ)).left

/-- The next leg (`rectNext`) extends `ℓ` along `F_n`, carrying the fillers adjoined by `F_n` to
the lifted ones (`def:extends`). A step of the proof of `lem:rectify`. -/
theorem rectNext_extends (n : Nat)
    (ℓ : {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}) :
    Extends (t.fillers n) (rectKL t P hP e n ℓ) (rectNext t P hP e n ℓ) :=
  Classical.choose_spec ((t.free n) L ℓ.val (rectKL t P hP e n ℓ)).left

/-- The class of `P` after the next leg (`rectNext`) is `e_{n+1}`. Both `P` after the next leg,
with the two-cell of its equation, and the chosen representative `e'_{n+1}` of `e_{n+1}`, with
the inverse of `γ`, carry the adjoined fillers to the moved ones. The step adjoins them up to
two-cells (`thm:strict-weak-filling`), so the two are joined. The main step of the proof of
`lem:rectify`. -/
theorem rectNext_cls (n : Nat)
    (ℓ : {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}) :
    (GlobularFunctor.comp P (rectNext t P hP e n ℓ)).cls = e.leg (n + 1) := by
  refine Eq.trans ?_ (repLeg_cls t e (n + 1))
  refine Quotient.sound ?_
  have hPU := Extends.postcomp (t.fillers n) (rectNext_extends t P hP e n ℓ) P
  have hfam : FillerFamily.mapAlong (t.fillers n) P (rectKL t P hP e n ℓ) = rectKW t P e n ℓ :=
    funext (fun j => Filler.ext
      (Classical.choose_spec (hP _ (Filler.ofComp (A := P) (B := ℓ.val) (rectKW t P e n ℓ j)))))
  rw [hfam] at hPU
  refine Exists.elim hPU (fun h hfill => ?_)
  refine (isWeakFillingBy_of_isFillingBy (t.free n) W (GlobularFunctor.comp P ℓ.val)
    (rectKW t P e n ℓ)).right (GlobularFunctor.comp P (rectNext t P hP e n ℓ)) (repLeg t e (n + 1))
    (TwoCell.ofEq (GlobularFunctor.ext h)) (rectGamma t P e n ℓ).symm (fun j => ?_) (fun j => rfl)
  exact Eq.trans (congrArg (fun x => W.cat.comp x _)
    (TwoCell.ofEq_app (GlobularFunctor.ext h) _)) (hfill j)

/-- The rectified legs: for a morphism `ℓ₀ : E → L` with `[P ∘ ℓ₀] = e_0`, the legs
`ℓ_n : t_n → L` with `[P ∘ ℓ_n] = e_n`, defined by recursion on `n`: `ℓ_0 = ℓ₀`, and `ℓ_{n+1}` is
the next leg after `ℓ_n` (`rectNext`). The recursion of the proof of `lem:rectify`. -/
noncomputable def rectLegIn (ℓ₀ : GlobularFunctor E L)
    (h₀ : (GlobularFunctor.comp P ℓ₀).cls = e.leg 0) :
    (n : Nat) → {ℓ : GlobularFunctor (t.chain.obj n) L // (GlobularFunctor.comp P ℓ).cls = e.leg n}
  | 0 => ⟨ℓ₀, h₀⟩
  | n + 1 => ⟨rectNext t P hP e n (rectLegIn ℓ₀ h₀ n), rectNext_cls t P hP e n (rectLegIn ℓ₀ h₀ n)⟩

/-- The rectified legs (`rectLegIn`) form a cocone: `ℓ_{n+1} ∘ F_n = ℓ_n` for every natural
number `n`. Part of the proof of `lem:rectify`. -/
theorem rectLegIn_step (ℓ₀ : GlobularFunctor E L) (h₀ : (GlobularFunctor.comp P ℓ₀).cls = e.leg 0)
    (n : Nat) : GlobularFunctor.comp (rectLegIn t P hP e ℓ₀ h₀ (n + 1)).val (t.chain.step n)
      = (rectLegIn t P hP e ℓ₀ h₀ n).val :=
  Exists.elim (rectNext_extends t P hP e n (rectLegIn t P hP e ℓ₀ h₀ n))
    (fun h _ => GlobularFunctor.ext h)

include hP in
/-- **Rectification** (blueprint `lem:rectify`). Let `t` be a cellular tower from a globular
extension `E`, `P : L → W` a morphism of globular extensions that reflects fillers, `e` a cocone
up to two-cells over `t` with vertex `W` (a cocone over the chain of the classes of the steps of
`t`), and `ℓ₀ : E → L` a morphism with `[P ∘ ℓ₀] = e_0`. Then there is a cocone `d` over the
chain of `t` in the category of globular extensions, with vertex `L`, whose leg at `0` is `ℓ₀`
and with `[P ∘ d_n] = e_n` for every `n`. There is no hypothesis on `E`. -/
theorem exists_rectified (ℓ₀ : GlobularFunctor E L)
    (h₀ : (GlobularFunctor.comp P ℓ₀).cls = e.leg 0) :
    ∃ d : t.chain.CoconeAt (C := extCat) L, d.leg 0 = ℓ₀ ∧
      ∀ n : Nat, (GlobularFunctor.comp P (d.leg n)).cls = e.leg n :=
  ⟨⟨fun n => (rectLegIn t P hP e ℓ₀ h₀ n).val, rectLegIn_step t P hP e ℓ₀ h₀⟩, rfl,
    fun n => (rectLegIn t P hP e ℓ₀ h₀ n).property⟩

end Rect

end HomotopyHypothesis.Globular
