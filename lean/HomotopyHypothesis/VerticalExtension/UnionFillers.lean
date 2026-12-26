import HomotopyHypothesis.VerticalExtension.Stages

/-!
# The filler set of the vertical extension

This file formalizes the subsection "The filler set of the vertical extension" of the section "The
vertical extension" (`sec:verticalext-extension`): the filler set `Φ_∞` of the vertical extension
(`def:vertical-fillers`) and its relation to the filler sets `Φ_r` of the stages
(`lem:vertical-fillers`).

Throughout, `Θ` is a globular completion, `𝓐` is a presented extension over `Θ` whose generators have the
dimension property (`hA`), `χ` is an admissible contraction of `𝓐`, `P` is a presentation of a morphism of globular
extensions `λ : Θ → M` as a relative cellular morphism by a cellular tower, `s` assigns a globular sum structure to
the arity of every generator of `P`, and `𝓜` is the presented extension of `(P, s)`. The filler set `Φ_∞` on the
vertical extension `𝓝(𝓜)`, for the operations `𝒪^{υ_∞}`, is defined at a marked generator `(Y, S)` exactly when there
are a natural number `r` and a generator `X` of `𝓝_r` with `ϖ_{r,∞}(X) = Y` at which `Φ_r` is defined; its value is
then `ζ̄^{ϖ_{r,∞}}_S(Φ_r(X, S))` for a chosen such pair `(r, X)`.

The formalization departs from the blueprint text in two places. First, the choice in `def:vertical-fillers` is the
choice of a triple of a stage `r`, a generator `X` of `𝓝_r` with `ϖ_{r,∞}(X) = Y`, and the value `Φ_r(X, S)`
(`rem:vertical-fillers-choice`); such a triple is a witness (`FillersWitness`, `def:fillers-witness` (1)), and
`FillersWitness.image` is its cell, the cell of `J_S` over `𝓝(𝓜)` that it determines (`def:fillers-witness` (2)).
Second, in the proof of `lem:vertical-fillers` (b) the two witnesses are moved to the stages `r + r'` and `r' + r`, as
in the blueprint proof; these are equal natural numbers but not the same term, so the comparison is made by
`FillersWitness.image_eq_of_stageIdx`, which takes an equation of stage indices as its hypothesis. Part (c) of
`lem:vertical-fillers` is stated, as in the blueprint, through the legs `ϖ_{m,∞}` rather than through the composites
`ϖ_{r,r+k}` (`rem:vertical-fillers-later`).

The main declarations are `fillers` (`def:vertical-fillers`) and the three parts
`stageFillers_extends`, `fillers_extends` and `fillers_isSome_iff` of `lem:vertical-fillers`. The
theorem `FillersWitness.image_eq` shows that the value of `Φ_∞` does not depend on the chosen
witness. The theorems `fillers_val`, `exists_witness_of_fillers`, `fillers_isSome_of_witness`,
`stageLeg_gen_stageHom` and `stageFillers_isSome_of_le` are Lean-only. Of these,
`exists_witness_of_fillers` is used in `WellDefined.lean`, `stageLeg_gen_stageHom` in
`ReadsLater.lean` and `Totality.lean`, and `stageFillers_isSome_of_le` in `ReadsLater.lean`.

## Background

A filler set `Φ` on a presented extension `E` for composition operations `O` (`FillerSet`, in
`RelativeCylinder/FillerSets.lean`, `def:filler-set`) assigns to every marked generator `(X, S)`,
with `X ∈ Gen_{T,n}` and `S` a marking of `T`, either nothing or an `(n+2)`-cell `Φ(X, S)` of the
chosen relative cylinder `J_S` over `(E, O)`; the value `Φ.val X S` is `none` or `some x`, and
`(Φ.val X S).isSome` says that `Φ` is defined at `(X, S)`. For a morphism of globular extensions
`σ : E → E'` and operations with `σ_♯O = O'`, the comparison `ζ̄^σ_S : J^E_S → σ^*J^{E'}_S`
(`Model.relCylCompare`, in `RelativeCylinder/BaseChange.lean`,
`def:relative-cylinder-comparison`) is the morphism of models out of the relative cylinder over
`(E, O)` that lifts the restriction of the datum of the relative cylinder over `(E', O')`;
`Presheaf.cellOfRestrict` reads a cell of `σ^*Y` as a cell of `Y` (`def:cell-to-restrict`). A filler
set `Φ'` on `E'` extends `Φ` along a morphism of presented extensions `σ`
(`FillerSet.Extends`, `def:filler-set-read` (2)) if `Φ'(σX, S) = ζ̄^σ_S(Φ(X, S))` wherever `Φ` is
defined.

From `Stages.lean` (`def:vertical-stages`, `def:vertical-step-composites`, `def:vertical-extension`,
`def:vertical-extension-morphisms`): `stage hΘ hA χ P s r` is the stage
`(𝓝_r, υ_r, Φ_r, V_r)` for vertical fillers, whose filler set `Φ_r` is for the operations `𝒪^{υ_r}` of `𝓝_r` along the
morphism `υ_r : 𝓐 → 𝓝_r` from `𝓐` (`AraCoherator.extensionOps`, `def:extension-ops`); `stageHom hΘ hA χ P s r k` is the
composite `ϖ_{r,r+k} : 𝓝_r → 𝓝_{r+k}` of the steps; `extension hΘ hA χ P s` is the vertical extension `𝓝(𝓜)`, the chosen
colimit of the stages, with legs `ϖ_{r,∞}` (`stageLeg`) and morphism from `𝓐` `υ_∞` (`fromCoherator`). The equations
of operations `(ϖ_{r,r+k})_♯𝒪^{υ_r} = 𝒪^{υ_{r+k}}` (`stageHom_ops`) and `(ϖ_{r,∞})_♯𝒪^{υ_r} = 𝒪^{υ_∞}`
(`stageLeg_ops`) of `eq:vertical-ops` are the arguments under which filler sets are extended along `ϖ_{r,r+k}` and
along `ϖ_{r,∞}`. -/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ M : GlobularExtension} {base : GlobularFunctor Θ M}

namespace VerticalExt

variable (hΘ : IsCompletion Θ) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
  (χ : AdmissibleContraction 𝓐.ext) (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r))

/-- **A witness at a marked generator of the vertical extension** (blueprint `def:fillers-witness` (1)). A witness at
the marked generator `(X', S)` of `𝓝(𝓜)` is a triple `(r, X, x)` of a stage `r`, a generator `X` of `𝓝_r` with
`ϖ_{r,∞}(X) = X'`, and an `(n+2)`-cell `x` of `J_S` over `𝓝_r` with `Φ_r(X, S) = x`. The definition of `Φ_∞`
(`def:vertical-fillers`) chooses among these triples (`rem:vertical-fillers-choice`). -/
structure FillersWitness {T : Table} {n : Nat} (X' : (extension hΘ hA χ P s).Gen T n) (S : T.Marking) : Type where
  /-- The index `r` of the stage. -/
  stageIdx : Nat
  /-- The generator `X` of `𝓝_r`. -/
  gen : (stage hΘ hA χ P s stageIdx).ext.Gen T n
  /-- The `(n+2)`-cell `x` of `J_S` over `𝓝_r`. -/
  value : (relCyl (AraCoherator.extensionOps χ (stage hΘ hA χ P s stageIdx).fromCoherator) S).cx.model.val.Cell
    (n + 2)
  /-- The equation `ϖ_{r,∞}(X) = X'`. -/
  leg_gen : (stageLeg hΘ hA χ P s stageIdx).gen gen = X'
  /-- The filler set `Φ_r` is defined at `(X, S)`, with value `x`. -/
  fillers_eq : (stage hΘ hA χ P s stageIdx).fillers.val gen S = some value

/-- **The cell of a witness** (blueprint `def:fillers-witness` (2)). The cell that a witness `(r, X, x)` determines: the
image `ζ̄^{ϖ_{r,∞}}_S(x)` of `x = Φ_r(X, S)` under the comparison of relative cylinders along `ϖ_{r,∞}`, read as an
`(n+2)`-cell of `J_S` over `𝓝(𝓜)`. It is the value of `Φ_∞` in `def:vertical-fillers`. -/
noncomputable def FillersWitness.image {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n} {S : T.Marking}
    (w : FillersWitness hΘ hA χ P s X' S) :
    (relCyl (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)) S).cx.model.val.Cell (n + 2) :=
  Presheaf.cellOfRestrict (stageLeg hΘ hA χ P s w.stageIdx).map _
    ((relCylCompare _ (stageLeg hΘ hA χ P s w.stageIdx).map (stageLeg_ops hΘ hA χ P s w.stageIdx) S).app _ w.value)

open Classical in
/-- **The filler set of the vertical extension** (blueprint `def:vertical-fillers`). Let `Θ` be a globular
completion, `𝓐` a presented extension over `Θ` whose generators have the dimension property, `χ` an admissible
contraction of `𝓐`, `P` a presentation of `λ : Θ → M` as a relative cellular morphism by a cellular tower, and `s` an
assignment of a globular sum structure to the arity of every generator of `P`. The filler set `Φ_∞` on `𝓝(𝓜)` for the
operations `𝒪^{υ_∞}` is defined at a marked generator `(Y, S)`, with `Y ∈ Gen_{T,n}`, exactly when there are a natural
number `r` and a generator `X` of `𝓝_r` with `ϖ_{r,∞}(X) = Y` at which `Φ_r` is defined; its value is then
`Φ_∞(Y, S) = ζ̄^{ϖ_{r,∞}}_S(Φ_r(X, S))` for a chosen such pair, read as an `(n+2)`-cell of `J_S` over `𝓝(𝓜)`.

In Lean the chosen pair, together with the value `Φ_r(X, S)`, is a witness (`FillersWitness`, `def:fillers-witness`)
chosen by `Classical.choice`; the value does not depend on the choice (`FillersWitness.image_eq`). -/
noncomputable def fillers : FillerSet (extension hΘ hA χ P s) (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P
    s)) :=
  ⟨fun X' S => if h : Nonempty (FillersWitness hΘ hA χ P s X' S) then some (Classical.choice h).image else none⟩

open Classical in
/-- The defining equation of `Φ_∞`, for rewriting. -/
theorem fillers_val {T : Table} {n : Nat} (X' : (extension hΘ hA χ P s).Gen T n) (S : T.Marking) :
    (fillers hΘ hA χ P s).val X' S
      = if h : Nonempty (FillersWitness hΘ hA χ P s X' S) then some (Classical.choice h).image else none := rfl

/-- If `Φ_∞(X', S) = x`, then some witness at `(X', S)` determines the cell `x`. This is how a value
of `Φ_∞` is traced back to a stage. -/
theorem exists_witness_of_fillers {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n} {S : T.Marking}
    {x : (relCyl (AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)) S).cx.model.val.Cell (n + 2)}
    (hx : (fillers hΘ hA χ P s).val X' S = some x) : ∃ w : FillersWitness hΘ hA χ P s X' S, w.image = x := by
  rw [fillers_val] at hx
  by_cases h : Nonempty (FillersWitness hΘ hA χ P s X' S)
  · rw [dite_eq_left h] at hx
    exact ⟨Classical.choice h, Option.some.inj hx⟩
  · rw [dite_eq_right h] at hx
    exact absurd hx.symm (Option.some_ne_none x)

/-- If there is a witness at `(X', S)`, then `Φ_∞` is defined at `(X', S)`. -/
theorem fillers_isSome_of_witness {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n} {S : T.Marking}
    (w : FillersWitness hΘ hA χ P s X' S) : ((fillers hΘ hA χ P s).val X' S).isSome := by
  rw [fillers_val, dite_eq_left ⟨w⟩]
  rfl

/-- The equation `ϖ_{r+k,∞}(ϖ_{r,r+k} X) = ϖ_{r,∞}(X)` for every generator `X` of `𝓝_r`: the map of
generators in `lem:vertical-legs` (b) (`stageLeg_comp_stageHom`), stated for rewriting. -/
theorem stageLeg_gen_stageHom (r k : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n) :
    (stageLeg hΘ hA χ P s (r + k)).gen ((stageHom hΘ hA χ P s r k).gen X) = (stageLeg hΘ hA χ P s r).gen X :=
  congrArg (fun σ : PresentedExt.Hom (stage hΘ hA χ P s r).ext (extension hΘ hA χ P s) => σ.gen X)
    (stageLeg_comp_stageHom hΘ hA χ P s r k)

/-! ### The filler sets of the stages and of the vertical extension (`lem:vertical-fillers`) -/

/-- **The filler sets of the stages extend one another** (blueprint `lem:vertical-fillers` (a)). For `Θ`, `𝓐`,
`χ`, `P` and `s` as in `fillers` and natural numbers `r` and `k`, the filler set `Φ_{r+k}` extends `Φ_r` along
`ϖ_{r,r+k}`. The extension is formed with the equation `(ϖ_{r,r+k})_♯𝒪^{υ_r} = 𝒪^{υ_{r+k}}` (`stageHom_ops`). The
proof is by induction on `k`. -/
theorem stageFillers_extends (r : Nat) : ∀ k : Nat,
    FillerSet.Extends (stageHom hΘ hA χ P s r k) (stageHom_ops hΘ hA χ P s r k) (stage hΘ hA χ P s r).fillers
      (stage hΘ hA χ P s (r + k)).fillers
  | 0 => by
    -- `ϖ_{r,r}` is the identity: the comparison along the identity is the identity
    -- (`lem:relative-cylinder-comparison-compose` (a)), and reading along the identity changes no
    -- cell (`lem:cell-to-restrict-comp` (1)).
    intro X S x hx
    refine Eq.trans hx (congrArg some ?_)
    show x = Presheaf.cellOfRestrict (GlobularFunctor.id _) _
      ((relCylCompare _ (GlobularFunctor.id _) (stageHom_ops hΘ hA χ P s r 0) S).app _ x)
    have hid := relCylCompare_id (AraCoherator.extensionOps χ (stage hΘ hA χ P s r).fromCoherator)
      (stageHom_ops hΘ hA χ P s r 0) S
    refine Eq.trans (cellOfRestrict_id _ _ x).symm ?_
    exact congrArg (fun g => Presheaf.cellOfRestrict (GlobularFunctor.id _) _ (g.app _ x)) hid.symm
  | k + 1 => by
    -- `Φ_{r+k+1}` extends `Φ_{r+k}` along the step `ϖ_{r+k}`: the reading along the step extends
    -- `Φ_{r+k}` (`lem:filler-set-read-extends`) and lies below `Φ_{r+k+1}` (`lem:vertical-step` (b)).
    -- Then compose with the induction hypothesis (`lem:filler-set-extends-compose`).
    have hstep : FillerSet.Extends (stageStep hΘ hA χ P s (r + k)).toHom (Stage.nextFrom_ops hΘ hA (stage hΘ hA χ P s
        (r + k)))
        (stage hΘ hA χ P s (r + k)).fillers (stage hΘ hA χ P s (r + k + 1)).fillers :=
      fun X S x hx => Stage.readFillers_le hΘ hA _ _ S _ (Stage.readFillers_extends hΘ hA _ X S x hx)
    exact FillerSet.Extends.comp (stageHom hΘ hA χ P s r k) (stageStep hΘ hA χ P s (r + k)).toHom (stageHom_ops hΘ hA χ
        P s r k)
      (Stage.nextFrom_ops hΘ hA (stage hΘ hA χ P s (r + k))) (stageFillers_extends r k) hstep

/-- A witness `(r, X, x)` moved to the stage `r + k`: the witness
`(r + k, ϖ_{r,r+k} X, ζ̄^{ϖ_{r,r+k}}_S(x))`, which is a witness by `lem:vertical-fillers` (a) and
`lem:vertical-legs` (b). It brings two witnesses to a common stage in the proof of
`lem:vertical-fillers` (b). -/
noncomputable def FillersWitness.advance {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n} {S : T.Marking}
    (w : FillersWitness hΘ hA χ P s X' S) (k : Nat) : FillersWitness hΘ hA χ P s X' S where
  stageIdx := w.stageIdx + k
  gen := (stageHom hΘ hA χ P s w.stageIdx k).gen w.gen
  value := Presheaf.cellOfRestrict (stageHom hΘ hA χ P s w.stageIdx k).map _
    ((relCylCompare _ (stageHom hΘ hA χ P s w.stageIdx k).map (stageHom_ops hΘ hA χ P s w.stageIdx k) S).app _ w.value)
  leg_gen := Eq.trans (stageLeg_gen_stageHom hΘ hA χ P s w.stageIdx k w.gen) w.leg_gen
  fillers_eq := stageFillers_extends hΘ hA χ P s w.stageIdx k w.gen S w.value w.fillers_eq

/-- Moving a witness to a later stage does not change the cell it determines:
`ζ̄^{ϖ_{r+k,∞}}_S(ζ̄^{ϖ_{r,r+k}}_S(x)) = ζ̄^{ϖ_{r,∞}}_S(x)`. -/
theorem FillersWitness.image_advance {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n} {S : T.Marking}
    (w : FillersWitness hΘ hA χ P s X' S) (k : Nat) : (w.advance hΘ hA χ P s k).image = w.image := by
  show Presheaf.cellOfRestrict (stageLeg hΘ hA χ P s (w.stageIdx + k)).map _
      ((relCylCompare _ (stageLeg hΘ hA χ P s (w.stageIdx + k)).map (stageLeg_ops hΘ hA χ P s (w.stageIdx + k)) S).app _
        (Presheaf.cellOfRestrict (stageHom hΘ hA χ P s w.stageIdx k).map _
          ((relCylCompare _ (stageHom hΘ hA χ P s w.stageIdx k).map (stageHom_ops hΘ hA χ P s w.stageIdx k) S).app _
            w.value))) = _
  -- The two comparisons compose to the comparison along `ϖ_{r+k,∞} ∘ ϖ_{r,r+k}`
  -- (`lem:relative-cylinder-comparison-compose` (b), `lem:cell-to-restrict-comp` (2)), and this
  -- composite is `ϖ_{r,∞}` (`lem:vertical-legs` (b)). The proof of the equation of operations depends
  -- on the composite, so `key` is quantified over the composite and that proof before substituting.
  rw [cellOfRestrict_relCylCompare_comp]
  have key : ∀ (σ' : PresentedExt.Hom (stage hΘ hA χ P s w.stageIdx).ext (extension hΘ hA χ P s))
      (hσ : PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (w.stageIdx + k)) (stageHom hΘ hA χ P s w.stageIdx k) = σ')
      (h' : (AraCoherator.extensionOps χ (stage hΘ hA χ P s w.stageIdx).fromCoherator).image σ'.map
        = AraCoherator.extensionOps χ (fromCoherator hΘ hA χ P s)),
      Presheaf.cellOfRestrict (PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (w.stageIdx + k))
          (stageHom hΘ hA χ P s w.stageIdx k)).map _
        ((relCylCompare _ (PresentedExt.Hom.comp (stageLeg hΘ hA χ P s (w.stageIdx + k))
          (stageHom hΘ hA χ P s w.stageIdx k)).map (Eq.trans (congrArg (fun σ'' => (AraCoherator.extensionOps χ
            (stage hΘ hA χ P s w.stageIdx).fromCoherator).image (PresentedExt.Hom.map σ'')) hσ) h') S).app _ w.value)
      = Presheaf.cellOfRestrict σ'.map _ ((relCylCompare _ σ'.map h' S).app _ w.value) := by
    intro σ' hσ h'
    subst hσ
    rfl
  exact key (stageLeg hΘ hA χ P s w.stageIdx) (stageLeg_comp_stageHom hΘ hA χ P s w.stageIdx k)
    (stageLeg_ops hΘ hA χ P s w.stageIdx)

/-- Two witnesses at the same stage determine the same cell: their generators have the same image
under the leg, which is injective on generators (`thm:presented-colimit` (b)), so the generators are
equal, and then so are the values. The hypothesis is an equation of stage indices, so that the
lemma applies to the indices `r + r'` and `r' + r`. -/
theorem FillersWitness.image_eq_of_stageIdx {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n}
    {S : T.Marking} (w w' : FillersWitness hΘ hA χ P s X' S) (h : w.stageIdx = w'.stageIdx) : w.image = w'.image := by
  cases w with
  | mk r X x hleg hx =>
    cases w' with
    | mk r' X'' x' hleg' hx' =>
      have hr : r = r' := h
      subst hr
      have hX : X = X'' := stageLeg_gen_injective hΘ hA χ P s r (Eq.trans hleg hleg'.symm)
      subst hX
      have hxx : x = x' := Option.some.inj (Eq.trans hx.symm hx')
      subst hxx
      rfl

/-- Two witnesses at the same marked generator `(X', S)` of `𝓝(𝓜)` determine the same cell. So the
value of `Φ_∞` does not depend on the chosen witness (`rem:vertical-fillers-choice`). This is the
main step of the proof of `lem:vertical-fillers` (b). -/
theorem FillersWitness.image_eq {T : Table} {n : Nat} {X' : (extension hΘ hA χ P s).Gen T n} {S : T.Marking}
    (w w' : FillersWitness hΘ hA χ P s X' S) : w.image = w'.image := by
  -- Move the witnesses of stages `r` and `r'` to the stages `r + r'` and `r' + r`, and compare there.
  rw [← w.image_advance hΘ hA χ P s w'.stageIdx, ← w'.image_advance hΘ hA χ P s w.stageIdx]
  exact FillersWitness.image_eq_of_stageIdx hΘ hA χ P s _ _ (Nat.add_comm w.stageIdx w'.stageIdx)

/-- **The filler set of the vertical extension extends those of the stages** (blueprint `lem:vertical-fillers`
(b)). For `Θ`, `𝓐`, `χ`, `P` and `s` as in `fillers` and every natural number `r`, the filler set `Φ_∞` extends `Φ_r`
along `ϖ_{r,∞}`. The extension is formed with the equation `(ϖ_{r,∞})_♯𝒪^{υ_r} = 𝒪^{υ_∞}` (`stageLeg_ops`). -/
theorem fillers_extends (r : Nat) :
    FillerSet.Extends (stageLeg hΘ hA χ P s r) (stageLeg_ops hΘ hA χ P s r) (stage hΘ hA χ P s r).fillers (fillers hΘ
        hA χ P s) := by
  intro T n X S x hx
  have w : FillersWitness hΘ hA χ P s ((stageLeg hΘ hA χ P s r).gen X) S := ⟨r, X, x, rfl, hx⟩
  rw [fillers_val, dite_eq_left ⟨w⟩]
  exact congrArg some (FillersWitness.image_eq hΘ hA χ P s _ ⟨r, X, x, rfl, hx⟩)

/-- **Where the filler set of the vertical extension is defined** (blueprint `lem:vertical-fillers` (c)). For
`Θ`, `𝓐`, `χ`, `P` and `s` as in `fillers`, a natural number `r`, a generator `X ∈ Gen_{T,n}` of `𝓝_r` and a marking
`S` of `T`, the filler set `Φ_∞` is defined at `(ϖ_{r,∞} X, S)` if and only if there are a natural number `m` and a
generator `X'' ∈ Gen_{T,n}` of `𝓝_m` such that `ϖ_{m,∞} X'' = ϖ_{r,∞} X` and `Φ_m` is defined at `(X'', S)`. The
statement quantifies over all stages `m` rather than over the stages `r + k` (`rem:vertical-fillers-later`). -/
theorem fillers_isSome_iff (r : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n) (S : T.Marking) :
    ((fillers hΘ hA χ P s).val ((stageLeg hΘ hA χ P s r).gen X) S).isSome ↔
      ∃ (m : Nat) (X'' : (stage hΘ hA χ P s m).ext.Gen T n),
        (stageLeg hΘ hA χ P s m).gen X'' = (stageLeg hΘ hA χ P s r).gen X ∧ ((stage hΘ hA χ P s m).fillers.val X''
            S).isSome := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome h
    obtain ⟨w, _⟩ := exists_witness_of_fillers hΘ hA χ P s hx
    exact ⟨w.stageIdx, w.gen, w.leg_gen, CategoryTheory.isSome_of_eq_some w.fillers_eq⟩
  · intro h
    obtain ⟨m, X'', hleg, hdef⟩ := h
    obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome hdef
    exact fillers_isSome_of_witness hΘ hA χ P s ⟨m, X'', x, hleg, hx⟩

/-- If `Φ_r` is defined at `(X, S)`, then `Φ_{r+k}` is defined at `(ϖ_{r,r+k} X, S)`; the
definedness half of `lem:vertical-fillers` (a), stated for later use. -/
theorem stageFillers_isSome_of_le (r k : Nat) {T : Table} {n : Nat} (X : (stage hΘ hA χ P s r).ext.Gen T n)
    (S : T.Marking) (h : ((stage hΘ hA χ P s r).fillers.val X S).isSome) :
    ((stage hΘ hA χ P s (r + k)).fillers.val ((stageHom hΘ hA χ P s r k).gen X) S).isSome := by
  obtain ⟨x, hx⟩ := CategoryTheory.exists_eq_some_of_isSome h
  exact CategoryTheory.isSome_of_eq_some (stageFillers_extends hΘ hA χ P s r k X S x hx)

end VerticalExt

end HomotopyHypothesis.Globular
