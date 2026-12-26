import HomotopyHypothesis.PresentedComplexes.Presented
import HomotopyHypothesis.Transfinite.CompositeExt
import HomotopyHypothesis.Prerequisites.TransfiniteChainNat
import HomotopyHypothesis.Prerequisites.ChainOfSteps

/-!
# Chains of presented morphisms

This file proves `thm:presents-chain` (`presents_chain`): for `E₀` presented over `Θ` with base
`λ`, a chain `c` in `Ext` from `E₀` with steps `F_n`, bases `λ_n` with `λ_0 = λ` and
`F_n ∘ λ_n = λ_{n+1}`, cells `ψ^n_g` presenting `F_n` over `λ_n`, and a colimit cocone `d` under
`c`, the cells `χ_Y` of `chainOutput` present `d_0 ∘ λ` over `id_Θ`. As in the blueprint, `chainPrep`
is the chain of Step 1, with first step `λ`. A `ChainStepData` at a step is a presentation of the
step with an injective map `ε` from its generators onto the triples `(T, k, Y)` adjoined there,
such that the filler of each generator, carried to `L`, presents its image under `ε`;
`presents_of_steps` proves Steps 2 and 3 for such data, and `chainStepData_all` supplies the data
at every step of `chainPrep` (Step 4). Fillers are compared as packaged cells (`rem:packaged-cells`).

## Background

The predicate `Presents` is `def:outputs-present`. A generator `r` of `R : RelCellular F` has arity
`R.genArity r` and filler `R.genSystem.fill r`, and `R.genCell r` packages that filler. The
comparison `ζ_{s,c'}` is `sumCompare hs c'`, `F.mapCocone_isColimit hs` is `F_* s`, `chosenCocone L T` is the
chosen cocone, written `c̄`, and `Presheaf.cellOfRestrict` reads cells of `σ^* D^T_L` in `D^T_L`.
The chain of length ℕ has the base `none`, written `⊥`, and the stages `some n`; `IsSucc s t` says
that `t` is the successor of `s`, and `c.toT` reads a chain indexed by ℕ at length ℕ.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- **The outputs along a chain** (`def:chain-output`): `χ_X = ζ^{d_0}_T(φ_X)` for a generator `X`
of `E₀`, and `χ_{(n,g)} = ζ^{d_{n+1}}_T(ψ^n_g)` for `g ∈ G^n_{T,k}`, both read in `D^T_L`. -/
noncomputable def chainOutput (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext)
    (G : Nat → Table → Nat → Type)
    (out : (n : Nat) → {T : Table} → {k : Nat} → G n T k →
      (tableRep (c.obj (n + 1)) T).val.Cell (k + 1))
    {L : GlobularExtension} (d : c.CoconeAt L) :
    {T : Table} → {k : Nat} → Sum (E₀.Gen T k) (Σ n : Nat, G n T k) →
      (tableRep L T).val.Cell (k + 1)
  | T, _, Sum.inl X =>
    Presheaf.cellOfRestrict (d.leg 0) (tableRep L T).val
      ((repCompare (d.leg 0) T).app _ (E₀.output X))
  | T, _, Sum.inr ⟨n, g⟩ =>
    Presheaf.cellOfRestrict (d.leg (n + 1)) (tableRep L T).val
      ((repCompare (d.leg (n + 1)) T).app _ (out n g))

/-- The comparisons `ζ_{σ_*(τ_* s),c̄}` and `ζ_{(στ)_* s,c̄}` agree (`lem:image-cell-composite`). -/
theorem sumCompare_mapCocone_comp {C L : GlobularExtension} (σ : GlobularFunctor C L)
    (τ : GlobularFunctor Θ C) {T : Table} {s : Cocone (Functor.comp Θ.incl T.functor)}
    (hs : IsColimit s) {m : Nat} (y : L.Cell m (σ.obj (τ.obj s.pt))) :
    (sumCompare (σ.mapCocone_isColimit (τ.mapCocone_isColimit hs)) (chosenCocone L T)).app _ y
      = (sumCompare ((GlobularFunctor.comp σ τ).mapCocone_isColimit hs)
          (chosenCocone L T)).app _ y := by
  have hdesc : ((GlobularFunctor.comp σ τ).mapCocone_isColimit hs).desc (chosenCocone L T)
      = (σ.mapCocone_isColimit (τ.mapCocone_isColimit hs)).desc (chosenCocone L T) := by
    refine IsColimit.desc_unique (σ.mapCocone_isColimit (τ.mapCocone_isColimit hs))
      (chosenCocone L T) _ (fun X => Eq.trans (congrArg (L.cat.comp _)
        (GlobularFunctor.comp_cell σ τ (s.leg X)).symm) (IsColimit.desc_leg _ _ X))
  refine Eq.trans (sumCompare_app (σ.mapCocone_isColimit (τ.mapCocone_isColimit hs))
    (chosenCocone L T) y) ?_
  refine Eq.trans ?_ (sumCompare_app ((GlobularFunctor.comp σ τ).mapCocone_isColimit hs)
    (chosenCocone L T) y).symm
  exact congrArg (fun t => L.cat.comp t y) hdesc.symm

/-- The packaged cell `z` presents the triple `(T, k, X)` over `F`: it is that of a cell `y` at
`F(a)`, `(U, s)` a globular sum structure on `a`, with `(U, k, ζ_{F_* s,c̄}(y)) = (T, k, ψ_X)`. -/
def CellPresents {L : GlobularExtension} (F : GlobularFunctor Θ L) {Gx : Table → Nat → Type}
    (out : {T : Table} → {k : Nat} → Gx T k → (tableRep L T).val.Cell (k + 1)) (z : CellT L)
    (x : Σ T : Table, Σ k : Nat, Gx T k) : Prop :=
  ∃ (a : Θ.cat.Obj) (s : GlobularSumOn Θ a) (k : Nat) (y : L.Cell (k + 1) (F.obj a)),
    L.cellT y = z ∧ (⟨s.table, k, (sumCompare (F.mapCocone_isColimit s.isColimit)
      (chosenCocone L s.table)).app _ y⟩ : Σ T : Table, Σ k : Nat, (tableRep L T).val.Cell (k + 1))
        = ⟨x.1, x.2.1, out x.2.2⟩

/-- The filler of `g`, moved along an equation `F(a_g) = Y`, keeps its packaged cell. -/
theorem RelCellular.cellT_comp_fill {C D : GlobularExtension} {F : GlobularFunctor C D}
    (P : RelCellular F) (g : P.tower.Gen) {Y : D.cat.Obj} (e : F.obj (P.genArity g) = Y) :
    D.cellT (D.cat.comp (eqToHom e) (P.genSystem.fill g)) = D.cellT (P.genFiller g).cell :=
  Eq.trans (cellT_eq_of_eqToHom e _ _ rfl).symm
    (cellT_eq_of_eqToHom (P.genArity_spec g) _ _ rfl).symm

/-- Step 3 of the proof of `thm:presents-chain`: for `F` injective on objects, a generator `r` of
`P` whose filler presents `x` meets the condition of `def:outputs-present` over `id_Θ` for `x`. -/
theorem presents_of_cellPresents {L : GlobularExtension} {F : GlobularFunctor Θ L}
    (hF : Function.Injective F.functor.obj) (P : RelCellular F) {Gx : Table → Nat → Type}
    {out : {T : Table} → {k : Nat} → Gx T k → (tableRep L T).val.Cell (k + 1)}
    (r : P.tower.Gen) (x : Σ T : Table, Σ k : Nat, Gx T k) {z : CellT L} (hz : P.genCell r = z)
    (hx : CellPresents F out z x) :
    ∃ (a : Θ.cat.Obj) (h : (GlobularFunctor.id Θ).obj a = P.genArity r) (s : GlobularSumOn Θ a),
      (⟨s.table, P.genSystem.pairDim r,
          (sumCompare ((GlobularFunctor.comp F (GlobularFunctor.id Θ)).mapCocone_isColimit
            s.isColimit) (chosenCocone L s.table)).app _
            (L.cat.comp (eqToHom (congrArg F.obj h).symm) (P.genSystem.fill r))⟩ :
          Σ T : Table, Σ n : Nat, (tableRep L T).val.Cell (n + 1))
        = ⟨x.1, x.2.1, out x.2.2⟩ := by
  refine Exists.elim hx (fun a ha => Exists.elim ha (fun s hs => Exists.elim hs (fun k hk =>
    Exists.elim hk (fun y hy => ?_))))
  have hyf : L.cellT y = L.cellT (L.cat.comp (eqToHom rfl) (P.genSystem.fill r)) :=
    Eq.trans (Eq.trans hy.left hz.symm) (P.cellT_comp_fill r rfl).symm
  have harity : a = P.genArity r := hF (congrArg (fun t : CellT L => t.2.1) hyf)
  refine ⟨a, harity, s, ?_⟩
  have hw : L.cellT (L.cat.comp (eqToHom (congrArg F.obj harity).symm) (P.genSystem.fill r))
      = L.cellT y := Eq.trans (P.cellT_comp_fill r _) (Eq.trans hz hy.left.symm)
  have h1 := Sigma.mk.inj hw
  have hk : P.genSystem.pairDim r = k := Nat.succ.inj h1.left
  subst hk
  have h2 := eq_of_heq (Sigma.mk.inj (eq_of_heq h1.right)).right
  subst h2
  exact hy.right

/-- Step 4 of the proof of `thm:presents-chain` (`lem:representable-comparison-image-cell`): if
`(U, k, ζ_{β_* s,c̄}(φ)) = (T, k', o)`, then `σ(φ)` presents `(T, k', ζ^σ_T(o))` over `σ β`. -/
theorem chain_step_cellPresents {C L : GlobularExtension} {F : GlobularFunctor Θ L}
    (σ : GlobularFunctor C L) (β : GlobularFunctor Θ C) (hF : F = GlobularFunctor.comp σ β)
    {a : Θ.cat.Obj} (s : GlobularSumOn Θ a) {k : Nat} (φ : C.Cell (k + 1) (β.obj a))
    {T : Table} {k' : Nat} (o : (tableRep C T).val.Cell (k' + 1))
    (h : (⟨s.table, k, (sumCompare (β.mapCocone_isColimit s.isColimit)
        (chosenCocone C s.table)).app _ φ⟩ :
      Σ T : Table, Σ k : Nat, (tableRep C T).val.Cell (k + 1)) = ⟨T, k', o⟩) :
    ∃ y : L.Cell (k + 1) (F.obj a), L.cellT y = L.cellT (σ.cell φ) ∧
      (⟨s.table, k, (sumCompare (F.mapCocone_isColimit s.isColimit)
          (chosenCocone L s.table)).app _ y⟩ :
        Σ T : Table, Σ k : Nat, (tableRep L T).val.Cell (k + 1))
        = ⟨T, k', Presheaf.cellOfRestrict σ (tableRep L T).val ((repCompare σ T).app _ o)⟩ := by
  subst hF
  refine ⟨σ.cell φ, rfl, ?_⟩
  have h1 := sumCompare_mapCocone_comp σ β s.isColimit (σ.cell φ)
  have h2 := Eq.trans (congrArg (Presheaf.cellOfRestrict σ (tableRep L s.table).val)
    (repCompare_sumCompare σ (β.mapCocone_isColimit s.isColimit) φ))
    (Presheaf.cellOfRestrict_cellToRestrict σ (tableRep L s.table).val _)
  have h3 := congrArg (fun z : Σ T : Table, Σ k : Nat, (tableRep C T).val.Cell (k + 1) =>
    (⟨z.1, z.2.1, Presheaf.cellOfRestrict σ (tableRep L z.1).val ((repCompare σ z.1).app _ z.2.2)⟩ :
      Σ T : Table, Σ k : Nat, (tableRep L T).val.Cell (k + 1))) h
  refine Eq.trans ?_ h3
  exact congrArg (fun t => (⟨s.table, k, t⟩ : Σ T : Table, Σ k : Nat,
    (tableRep L T).val.Cell (k + 1))) (Eq.trans h1.symm h2.symm)

/-- The objects `C'_0 = Θ` and `C'_{n+1} = C_n` of the chain `C'` of Step 1. -/
def chainPrepObj (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext) : Nat → GlobularExtension
  | 0 => Θ
  | n + 1 => c.obj n

/-- The steps of `C'`: first `λ : Θ → C_0`, then the steps `F_n` of `c`. -/
def chainPrepStep (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext) :
    (n : Nat) → GlobularFunctor (chainPrepObj E₀ c n) (chainPrepObj E₀ c (n + 1))
  | 0 => E₀.base
  | n + 1 => c.step n

/-- The chain `C'` of Step 1 of the proof of `thm:presents-chain` (`def:chain-of-steps`). -/
def chainPrep (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext) : ChainFrom extCat Θ :=
  ChainFrom.ofSteps (C := extCat) (chainPrepObj E₀ c) (chainPrepStep E₀ c)

/-- The legs `d'_0 = d_0 λ` and `d'_{n+1} = d_n` of the cocone `d'` under `C'`. -/
def chainPrepLeg (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext) {L : GlobularExtension}
    (d : c.CoconeAt L) : (n : Nat) → GlobularFunctor (chainPrepObj E₀ c n) L
  | 0 => GlobularFunctor.comp (d.leg 0) E₀.base
  | n + 1 => d.leg n

/-- The cocone `d'` under `C'` (`def:chain-of-steps`). -/
def chainPrepCocone (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext) {L : GlobularExtension}
    (d : c.CoconeAt L) : (chainPrep E₀ c).CoconeAt L :=
  ChainFrom.ofStepsCocone (C := extCat) (chainPrepLeg E₀ c d) (fun n => match n with
    | 0 => rfl
    | n + 1 => d.leg_step n)

/-- If `d` is a colimit cocone, so is `d'` (Step 1 of the proof of `thm:presents-chain`). -/
theorem chainPrepCocone_isColimit (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext)
    {L : GlobularExtension} {d : c.CoconeAt L} (hd : d.IsColimit) :
    (chainPrepCocone E₀ c d).IsColimit := by
  intro V e
  refine Exists.elim (hd V ⟨fun n => e.leg (n + 1), fun n => e.leg_step (n + 1)⟩) (fun m hm =>
    ⟨m, fun n => ?_, fun m' hm' => hm.right m' (fun n => hm' (n + 1))⟩)
  cases n with
  | zero =>
    show GlobularFunctor.comp (GlobularFunctor.comp m (d.leg 0)) E₀.base = e.leg 0
    exact Eq.trans (congrArg (fun t => GlobularFunctor.comp t E₀.base) (hm.left 0)) (e.leg_step 0)
  | succ k => exact hm.left k

/-- No stage of length ℕ is a limit (`lem:nat-pred-succ`, `lem:succ-unique`). -/
theorem nat_stages_not_isLimit (t : Option Nat) (ht : WellOrder.nat.stages.IsLimit t) : False := by
  cases t with
  | none => exact Exists.elim ht.left (fun s hs =>
    WellOrder.nat.stages.not_lt_of_le (WellOrder.nat.stages_none_le s) hs)
  | some n => exact WellOrder.IsLimit.not_isSucc ht (natPred_isSucc n)

/-- If `λ_0 = λ` and `F_n λ_n = λ_{n+1}`, then `d_n λ_n = d_0 λ` for every `n`. -/
theorem chain_leg_base (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext)
    {base : (n : Nat) → GlobularFunctor Θ (c.obj n)} (h0 : base 0 = E₀.base)
    (hstep : ∀ n : Nat, GlobularFunctor.comp (c.step n) (base n) = base (n + 1))
    {L : GlobularExtension} (d : c.CoconeAt L) (n : Nat) :
    GlobularFunctor.comp (d.leg n) (base n) = GlobularFunctor.comp (d.leg 0) E₀.base := by
  induction n with
  | zero => exact congrArg (GlobularFunctor.comp (d.leg 0)) h0
  | succ n ih =>
    exact Eq.trans (congrArg (GlobularFunctor.comp (d.leg (n + 1))) (hstep n).symm)
      (Eq.trans (congrArg (fun t => GlobularFunctor.comp t (base n)) (d.leg_step n)) ih)

/-- The step of `C'` adjoining `Y`: `0` for a generator of `E₀`, `n + 1` for `(n, g)`. -/
def chainGenIdx {E₀ : PresentedExt Θ} {G : Nat → Table → Nat → Type} :
    (Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k)) → Nat
  | ⟨_, _, Sum.inl _⟩ => 0
  | ⟨_, _, Sum.inr ⟨n, _⟩⟩ => n + 1

/-- The stage of length ℕ at which `Y` is adjoined, the end of the step `chainGenIdx Y`. -/
def chainGenStage {E₀ : PresentedExt Θ} {G : Nat → Table → Nat → Type}
    (x : Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k)) : Option Nat :=
  some (chainGenIdx x)

/-- Maps `A_{T,k} → B_{T,k}`, each injective, are injective on the triples `(T, k, X)`. -/
theorem sigma_map_injective {A B : Table → Nat → Type} (f : {T : Table} → {k : Nat} → A T k → B T k)
    (hf : ∀ {T : Table} {k : Nat}, Function.Injective (@f T k)) :
    ∀ {x y : Σ T : Table, Σ k : Nat, A T k},
      (⟨x.1, x.2.1, f x.2.2⟩ : Σ T : Table, Σ k : Nat, B T k) = ⟨y.1, y.2.1, f y.2.2⟩ → x = y := by
  intro ⟨T, k, X⟩ ⟨T', k', Y⟩ h
  have h1 := Sigma.mk.inj h
  have hT : T = T' := h1.left
  subst hT
  have h3 := Sigma.mk.inj (eq_of_heq h1.right)
  have hk : k = k' := h3.left
  subst hk
  exact congrArg (fun z => (⟨T, k, z⟩ : Σ T : Table, Σ k : Nat, A T k)) (hf (eq_of_heq h3.right))

/-- The matching at a step `(s, t)`: `ε` maps the generators of `R` injectively onto the triples of
stage `t`, and each filler, carried to `L`, presents its image under `ε`. -/
def ChainStepData {L : GlobularExtension} (c' : TChainFrom extCat WellOrder.nat Θ)
    (d' : c'.CoconeAt L) (F : GlobularFunctor Θ L) {Gx : Table → Nat → Type}
    (out : {T : Table} → {k : Nat} → Gx T k → (tableRep L T).val.Cell (k + 1))
    (tag : (Σ T : Table, Σ k : Nat, Gx T k) → Option Nat) {s t : Option Nat}
    (h : WellOrder.nat.stages.IsSucc s t) (R : RelCellular (c'.map (WellOrder.nat.stages.le_of_lt
      h.left))) (ε : R.tower.Gen → Σ T : Table, Σ k : Nat, Gx T k) : Prop :=
  Function.Injective ε ∧ (∀ x, tag x = t → ∃ b, ε b = x) ∧ ∀ b, tag (ε b) = t ∧
    CellPresents F out (L.cellT (Filler.map (d'.leg t) (R.genFiller b)).cell) (ε b)

/-- Steps 2 and 3 of the proof of `thm:presents-chain` (`cor:transfinite-composite`): given a
colimit cocone `d'` under a chain of length ℕ from `Θ`, successor tags and `ChainStepData` at every
step, the cells present `d'_⊥` over `id_Θ`. -/
theorem presents_of_steps {L : GlobularExtension} (c' : TChainFrom extCat WellOrder.nat Θ)
    (d' : c'.CoconeAt L) (hd' : d'.IsColimit) {F : GlobularFunctor Θ L} (hF : d'.leg none = F)
    {Gx : Table → Nat → Type}
    {out : {T : Table} → {k : Nat} → Gx T k → (tableRep L T).val.Cell (k + 1)}
    (tag : (Σ T : Table, Σ k : Nat, Gx T k) → Option Nat)
    (hpred : ∀ x, ∃ s : Option Nat, WellOrder.nat.stages.IsSucc s (tag x))
    (R : {s t : Option Nat} → (h : WellOrder.nat.stages.IsSucc s t) →
      RelCellular (c'.map (WellOrder.nat.stages.le_of_lt h.left)))
    (ε : {s t : Option Nat} → (h : WellOrder.nat.stages.IsSucc s t) → (R h).tower.Gen →
      Σ T : Table, Σ k : Nat, Gx T k)
    (hε : ∀ {s t : Option Nat} (h : WellOrder.nat.stages.IsSucc s t),
      ChainStepData c' d' F out tag h (R h) (ε h)) :
    Presents (GlobularFunctor.id Θ) F Gx out := by
  subst hF
  refine Exists.elim (exists_relCellular_transfinite_composite c'
    (fun t ht => False.elim (nat_stages_not_isLimit t ht)) R d' hd')
    (fun P hP => Exists.elim hP (fun ecomp he => ?_))
  have hinjε : Function.Injective (fun p : (Σ' (s t : Option Nat)
      (h : WellOrder.nat.stages.IsSucc s t), (R h).tower.Gen) => ε p.2.2.1 p.2.2.2) := by
    intro ⟨s, t, h, b⟩ ⟨s', t', h', b'⟩ hpq
    have hb : ε h b = ε h' b' := hpq
    have ht : t = t' :=
      Eq.trans ((hε h).2.2 b).1.symm (Eq.trans (congrArg tag hb) ((hε h').2.2 b').1)
    subst ht
    have hs : s = s' := WellOrder.IsSucc.eq h h'
    subst hs
    have hbb : b = b' := (hε h).1 hb
    subst hbb
    rfl
  have hinj := (obj_bijective_of_isRelativeCellular ⟨P⟩).left
  refine ⟨P, _, Function.Injective.comp hinjε he.1, Function.Surjective.comp (fun x =>
    Exists.elim (hpred x) (fun s hs => Exists.elim ((hε hs).2.1 x rfl) (fun b hb =>
      ⟨⟨s, tag x, hs, b⟩, hb⟩))) he.2.1, fun r => ?_⟩
  exact presents_of_cellPresents hinj P r _ (he.2.2 r) ((hε (ecomp r).2.2.1).2.2 (ecomp r).2.2.2).2

section Steps

variable (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext) (G : Nat → Table → Nat → Type)
  (out : (n : Nat) → {T : Table} → {k : Nat} → G n T k →
    (tableRep (c.obj (n + 1)) T).val.Cell (k + 1)) {L : GlobularExtension} (d : c.CoconeAt L)

/-- The matching `ChainStepData` at a step of `C'` from cells presenting it over `β`, and an
injection of their generators onto those of `G^∞` adjoined there that carries them to the `χ_Y`. -/
theorem chainStepData_of {s t : Option Nat} (h : WellOrder.nat.stages.IsSucc s t)
    (β : GlobularFunctor Θ ((chainPrep E₀ c).toT.obj s)) {G' : Table → Nat → Type}
    {out' : {T : Table} → {k : Nat} → G' T k →
      (tableRep ((chainPrep E₀ c).toT.obj t) T).val.Cell (k + 1)}
    {Fm : GlobularFunctor ((chainPrep E₀ c).toT.obj s) ((chainPrep E₀ c).toT.obj t)}
    (hmap : Fm = (chainPrep E₀ c).toT.map (WellOrder.nat.stages.le_of_lt h.left))
    (hP : Presents β Fm G' out')
    (f : {T : Table} → {k : Nat} → G' T k → Sum (E₀.Gen T k) (Σ n : Nat, G n T k))
    (hf : ∀ {T : Table} {k : Nat}, Function.Injective (@f T k))
    (hstage : ∀ {T : Table} {k : Nat} (g : G' T k), chainGenStage ⟨T, k, f g⟩ = t)
    (hcover : ∀ x, chainGenStage x = t → ∃ y : Σ T : Table, Σ k : Nat, G' T k,
      (⟨y.1, y.2.1, f y.2.2⟩ : Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k)) = x)
    (hF : GlobularFunctor.comp (d.leg 0) E₀.base = GlobularFunctor.comp
      ((chainPrepCocone E₀ c d).toT.leg t)
        (GlobularFunctor.comp ((chainPrep E₀ c).toT.map (WellOrder.nat.stages.le_of_lt h.left)) β))
    (hout : ∀ {T : Table} {k : Nat} (g : G' T k), chainOutput E₀ c G out d (f g)
      = Presheaf.cellOfRestrict ((chainPrepCocone E₀ c d).toT.leg t) (tableRep L T).val
          ((repCompare ((chainPrepCocone E₀ c d).toT.leg t) T).app _ (out' g))) :
    ∃ (R : RelCellular ((chainPrep E₀ c).toT.map (WellOrder.nat.stages.le_of_lt h.left)))
      (ε : R.tower.Gen → Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k)),
      ChainStepData (chainPrep E₀ c).toT (chainPrepCocone E₀ c d).toT (GlobularFunctor.comp
        (d.leg 0) E₀.base) (chainOutput E₀ c G out d) chainGenStage h R ε := by
  subst hmap
  refine Exists.elim hP (fun R hR => Exists.elim hR (fun e he => ?_))
  refine ⟨R, fun b => ⟨(e b).1, (e b).2.1, f (e b).2.2⟩, fun b b' hb => he.1 (sigma_map_injective
    f @hf hb), fun x hx => ?_, fun b => ⟨hstage (e b).2.2, ?_⟩⟩
  · refine Exists.elim (hcover x hx) (fun y hy => Exists.elim (he.2.1 y) (fun b hb => ⟨b, ?_⟩))
    exact Eq.trans (congrArg (fun z : Σ T : Table, Σ k : Nat, G' T k => (⟨z.1, z.2.1, f z.2.2⟩ :
      Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k))) hb) hy
  · refine Exists.elim (he.2.2 b) (fun a ha => Exists.elim ha (fun hA hs => Exists.elim hs
      (fun s hs' => ?_)))
    refine Exists.elim (chain_step_cellPresents _ _ hF s _ _ hs') (fun y hy => ⟨a, s, _, y, ?_, ?_⟩)
    · exact Eq.trans hy.left (GlobularFunctor.cellT_congr _ (R.cellT_comp_fill b _))
    · exact Eq.trans hy.right (congrArg (fun w => (⟨(e b).1, (e b).2.1, w⟩ : Σ T : Table,
        Σ k : Nat, (tableRep L T).val.Cell (k + 1))) (hout (e b).2.2).symm)

/-- Every step of `C'` has `ChainStepData`: `⊥ → 0` is `λ`, presented by the outputs of `E₀`, and
`m → m + 1` is `F_m`, presented by `ψ^m` (`lem:omega-chain-transfinite`). -/
theorem chainStepData_all {base : (n : Nat) → GlobularFunctor Θ (c.obj n)}
    (h0 : base 0 = E₀.base)
    (hstep : ∀ n : Nat, GlobularFunctor.comp (c.step n) (base n) = base (n + 1))
    (hG : ∀ n : Nat, Presents (base n) (c.step n) (G n) (out n)) {s t : Option Nat}
    (h : WellOrder.nat.stages.IsSucc s t) :
    ∃ (R : RelCellular ((chainPrep E₀ c).toT.map (WellOrder.nat.stages.le_of_lt h.left)))
      (ε : R.tower.Gen → Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k)),
      ChainStepData (chainPrep E₀ c).toT (chainPrepCocone E₀ c d).toT (GlobularFunctor.comp
        (d.leg 0) E₀.base) (chainOutput E₀ c G out d) chainGenStage h R ε := by
  cases t with
  | none =>
    exact False.elim (WellOrder.nat.stages.not_lt_of_le (WellOrder.nat.stages_none_le s) h.left)
  | some n =>
    have hs : s = natPred n := WellOrder.IsSucc.eq h (natPred_isSucc n)
    subst hs
    cases n with
    | zero =>
      refine chainStepData_of E₀ c G out d h (GlobularFunctor.id Θ)
        (chainPrep E₀ c).step_eq_toT_none E₀.presents Sum.inl (fun hx => Sum.inl.inj hx)
        (fun _ => rfl) (fun ⟨T, k, z⟩ hx => ?_) (congrArg (fun m => GlobularFunctor.comp (d.leg 0)
          (GlobularFunctor.comp m (GlobularFunctor.id Θ))) (chainPrep E₀ c).step_eq_toT_none)
        (fun _ => rfl)
      cases z with
      | inl X => exact ⟨⟨T, k, X⟩, rfl⟩
      | inr g => exact False.elim (Nat.succ_ne_zero g.1 (Option.some.inj hx))
    | succ n =>
      have hmap : c.step n = (chainPrep E₀ c).toT.map (WellOrder.nat.stages.le_of_lt h.left) :=
        (chainPrep E₀ c).step_eq_toT_some n
      refine chainStepData_of E₀ c G out d h (base n) hmap (hG n)
        (fun g => Sum.inr ⟨n, g⟩) (fun hx => eq_of_heq (Sigma.mk.inj (Sum.inr.inj hx)).right)
        (fun _ => rfl) (fun ⟨T, k, z⟩ hx => ?_)
        (Eq.trans (chain_leg_base E₀ c h0 hstep d (n + 1)).symm
          (Eq.trans (congrArg (GlobularFunctor.comp (d.leg (n + 1))) (hstep n).symm)
            (congrArg (fun m => GlobularFunctor.comp (d.leg (n + 1))
              (GlobularFunctor.comp m (base n))) hmap))) (fun _ => rfl)
      cases z with
      | inl X => exact False.elim (Nat.succ_ne_zero n (Option.some.inj hx).symm)
      | inr g =>
        cases g with
        | mk m g =>
          have hm : m = n := Nat.succ.inj (Option.some.inj hx)
          subst hm
          exact ⟨⟨T, k, g⟩, rfl⟩

end Steps

/-- Chains of presented morphisms (`thm:presents-chain`). Let `E₀` be presented over `Θ` with base
`λ`, generators `Gen_{T,k}` and outputs `φ_X`; `c` a chain in `Ext` from `E₀` with objects `C_n` and
steps `F_n`; `λ_n : Θ → C_n` with `λ_0 = λ` and `F_n λ_n = λ_{n+1}`; for every `n`, sets `G^n_{T,k}`
and `(k+1)`-cells `ψ^n_g` of `D^T_{C_{n+1}}` presenting `F_n` over `λ_n`; and `d` a colimit cocone
under `c` with vertex `L` and legs `d_n`. Then the cells `χ_Y` of `chainOutput`, `Y` in
`G^∞_{T,k} = Gen_{T,k} ⊔ {(n, g) | g ∈ G^n_{T,k}}`, present `d_0 λ` over `id_Θ`. -/
theorem presents_chain (E₀ : PresentedExt Θ) (c : ChainFrom extCat E₀.ext)
    (base : (n : Nat) → GlobularFunctor Θ (c.obj n)) (h0 : base 0 = E₀.base)
    (hstep : ∀ n : Nat, GlobularFunctor.comp (c.step n) (base n) = base (n + 1))
    (G : Nat → Table → Nat → Type)
    (out : (n : Nat) → {T : Table} → {k : Nat} → G n T k →
      (tableRep (c.obj (n + 1)) T).val.Cell (k + 1))
    (hG : ∀ n : Nat, Presents (base n) (c.step n) (G n) (out n))
    {L : GlobularExtension} (d : c.CoconeAt L) (hd : d.IsColimit) :
    Presents (GlobularFunctor.id Θ) (GlobularFunctor.comp (d.leg 0) E₀.base)
      (fun T k => Sum (E₀.Gen T k) (Σ n : Nat, G n T k)) (chainOutput E₀ c G out d) := by
  -- Step 1: `d'` is a colimit, also at length ℕ (`lem:omega-chain-transfinite`).
  have hd' : (chainPrepCocone E₀ c d).toT.IsColimit :=
    ChainFrom.CoconeAt.toT_isColimit (chainPrepCocone_isColimit E₀ c hd)
  have hpred : ∀ x : Σ T : Table, Σ k : Nat, Sum (E₀.Gen T k) (Σ n : Nat, G n T k),
      ∃ s : Option Nat, WellOrder.nat.stages.IsSucc s (chainGenStage x) :=
    fun x => ⟨natPred (chainGenIdx x), natPred_isSucc (chainGenIdx x)⟩
  -- Step 2: the presentations of the steps, chosen, and composed (`presents_of_steps`).
  have hEx := fun {s t : Option Nat} (h : WellOrder.nat.stages.IsSucc s t) =>
    chainStepData_all E₀ c G out d h0 hstep hG h
  exact presents_of_steps (chainPrep E₀ c).toT (chainPrepCocone E₀ c d).toT hd' rfl chainGenStage
    hpred (fun h => Classical.choose (hEx h))
    (fun h => Classical.choose (Classical.choose_spec (hEx h)))
    (fun h => Classical.choose_spec (Classical.choose_spec (hEx h)))

end HomotopyHypothesis.Globular
