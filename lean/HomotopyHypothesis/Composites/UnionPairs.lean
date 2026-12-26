import HomotopyHypothesis.Composites.UnionStage
import HomotopyHypothesis.Globular.CellTriple

/-!
# Finite stages of a presentation: morphisms between any objects, and parallel pairs

This file formalizes lem:union-stage-eq (for morphisms between any objects of a stage) and
lem:union-stage-pair of the section "Finite stages of a presentation" (`sec:union-stages`,
chapter/composites/union.tex) of the blueprint chapter "Composites of relative cellular
morphisms".

Let `F : A → B` be a morphism of globular extensions with a presentation `P`: stages `A_ℓ`, steps
`F_ℓ`, legs `λ_ℓ : A_ℓ → B` with `λ_0 = F`, composites `F_{<ℓ} : A → A_ℓ` of the first `ℓ` steps
and `F_{ℓ,N} : A_ℓ → A_N` of the steps from `ℓ` to `N`. This file completes the facts about finite
stages begun in Composites/UnionStage.lean:
* two morphisms `f, f' : x → y` between any objects of a stage `A_ℓ` with `λ_ℓ(f) = λ_ℓ(f')` have
  `F_{ℓ,N}(f) = F_{ℓ,N}(f')` for some `N ≥ ℓ` (`RelCellular.stage_hom_eq_eventually'`,
  lem:union-stage-eq): every object of `A_ℓ` is `F_{<ℓ}(a)` for an object `a` of `A`
  (lem:tower-composite-bijective), which reduces it to `RelCellular.stage_hom_eq_eventually`;
* for every natural number `k`, every parallel pair `q` of `B` is the image `λ_ℓ(q')` of a parallel
  pair `q'` of some stage `A_ℓ` with `ℓ ≥ k` (`RelCellular.exists_stage_pair`,
  lem:union-stage-pair).

The proof of the second runs as follows. The object of `q` is `F(b)` for an object `b` of `A`,
since `F` is surjective on objects (thm:rel-cellular-bijective). Two morphisms `F(a) → F(b)` of `B`
come from a common stage at or above `k` (`RelCellular.exists_stage_hom₂`, the glued model of the
lax system of representables at `b` as in Composites/UnionStage.lean); an `n`-cell at `F(b)` is a
morphism `ι(D_n) → F(b)`, and `ι(D_n) = F(ι(D_n))`, so the two cells of `q` come from two `n`-cells
of a common stage `A_ℓ` at `F_{<ℓ}(b)` (`RelCellular.exists_stage_cell₂`). In dimension `0` any two
cells are parallel. In dimension `m + 1` the faces of the two lifted cells have equal images under
`λ_ℓ`, because the cells of `q` are parallel; so they become equal under `F_{ℓ,N₁}` and `F_{ℓ,N₂}`
(lem:union-stage-eq), hence under `F_{ℓ,N}` for `N = max(N₁, N₂)` (`chainH_map_eq_of_le`), and the
images of the lifted cells at stage `N` are parallel, with image pair `q` under `λ_N`.

## Background

Recall from Globular/Cell.lean that a parallel pair (`ParallelPair`, def:parallel-pair) is a
record `⟨n, y, s, t, hp⟩` of a dimension `n`, an object `y`, two `n`-cells `s` and `t` at `y` and a
proof `hp` that they are parallel (`Parallel E n s t`: always in dimension `0`, and in dimension
`m + 1` when `s` and `t` have the same source and the same target, their faces `E.restrict c e` at
`e = σ, τ`, def:cell-face); that `G.cell c` is the image cell of a cell `c` under a morphism `G`,
`G(c)` after the transport of `G(ι(D_n)) = ι(D_n)` (def:image-cell); and that
`ParallelPair.map G p` is the image pair (def:image-pair). Recall from Globular/CellTriple.lean the
transport lemmas `GlobularFunctor.cell_of_comp` (the image under `G` of a cell `f ∘ t` built from
a morphism `f : H(ι(D_n)) → H(b)`), `GlobularFunctor.cell_eq_of_eq` (images of a cell under equal
morphisms) and `ParallelPair.ext_eqToHom` (equality of parallel pairs across a transport), all
under rem:packaged-cells. The presentations, the composites `chainUpTo` and `chainH`, and the
transports `conj` and `eqToHom` are recalled in Composites/UnionStage.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

section Pair

variable {A B : GlobularExtension} {F : GlobularFunctor A B} (P : RelCellular F)

/-- Two morphisms of the target come from a common stage at or above a given one:
lem:union-stage-hom for two morphisms at once, above a threshold. Let `F : A → B` be a morphism of
globular extensions with a presentation `P` (stages `A_ℓ`, legs `λ_ℓ`, composites `F_{<ℓ} : A → A_ℓ`
of the first `ℓ` steps), `k` a natural number, `a` and `b` objects of `A`, and
`u₁, u₂ : F(a) → F(b)` morphisms of `B`. There are a natural number `ℓ ≥ k` and morphisms
`f₁, f₂ : F_{<ℓ}(a) → F_{<ℓ}(b)` of `A_ℓ` with `λ_ℓ(f₁) = u₁` and `λ_ℓ(f₂) = u₂`, read through the
equations `λ_ℓ(F_{<ℓ}(a)) = F(a)` and `λ_ℓ(F_{<ℓ}(b)) = F(b)`. The proof is that of
lem:union-stage-hom, from the glued model of the representables at `b` (lem:yoneda-glue), with both
elements carried to the stage `max(m₁, m₂, k)`. It has no blueprint node of its own; it is used in
the proof of lem:union-stage-pair. -/
theorem RelCellular.exists_stage_hom₂ (k : Nat) (a b : A.cat.Obj)
    (u₁ u₂ : B.cat.Hom (F.obj a) (F.obj b)) :
    ∃ (ℓ : Nat), k ≤ ℓ ∧
      ∃ (f₁ f₂ : (P.tower.chain.obj ℓ).cat.Hom ((chainUpTo P.tower.chain ℓ).obj a)
        ((chainUpTo P.tower.chain ℓ).obj b)),
      conj (P.leg_upTo_obj ℓ a) (P.leg_upTo_obj ℓ b) ((P.cocone.leg ℓ).functor.map f₁) = u₁ ∧
      conj (P.leg_upTo_obj ℓ a) (P.leg_upTo_obj ℓ b) ((P.cocone.leg ℓ).functor.map f₂) = u₂ := by
  obtain ⟨X, v, t, hX, hval⟩ := exists_glue_yoneda P b
  let x₀ : X.val.obj (F.obj b) := ((yonedaLax P b).restrictLeg P v 0).app b (A.cat.id b)
  have ht₀ : t.app (F.obj b) x₀ = B.cat.id (F.obj b) :=
    Eq.trans (hval 0 b (A.cat.id b)) (Eq.trans
      (congrArg (conj (P.leg_upTo_obj 0 b) (P.leg_upTo_obj 0 b))
        ((P.cocone.leg 0).functor.map_id b))
      (conj_id (P.leg_upTo_obj 0 b)))
  have htu : ∀ u : B.cat.Hom (F.obj a) (F.obj b), t.app (F.obj a) (X.val.restrict u x₀) = u :=
    fun u => Eq.trans (t.naturality u x₀)
      (Eq.trans (congrArg (fun z => B.cat.comp z u) ht₀) (B.cat.id_comp u))
  obtain ⟨m₁, x₁, hx₁⟩ := hX.exists_leg_elt a (X.val.restrict u₁ x₀)
  obtain ⟨m₂, x₂, hx₂⟩ := hX.exists_leg_elt a (X.val.restrict u₂ x₀)
  let N := Nat.max (Nat.max m₁ m₂) k
  have h₁ : m₁ ≤ N := Nat.le_trans (Nat.le_max_left m₁ m₂) (Nat.le_max_left _ k)
  have h₂ : m₂ ≤ N := Nat.le_trans (Nat.le_max_right m₁ m₂) (Nat.le_max_left _ k)
  -- An element of the stage `m ≤ N` of the restricted chain and its image at the stage `N` have
  -- the same image under the legs of the colimit cocone.
  have hpush : ∀ {m : Nat} (hm : m ≤ N) (x : ((yonedaLax P b).restrictObj m).val.obj a),
      ((yonedaLax P b).restrictLeg P v N).app a
          ((chainUp (C := modelCat A) (yonedaLax P b).restrictObj
            (yonedaLax P b).restrictStep hm).app a x)
        = ((yonedaLax P b).restrictLeg P v m).app a x := fun hm x =>
    PresheafHom.congr_app (leg_comp_chainUp (C := modelCat A) hX.leg_step hm) a x
  refine ⟨N, Nat.le_max_right _ k,
    (chainUp (C := modelCat A) (yonedaLax P b).restrictObj
      (yonedaLax P b).restrictStep h₁).app a x₁,
    (chainUp (C := modelCat A) (yonedaLax P b).restrictObj
      (yonedaLax P b).restrictStep h₂).app a x₂,
    ?_, ?_⟩
  · exact Eq.trans (hval N a _).symm (Eq.trans (congrArg (t.app (F.obj a))
      (Eq.trans (hpush h₁ x₁) hx₁)) (htu u₁))
  · exact Eq.trans (hval N a _).symm (Eq.trans (congrArg (t.app (F.obj a))
      (Eq.trans (hpush h₂ x₂) hx₂)) (htu u₂))

end Pair

section Pair

variable {A B : GlobularExtension} {F : GlobularFunctor A B} (P : RelCellular F)

/-- Morphisms with the same image agree at a later stage (blueprint lem:union-stage-eq). Let
`F : A → B` be a morphism of globular extensions with a presentation `P` (stages `A_ℓ`, legs `λ_ℓ`,
composites `F_{ℓ,N} : A_ℓ → A_N` of the steps from `ℓ` to `N`), `ℓ` a natural number, `x` and `y`
objects of `A_ℓ`, and `f, f' : x → y` morphisms of `A_ℓ` with `λ_ℓ(f) = λ_ℓ(f')`. Then
`F_{ℓ,N}(f) = F_{ℓ,N}(f')` for some natural number `N ≥ ℓ`. Every object of `A_ℓ` is `F_{<ℓ}(a)` for
an object `a` of `A` (lem:tower-composite-bijective), which reduces the statement to
`RelCellular.stage_hom_eq_eventually`. -/
theorem RelCellular.stage_hom_eq_eventually' {ℓ : Nat} {x y : (P.tower.chain.obj ℓ).cat.Obj}
    (f f' : (P.tower.chain.obj ℓ).cat.Hom x y)
    (h : (P.cocone.leg ℓ).functor.map f = (P.cocone.leg ℓ).functor.map f') :
    ∃ (N : Nat) (hN : ℓ ≤ N), (chainH P.tower.chain hN).functor.map f
      = (chainH P.tower.chain hN).functor.map f' := by
  obtain ⟨a, rfl⟩ := (P.tower.upTo_bijective ℓ).right x
  obtain ⟨b, rfl⟩ := (P.tower.upTo_bijective ℓ).right y
  exact P.stage_hom_eq_eventually b a f f' h

/-- Morphisms with equal images under a composite of steps have equal images under every longer
composite. For a
chain `c` of globular extensions from `C`, with composites `F_{ℓ,N} : C_ℓ → C_N` of the steps from
`ℓ` to `N`, natural numbers `ℓ ≤ N ≤ M`, and morphisms `f, f' : x → y` of `C_ℓ` with
`F_{ℓ,N}(f) = F_{ℓ,N}(f')`, also `F_{ℓ,M}(f) = F_{ℓ,M}(f')`, since `F_{ℓ,M} = F_{N,M} ∘ F_{ℓ,N}`.
It has no blueprint node of its own; it is used in the proof of lem:union-stage-pair. -/
theorem chainH_map_eq_of_le {C : GlobularExtension} (c : ChainFrom extCat C) {ℓ N M : Nat}
    (hN : ℓ ≤ N) (hM : N ≤ M) {x y : (c.obj ℓ).cat.Obj} {f f' : (c.obj ℓ).cat.Hom x y}
    (h : (chainH c hN).functor.map f = (chainH c hN).functor.map f') :
    (chainH c (Nat.le_trans hN hM)).functor.map f
      = (chainH c (Nat.le_trans hN hM)).functor.map f' := by
  have htr : GlobularFunctor.comp (chainH c hM) (chainH c hN) = chainH c (Nat.le_trans hN hM) :=
    chainUp_trans (C := extCat) c.obj c.step hN hM
  rw [← htr]
  exact congrArg (chainH c hM).functor.map h

/-- Two cells of the target come from a common stage at or above a given one: lem:union-stage-hom
for two cells at once, above a threshold. Let
`F : A → B` be a morphism of globular extensions with a presentation `P` (stages `A_ℓ`, legs
`λ_ℓ`, composites `F_{<ℓ} : A → A_ℓ` of the first `ℓ` steps), `k` and `n` natural numbers, `b` an
object of `A`, and `c₁, c₂` two `n`-cells of `B` at `F(b)`. There are a natural number `ℓ ≥ k` and
two `n`-cells `c₁', c₂'` of `A_ℓ` at `F_{<ℓ}(b)` whose image cells `λ_ℓ(c₁')`, `λ_ℓ(c₂')`, followed
by the transport morphism of `λ_ℓ(F_{<ℓ}(b)) = F(b)`, are `c₁` and `c₂`. An `n`-cell at `F(b)` is
a morphism `ι(D_n) → F(b)`, and `ι(D_n) = F(ι(D_n))`, so this is `RelCellular.exists_stage_hom₂`
at `a = ι(D_n)`. It has no blueprint node of its own; it is used in the proof of
lem:union-stage-pair. -/
theorem RelCellular.exists_stage_cell₂ (k : Nat) {n : Nat} (b : A.cat.Obj)
    (c₁ c₂ : B.Cell n (F.obj b)) :
    ∃ (ℓ : Nat), k ≤ ℓ ∧
      ∃ (c₁' c₂' : (P.tower.chain.obj ℓ).Cell n ((chainUpTo P.tower.chain ℓ).obj b)),
      B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).cell c₁') = c₁ ∧
      B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).cell c₂') = c₂ := by
  obtain ⟨ℓ, hk, f₁, f₂, hf₁, hf₂⟩ := P.exists_stage_hom₂ k (A.incl.obj n) b
    (B.cat.comp c₁ (eqToHom (F.obj_incl n))) (B.cat.comp c₂ (eqToHom (F.obj_incl n)))
  have key : ∀ (c : B.Cell n (F.obj b))
      (f : (P.tower.chain.obj ℓ).cat.Hom ((chainUpTo P.tower.chain ℓ).obj (A.incl.obj n))
        ((chainUpTo P.tower.chain ℓ).obj b)),
      conj (P.leg_upTo_obj ℓ (A.incl.obj n)) (P.leg_upTo_obj ℓ b) ((P.cocone.leg ℓ).functor.map f)
          = B.cat.comp c (eqToHom (F.obj_incl n)) →
        B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).cell
          ((P.tower.chain.obj ℓ).cat.comp f
            (eqToHom ((chainUpTo P.tower.chain ℓ).obj_incl n).symm)))
          = c := by
    intro c f hf
    refine Eq.trans (congrArg (fun z => B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) z)
      (GlobularFunctor.cell_of_comp (P.cocone.leg ℓ) (chainUpTo P.tower.chain ℓ) f)) ?_
    have hsplit : B.cat.comp (eqToHom (P.leg_upTo_obj ℓ (A.incl.obj n)).symm)
        (eqToHom (F.obj_incl n).symm)
        = eqToHom (C := B.cat)
          ((GlobularFunctor.comp (P.cocone.leg ℓ) (chainUpTo P.tower.chain ℓ)).obj_incl n).symm :=
      eqToHom_trans _ _
    refine Eq.trans (congrArg (fun z => B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b))
      (B.cat.comp ((P.cocone.leg ℓ).functor.map f) z)) hsplit.symm) ?_
    refine Eq.trans (congrArg (fun z => B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) z)
      (B.cat.assoc _ _ _).symm) ?_
    refine Eq.trans (B.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun z => B.cat.comp z (eqToHom (F.obj_incl n).symm)) hf) ?_
    refine Eq.trans (B.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun z => B.cat.comp c z) (eqToHom_comp_symm (F.obj_incl n))) ?_
    exact B.cat.comp_id c
  exact ⟨ℓ, hk, _, _, key c₁ f₁ hf₁, key c₂ f₂ hf₂⟩

/-- Parallel pairs of the target come from late stages (blueprint lem:union-stage-pair). Let
`F : A → B` be a morphism of globular extensions with a presentation `P` (stages `A_ℓ` and legs
`λ_ℓ`), `k` a natural number and `q` a parallel pair of `B`. There are a natural number `ℓ ≥ k` and
a parallel pair `q'` of `A_ℓ` whose image pair `λ_ℓ(q')` (def:image-pair) is `q`. -/
theorem RelCellular.exists_stage_pair (k : Nat) (q : ParallelPair B) :
    ∃ (ℓ : Nat), k ≤ ℓ ∧ ∃ q' : ParallelPair (P.tower.chain.obj ℓ),
      ParallelPair.map (P.cocone.leg ℓ) q' = q := by
  obtain ⟨n, y, s, t, par⟩ := q
  obtain ⟨b, rfl⟩ := IsRelativeCellular.obj_surjective ⟨P⟩ y
  obtain ⟨ℓ, hk, c₁, c₂, h₁, h₂⟩ := P.exists_stage_cell₂ k b s t
  cases n with
  | zero =>
    exact ⟨ℓ, hk, ⟨0, _, c₁, c₂, trivial⟩, ParallelPair.ext_eqToHom (P.leg_upTo_obj ℓ b) _ _ h₁ h₂⟩
  | succ m =>
    -- Dimension `m + 1`: the faces of the lifted cells `c₁`, `c₂` have equal images under `λ_ℓ`,
    -- since the cells of `q` are parallel.
    have hface : ∀ (e : Globe.Face) (c : (P.tower.chain.obj ℓ).Cell (m + 1)
        ((chainUpTo P.tower.chain ℓ).obj b)) (d : B.Cell (m + 1) (F.obj b)),
        B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).cell c) = d →
        B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b))
          ((P.cocone.leg ℓ).cell ((P.tower.chain.obj ℓ).restrict c e)) = B.restrict d e := by
      intro e c d hd
      refine Eq.trans (congrArg (fun z => B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) z)
        ((P.cocone.leg ℓ).cell_restrict c e)) ?_
      refine Eq.trans (B.cat.assoc _ _ _).symm ?_
      exact congrArg (fun z => B.cat.comp z (B.globeFace m e)) hd
    have hmap : ∀ e : Globe.Face, B.restrict s e = B.restrict t e →
        (P.cocone.leg ℓ).functor.map ((P.tower.chain.obj ℓ).restrict c₁ e)
          = (P.cocone.leg ℓ).functor.map ((P.tower.chain.obj ℓ).restrict c₂ e) := by
      intro e hst
      refine comp_eqToHom_inj ((P.cocone.leg ℓ).obj_incl m).symm _ _ ?_
      exact eqToHom_comp_inj (P.leg_upTo_obj ℓ b) _ _
        (Eq.trans (hface e c₁ s h₁) (Eq.trans hst (hface e c₂ t h₂).symm))
    obtain ⟨N₁, hN₁, e₁⟩ := P.stage_hom_eq_eventually' _ _ (hmap Globe.Face.sigma par.left)
    obtain ⟨N₂, hN₂, e₂⟩ := P.stage_hom_eq_eventually' _ _ (hmap Globe.Face.tau par.right)
    let N := Nat.max N₁ N₂
    have hN : ℓ ≤ N := Nat.le_trans hN₁ (Nat.le_max_left N₁ N₂)
    let H := chainH P.tower.chain hN
    have e₁' := chainH_map_eq_of_le P.tower.chain hN₁ (Nat.le_max_left N₁ N₂) e₁
    have e₂' := chainH_map_eq_of_le P.tower.chain hN₂ (Nat.le_max_right N₁ N₂) e₂
    have hpar : Parallel (P.tower.chain.obj N) (m + 1) (H.cell c₁) (H.cell c₂) := by
      refine ⟨?_, ?_⟩
      · refine Eq.trans (H.cell_src c₁).symm (Eq.trans ?_ (H.cell_src c₂))
        exact congrArg (fun z => (P.tower.chain.obj N).cat.comp z (eqToHom (H.obj_incl m).symm)) e₁'
      · refine Eq.trans (H.cell_tgt c₁).symm (Eq.trans ?_ (H.cell_tgt c₂))
        exact congrArg (fun z => (P.tower.chain.obj N).cat.comp z (eqToHom (H.obj_incl m).symm)) e₂'
    -- The images of `c₁`, `c₂` under `H = F_{ℓ,N}` are parallel; their image pair under `λ_N` is
    -- `q`, since `λ_N ∘ F_{ℓ,N} = λ_ℓ`.
    have hleg : GlobularFunctor.comp (P.cocone.leg N) H = P.cocone.leg ℓ :=
      P.cocone.leg_chainUp hN
    have hobj : (GlobularFunctor.comp (P.cocone.leg N) H).obj ((chainUpTo P.tower.chain ℓ).obj b)
        = (P.cocone.leg ℓ).obj ((chainUpTo P.tower.chain ℓ).obj b) :=
      Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor hleg) _
    have hcell : ∀ (c : (P.tower.chain.obj ℓ).Cell (m + 1) ((chainUpTo P.tower.chain ℓ).obj b))
        (d : B.Cell (m + 1) (F.obj b)),
        B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).cell c) = d →
        B.cat.comp (eqToHom (hobj.trans (P.leg_upTo_obj ℓ b))) ((P.cocone.leg N).cell (H.cell c))
          = d := by
      intro c d hd
      refine Eq.trans (congrArg (fun z => B.cat.comp (eqToHom (hobj.trans (P.leg_upTo_obj ℓ b))) z)
        (GlobularFunctor.comp_cell (P.cocone.leg N) H c).symm) ?_
      refine Eq.trans (congrArg (fun z => B.cat.comp z
        ((GlobularFunctor.comp (P.cocone.leg N) H).cell c))
        (eqToHom_trans hobj (P.leg_upTo_obj ℓ b)).symm) ?_
      refine Eq.trans (B.cat.assoc _ _ _) ?_
      refine Eq.trans (congrArg (fun z => B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) z)
        (GlobularFunctor.cell_eq_of_eq hleg c hobj)) ?_
      exact hd
    exact ⟨N, Nat.le_trans hk hN, ⟨m + 1, _, H.cell c₁, H.cell c₂, hpar⟩,
      ParallelPair.ext_eqToHom (hobj.trans (P.leg_upTo_obj ℓ b)) _ _ (hcell c₁ s h₁)
        (hcell c₂ t h₂)⟩

end Pair

end HomotopyHypothesis.Globular
