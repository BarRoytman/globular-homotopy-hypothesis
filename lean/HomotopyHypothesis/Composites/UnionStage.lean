import HomotopyHypothesis.Models.ChainColimitEventually
import HomotopyHypothesis.Restriction.Main

/-!
# Finite stages of a presentation: morphisms

This file formalizes def:yoneda-lax-system, lem:yoneda-glue, lem:union-stage-hom and
lem:union-stage-eq (for morphisms between images of objects of the source) of the section "Finite
stages of a presentation" (`sec:union-stages`, chapter/composites/union.tex) of the blueprint
chapter "Composites of relative cellular morphisms".

Let `F : A → B` be a morphism of globular extensions with a presentation `P`: a cellular tower
`A = A_0 → A_1 → ⋯` with steps `F_ℓ : A_ℓ → A_{ℓ+1}` and a colimit cocone `λ_ℓ : A_ℓ → B`, in the
category of globular extensions, with `λ_0 = F`. Write `F_{<ℓ} : A → A_ℓ` for the composite of the
first `ℓ` steps and `F_{ℓ,N} : A_ℓ → A_N` for the composite of the steps from `ℓ` to `N`. Since
`λ_ℓ ∘ F_{<ℓ} = F`, `λ_ℓ(F_{<ℓ}(x)) = F(x)` for every object `x` of `A`
(`RelCellular.leg_upTo_obj`), and a morphism `λ_ℓ(f)`, for `f : F_{<ℓ}(a) → F_{<ℓ}(b)`, is read as
a morphism `F(a) → F(b)` through these equations. Two facts about finite stages are proved:
* every morphism `u : F(a) → F(b)` of `B` is `λ_ℓ(f)` for some `ℓ` and some morphism
  `f : F_{<ℓ}(a) → F_{<ℓ}(b)` of `A_ℓ` (`RelCellular.exists_stage_hom`, lem:union-stage-hom);
* two morphisms `f, f' : F_{<ℓ}(a) → F_{<ℓ}(b)` of `A_ℓ` with `λ_ℓ(f) = λ_ℓ(f')` have
  `F_{ℓ,N}(f) = F_{ℓ,N}(f')` for some `N ≥ ℓ` (`RelCellular.stage_hom_eq_eventually`,
  lem:union-stage-eq; for morphisms between arbitrary objects of `A_ℓ` it is
  `RelCellular.stage_hom_eq_eventually'`, Composites/UnionPairs.lean).

Both are consequences, at the finite stages, of the statement that the colimit of the tower in
globular extensions is computed by the colimit of the underlying categories
(`exists_chain_colimit_extCat`, thm:chain-ext-colimit, Globular/ExtColimChain.lean), together with a
description of the finite stages of an arbitrary colimit cocone, which is not formalized
(rem:union-lemma). They are proved instead from the gluing of models along the tower, used only
through its existence and its universal property (thm:glue-exists, thm:glue-universal). Fix an
object `b` of `A`. The representable models `y(F_{<ℓ}(b))` of the stages `A_ℓ`, with the comparisons
`g ↦ F_ℓ(g)` (def:yoneda-to-restrict), form a lax system along the tower (`yonedaLax`,
def:yoneda-lax-system (1)), and the morphisms `w_ℓ : g ↦ λ_ℓ(g)` into the representable model
`y(F(b))` of `B` form a compatible family (`yonedaLaxLeg`, def:yoneda-lax-system (2);
`yonedaLaxLeg_compatible`). Gluing gives a model `X` of `B` and morphisms `v_ℓ` whose restrictions
to `A` form a colimit cocone of the restriction of the lax system to `A`, and the universal property
gives a morphism `ω : X → y(F(b))` with `ω(v_ℓ(f)) = λ_ℓ(f)` (`exists_glue_yoneda`,
lem:yoneda-glue). For the first fact, the element `X(u)(v_0(id_b))` of `X(F(a))` comes from a stage
(lem:model-chain-steps-elt), and `t` carries it to `u`. For the second, a morphism out of a
representable is determined by its value at the identity, so `v_ℓ(f) = v_ℓ(f')`; two elements of a
stage with equal images in a colimit agree at a later stage (lem:model-chain-steps-eventually); and
the composite of the restricted steps of the lax system from `ℓ` to `N` is `F_{ℓ,N}`, read through
transports (`climbHom_yonedaLax_app`).

## Background

Recall from Cellular/Tower.lean that a presentation `P : RelCellular F` (def:rel-cellular) has a
cellular tower `P.tower` (def:cellular-tower), with stages `P.tower.chain.obj ℓ` and steps
`P.tower.chain.step ℓ`, a cocone `P.cocone` with legs `P.cocone.leg ℓ`, the equation
`P.leg_zero : λ_0 = F` and the colimit property `P.isColimit`; and from Cellular/Composite.lean
that `chainUpTo c ℓ` is the composite `F_{<ℓ}` and `chainH c h` the composite `F_{ℓ,N}` for
`h : ℓ ≤ N` (def:tower-composite), with `λ_ℓ ∘ F_{<ℓ} = F` (`RelCellular.legUpTo`,
lem:tower-composite-leg). Recall from Restriction/LaxSystem.lean that a lax system along a chain of
globular extensions (`LaxSystem`, def:lax-system) is a model `X^{(ℓ)}` of every stage with
morphisms of models `i_ℓ : X^{(ℓ)} → F_ℓ^* X^{(ℓ+1)}`, that its restriction to the bottom is the
chain of models `F_{<ℓ}^* X^{(ℓ)}` of `A` (`LaxSystem.restrictObj`, `LaxSystem.restrictStep`), and
that a family `w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` restricts to the morphisms
`F_{<ℓ}^*(w_ℓ) : F_{<ℓ}^* X^{(ℓ)} → F^* Z` (`LaxSystem.restrictLeg`) and is compatible when
`w_ℓ = F_ℓ^*(w_{ℓ+1}) ∘ i_ℓ` for every `ℓ` (`LaxSystem.IsCompatible`, def:lax-compatible-family).
Here `restrictModel G Y` is the restriction `G^*Y` of a model along a morphism `G`, with
`(G^*Y)(c) = Y(G(c))` (def:restrict-model), and `yonedaModel E a` the representable model of an
object `a`, whose value at `x` is the set of morphisms `x → a` (def:representable-model). Recall
from Prerequisites/Iso.lean that `conj ha hb u` is a morphism `u : a → b` transported along
equations `ha : a = a'` and `hb : b = b'` of its source and target, and `eqToHom h` the transport
of an equation `h` of objects (rem:transport).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

section Union

variable {A B : GlobularExtension} {F : GlobularFunctor A B} (P : RelCellular F) (b : A.cat.Obj)

/-- The legs after the composites of the first steps, on objects: lem:tower-composite-leg read on
objects. For a presentation `P` of a morphism `F : A → B` of globular extensions, with legs `λ_ℓ`
and composites `F_{<ℓ} : A → A_ℓ` of the first `ℓ` steps, `λ_ℓ(F_{<ℓ}(x)) = F(x)` for every `ℓ`
and every object `x` of `A`. It has no blueprint node of its own; it is used throughout this file
and Composites/UnionPairs.lean. -/
theorem RelCellular.leg_upTo_obj (ℓ : Nat) (x : A.cat.Obj) :
    (P.cocone.leg ℓ).obj ((chainUpTo P.tower.chain ℓ).obj x) = F.obj x :=
  Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (P.legUpTo ℓ)) x

/-- The lax system of representables at `b` (blueprint def:yoneda-lax-system (1)). For a
presentation `P` of a morphism `F : A → B` of globular extensions, with stages `A_ℓ`, steps
`F_ℓ : A_ℓ → A_{ℓ+1}` and composites `F_{<ℓ} : A → A_ℓ` of the first `ℓ` steps, and an object `b`
of `A`, the lax system along the chain of the tower whose model at `ℓ` is the representable model
`y(F_{<ℓ}(b))` of `A_ℓ` (def:representable-model) and whose morphism at `ℓ` is the comparison
`y(F_{<ℓ}(b)) → F_ℓ^* y(F_{<ℓ+1}(b))`, `g ↦ F_ℓ(g)` (def:yoneda-to-restrict); here
`F_{<ℓ+1}(b) = F_ℓ(F_{<ℓ}(b))` by definition. -/
def yonedaLax : LaxSystem P.tower.chain where
  obj ℓ := yonedaModel (P.tower.chain.obj ℓ) ((chainUpTo P.tower.chain ℓ).obj b)
  map ℓ := yonedaToRestrict (P.tower.chain.step ℓ) ((chainUpTo P.tower.chain ℓ).obj b)

/-- The family `w_ℓ` out of the lax system of representables (blueprint
def:yoneda-lax-system (2)). For a presentation `P` of a morphism `F : A → B` of globular
extensions, with stages `A_ℓ` and legs `λ_ℓ`, an object `b` of `A` and a natural number `ℓ`, the
morphism of models `w_ℓ : y(F_{<ℓ}(b)) → λ_ℓ^* y(F(b))` of `A_ℓ` sending a morphism
`g : x → F_{<ℓ}(b)` of `A_ℓ` to `t ∘ λ_ℓ(g) : λ_ℓ(x) → F(b)`, where `t` is the transport morphism
of the equation `λ_ℓ(F_{<ℓ}(b)) = F(b)`. It is natural because `λ_ℓ` preserves composites. -/
def yonedaLaxLeg (ℓ : Nat) :
    (modelCat (P.tower.chain.obj ℓ)).Hom ((yonedaLax P b).obj ℓ)
      (restrictModel (P.cocone.leg ℓ) (yonedaModel B (F.obj b))) where
  app x g := B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).functor.map g)
  naturality {x' x} h g := by
    show B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b))
        ((P.cocone.leg ℓ).functor.map ((P.tower.chain.obj ℓ).cat.comp g h))
      = B.cat.comp (B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) ((P.cocone.leg ℓ).functor.map g))
          ((P.cocone.leg ℓ).functor.map h)
    exact Eq.trans (congrArg (fun t => B.cat.comp (eqToHom (P.leg_upTo_obj ℓ b)) t)
      ((P.cocone.leg ℓ).functor.map_comp g h)) (B.cat.assoc _ _ _).symm

/-- A transport identity for equal morphisms. For equal morphisms `G = G' : X → Y` of globular
extensions, objects `x`, `y` of `X` and `z` of `Y`, equations `e : G'(y) = z` and
`e' : G(y) = z`, and a morphism `g : x → y` of `X`, the morphism `G'(g)` followed by the
transport morphism of `e` is `G(g)` followed by the transport morphism of `e'`, after the
transport morphism of `G'(x) = G(x)`. It has no blueprint node of its own; it is used for the
compatibility of the family `w_ℓ` (Step 1 of the proof of lem:yoneda-glue). -/
theorem map_eqToHom_of_eq {X Y : GlobularExtension} {G G' : GlobularFunctor X Y} (h : G = G')
    {x y : X.cat.Obj} {z : Y.cat.Obj} (e : G'.obj y = z) (e' : G.obj y = z) (g : X.cat.Hom x y) :
    Y.cat.comp (eqToHom e) (G'.functor.map g)
      = Y.cat.comp (Y.cat.comp (eqToHom e') (G.functor.map g))
          (eqToHom (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor h) x).symm) := by
  subst h
  exact (Y.cat.comp_id _).symm

/-- Step 1 of the proof of blueprint lem:yoneda-glue: the family `w_ℓ` is compatible
(def:lax-compatible-family). For a presentation `P` of a morphism `F : A → B` of globular
extensions and an object `b` of `A`, the morphisms `w_ℓ` into `λ_ℓ^* y(F(b))` satisfy
`w_ℓ = F_ℓ^*(w_{ℓ+1}) ∘ κ_ℓ`, where `κ_ℓ : g ↦ F_ℓ(g)` are the morphisms of the lax system of
representables, through the transport of the cocone equation `λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`
(rem:glue-transports). It has no blueprint node of its own. -/
theorem yonedaLaxLeg_compatible : (yonedaLax P b).IsCompatible P (yonedaLaxLeg P b) := by
  intro ℓ
  refine PresheafHom.ext (fun x g => ?_)
  refine Eq.trans ?_
    (eqToHom_restrictModel_app (P.cocone.leg_step ℓ) (yonedaModel B (F.obj b)) x _).symm
  exact map_eqToHom_of_eq (P.cocone.leg_step ℓ) (P.leg_upTo_obj ℓ b)
    (P.leg_upTo_obj (ℓ + 1) b) g

/-- The glued model of the representables (blueprint lem:yoneda-glue), used in the proofs of
lem:union-stage-hom and lem:union-stage-pair. For a presentation `P` of a morphism `F : A → B` of
globular extensions, with stages `A_ℓ`, legs `λ_ℓ` and composites `F_{<ℓ} : A → A_ℓ` of the first
`ℓ` steps, and an object `b` of `A`, there are a model `X` of `B`, morphisms of models
`v_ℓ : y(F_{<ℓ}(b)) → λ_ℓ^* X` of `A_ℓ` and a morphism of models `ω : X → y(F(b))` (`t` in the
statement) such that (1) the restrictions `F_{<ℓ}^*(v_ℓ)` form a colimit cocone of the restriction
to `A` of the lax system of representables at `b` (def:chain-colimit-unbundled), and (2) for every
`ℓ`, every object `a` of `A` and every morphism `f : F_{<ℓ}(a) → F_{<ℓ}(b)` of `A_ℓ`, the component
of `ω` at `F(a)` carries `(F_{<ℓ}^*(v_ℓ))_a(f)` to `λ_ℓ(f)`, transported along the equations
`λ_ℓ(F_{<ℓ}(a)) = F(a)` and `λ_ℓ(F_{<ℓ}(b)) = F(b)`. The model and the `v_ℓ` are those of
thm:glue-exists, and `ω` is given by thm:glue-universal for the compatible family `w_ℓ`. -/
theorem exists_glue_yoneda :
    ∃ (X : Mod B)
      (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom ((yonedaLax P b).obj ℓ)
        (restrictModel (P.cocone.leg ℓ) X)) (t : (modelCat B).Hom X (yonedaModel B (F.obj b))),
      IsChainColimit (yonedaLax P b).restrictObj (yonedaLax P b).restrictStep
        ((yonedaLax P b).restrictLeg P v) ∧
      ∀ (ℓ : Nat) (a : A.cat.Obj) (f : ((yonedaLax P b).restrictObj ℓ).val.obj a),
        t.app (F.obj a) (((yonedaLax P b).restrictLeg P v ℓ).app a f)
          = conj (P.leg_upTo_obj ℓ a) (P.leg_upTo_obj ℓ b)
              ((P.cocone.leg ℓ).functor.map f) := by
  obtain ⟨X, v, _, hX⟩ := LaxSystem.exists_glue P (yonedaLax P b)
  obtain ⟨t, ht, _⟩ := LaxSystem.glue_universal P (yonedaLax P b) v hX (yonedaModel B (F.obj b))
    (yonedaLaxLeg P b) (yonedaLaxLeg_compatible P b)
  refine ⟨X, v, t, hX, fun ℓ a f => ?_⟩
  refine Eq.trans (PresheafHom.congr_app ((yonedaLax P b).restrictLeg_comp P v t ℓ) a f) ?_
  refine Eq.trans (congrArg (fun w => ((yonedaLax P b).restrictLeg P w ℓ).app a f) (funext ht)) ?_
  refine Eq.trans (eqToHom_restrictModel_app (P.legUpTo ℓ) (yonedaModel B (F.obj b)) a _) ?_
  exact B.cat.assoc _ _ _

/-- Morphisms of the target come from stages (blueprint lem:union-stage-hom). Let `F : A → B` be a
morphism of globular extensions with a presentation `P` (stages `A_ℓ`, legs `λ_ℓ`, composites
`F_{<ℓ} : A → A_ℓ` of the first `ℓ` steps), and let `a` and `b` be objects of `A`. Every morphism
`u : F(a) → F(b)` of `B` is `λ_ℓ(f)`, transported along the equations `λ_ℓ(F_{<ℓ}(a)) = F(a)` and
`λ_ℓ(F_{<ℓ}(b)) = F(b)`, for some natural number `ℓ` and some morphism
`f : F_{<ℓ}(a) → F_{<ℓ}(b)` of `A_ℓ`. -/
theorem RelCellular.exists_stage_hom (a : A.cat.Obj) (u : B.cat.Hom (F.obj a) (F.obj b)) :
    ∃ (ℓ : Nat) (f : (P.tower.chain.obj ℓ).cat.Hom ((chainUpTo P.tower.chain ℓ).obj a)
        ((chainUpTo P.tower.chain ℓ).obj b)),
      conj (P.leg_upTo_obj ℓ a) (P.leg_upTo_obj ℓ b) ((P.cocone.leg ℓ).functor.map f)
        = u := by
  obtain ⟨X, v, t, hX, hval⟩ := exists_glue_yoneda P b
  -- The element `x₀ = v_0(id_b)` of `X(F(b))`, with `ω(x₀) = id_{F(b)}`; the element
  -- `X(u)(x₀)` of `X(F(a))` comes from a stage (lem:model-chain-steps-elt), and `ω` carries it
  -- to `u`.
  let x₀ : X.val.obj (F.obj b) := ((yonedaLax P b).restrictLeg P v 0).app b (A.cat.id b)
  have ht₀ : t.app (F.obj b) x₀ = B.cat.id (F.obj b) :=
    Eq.trans (hval 0 b (A.cat.id b)) (Eq.trans
      (congrArg (conj (P.leg_upTo_obj 0 b) (P.leg_upTo_obj 0 b))
        ((P.cocone.leg 0).functor.map_id b))
      (conj_id (P.leg_upTo_obj 0 b)))
  obtain ⟨m, f, hf⟩ := hX.exists_leg_elt a (X.val.restrict u x₀)
  refine ⟨m, f, ?_⟩
  refine Eq.trans (hval m a f).symm ?_
  refine Eq.trans (congrArg (t.app (F.obj a)) hf) ?_
  refine Eq.trans (t.naturality u x₀) ?_
  show B.cat.comp (t.app (F.obj b) x₀) u = u
  exact Eq.trans (congrArg (fun z => B.cat.comp z u) ht₀) (B.cat.id_comp u)

/-- The composite of the steps along a climb after the composite of the first steps:
lem:tower-composite-laws (1) along a climb. For a chain `c` of globular extensions from `C`, with
composites `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps, and a climb `p` from `ℓ` to `t`, the
composite `F_p` of the steps of `c` along `p` satisfies `F_p ∘ F_{<ℓ} = F_{<t}`. It has no
blueprint node of its own; it is used in the proof of lem:union-stage-eq. -/
theorem climbHom_comp_chainUpTo {C : GlobularExtension} (c : ChainFrom extCat C) {ℓ : Nat} :
    ∀ {t : Nat} (p : Climb ℓ t),
      GlobularFunctor.comp (climbHom (C := extCat) c.obj c.step p) (chainUpTo c ℓ) = chainUpTo c t
  | _, Climb.refl => rfl
  | _, Climb.step p => congrArg (fun G => GlobularFunctor.comp (c.step _) G)
      (climbHom_comp_chainUpTo c p)

/-- The restricted steps of the lax system of representables along a climb. For a presentation `P`
of a morphism `F : A → B` of globular extensions, objects `a` and `b` of `A`, a climb `p` from `ℓ`
to `t` and a morphism `f : F_{<ℓ}(a) → F_{<ℓ}(b)` of `A_ℓ`, the composite along `p` of the steps of
the restriction to `A` of the lax system of representables at `b`, applied to `f` at `a`, is the
image of `f` under the composite of the steps of the tower along `p`, read through the equations
`F_p(F_{<ℓ}(x)) = F_{<t}(x)` for `x = a, b` (`climbHom_comp_chainUpTo`). It has no blueprint node of
its own; it is used in the proof of lem:union-stage-eq. -/
theorem climbHom_yonedaLax_app (a : A.cat.Obj) {ℓ : Nat} :
    ∀ {t : Nat} (p : Climb ℓ t) (f : ((yonedaLax P b).restrictObj ℓ).val.obj a),
      (climbHom (C := modelCat A) (yonedaLax P b).restrictObj
          (yonedaLax P b).restrictStep p).app a f
        = conj (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor
              (climbHom_comp_chainUpTo P.tower.chain p)) a)
            (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor
              (climbHom_comp_chainUpTo P.tower.chain p)) b)
            ((climbHom (C := extCat) P.tower.chain.obj P.tower.chain.step p).functor.map f)
  | _, Climb.refl, f => (conj_rfl f).symm
  | _, Climb.step (m := m) p, f => by
    show (P.tower.chain.step m).functor.map
        ((climbHom (C := modelCat A) (yonedaLax P b).restrictObj
          (yonedaLax P b).restrictStep p).app a f)
      = _
    refine Eq.trans (congrArg (P.tower.chain.step m).functor.map (climbHom_yonedaLax_app a p f)) ?_
    exact Functor.map_conj (P.tower.chain.step m).functor _ _ _

/-- Morphisms with the same image agree at a later stage (blueprint lem:union-stage-eq), for
morphisms between the images of objects of the source; the general form is
`RelCellular.stage_hom_eq_eventually'` (Composites/UnionPairs.lean). Let `F : A → B` be a morphism
of globular extensions with a presentation `P` (stages `A_ℓ`, legs `λ_ℓ`, composites
`F_{<ℓ} : A → A_ℓ` of the first `ℓ` steps and `F_{ℓ,N} : A_ℓ → A_N` of the steps from `ℓ` to `N`),
let `a` and `b` be objects of `A`, `ℓ` a natural number, and `f, f' : F_{<ℓ}(a) → F_{<ℓ}(b)`
morphisms of `A_ℓ` with `λ_ℓ(f) = λ_ℓ(f')`. Then `F_{ℓ,N}(f) = F_{ℓ,N}(f')` for some natural number
`N ≥ ℓ`. -/
theorem RelCellular.stage_hom_eq_eventually (a : A.cat.Obj) {ℓ : Nat}
    (f f' : (P.tower.chain.obj ℓ).cat.Hom ((chainUpTo P.tower.chain ℓ).obj a)
      ((chainUpTo P.tower.chain ℓ).obj b))
    (h : (P.cocone.leg ℓ).functor.map f = (P.cocone.leg ℓ).functor.map f') :
    ∃ (N : Nat) (hN : ℓ ≤ N), (chainH P.tower.chain hN).functor.map f
      = (chainH P.tower.chain hN).functor.map f' := by
  obtain ⟨X, v, _, hX⟩ := LaxSystem.exists_glue P (yonedaLax P b)
  -- A morphism out of a representable model is determined by its value at the identity:
  -- `v_ℓ(g)` is the restriction of `v_ℓ(id)` along `λ_ℓ(g)`, so `v_ℓ(f) = v_ℓ(f')`.
  have hv : ∀ g : (P.tower.chain.obj ℓ).cat.Hom ((chainUpTo P.tower.chain ℓ).obj a)
      ((chainUpTo P.tower.chain ℓ).obj b),
      (v ℓ).app _ g = X.val.restrict ((P.cocone.leg ℓ).functor.map g)
        ((v ℓ).app _ ((P.tower.chain.obj ℓ).cat.id ((chainUpTo P.tower.chain ℓ).obj b))) :=
    fun g => Eq.trans (congrArg ((v ℓ).app _) ((P.tower.chain.obj ℓ).cat.id_comp g).symm)
      ((v ℓ).naturality g _)
  have hleg : ((yonedaLax P b).restrictLeg P v ℓ).app a f
      = ((yonedaLax P b).restrictLeg P v ℓ).app a f' :=
    congrArg (fun z => (eqToHom (C := modelCat A)
        (congrArg (fun G => restrictModel G X) (P.legUpTo ℓ))).app a z)
      (Eq.trans (hv f) (Eq.trans (congrArg (fun g => X.val.restrict g _) h) (hv f').symm))
  obtain ⟨N, hN, hNe⟩ := hX.eq_eventually a f f' hleg
  refine ⟨N, hN, ?_⟩
  let q : Climb ℓ N := Classical.choice (Climb.nonempty hN)
  exact conj_inj _ _ _ _ (Eq.trans (climbHom_yonedaLax_app P b a q f).symm
    (Eq.trans hNe (climbHom_yonedaLax_app P b a q f')))

end Union
end HomotopyHypothesis.Globular
