import HomotopyHypothesis.Restriction.LaxSystem
import HomotopyHypothesis.Cellular.CompositeObjects

/-!
# Morphisms of the stages of a tower, carried up and read in the top

This file formalizes `lem:glue-object-sections` and the carried morphism of
`def:glue-action` (1) of the blueprint section "Gluing models along a tower"
(`sec:models-glue`, chapter/restriction/glue.tex) of the chapter "Restriction and free models".
The other declarations are the transport bookkeeping of `def:glue-action` and of the proof of
`thm:glue-universal`, and have no blueprint node of their own.

Let `c` be a chain `C = C_0 → C_1 → ⋯` of globular extensions with steps `F_ℓ`, with
composites `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps and `F_{ℓ,s} : C_ℓ → C_s` of the steps from
`ℓ` to `s`, for `ℓ ≤ s` (`chainUpTo c ℓ`, `chainH c h`, `def:tower-composite`), and let `r_ℓ` be
inverses on objects of the `F_{<ℓ}` (`ObjSect`, `def:object-sections`). Then
`F_{<s}(r_ℓ b) = F_{ℓ,s}(b)` for every object `b` of `C_ℓ` and `ℓ ≤ s` (`ObjSect.tau`), and
`r_{ℓ+1}(F_ℓ b) = r_ℓ b` (`ObjSect.r_step`, `lem:glue-object-sections`). A morphism
`φ : b → b'` of `C_ℓ` is carried to the stage `s` as `F_{ℓ,s}(φ)` and read, through the first
equation, as a morphism `φ_s : F_{<s}(r_ℓ b) → F_{<s}(r_ℓ b')` of `C_s` (`ObjSect.psi`). This is
functorial in `φ` (`psi_id`, `psi_comp`); carrying one stage further is applying the step
`F_s : C_s → C_{s+1}` (`psi_succ`); the image of `φ` under a step, carried from `ℓ + 1`, is `φ`
carried from `ℓ`, read between the other names of the objects (`psi_step`); and a morphism
`F_{<ℓ}(f)` of `C_ℓ`, for `f` a morphism of `C`, is carried to `F_{<s}(f)` (`psi_upTo`).

Over a presentation of a relative cellular morphism `F : C → D`, with legs `λ_ℓ : C_ℓ → D`,
the equation `λ_ℓ ∘ F_{<ℓ} = F` gives `F(r_ℓ b) = λ_ℓ(b)` (`LaxSystem.kappa`), and a morphism
`φ : b → b'` of `C_ℓ` is read in the top as the morphism `λ_ℓ(φ) : F(r_ℓ b) → F(r_ℓ b')` of
`D` (`LaxSystem.topMor`). Reading in the top commutes with carrying up the tower
(`topMor_square`), is functorial (`topMor_id`, `topMor_comp`), is `λ_ℓ(φ)` through the
transports (`topMor_spec`), is `F(f)` on the image of a morphism `f` of `C` (`topMor_upTo`),
and agrees for consecutive stages (`topMor_step`).

All of this is transport calculus (`rem:glue-transports`): on paper `F_{<ℓ}(r_ℓ b)` is
identified with `b`, and every equation here is an identity. The equations of objects come from
equations of morphisms of globular extensions, which hold only as proved equations and not by
definition, so morphisms are read between equal objects with `conj` (Prerequisites/Iso.lean:
`conj ha hb u` is `u` transported along equations `ha`, `hb` of its source and target).

The lemmas about `ObjSect` are in the namespace `HomotopyHypothesis.Globular` of the notion,
so that they apply by dot notation (`σ.psi h φ`); the readings in the top are internal to the
gluing of lax systems, in the namespace `LaxSystem`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Carry

variable {C : GlobularExtension} {c : ChainFrom extCat C}

/-- The object of the stage `C_s` over an object `b` of the stage `C_ℓ`, for `ℓ ≤ s`, written in
two ways: `F_{<s}(r_ℓ b) = F_{ℓ,s}(b)`, where `r_ℓ` is an inverse on objects of the composite
`F_{<ℓ} : C → C_ℓ` and `F_{ℓ,s} : C_ℓ → C_s` is the composite of the steps from `ℓ` to `s`. It
follows from `F_{ℓ,s} ∘ F_{<ℓ} = F_{<s}` (`chainUpTo_eq`) and `F_{<ℓ}(r_ℓ b) = b`. This is the
equation in `def:glue-action` (1) and has no blueprint node of its own. -/
theorem ObjSect.tau (σ : ObjSect c) {ℓ s : Nat} (h : ℓ ≤ s) (b : (c.obj ℓ).cat.Obj) :
    (chainUpTo c s).obj (σ.r ℓ b) = (chainH c h).obj b :=
  Eq.trans (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (chainUpTo_eq c h))
      (σ.r ℓ b)).symm
    (congrArg (chainH c h).functor.obj (σ.upTo_r ℓ b))

/-- **A morphism carried to a later stage** (blueprint `def:glue-action` (1)). For `ℓ ≤ s` and
a morphism `φ : b → b'` of the stage `C_ℓ`, the morphism `φ_s : F_{<s}(r_ℓ b) → F_{<s}(r_ℓ b')`
of `C_s` that is `F_{ℓ,s}(φ)` transported along `F_{<s}(r_ℓ b) = F_{ℓ,s}(b)` and
`F_{<s}(r_ℓ b') = F_{ℓ,s}(b')` (`ObjSect.tau`). -/
noncomputable def ObjSect.psi (σ : ObjSect c) {ℓ s : Nat} (h : ℓ ≤ s)
    {b b' : (c.obj ℓ).cat.Obj} (φ : (c.obj ℓ).cat.Hom b b') :
    (c.obj s).cat.Hom ((chainUpTo c s).obj (σ.r ℓ b)) ((chainUpTo c s).obj (σ.r ℓ b')) :=
  conj (σ.tau h b).symm (σ.tau h b').symm ((chainH c h).functor.map φ)

/-- Carrying preserves identities: `(id_b)_s = id` (no blueprint node of its own). -/
theorem ObjSect.psi_id (σ : ObjSect c) {ℓ s : Nat} (h : ℓ ≤ s) (b : (c.obj ℓ).cat.Obj) :
    σ.psi h ((c.obj ℓ).cat.id b) = (c.obj s).cat.id ((chainUpTo c s).obj (σ.r ℓ b)) := by
  refine Eq.trans (congrArg (conj (σ.tau h b).symm (σ.tau h b).symm)
    ((chainH c h).functor.map_id b)) ?_
  exact conj_id (σ.tau h b).symm

/-- Carrying preserves composites: `(g ∘ f)_s = g_s ∘ f_s` (no blueprint node of its own). -/
theorem ObjSect.psi_comp (σ : ObjSect c) {ℓ s : Nat} (h : ℓ ≤ s)
    {b b' b'' : (c.obj ℓ).cat.Obj} (g : (c.obj ℓ).cat.Hom b' b'') (f : (c.obj ℓ).cat.Hom b b') :
    σ.psi h ((c.obj ℓ).cat.comp g f) = (c.obj s).cat.comp (σ.psi h g) (σ.psi h f) := by
  refine Eq.trans (congrArg (conj (σ.tau h b).symm (σ.tau h b'').symm)
    ((chainH c h).functor.map_comp g f)) ?_
  exact (conj_comp (σ.tau h b).symm (σ.tau h b').symm (σ.tau h b'').symm _ _).symm

/-- Carrying one stage further is applying the step: `φ_{s+1} = F_s(φ_s)` for `ℓ ≤ s`. It
follows from `F_{ℓ,s+1} = F_s ∘ F_{ℓ,s}` (`chainH_succ`, `lem:tower-composite-laws` (2)); no
blueprint node of its own. -/
theorem ObjSect.psi_succ (σ : ObjSect c) {ℓ s : Nat} (h : ℓ ≤ s)
    {b b' : (c.obj ℓ).cat.Obj} (φ : (c.obj ℓ).cat.Hom b b') :
    σ.psi (Nat.le_succ_of_le h) φ = (c.step s).functor.map (σ.psi h φ) := by
  refine Eq.trans (conj_map_congr (congrArg GlobularFunctor.functor (chainH_succ c h)) φ
    (σ.tau (Nat.le_succ_of_le h) b) (σ.tau (Nat.le_succ_of_le h) b')
    (congrArg (c.step s).functor.obj (σ.tau h b))
    (congrArg (c.step s).functor.obj (σ.tau h b'))) ?_
  exact (Functor.map_conj (c.step s).functor (σ.tau h b).symm (σ.tau h b').symm
    ((chainH c h).functor.map φ)).symm

/-- **Inverses on objects along a step** (blueprint `lem:glue-object-sections`). The inverses
on objects of consecutive composites agree along the step: `r_{ℓ+1}(F_ℓ b) = r_ℓ b` for every
object `b` of `C_ℓ`. Indeed `F_{<ℓ+1}` sends `r_ℓ b` to `F_ℓ b`, since `F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}`,
and `r_{ℓ+1}` is inverse to `F_{<ℓ+1}` on objects. -/
theorem ObjSect.r_step (σ : ObjSect c) (ℓ : Nat) (b : (c.obj ℓ).cat.Obj) :
    σ.r (ℓ + 1) ((c.step ℓ).obj b) = σ.r ℓ b := by
  have h1 : (chainUpTo c (ℓ + 1)).obj (σ.r ℓ b) = (c.step ℓ).obj b :=
    congrArg (c.step ℓ).functor.obj (σ.upTo_r ℓ b)
  exact Eq.trans (congrArg (σ.r (ℓ + 1)) h1).symm (σ.r_upTo (ℓ + 1) (σ.r ℓ b))

/-- The image `F_ℓ(φ)` of a morphism `φ : b → b'` of `C_ℓ` under the step, carried from `ℓ + 1`
to `s`, is `φ` carried from `ℓ` to `s`, read between `r_{ℓ+1}(F_ℓ b) = r_ℓ b` and
`r_{ℓ+1}(F_ℓ b') = r_ℓ b'` (`ObjSect.r_step`). It follows from `F_{ℓ+1,s} ∘ F_ℓ = F_{ℓ,s}`
(`chainH_step`); no blueprint node of its own. -/
theorem ObjSect.psi_step (σ : ObjSect c) {ℓ s : Nat} (h : ℓ + 1 ≤ s)
    {b b' : (c.obj ℓ).cat.Obj} (φ : (c.obj ℓ).cat.Hom b b') :
    σ.psi h ((c.step ℓ).functor.map φ)
      = conj (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b)).symm
          (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b')).symm
          (σ.psi (Nat.le_of_succ_le h) φ) := by
  refine Eq.trans (conj_map_congr (congrArg GlobularFunctor.functor (chainH_step c h)) φ
    (σ.tau h ((c.step ℓ).obj b)) (σ.tau h ((c.step ℓ).obj b'))
    (Eq.trans (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b))
      (σ.tau (Nat.le_of_succ_le h) b))
    (Eq.trans (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b'))
      (σ.tau (Nat.le_of_succ_le h) b'))) ?_
  exact (conj_conj (σ.tau (Nat.le_of_succ_le h) b).symm
    (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b)).symm
    (σ.tau (Nat.le_of_succ_le h) b').symm
    (congrArg (chainUpTo c s).functor.obj (σ.r_step ℓ b')).symm _).symm

/-- The image `F_{<ℓ}(f)` of a morphism `f : a → a'` of `C`, carried from `ℓ` to `s`, is
`F_{<s}(f)`, read between `F_{<s}(r_ℓ(F_{<ℓ} a)) = F_{<s}(a)` and
`F_{<s}(r_ℓ(F_{<ℓ} a')) = F_{<s}(a')`. It follows from `F_{ℓ,s} ∘ F_{<ℓ} = F_{<s}`
(`chainUpTo_eq`); no blueprint node of its own. -/
theorem ObjSect.psi_upTo (σ : ObjSect c) {ℓ s : Nat} (h : ℓ ≤ s) {a a' : C.cat.Obj}
    (f : C.cat.Hom a a') :
    σ.psi h ((chainUpTo c ℓ).functor.map f)
      = conj (congrArg (chainUpTo c s).functor.obj (σ.r_upTo ℓ a)).symm
          (congrArg (chainUpTo c s).functor.obj (σ.r_upTo ℓ a')).symm
          ((chainUpTo c s).functor.map f) :=
  conj_map_congr (congrArg GlobularFunctor.functor (chainUpTo_eq c h)) f
    (σ.tau h ((chainUpTo c ℓ).obj a)) (σ.tau h ((chainUpTo c ℓ).obj a'))
    (congrArg (chainUpTo c s).functor.obj (σ.r_upTo ℓ a))
    (congrArg (chainUpTo c s).functor.obj (σ.r_upTo ℓ a'))

end Carry

end HomotopyHypothesis.Globular

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

section Top

variable {C D : GlobularExtension} {F : GlobularFunctor C D} (P : RelCellular F)
  (σ : ObjSect P.tower.chain)

/-- The object of the top over an object `b` of the stage `C_ℓ`, written in two ways:
`F(r_ℓ b) = λ_ℓ(b)`. It follows from `λ_ℓ ∘ F_{<ℓ} = F` (`RelCellular.legUpTo`) and
`F_{<ℓ}(r_ℓ b) = b`; no blueprint node of its own (`rem:glue-transports`). -/
theorem LaxSystem.kappa (ℓ : Nat) (b : (P.tower.chain.obj ℓ).cat.Obj) :
    F.obj (σ.r ℓ b) = (P.cocone.leg ℓ).obj b :=
  Eq.trans (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (P.legUpTo ℓ))
      (σ.r ℓ b)).symm
    (congrArg (P.cocone.leg ℓ).functor.obj (σ.upTo_r ℓ b))

/-- A morphism `φ : b → b'` of the stage `C_ℓ` read in the top: the morphism
`λ_ℓ(φ) : F(r_ℓ b) → F(r_ℓ b')` of `D`, transported along `F(r_ℓ b) = λ_ℓ(b)` and
`F(r_ℓ b') = λ_ℓ(b')` (`LaxSystem.kappa`). No blueprint node of its own: it is used in the proof
of `thm:glue-universal`. -/
def LaxSystem.topMor (ℓ : Nat) {b b' : (P.tower.chain.obj ℓ).cat.Obj}
    (φ : (P.tower.chain.obj ℓ).cat.Hom b b') :
    D.cat.Hom (F.obj (σ.r ℓ b)) (F.obj (σ.r ℓ b')) :=
  conj (kappa P σ ℓ b).symm (kappa P σ ℓ b').symm ((P.cocone.leg ℓ).functor.map φ)

/-- The object `F(a)` of the top is `λ_ℓ(F_{<ℓ} a)`, for an object `a` of `C`: the equation
`λ_ℓ ∘ F_{<ℓ} = F` at `a` (no blueprint node of its own). -/
theorem LaxSystem.legUpToObj (ℓ : Nat) (a : C.cat.Obj) :
    F.obj a = (P.cocone.leg ℓ).obj ((chainUpTo P.tower.chain ℓ).obj a) :=
  (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor (P.legUpTo ℓ)) a).symm

/-- Reading in the top commutes with carrying up the tower. For `ℓ ≤ s` and `φ : b → b'` in
`C_ℓ`, the morphism `λ_s(φ_s)`, read between `F(r_ℓ b)` and `F(r_ℓ b')` through
`λ_s ∘ F_{<s} = F`, is `φ` read in the top. It follows from `λ_s ∘ F_{ℓ,s} = λ_ℓ`
(`ChainFrom.CoconeAt.leg_chainUp`); no blueprint node of its own. -/
theorem LaxSystem.topMor_square {ℓ s : Nat} (h : ℓ ≤ s) {b b' : (P.tower.chain.obj ℓ).cat.Obj}
    (φ : (P.tower.chain.obj ℓ).cat.Hom b b') :
    D.cat.comp ((P.cocone.leg s).functor.map (σ.psi h φ)) (eqToHom (legUpToObj P s (σ.r ℓ b)))
      = D.cat.comp (eqToHom (legUpToObj P s (σ.r ℓ b'))) (topMor P σ ℓ φ) := by
  have h1 : (P.cocone.leg s).functor.map (σ.psi h φ)
      = conj ((legUpToObj P s (σ.r ℓ b)).symm.trans (kappa P σ ℓ b)).symm
          ((legUpToObj P s (σ.r ℓ b')).symm.trans (kappa P σ ℓ b')).symm
          ((P.cocone.leg ℓ).functor.map φ) := by
    refine Eq.trans (Functor.map_conj (P.cocone.leg s).functor (σ.tau h b).symm (σ.tau h b').symm
      ((chainH P.tower.chain h).functor.map φ)) ?_
    exact conj_map_congr (congrArg GlobularFunctor.functor
        (ChainFrom.CoconeAt.leg_chainUp (C := extCat) P.cocone h)) φ
      (congrArg (P.cocone.leg s).functor.obj (σ.tau h b))
      (congrArg (P.cocone.leg s).functor.obj (σ.tau h b'))
      ((legUpToObj P s (σ.r ℓ b)).symm.trans (kappa P σ ℓ b))
      ((legUpToObj P s (σ.r ℓ b')).symm.trans (kappa P σ ℓ b'))
  refine Eq.trans (congrArg (fun t => D.cat.comp t (eqToHom (legUpToObj P s (σ.r ℓ b)))) h1) ?_
  refine Eq.trans (D.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (D.cat.comp (eqToHom _)) (D.cat.assoc _ _ _)) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp (eqToHom _)
    (D.cat.comp ((P.cocone.leg ℓ).functor.map φ) t)) (eqToHom_trans _ _)) ?_
  refine Eq.trans ?_ (D.cat.assoc _ _ _)
  exact (congrArg (fun t => D.cat.comp t (D.cat.comp ((P.cocone.leg ℓ).functor.map φ)
    (eqToHom (kappa P σ ℓ b)))) (eqToHom_trans _ _)).symm

/-- Reading in the top preserves identities (no blueprint node of its own). -/
theorem LaxSystem.topMor_id (ℓ : Nat) (b : (P.tower.chain.obj ℓ).cat.Obj) :
    topMor P σ ℓ ((P.tower.chain.obj ℓ).cat.id b) = D.cat.id (F.obj (σ.r ℓ b)) :=
  Eq.trans (congrArg (conj (kappa P σ ℓ b).symm (kappa P σ ℓ b).symm)
    ((P.cocone.leg ℓ).functor.map_id b)) (conj_id (kappa P σ ℓ b).symm)

/-- Reading in the top preserves composites (no blueprint node of its own). -/
theorem LaxSystem.topMor_comp (ℓ : Nat) {b b' b'' : (P.tower.chain.obj ℓ).cat.Obj}
    (g : (P.tower.chain.obj ℓ).cat.Hom b' b'') (f : (P.tower.chain.obj ℓ).cat.Hom b b') :
    topMor P σ ℓ ((P.tower.chain.obj ℓ).cat.comp g f)
      = D.cat.comp (topMor P σ ℓ g) (topMor P σ ℓ f) :=
  Eq.trans (congrArg (conj (kappa P σ ℓ b).symm (kappa P σ ℓ b'').symm)
    ((P.cocone.leg ℓ).functor.map_comp g f))
    (conj_comp (kappa P σ ℓ b).symm (kappa P σ ℓ b').symm (kappa P σ ℓ b'').symm _ _).symm

/-- A morphism `φ : b → b'` of `C_ℓ` read in the top is `λ_ℓ(φ)`, through the transports along
`F(r_ℓ b) = λ_ℓ(b)` and `F(r_ℓ b') = λ_ℓ(b')` (no blueprint node of its own). -/
theorem LaxSystem.topMor_spec (ℓ : Nat) {b b' : (P.tower.chain.obj ℓ).cat.Obj}
    (φ : (P.tower.chain.obj ℓ).cat.Hom b b') :
    D.cat.comp (eqToHom (kappa P σ ℓ b')) (topMor P σ ℓ φ)
      = D.cat.comp ((P.cocone.leg ℓ).functor.map φ) (eqToHom (kappa P σ ℓ b)) := by
  refine Eq.trans (D.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp t (D.cat.comp ((P.cocone.leg ℓ).functor.map φ)
    (eqToHom (kappa P σ ℓ b).symm.symm))) (eqToHom_comp_symm (kappa P σ ℓ b'))) ?_
  exact D.cat.id_comp _

/-- The image `F_{<ℓ}(f)` of a morphism `f : a → a'` of `C`, read in the top, is `F(f)`, through
the images under `F` of the transports along `r_ℓ(F_{<ℓ} a) = a` and `r_ℓ(F_{<ℓ} a') = a'`. It
follows from `λ_ℓ ∘ F_{<ℓ} = F`; no blueprint node of its own. -/
theorem LaxSystem.topMor_upTo (ℓ : Nat) {a a' : C.cat.Obj} (f : C.cat.Hom a a') :
    D.cat.comp (F.functor.map (eqToHom (σ.r_upTo ℓ a')))
        (topMor P σ ℓ ((chainUpTo P.tower.chain ℓ).functor.map f))
      = D.cat.comp (F.functor.map f) (F.functor.map (eqToHom (σ.r_upTo ℓ a))) := by
  have h1 : topMor P σ ℓ ((chainUpTo P.tower.chain ℓ).functor.map f)
      = conj (congrArg F.functor.obj (σ.r_upTo ℓ a)).symm
          (congrArg F.functor.obj (σ.r_upTo ℓ a')).symm (F.functor.map f) :=
    conj_map_congr (congrArg GlobularFunctor.functor (P.legUpTo ℓ)) f
      (kappa P σ ℓ _) (kappa P σ ℓ _) (congrArg F.functor.obj (σ.r_upTo ℓ a))
      (congrArg F.functor.obj (σ.r_upTo ℓ a'))
  refine Eq.trans (congrArg (D.cat.comp (F.functor.map (eqToHom (σ.r_upTo ℓ a')))) h1) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp t _)
    (Functor.map_eqToHom F.functor (σ.r_upTo ℓ a'))) ?_
  refine Eq.trans (D.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp t _) (eqToHom_comp_symm _)) ?_
  refine Eq.trans (D.cat.id_comp _) ?_
  exact congrArg (D.cat.comp (F.functor.map f))
    (Functor.map_eqToHom F.functor (σ.r_upTo ℓ a)).symm

/-- Consecutive stages read in the top agree: the image `F_ℓ(φ)` of a morphism `φ` of `C_ℓ`
under the step, read in the top through the stage `ℓ + 1`, is `φ` read through the stage `ℓ`,
through the images under `F` of the transports along `r_{ℓ+1}(F_ℓ b) = r_ℓ b`. It follows from
`λ_{ℓ+1} ∘ F_ℓ = λ_ℓ`; no blueprint node of its own. -/
theorem LaxSystem.topMor_step (ℓ : Nat) {b b' : (P.tower.chain.obj ℓ).cat.Obj}
    (φ : (P.tower.chain.obj ℓ).cat.Hom b b') :
    D.cat.comp (F.functor.map (eqToHom (σ.r_step ℓ b')))
        (topMor P σ (ℓ + 1) ((P.tower.chain.step ℓ).functor.map φ))
      = D.cat.comp (topMor P σ ℓ φ) (F.functor.map (eqToHom (σ.r_step ℓ b))) := by
  have h1 : topMor P σ (ℓ + 1) ((P.tower.chain.step ℓ).functor.map φ)
      = conj ((congrArg F.functor.obj (σ.r_step ℓ b)).trans (kappa P σ ℓ b)).symm
          ((congrArg F.functor.obj (σ.r_step ℓ b')).trans (kappa P σ ℓ b')).symm
          ((P.cocone.leg ℓ).functor.map φ) :=
    conj_map_congr (congrArg GlobularFunctor.functor (P.cocone.leg_step ℓ)) φ
      (kappa P σ (ℓ + 1) _) (kappa P σ (ℓ + 1) _)
      ((congrArg F.functor.obj (σ.r_step ℓ b)).trans (kappa P σ ℓ b))
      ((congrArg F.functor.obj (σ.r_step ℓ b')).trans (kappa P σ ℓ b'))
  refine Eq.trans (congrArg (D.cat.comp (F.functor.map (eqToHom (σ.r_step ℓ b')))) h1) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp t _)
    (Functor.map_eqToHom F.functor (σ.r_step ℓ b'))) ?_
  refine Eq.trans ?_ (congrArg (D.cat.comp _) (Functor.map_eqToHom F.functor (σ.r_step ℓ b))).symm
  refine Eq.trans (D.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp t _) (eqToHom_trans _ _)) ?_
  refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
  refine congrArg (D.cat.comp (eqToHom _)) ?_
  refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
  exact congrArg (D.cat.comp ((P.cocone.leg ℓ).functor.map φ)) (eqToHom_trans _ _).symm

end Top

end HomotopyHypothesis.Model
