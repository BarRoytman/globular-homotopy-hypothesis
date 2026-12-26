import HomotopyHypothesis.Restriction.GlueAction
import HomotopyHypothesis.Restriction.OperationsHom

/-!
# The universal property of a gluing

This file formalizes `thm:glue-universal` of the blueprint section "Gluing models along a
tower" (`sec:models-glue`, chapter/restriction/glue.tex) of the chapter "Restriction and free
models": the universal property of a gluing of a lax system along the tower of a relative
cellular morphism. It also bears out `rem:glue-no-compatibility`.

Let `F : C → D` be a relative cellular morphism with a presentation: a cellular tower
`C = C_0 → C_1 → ⋯` with steps `F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`, with
composites `F_{<ℓ} : C → C_ℓ` of the first steps and inverses `r_ℓ` on objects of the `F_{<ℓ}`. Let
`(X^{(ℓ)}, i_ℓ)` be a lax system along the tower, `X` a model of `D` and `v_ℓ : X^{(ℓ)} → λ_ℓ^* X`
morphisms whose restrictions `F_{<ℓ}^*(v_ℓ)` to the bottom form a colimit cocone of the
restriction of the lax system. Then morphisms of models `X → T` correspond to the compatible
families `f_ℓ : X^{(ℓ)} → λ_ℓ^* T` (`LaxSystem.glue_universal`). Nothing is assumed of `v` beyond
the colimit property of its restriction; in particular `v` need not be compatible
(`rem:glue-no-compatibility`).

The proof, for a compatible family `f`:
1. Its restriction to the bottom is a cocone (`lem:lax-compatible-family-cocone`), so the colimit
   gives a morphism `β : F^* X → F^* T` of models of `C` with `β ∘ F_{<ℓ}^*(v_ℓ) = F_{<ℓ}^*(f_ℓ)`.
2. `β` commutes with the action of every stage read in the top (`glue_comm`): for `φ` in
   `C_ℓ`, `β ∘ X(λ_ℓ φ) = T(λ_ℓ φ) ∘ β`, read between the objects `F(r_ℓ b)`
   (`LaxSystem.topMor`, Restriction/GlueStages.lean). Every element of `F^* X` comes from a
   stage of the restriction (`lem:model-chain-steps-elt`), and there the actions are carried by
   `F_{<s}^*(v_s)` and `F_{<s}^*(f_s)` to restrictions along `λ_ℓ(φ)` (`restrictLeg_act`).
3. So each stage acts on the commuting squares over `β` (`glueSq`), the actions restrict to
   `β̂` on the bottom (`glueSq_upTo`) and agree for consecutive stages (`glueSq_step`); they
   form a cocone in globular extensions, and the top `D` acts on the squares over `β` by a
   morphism `U : D → End(β)` (`def:end-functor-globular`). Its two projections, followed by the
   comparisons `End(F^*X) → End(X)` and `End(F^*T) → End(T)`, are `X̂` and `T̂`, by the
   uniqueness of morphisms out of the colimit `D`.
4. `lem:hom-of-end-square` gives `t : X → T` with `F^* t = β`. Then `λ_ℓ^*(t) ∘ v_ℓ = f_ℓ`,
   because the two sides have equal restrictions along `F_{<ℓ}`, and restriction along `F_{<ℓ}`
   is injective on morphisms of models since `F_{<ℓ}` is surjective on objects
   (`lem:restrict-faithful`). Uniqueness: two such `t` have restrictions along `F` that agree on
   the colimit cocone, and restriction along `F` is injective on morphisms of models, `F` being
   surjective on objects (`thm:rel-cellular-bijective`).

## Background

Recall from Prerequisites/EndSquare.lean that `endSquareCat β`, for a morphism of presheaves
`β : X₁ → X₂`, is the category `End(β)` with the objects of the base and, as morphisms
`a → a'`, the commuting squares: pairs of functions `u₁ : X₁(a') → X₁(a)` and
`u₂ : X₂(a') → X₂(a)` with `β ∘ u₁ = u₂ ∘ β`; `endSquareFunctor β` is `β̂ : f ↦ (X₁(f), X₂(f))`.
From Restriction/EndExtension.lean, `endSquareExt β` is `End(β)` as a globular extension for
a morphism of models, with projections `endSquareFstGlobular β`, `endSquareSndGlobular β`, and
`restrictEndGlobular F Y : End(F^*Y) → End(Y)` the comparison.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

section Squares

variable (P : RelCellular F) (σ : ObjSect P.tower.chain) (S : LaxSystem P.tower.chain)

/-- The restriction to the bottom of a family of morphisms out of the lax system carries the
action of a stage to the restriction map along the morphism read in the top. Let
`w_ℓ : X^{(ℓ)} → λ_ℓ^* Z` be morphisms of models, `ℓ ≤ s`, `φ : b → b'` in `C_ℓ` and
`x ∈ X^{(s)}(F_{<s}(r_ℓ b'))`. Then `F_{<s}^*(w_s)(X^{(s)}(φ_s)(x)) = Z(λ_ℓ φ)(F_{<s}^*(w_s)(x))`,
with `λ_ℓ(φ)` read between `F(r_ℓ b)` and `F(r_ℓ b')` (`topMor`). The proof uses the
naturality of `w_s` at `φ_s` and `topMor_square`. No blueprint node of its own: it is a step of
the proof of `thm:glue-universal`. -/
theorem LaxSystem.restrictLeg_act {Z : Mod D}
    (w : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) Z)) {ℓ s : Nat} (h : ℓ ≤ s)
    {b b' : (P.tower.chain.obj ℓ).cat.Obj} (φ : (P.tower.chain.obj ℓ).cat.Hom b b')
    (x : (S.restrictObj s).val.obj (σ.r ℓ b')) :
    (S.restrictLeg P w s).app _ (S.act σ h φ x)
      = Z.val.restrict (topMor P σ ℓ φ) ((S.restrictLeg P w s).app _ x) := by
  refine Eq.trans (eqToHom_restrictModel_app (P.legUpTo s) Z _ _) ?_
  refine Eq.trans ?_ (congrArg (Z.val.restrict (topMor P σ ℓ φ))
    (eqToHom_restrictModel_app (P.legUpTo s) Z _ _)).symm
  refine Eq.trans (congrArg (Z.val.restrict (eqToHom _)) ((w s).naturality (σ.psi h φ) x)) ?_
  refine Eq.trans (Z.val.restrict_comp _ _ _).symm ?_
  refine Eq.trans ?_ (Z.val.restrict_comp _ _ _)
  exact congrArg (fun t => Z.val.restrict t ((w s).app _ x)) (topMor_square P σ h φ)

variable {X T : Mod D}
  (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
    (restrictModel (P.cocone.leg ℓ) X))
  (f : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
    (restrictModel (P.cocone.leg ℓ) T))
  (β : (modelCat C).Hom (restrictModel F X) (restrictModel F T))

/-- Suppose that the restrictions of `v` to the bottom form a colimit cocone, and let
`β : F^* X → F^* T` be a morphism of models that carries the restrictions of `v` to those of
`f`. Then `β` commutes with the action of the stages read in the top:
`β(X(λ_ℓ φ)(y)) = T(λ_ℓ φ)(β(y))` for `φ` in `C_ℓ`. The element `y` is `F_{<m}^*(v_m)(x)` for some
stage `m` (`lem:model-chain-steps-elt`), hence `F_{<m+ℓ}^*(v_{m+ℓ})` of `x` climbed to the stage
`m + ℓ`; there `restrictLeg_act`, for `v` and for `f`, carries the action of `φ` to both sides.
No blueprint node of its own: it is step 2 of the proof of `thm:glue-universal`. -/
theorem LaxSystem.glue_comm (hX : IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v))
    (hβ : ∀ ℓ : Nat, (modelCat C).comp β (S.restrictLeg P v ℓ) = S.restrictLeg P f ℓ) (ℓ : Nat)
    {b b' : (P.tower.chain.obj ℓ).cat.Obj} (φ : (P.tower.chain.obj ℓ).cat.Hom b b')
    (y : (restrictModel F X).val.obj (σ.r ℓ b')) :
    β.app _ (X.val.restrict (topMor P σ ℓ φ) y)
      = T.val.restrict (topMor P σ ℓ φ) (β.app _ y) := by
  refine Exists.elim (hX.exists_leg_elt _ y) (fun m hm => Exists.elim hm (fun x hx => ?_))
  have hy : (S.restrictLeg P v (m + ℓ)).app _ ((chainUp (C := modelCat C) S.restrictObj
      S.restrictStep (Nat.le_add_right m ℓ)).app _ x) = y :=
    Eq.trans (congrArg (fun t : (modelCat C).Hom (S.restrictObj m) (restrictModel F X) =>
      t.app _ x) (leg_comp_chainUp hX.leg_step (Nat.le_add_right m ℓ))) hx
  refine Eq.subst (motive := fun y => β.app _ (X.val.restrict (topMor P σ ℓ φ) y)
    = T.val.restrict (topMor P σ ℓ φ) (β.app _ y)) hy ?_
  have hb : ∀ z, β.app _ ((S.restrictLeg P v (m + ℓ)).app (σ.r ℓ b) z)
      = (S.restrictLeg P f (m + ℓ)).app _ z :=
    fun z => congrArg (fun t : (modelCat C).Hom (S.restrictObj (m + ℓ)) (restrictModel F T) =>
      t.app _ z) (hβ (m + ℓ))
  have hb' : ∀ z, β.app _ ((S.restrictLeg P v (m + ℓ)).app (σ.r ℓ b') z)
      = (S.restrictLeg P f (m + ℓ)).app _ z :=
    fun z => congrArg (fun t : (modelCat C).Hom (S.restrictObj (m + ℓ)) (restrictModel F T) =>
      t.app _ z) (hβ (m + ℓ))
  refine Eq.trans (congrArg (β.app _)
    (S.restrictLeg_act P σ v (Nat.le_add_left ℓ m) φ _).symm) ?_
  refine Eq.trans (hb _) ?_
  refine Eq.trans (S.restrictLeg_act P σ f (Nat.le_add_left ℓ m) φ _) ?_
  exact congrArg (T.val.restrict (topMor P σ ℓ φ)) (hb' _).symm

variable (hX : IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v))
  (hβ : ∀ ℓ : Nat, (modelCat C).comp β (S.restrictLeg P v ℓ) = S.restrictLeg P f ℓ)

/-- The action of the stage `C_ℓ` on the commuting squares over `β`: the functor
`C_ℓ → End(β)`, `b ↦ r_ℓ b`, sending `φ` to the pair of restriction maps of `X` and of `T` along
`λ_ℓ(φ)` read in the top, a commuting square over `β` by `glue_comm`. No blueprint node of its
own: it is step 3 of the proof of `thm:glue-universal`. -/
noncomputable def LaxSystem.glueSq (ℓ : Nat) :
    Functor (P.tower.chain.obj ℓ).cat (endSquareCat (X₁ := (restrictModel F X).val)
      (X₂ := (restrictModel F T).val) β) where
  obj b := σ.r ℓ b
  map φ := ⟨X.val.restrict (topMor P σ ℓ φ), T.val.restrict (topMor P σ ℓ φ),
    S.glue_comm P σ v f β hX hβ ℓ φ⟩
  map_id b := EndSquare.ext
    (funext (fun x => Eq.trans (congrArg (fun t => X.val.restrict t x) (topMor_id P σ ℓ b))
      (X.val.restrict_id _ x)))
    (funext (fun x => Eq.trans (congrArg (fun t => T.val.restrict t x) (topMor_id P σ ℓ b))
      (T.val.restrict_id _ x)))
  map_comp g h := EndSquare.ext
    (funext (fun x => Eq.trans (congrArg (fun t => X.val.restrict t x) (topMor_comp P σ ℓ g h))
      (X.val.restrict_comp _ _ x)))
    (funext (fun x => Eq.trans (congrArg (fun t => T.val.restrict t x) (topMor_comp P σ ℓ g h))
      (T.val.restrict_comp _ _ x)))

/-- The action of the stage `C_ℓ` on the commuting squares over `β` restricts to `β̂` along
`F_{<ℓ}`: the image `F_{<ℓ}(f)` of a morphism of `C` read in the top is `F(f)` (`topMor_upTo`),
and transport morphisms in `End(β)` are pairs of transport morphisms (`endSquareCat_eqToHom`).
No blueprint node of its own: it is step 3 of the proof of `thm:glue-universal`. -/
theorem LaxSystem.glueSq_upTo (ℓ : Nat) :
    Functor.comp (S.glueSq P σ v f β hX hβ ℓ) (chainUpTo P.tower.chain ℓ).functor
      = endSquareFunctor β := by
  refine Functor.ext_eqToHom _ _ (fun a => σ.r_upTo ℓ a) (fun {a a'} g => ?_)
  refine Eq.trans (congrArg (fun t => (endSquareCat β).comp t _)
    (endSquareCat_eqToHom (X₁ := (restrictModel F X).val) (X₂ := (restrictModel F T).val) β
      (σ.r_upTo ℓ a'))) ?_
  refine Eq.trans ?_ (congrArg (fun t => (endSquareCat β).comp _ t)
    (endSquareCat_eqToHom (X₁ := (restrictModel F X).val) (X₂ := (restrictModel F T).val) β
      (σ.r_upTo ℓ a))).symm
  refine EndSquare.ext (funext (fun x => ?_)) (funext (fun x => ?_))
  · refine Eq.trans (X.val.restrict_comp _ _ x).symm ?_
    refine Eq.trans ?_ (X.val.restrict_comp _ _ x)
    exact congrArg (fun t => X.val.restrict t x) (topMor_upTo P σ ℓ g)
  · refine Eq.trans (T.val.restrict_comp _ _ x).symm ?_
    refine Eq.trans ?_ (T.val.restrict_comp _ _ x)
    exact congrArg (fun t => T.val.restrict t x) (topMor_upTo P σ ℓ g)

/-- The actions of consecutive stages on the commuting squares over `β` agree: the action of
the stage `ℓ + 1` composed with `F_ℓ` is the action of the stage `ℓ`. It follows from
`topMor_step` and `endSquareCat_eqToHom`. No blueprint node of its own: it is step 3 of the
proof of `thm:glue-universal`. -/
theorem LaxSystem.glueSq_step (ℓ : Nat) :
    Functor.comp (S.glueSq P σ v f β hX hβ (ℓ + 1)) (P.tower.chain.step ℓ).functor
      = S.glueSq P σ v f β hX hβ ℓ := by
  refine Functor.ext_eqToHom _ _ (fun b => σ.r_step ℓ b) (fun {b b'} φ => ?_)
  refine Eq.trans (congrArg (fun t => (endSquareCat β).comp t _)
    (endSquareCat_eqToHom (X₁ := (restrictModel F X).val) (X₂ := (restrictModel F T).val) β
      (σ.r_step ℓ b'))) ?_
  refine Eq.trans ?_ (congrArg (fun t => (endSquareCat β).comp _ t)
    (endSquareCat_eqToHom (X₁ := (restrictModel F X).val) (X₂ := (restrictModel F T).val) β
      (σ.r_step ℓ b))).symm
  refine EndSquare.ext (funext (fun x => ?_)) (funext (fun x => ?_))
  · refine Eq.trans (X.val.restrict_comp _ _ x).symm ?_
    refine Eq.trans ?_ (X.val.restrict_comp _ _ x)
    exact congrArg (fun t => X.val.restrict t x) (topMor_step P σ ℓ φ)
  · refine Eq.trans (T.val.restrict_comp _ _ x).symm ?_
    refine Eq.trans ?_ (T.val.restrict_comp _ _ x)
    exact congrArg (fun t => T.val.restrict t x) (topMor_step P σ ℓ φ)

end Squares

/-- **The universal property of a gluing** (blueprint `thm:glue-universal`). Let `F : C → D`
be a relative cellular morphism with a presentation `P`: a cellular tower `C = C_0 → C_1 → ⋯`
with steps `F_ℓ` and a colimit cocone `λ_ℓ : C_ℓ → D` with `λ_0 = F`. Let `S` be a lax system
along the tower (`def:lax-system`), `X` a model of `D` and `v_ℓ : X^{(ℓ)} → λ_ℓ^* X` morphisms of
models whose restrictions `F_{<ℓ}^*(v_ℓ) : F_{<ℓ}^* X^{(ℓ)} → F^* X` form a colimit cocone of the
restriction of `S` to the bottom. Then for every model `T` of `D` and every compatible family
`f_ℓ : X^{(ℓ)} → λ_ℓ^* T` (`def:lax-compatible-family`) there is exactly one morphism of models
`t : X → T` with `λ_ℓ^*(t) ∘ v_ℓ = f_ℓ` for every `ℓ`. The family `v` need not be compatible
(`rem:glue-no-compatibility`). The models written `X` and `T` here are written `Z` and `W` in
the blueprint. -/
theorem LaxSystem.glue_universal (P : RelCellular F) (S : LaxSystem P.tower.chain) {X : Mod D}
    (v : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) X))
    (hX : IsChainColimit S.restrictObj S.restrictStep (S.restrictLeg P v)) (T : Mod D)
    (f : (ℓ : Nat) → (modelCat (P.tower.chain.obj ℓ)).Hom (S.obj ℓ)
      (restrictModel (P.cocone.leg ℓ) T))
    (hf : S.IsCompatible P f) :
    ∃ t : (modelCat D).Hom X T,
      (∀ ℓ : Nat, (modelCat _).comp (restrictModelHom (P.cocone.leg ℓ) t) (v ℓ) = f ℓ) ∧
        ∀ t' : (modelCat D).Hom X T,
          (∀ ℓ : Nat, (modelCat _).comp (restrictModelHom (P.cocone.leg ℓ) t') (v ℓ) = f ℓ) →
            t' = t := by
  -- the morphism of restrictions to the bottom, from the colimit
  refine Exists.elim (hX.desc (restrictModel F T) (S.restrictLeg P f) (S.restrictLeg_step P hf))
    (fun β hβ => ?_)
  let σ := P.tower.objSect
  -- the stages act on the squares over `β`, and so does the top
  let W : (ℓ : Nat) → GlobularFunctor (P.tower.chain.obj ℓ) (endSquareExt β) := fun ℓ =>
    globularOfEndSquare β (S.glueSq P σ v f β hX hβ ℓ) (chainUpTo P.tower.chain ℓ)
      (S.glueSq_upTo P σ v f β hX hβ ℓ)
  let cW : P.tower.chain.CoconeAt (C := extCat) (endSquareExt β) :=
    ⟨W, fun ℓ => GlobularFunctor.ext (S.glueSq_step P σ v f β hX hβ ℓ)⟩
  let U := P.isColimit.desc cW
  have hU : ∀ ℓ : Nat, GlobularFunctor.comp U (P.cocone.leg ℓ) = W ℓ := P.isColimit.desc_leg cW
  have hUF : Functor.comp U.functor F.functor = endSquareFunctor β := by
    have h0 := hU 0
    rw [P.leg_zero] at h0
    exact Eq.trans (congrArg GlobularFunctor.functor h0) (S.glueSq_upTo P σ v f β hX hβ 0)
  -- its two projections are `X̂` and `T̂`, by the uniqueness of factorizations through `D`
  have h₁ : GlobularFunctor.comp (restrictEndGlobular F X)
      (GlobularFunctor.comp (endSquareFstGlobular β) U) = endGlobular X := by
    refine P.isColimit.hom_ext _ _ (fun ℓ => GlobularFunctor.ext ?_)
    refine Eq.trans (congrArg (fun G : GlobularFunctor (P.tower.chain.obj ℓ) (endSquareExt β) =>
      Functor.comp (restrictEndFunctor F X.val) (Functor.comp (endSquareFst β) G.functor))
      (hU ℓ)) ?_
    refine Functor.ext_eqToHom _ _ (fun b => kappa P σ ℓ b)
      (fun {b b'} φ => funext (fun z => ?_))
    show X.val.restrict (topMor P σ ℓ φ) (eqToHom (C := endCat X.val) (kappa P σ ℓ b') z)
      = eqToHom (C := endCat X.val) (kappa P σ ℓ b)
          (X.val.restrict ((P.cocone.leg ℓ).functor.map φ) z)
    refine Eq.trans (congrArg (X.val.restrict (topMor P σ ℓ φ))
      (congrFun (endCat_eqToHom X.val (kappa P σ ℓ b')) z)) ?_
    refine Eq.trans ?_ (congrFun (endCat_eqToHom X.val (kappa P σ ℓ b)) _).symm
    refine Eq.trans (X.val.restrict_comp _ _ z).symm ?_
    refine Eq.trans ?_ (X.val.restrict_comp _ _ z)
    exact congrArg (fun u => X.val.restrict u z) (topMor_spec P σ ℓ φ)
  have h₂ : GlobularFunctor.comp (restrictEndGlobular F T)
      (GlobularFunctor.comp (endSquareSndGlobular β) U) = endGlobular T := by
    refine P.isColimit.hom_ext _ _ (fun ℓ => GlobularFunctor.ext ?_)
    refine Eq.trans (congrArg (fun G : GlobularFunctor (P.tower.chain.obj ℓ) (endSquareExt β) =>
      Functor.comp (restrictEndFunctor F T.val) (Functor.comp (endSquareSnd β) G.functor))
      (hU ℓ)) ?_
    refine Functor.ext_eqToHom _ _ (fun b => kappa P σ ℓ b)
      (fun {b b'} φ => funext (fun z => ?_))
    show T.val.restrict (topMor P σ ℓ φ) (eqToHom (C := endCat T.val) (kappa P σ ℓ b') z)
      = eqToHom (C := endCat T.val) (kappa P σ ℓ b)
          (T.val.restrict ((P.cocone.leg ℓ).functor.map φ) z)
    refine Eq.trans (congrArg (T.val.restrict (topMor P σ ℓ φ))
      (congrFun (endCat_eqToHom T.val (kappa P σ ℓ b')) z)) ?_
    refine Eq.trans ?_ (congrFun (endCat_eqToHom T.val (kappa P σ ℓ b)) _).symm
    refine Eq.trans (T.val.restrict_comp _ _ z).symm ?_
    refine Eq.trans ?_ (T.val.restrict_comp _ _ z)
    exact congrArg (fun u => T.val.restrict u z) (topMor_spec P σ ℓ φ)
  -- the morphism of the top, by `lem:hom-of-end-square` (`U(F a) = a` from `U ∘ F = β̂`)
  refine Exists.elim (exists_hom_of_endSquare β U (fun a => Functor.obj_eq_of_eq hUF a) h₁ h₂)
    (fun α hα => ⟨α, fun ℓ => ?_, ?_⟩)
  · -- restriction along `F_{<ℓ}` is injective, `F_{<ℓ}` being surjective on objects
    refine restrictModelHom_injective (F := chainUpTo P.tower.chain ℓ)
      (fun b => ⟨σ.r ℓ b, σ.upTo_r ℓ b⟩) _ _ ?_
    refine eqToHom_comp_inj (C := modelCat C)
      (congrArg (fun G => restrictModel G T) (P.legUpTo ℓ)) _ _ ?_
    refine Eq.trans (S.restrictLeg_comp P v α ℓ).symm ?_
    refine Eq.trans (congrArg (fun u => (modelCat C).comp u (S.restrictLeg P v ℓ)) hα) ?_
    exact hβ ℓ
  · intro t' ht'
    refine restrictModelHom_injective (IsRelativeCellular.obj_surjective ⟨P⟩) _ _ ?_
    refine Eq.trans ?_ hα.symm
    refine hX.hom_ext (restrictModel F T) _ _ (fun ℓ => ?_)
    refine Eq.trans (S.restrictLeg_comp P v t' ℓ) ?_
    refine Eq.trans (congrArg (fun w => S.restrictLeg P w ℓ) (funext ht')) ?_
    exact (hβ ℓ).symm

end HomotopyHypothesis.Model
