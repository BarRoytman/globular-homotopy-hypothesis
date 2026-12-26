import HomotopyHypothesis.Prerequisites.PresheafRestrict
import HomotopyHypothesis.Prerequisites.ChainSteps
import HomotopyHypothesis.Globular.RestrictCell
import HomotopyHypothesis.Models.Attach
import HomotopyHypothesis.Models.ChainColimit
import HomotopyHypothesis.Prerequisites.ChainColimitUnique

/-!
# Restriction of models

This file formalizes the blueprint section "Restriction of models"
(`sec:models-restriction`, chapter/restriction/restrict.tex) of the chapter "Restriction and
free models": `lem:model-restrict-iff`, `def:restrict-model`, `lem:restrict-faithful`,
`def:cell-data-restrict`, `thm:restrict-chain-colimit` and `rem:restrict-transport-encoding`.

For a morphism `F : C → D` of globular extensions and a presheaf `Y` on `D`, the
restriction `F^*Y` (Prerequisites/PresheafRestrict.lean) is a model of `C` if and only if
`Y` is a model of `D` (`isModel_restrictAlong_iff`). `F` carries every colimit cocone of a
table diagram of `C` to a colimit of the same table in `D`, and the condition for `F^*Y` at
the cocone is the condition for `Y` at its image; so `F^*Y` is a model when `Y` is.
Conversely, at a table `T`, compare a colimit cocone `d` of `T` in `D` with the image of a
colimit cocone of `T` in `C` (which exists, `C` being a globular extension); the two are
isomorphic compatibly with the legs, and being sent to a limit survives that
(`Presheaf.SendsToLimit.of_iso`). So restriction is a functor `F^* : Mod(D) → Mod(C)`
(`restrictModel`, `restrictModelHom`, `restrictFunctor`), and cell data on `Y` restrict to
cell data on `F^*Y` with the same indices and dimensions (`CellData.restrictAlong`). When
`F` is surjective on objects, `F^*` is faithful (`restrictModelHom_injective`): every
component of a morphism of models of `D` is a component of its restriction.

Restriction of models preserves colimits of chains (`isChainColimit_restrict`): if `d` is a
colimit cocone in models of `D` of a chain `X^{(0)} → X^{(1)} → ⋯`, then the restricted legs are a
colimit cocone in models of `C` of the chain of the restrictions `F^*X^{(n)}`, given by its
stages and steps. The mediating morphism to a cocone `e` is read off the objectwise colimit
`X^{(∞)}` of the chain (`modelChainColim`), whose class `[n, x]` goes to `e_n(x)`, transported
along the isomorphism `X^{(∞)} ≅ Y` under the legs; it is unique because every element of
`X^{(∞)}` is a class.

Later files compute with these definitions as they stand: `(restrictModel F Y).val` is
`Y.val.restrictAlong F.functor`, the component of `restrictModelHom F u` at `c` is
`u.app (F.obj c)`, `restrictFunctor F` maps by `restrictModelHom F`, and restriction along an
identity or along a composite is again a restriction (`restrictModel_id`,
`restrictModel_comp`), all by definition. Restrictions along equal morphisms are related by
transports (`eqToHom_restrictModel_app`, `restrictModelHom_eqToHom`), which are invisible on
paper. `rem:restrict-transport-encoding` explains them; they have no blueprint node of their
own.

The proof of `isModel_restrictAlong_iff` works over a variable functor `I` from the globes
with an equation `F ∘ ι_C = I`, eliminated by substitution, so that the image of a cocone on
`ι_C ∘ T` is a cocone on `I ∘ T` (`isModel_restrictAlong_aux`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

/-- The model condition at one table, for `Y` on `D` and for `F^*Y` on `C`, over a functor `I`
from the globes equal to `F ∘ ι_C`. Suppose that `F` carries colimit cocones of the diagram of
the table `T` in `C` to colimit cocones. Then `F^*Y` sends every colimit cocone of the diagram of
`T` in `C` to a limit if and only if `Y` sends every colimit cocone of the diagram `I ∘ T` in `D`
to a limit. For the direction from `F^*Y` to `Y`: the diagram of `T` in `C` has a colimit cocone
`c₀`, `C` being a globular extension, and the image of `c₀` is isomorphic, compatibly with the
legs, to every colimit cocone of `I ∘ T` (`Presheaf.SendsToLimit.of_iso`). No blueprint node of
its own: it is the core of the proof of `lem:model-restrict-iff`. -/
theorem isModel_restrictAlong_aux {C D : GlobularExtension} (F : Functor C.cat D.cat)
    (Y : Presheaf D.cat) (T : Table) (I : Functor Globe.category D.cat)
    (h : Functor.comp F C.incl = I)
    (hpres : ∀ c : Cocone (Functor.comp C.incl T.functor), IsColimit c →
      IsColimit (Cocone.map F c)) :
    (∀ c : Cocone (Functor.comp C.incl T.functor), IsColimit c →
        (Y.restrictAlong F).SendsToLimit c) ↔
      (∀ d : Cocone (Functor.comp I T.functor), IsColimit d → Y.SendsToLimit d) := by
  subst h
  refine Iff.intro (fun hC d hd => ?_) (fun hD c hc => hD (Cocone.map F c) (hpres c hc))
  refine Exists.elim (C.table_colimit T) (fun c₀ hc₀ => ?_)
  have h₀ : Y.SendsToLimit (Cocone.map F c₀) := hC c₀ hc₀
  refine Exists.elim (IsColimit.exists_iso_leg (hpres c₀ hc₀) hd) (fun e he => ?_)
  exact h₀.of_iso e he

/-- **Models and restriction** (blueprint `lem:model-restrict-iff`). Let `F : C → D` be a
morphism of globular extensions and `Y` a presheaf on `D`. Then the restriction `F^*Y` is a
model of `C` if and only if `Y` is a model of `D`. At each table the proof applies
`isModel_restrictAlong_aux` with `I = ι_D`, the equation `F ∘ ι_C = ι_D` of `F`, and the
preservation of table colimits by `F`. -/
theorem isModel_restrictAlong_iff {C D : GlobularExtension} (F : GlobularFunctor C D)
    (Y : Presheaf D.cat) : IsModel C (Y.restrictAlong F.functor) ↔ IsModel D Y := by
  refine Iff.intro (fun hC T => ?_) (fun hD T => ?_)
  · exact (isModel_restrictAlong_aux F.functor Y T D.incl F.globes (F.preserves T)).mp (hC T)
  · exact (isModel_restrictAlong_aux F.functor Y T D.incl F.globes (F.preserves T)).mpr (hD T)

/-- **Restriction of models**, on objects (blueprint `def:restrict-model`). The restriction
`F^*Y` of a model `Y` of `D` along a morphism `F : C → D` of globular extensions, a model of `C`
by `lem:model-restrict-iff`. -/
def restrictModel {C D : GlobularExtension} (F : GlobularFunctor C D) (Y : Mod D) : Mod C :=
  ⟨Y.val.restrictAlong F.functor, (isModel_restrictAlong_iff F Y.val).mpr Y.property⟩

/-- The underlying presheaf of `F^*Y` is the restriction of the underlying presheaf of `Y`. It
holds by definition and has no blueprint node of its own. -/
theorem restrictModel_val {C D : GlobularExtension} (F : GlobularFunctor C D) (Y : Mod D) :
    (restrictModel F Y).val = Y.val.restrictAlong F.functor := rfl

/-- **Restriction of models**, on morphisms (blueprint `def:restrict-model`). The restriction
`F^*u : F^*Y → F^*W` of a morphism of models `u : Y → W`, whose component at `c` is `u_{F c}`. -/
def restrictModelHom {C D : GlobularExtension} (F : GlobularFunctor C D) {Y W : Mod D}
    (u : (modelCat D).Hom Y W) : (modelCat C).Hom (restrictModel F Y) (restrictModel F W) :=
  PresheafHom.restrictAlong F.functor u

/-- The components of `F^*u` are `(F^*u)_c = u_{F c}`. This holds by definition and has no
blueprint node of its own. -/
theorem restrictModelHom_app {C D : GlobularExtension} (F : GlobularFunctor C D) {Y W : Mod D}
    (u : (modelCat D).Hom Y W) (c : C.cat.Obj) (y : Y.val.obj (F.obj c)) :
    (restrictModelHom F u).app c y = u.app (F.obj c) y := rfl

/-- **Restriction of models**, as a functor `F^* : Mod(D) → Mod(C)` (blueprint
`def:restrict-model`). Its laws hold by definition, since restriction of morphisms of presheaves
preserves identities and composites by definition. Restricting an isomorphism `e` is
`(restrictFunctor F).mapIso e`, whose forward morphism is `restrictModelHom F e.hom`
(`rem:restrict-transport-encoding`). -/
def restrictFunctor {C D : GlobularExtension} (F : GlobularFunctor C D) :
    Functor (modelCat D) (modelCat C) where
  obj := restrictModel F
  map := restrictModelHom F
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction preserves composites: `F^*(v ∘ u) = F^*v ∘ F^*u`, by definition (no blueprint
node of its own). -/
theorem restrictModelHom_comp {C D : GlobularExtension} (F : GlobularFunctor C D)
    {Y W V : Mod D} (v : (modelCat D).Hom W V) (u : (modelCat D).Hom Y W) :
    restrictModelHom F ((modelCat D).comp v u)
      = (modelCat C).comp (restrictModelHom F v) (restrictModelHom F u) := rfl

/-- Restriction preserves identities: `F^*(id_Y) = id_{F^*Y}`, by definition (no blueprint node
of its own). -/
theorem restrictModelHom_id {C D : GlobularExtension} (F : GlobularFunctor C D) (Y : Mod D) :
    restrictModelHom F ((modelCat D).id Y) = (modelCat C).id (restrictModel F Y) := rfl

/-- **Restriction along a morphism surjective on objects is faithful** (blueprint
`lem:restrict-faithful`). Let `F : E → E'` be a morphism of globular extensions that is
surjective on objects. If two morphisms of models `α, α' : Y₁ → Y₂` of `E'` have `F^*α = F^*α'`,
then `α = α'`, since every component of `α` is a component `α_{F a}` of `F^*α`. -/
theorem restrictModelHom_injective {E E' : GlobularExtension} {F : GlobularFunctor E E'}
    (hF : Function.Surjective F.functor.obj) {Y₁ Y₂ : Mod E'}
    (α α' : (modelCat E').Hom Y₁ Y₂) (h : restrictModelHom F α = restrictModelHom F α') :
    α = α' := by
  refine PresheafHom.ext (fun b y => ?_)
  refine Exists.elim (hF b) (fun a ha => ?_)
  subst ha
  exact congrFun (congrFun (congrArg PresheafHom.app h) a) y

/-- **Restriction of cell data** (blueprint `def:cell-data-restrict`). Cell data `K` on a
presheaf `Y` on `D` give cell data on `F^*Y` with the same indices and dimensions, and with the
boundary data of `K` read as boundary data of `F^*Y` (`Presheaf.bdryToRestrict`). -/
def CellData.restrictAlong {C D : GlobularExtension} (F : GlobularFunctor C D)
    {Y : Presheaf D.cat} (K : CellData Y) : CellData (Y.restrictAlong F.functor) where
  Index := K.Index
  dim := K.dim
  bdry a := Y.bdryToRestrict F (K.dim a) (K.bdry a)

/-- The boundary data of the restricted cell data are the boundary data of `K` read in `F^*Y`.
This holds by definition and has no blueprint node of its own. -/
theorem CellData.restrictAlong_bdry {C D : GlobularExtension} (F : GlobularFunctor C D)
    {Y : Presheaf D.cat} (K : CellData Y) (a : K.Index) :
    (K.restrictAlong F).bdry a = Y.bdryToRestrict F (K.dim a) (K.bdry a) := rfl

/-- Restriction along the identity is the identity, by definition (no blueprint node of its
own; `rem:restrict-transport-encoding`). -/
theorem restrictModel_id {E : GlobularExtension} (Y : Mod E) :
    restrictModel (GlobularFunctor.id E) Y = Y := rfl

/-- Restriction along a composite `G ∘ F` is restriction along `G` followed by restriction
along `F`, by definition (no blueprint node of its own; `rem:restrict-transport-encoding`). -/
theorem restrictModel_comp {B C D : GlobularExtension} (G : GlobularFunctor C D)
    (F : GlobularFunctor B C) (Y : Mod D) :
    restrictModel (GlobularFunctor.comp G F) Y = restrictModel F (restrictModel G Y) := rfl

/-- The transport between the restrictions of a model `T` along equal morphisms `G = G'`,
evaluated at an element, is the restriction map of `T` along the transport morphism of the
equation `G'(a) = G(a)`. Once `G = G'` is eliminated by substitution, both sides are the element
itself. No blueprint node of its own (`rem:restrict-transport-encoding`). -/
theorem eqToHom_restrictModel_app {A B : GlobularExtension} {G G' : GlobularFunctor A B}
    (h : G = G') (T : Mod B) (a : A.cat.Obj) (z : (restrictModel G T).val.obj a) :
    (eqToHom (C := modelCat A) (congrArg (fun H => restrictModel H T) h)).app a z
      = T.val.restrict
          (eqToHom (Functor.obj_eq_of_eq (congrArg GlobularFunctor.functor h) a).symm) z := by
  subst h
  exact (T.val.restrict_id _ z).symm

/-- Restriction of a morphism of models `u : Z → Z'` along equal morphisms `G = G'` commutes
with the transports `τ` between the restrictions: `τ_{Z'} ∘ G^*u = G'^*u ∘ τ_Z`. Once `G = G'` is
eliminated by substitution, both transports are identities. No blueprint node of its own
(`rem:restrict-transport-encoding`). -/
theorem restrictModelHom_eqToHom {A B : GlobularExtension} {G G' : GlobularFunctor A B}
    (h : G = G') {Z Z' : Mod B} (u : (modelCat B).Hom Z Z') :
    (modelCat A).comp (eqToHom (C := modelCat A) (congrArg (fun H => restrictModel H Z') h))
        (restrictModelHom G u)
      = (modelCat A).comp (restrictModelHom G' u)
          (eqToHom (C := modelCat A) (congrArg (fun H => restrictModel H Z) h)) := by
  subst h
  exact Eq.trans ((modelCat A).id_comp _) ((modelCat A).comp_id _).symm

/-- **Restriction preserves colimits of chains of models** (blueprint
`thm:restrict-chain-colimit`). Let `G : C → D` be a morphism of globular extensions and `d` a
colimit cocone, in models of `D` and with vertex `Y`, of a chain `X^{(0)} → X^{(1)} → ⋯` of models
of `D`. Then the restricted legs `G^*d_n : G^*X^{(n)} → G^*Y` are a colimit cocone, in models of
`C`, of the chain with stages `G^*X^{(n)}` and the restricted steps. The cocone equations are
those of `d`, restricted. For a cocone `e` with vertex `W`, let `φ : Y ≅ X^{(∞)}` be the
isomorphism under the legs with the objectwise colimit `X^{(∞)}`, and `m₀ : G^*X^{(∞)} → W` the
morphism sending the equivalence class `[n, x]` to `e_n(x)`; then `m₀ ∘ G^*φ` is a mediating
morphism. A mediating morphism `m'` satisfies `m' ∘ G^*(φ⁻¹) = m₀`, since both send `[n, x]` to
`e_n(x)`; so `m' = m₀ ∘ G^*φ`. The morphism and the cocone written `G` and `d` here are written
`F` and `γ` in the blueprint. -/
theorem isChainColimit_restrict {C D : GlobularExtension} (G : GlobularFunctor C D) {X : Mod D}
    {c : ChainFrom (modelCat D) X} {Y : Mod D} {d : c.CoconeAt Y} (hd : d.IsColimit) :
    IsChainColimit (fun n => restrictModel G (c.obj n)) (fun n => restrictModelHom G (c.step n))
      (fun n => restrictModelHom G (d.leg n)) := by
  refine ⟨fun n => congrArg (restrictModelHom G) (d.leg_step n), fun W e he => ?_⟩
  refine Exists.elim (ChainFrom.CoconeAt.IsColimit.exists_iso_leg hd (modelChainCocone_isColimit c))
    (fun φ hφ => ?_)
  let m₀ : (modelCat C).Hom (restrictModel G (modelChainColim c)) W :=
    { app := fun a => Quot.lift (fun u => (e u.1).app a u.2) (by
        intro u v huv
        cases huv with
        | next n x => exact (congrArg (fun t : (modelCat C).Hom _ W => t.app a x) (he n)).symm)
      naturality := fun {a b} f q => by
        induction q using Quot.ind with
        | mk u => exact (e u.1).naturality f u.2 }
  have hφinv : ∀ n : Nat, (modelCat D).comp φ.inv ((modelChainCocone c).leg n) = d.leg n :=
    fun n => Eq.trans (congrArg (fun t => (modelCat D).comp φ.inv t) (hφ n).symm)
      (Eq.trans ((modelCat D).assoc _ _ _).symm
        (Eq.trans (congrArg (fun t => (modelCat D).comp t (d.leg n)) φ.inv_hom)
          ((modelCat D).id_comp _)))
  refine ⟨(modelCat C).comp m₀ (restrictModelHom G φ.hom), fun n => ?_, fun m' hm' => ?_⟩
  · exact PresheafHom.ext (fun a x => congrArg (m₀.app a)
      (congrArg (fun t : (modelCat D).Hom _ _ => t.app (G.obj a) x) (hφ n)))
  · have h₀ : (modelCat C).comp m' (restrictModelHom G φ.inv) = m₀ := by
      refine PresheafHom.ext (fun a q => ?_)
      induction q using Quot.ind with
      | mk u =>
        show m'.app a (φ.inv.app (G.obj a) (((modelChainCocone c).leg u.1).app (G.obj a) u.2))
          = (e u.1).app a u.2
        refine Eq.trans (congrArg (m'.app a)
          (congrArg (fun t : (modelCat D).Hom _ _ => t.app (G.obj a) u.2) (hφinv u.1))) ?_
        exact congrArg (fun t : (modelCat C).Hom _ W => t.app a u.2) (hm' u.1)
    refine Eq.trans ?_ (congrArg (fun t => (modelCat C).comp t (restrictModelHom G φ.hom)) h₀)
    refine PresheafHom.ext (fun a y => ?_)
    show m'.app a y = m'.app a (φ.inv.app (G.obj a) (φ.hom.app (G.obj a) y))
    exact congrArg (m'.app a) (Iso.inv_hom_app φ (G.obj a) y).symm

end HomotopyHypothesis.Model

namespace HomotopyHypothesis

open CategoryTheory Globular Model

/-- For a morphism of globular extensions `τ : E₀ → E₁`, a morphism of models `g : Y → Y'` of `E₁`
and a cell `x` of `τ^*Y`, the cell `(τ^*g)(x)` is `g` applied to `x` read in `Y`, read back in
`τ^*Y'`. It combines `lem:cell-to-restrict-map` (1) with `lem:cell-to-restrict-inv` and has no
blueprint node of its own; the chapters on relative cylinders use it. -/
theorem restrictModelHom_app_eq {E₀ E₁ : GlobularExtension} (τ : GlobularFunctor E₀ E₁)
    {Y Y' : Mod E₁} (g : (modelCat E₁).Hom Y Y') {k : Nat} (x : (restrictModel τ Y).val.Cell k) :
    (restrictModelHom τ g).app _ x
      = Presheaf.cellToRestrict τ Y'.val (g.app _ (Presheaf.cellOfRestrict τ Y.val x)) :=
  Eq.trans (congrArg ((restrictModelHom τ g).app _)
    (Presheaf.cellToRestrict_cellOfRestrict τ Y.val x).symm) (Presheaf.cellToRestrict_map τ g _)

end HomotopyHypothesis
