import HomotopyHypothesis.Cellular.Objects
import HomotopyHypothesis.Cellular.Composite

/-!
# The composites of the first steps of a cellular tower are bijective on objects

This file formalizes lem:tower-composite-bijective and def:object-sections of the section "Objects
of relative cellular morphisms" (`sec:rel-cellular-objects`, chapter/cellular/objects.tex) of the
blueprint chapter "Cellular globular extensions".

Let `t` be a cellular tower from `C`, with stages `C_ℓ` and steps `F_ℓ : C_ℓ → C_{ℓ+1}`, and
let `chainUpTo t.chain ℓ : C → C_ℓ` be the composite `F_{<ℓ}` of its first `ℓ` steps
(def:tower-composite, Cellular/Composite.lean). Each of these composites is bijective on
objects (`CellularTower.upTo_bijective`): `F_{<0}` is the identity, and `F_{<ℓ+1}` is
`F_ℓ ∘ F_{<ℓ}`, where the step `F_ℓ` adjoins fillers and is therefore bijective on objects
(lem:filling-bijective).

An `ObjSect` of a chain of globular extensions from `C` is a family of inverses on objects of
these composites, one function `r_ℓ` from the objects of `C_ℓ` to those of `C` for each `ℓ`
(def:object-sections (1)). `CellularTower.objSect t` is the family of inverses on objects
`F_{<ℓ}^{-1}` of the tower (def:object-sections (2)), chosen once, so that every reading of an
object of a stage as an object of the source goes through the same choice.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The composites of the first steps are bijective on objects (blueprint
lem:tower-composite-bijective). Let `t` be a cellular tower from `C` (def:cellular-tower), with
stages `C_ℓ` and steps `F_ℓ`. For every natural number `ℓ`, the function on objects of the
composite `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps (def:tower-composite) is injective and
surjective. The proof is by induction on `ℓ`: `F_{<0}` is the identity, and
`F_{<ℓ+1} = F_ℓ ∘ F_{<ℓ}`, where the step `F_ℓ` adjoins exactly the fillers of the tower at `ℓ`
and is therefore bijective on objects (lem:filling-bijective). -/
theorem CellularTower.upTo_bijective {C : GlobularExtension} (t : CellularTower C) (ℓ : Nat) :
    Function.Injective (chainUpTo t.chain ℓ).functor.obj ∧
      Function.Surjective (chainUpTo t.chain ℓ).functor.obj := by
  induction ℓ with
  | zero => exact ⟨fun _ _ h => h, fun d => ⟨d, rfl⟩⟩
  | succ ℓ ih =>
    have hs : Function.Injective (t.chain.step ℓ).functor.obj ∧
        Function.Surjective (t.chain.step ℓ).functor.obj :=
      ⟨IsFilling.obj_injective ⟨_, t.free ℓ⟩, IsFilling.obj_surjective ⟨_, t.free ℓ⟩⟩
    refine ⟨fun a b h => ih.left (hs.left h), fun d => ?_⟩
    refine Exists.elim (hs.right d) (fun d' hd' => Exists.elim (ih.right d') (fun c hc => ⟨c, ?_⟩))
    exact Eq.trans (congrArg (t.chain.step ℓ).functor.obj hc) hd'

/-- A family of inverses on objects of the composites of the first steps (blueprint
def:object-sections (1)). For a chain `c` of globular extensions from `C`, with stages `C_ℓ` and
steps `F_ℓ`: for every natural number `ℓ`, a function `r_ℓ` from the objects of `C_ℓ` to those
of `C`, inverse on objects to the composite `F_{<ℓ} : C → C_ℓ` of the first `ℓ` steps
(def:tower-composite), that is, `r_ℓ(F_{<ℓ}(a)) = a` for every object `a` of `C` (`r_upTo`) and
`F_{<ℓ}(r_ℓ(b)) = b` for every object `b` of `C_ℓ` (`upTo_r`). -/
structure ObjSect {C : GlobularExtension} (c : ChainFrom extCat C) : Type where
  r : (ℓ : Nat) → (c.obj ℓ).cat.Obj → C.cat.Obj
  r_upTo : ∀ (ℓ : Nat) (a : C.cat.Obj), r ℓ ((chainUpTo c ℓ).obj a) = a
  upTo_r : ∀ (ℓ : Nat) (b : (c.obj ℓ).cat.Obj), (chainUpTo c ℓ).obj (r ℓ b) = b

/-- The inverses on objects of a cellular tower (blueprint def:object-sections (2)). For a
cellular tower `t` from `C` and every natural number `ℓ`, the function `F_{<ℓ}^{-1}` sends an
object `b` of the stage `C_ℓ` to the object `a` of `C` with `F_{<ℓ}(a) = b`; this object exists
and is unique by lem:tower-composite-bijective. -/
noncomputable def CellularTower.objSect {C : GlobularExtension} (t : CellularTower C) :
    ObjSect t.chain where
  r ℓ b := Classical.choose ((t.upTo_bijective ℓ).right b)
  r_upTo ℓ a := (t.upTo_bijective ℓ).left
    (Classical.choose_spec ((t.upTo_bijective ℓ).right ((chainUpTo t.chain ℓ).obj a)))
  upTo_r ℓ b := Classical.choose_spec ((t.upTo_bijective ℓ).right b)

end HomotopyHypothesis.Globular
