import HomotopyHypothesis.Lifting.Lifting
import HomotopyHypothesis.Prerequisites.Initial
import HomotopyHypothesis.Prerequisites.Squares

/-!
# Ball shapes and homotopy lifting for balls

This file formalizes the first half of the section "Ball shapes and homotopy lifting"
(`sec:balllifting-shapes`) of the blueprint chapter "Homotopy lifting for balls"
(`ch:balllifting`): ball shapes in a category (`BallShapes`, `def:ball-shapes`), the globular
identity `σ_n ∘ δ_n = τ_n ∘ δ_n` (`BallShapes.src_comp_bdry`, `lem:ball-shapes-globular`), the
families of the boundary inclusions and of the source inclusions (`BallShapes.bdryFamily`,
`BallShapes.srcFamily`, `def:ball-families`), cells between morphisms out of a ball
(`BallShapes.IsCellFromTo`, `def:ball-cell`) and their images under a morphism
(`BallShapes.IsCellFromTo.comp`, `lem:ball-cell-comp`), and the class of morphisms with homotopy
lifting for balls (`BallShapes.HasBallLifting`, `def:ball-lifting`) with its two halves, cells to
the image and cells from the image (`BallShapes.HasBallLiftingToImage`,
`BallShapes.HasBallLiftingFromImage`, `def:ball-lifting-halves`). The closure of the class
under retracts, and the right lifting property against the boundary inclusions of its members that
have it against the source inclusions, are in `Class.lean`.

The formalization follows the blueprint. The equation `h^σ_n ∘ δ_n = h^τ_n ∘ δ_n` is the
commutativity clause of condition (3) of `def:ball-shapes` (`isPushout`, `def:pushout`), and the
globular identity `σ_n ∘ δ_n = τ_n ∘ δ_n` is derived from conditions (1) and (3)
(`BallShapes.src_comp_bdry`, `lem:ball-shapes-globular`).

## Background

A category `C` has objects `C.Obj` and morphisms `C.Hom X Y`, and `C.comp g f` is the composite
`g ∘ f` (`Prerequisites/Category.lean`, `def:category`). `IsInitial C X` says that every object
receives exactly one morphism from `X` (`Prerequisites/Initial.lean`, `def:initial-object`).
`IsPushout f g i j`, for `f : A → B`, `g : A → D`, `i : B → P` and `j : D → P`, says that
`i ∘ f = j ∘ g` and that every pair `u : B → Z`, `w : D → Z` with `u ∘ f = w ∘ g` is
`(m ∘ i, m ∘ j)` for exactly one `m : P → Z` (`Prerequisites/Squares.lean`, `def:pushout`). A
family of morphisms `MorphismFamily C` is an index set with a morphism for every index
(`Lifting/Lifting.lean`, `def:morphism-family`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Ball shapes** (blueprint `def:ball-shapes`) in a category `C`: objects `S^n` (`sphere n`)
and `B^n` (`ball n`) for `n ≥ 0`, the boundary inclusions `δ_n : S^n → B^n` (`bdry n`), the source
and target inclusions `σ_n, τ_n : B^n → B^{n+1}` (`src n`, `tgt n`) and the hemispheres
`h^σ_n, h^τ_n : B^n → S^{n+1}` (`hemiSrc n`, `hemiTgt n`), such that (1) `δ_{n+1} ∘ h^σ_n = σ_n`
and `δ_{n+1} ∘ h^τ_n = τ_n`; (2) `S^0` is an initial object; (3) `S^{n+1}` with `h^σ_n` and
`h^τ_n` is a pushout of `δ_n` along `δ_n`. -/
structure BallShapes (C : Category.{u}) where
  sphere : Nat → C.Obj
  ball : Nat → C.Obj
  bdry : (n : Nat) → C.Hom (sphere n) (ball n)
  src : (n : Nat) → C.Hom (ball n) (ball (n + 1))
  tgt : (n : Nat) → C.Hom (ball n) (ball (n + 1))
  hemiSrc : (n : Nat) → C.Hom (ball n) (sphere (n + 1))
  hemiTgt : (n : Nat) → C.Hom (ball n) (sphere (n + 1))
  bdry_comp_hemiSrc : ∀ n : Nat, C.comp (bdry (n + 1)) (hemiSrc n) = src n
  bdry_comp_hemiTgt : ∀ n : Nat, C.comp (bdry (n + 1)) (hemiTgt n) = tgt n
  sphere_initial : IsInitial C (sphere 0)
  isPushout : ∀ n : Nat, IsPushout (bdry n) (bdry n) (hemiSrc n) (hemiTgt n)

namespace BallShapes

variable {C : Category.{u}} (S : BallShapes C)

/-- **The globular identity** (blueprint `lem:ball-shapes-globular`): `σ_n ∘ δ_n = τ_n ∘ δ_n` for
ball shapes. Proof: `σ_n ∘ δ_n = δ_{n+1} ∘ h^σ_n ∘ δ_n = δ_{n+1} ∘ h^τ_n ∘ δ_n = τ_n ∘ δ_n`, by
condition (1) and the commutativity clause of the pushout (3). -/
theorem src_comp_bdry (n : Nat) :
    C.comp (S.src n) (S.bdry n) = C.comp (S.tgt n) (S.bdry n) := by
  have h₁ : C.comp (S.src n) (S.bdry n)
      = C.comp (S.bdry (n + 1)) (C.comp (S.hemiSrc n) (S.bdry n)) :=
    Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) (S.bdry_comp_hemiSrc n).symm)
      (C.assoc _ _ _)
  have h₂ : C.comp (S.tgt n) (S.bdry n)
      = C.comp (S.bdry (n + 1)) (C.comp (S.hemiTgt n) (S.bdry n)) :=
    Eq.trans (congrArg (fun t => C.comp t (S.bdry n)) (S.bdry_comp_hemiTgt n).symm)
      (C.assoc _ _ _)
  refine Eq.trans h₁ (Eq.trans ?_ h₂.symm)
  exact congrArg (fun t => C.comp (S.bdry (n + 1)) t) (S.isPushout n).left

/-- **The family of the boundary inclusions** `I(S)` (blueprint `def:ball-families`, first family):
the family indexed by the natural numbers whose member at `n` is `δ_n : S^n → B^n`. -/
def bdryFamily : MorphismFamily C where
  Index := Nat
  src := S.sphere
  tgt := S.ball
  map := S.bdry

/-- **The family of the source inclusions** `J(S)` (blueprint `def:ball-families`, second family):
the family indexed by the natural numbers whose member at `n` is `σ_n : B^n → B^{n+1}`. -/
def srcFamily : MorphismFamily C where
  Index := Nat
  src := S.ball
  tgt n := S.ball (n + 1)
  map := S.src

/-- **Cells between morphisms out of a ball** (blueprint `def:ball-cell`): for morphisms
`c, c' : B^n → Z`, a morphism `H : B^{n+1} → Z` is a cell from `c` to `c'` if `H ∘ σ_n = c` and
`H ∘ τ_n = c'`. -/
def IsCellFromTo {Z : C.Obj} {n : Nat} (H : C.Hom (S.ball (n + 1)) Z)
    (c c' : C.Hom (S.ball n) Z) : Prop :=
  C.comp H (S.src n) = c ∧ C.comp H (S.tgt n) = c'

/-- **Images of cells** (blueprint `lem:ball-cell-comp`): if `H` is a cell from `c` to `c'` and
`g : Z → W` is a morphism, then `g ∘ H` is a cell from `g ∘ c` to `g ∘ c'`, by associativity. -/
theorem IsCellFromTo.comp {S : BallShapes C} {Z W : C.Obj} {n : Nat}
    {H : C.Hom (S.ball (n + 1)) Z} {c c' : C.Hom (S.ball n) Z} (h : S.IsCellFromTo H c c')
    (g : C.Hom Z W) : S.IsCellFromTo (C.comp g H) (C.comp g c) (C.comp g c') :=
  ⟨Eq.trans (C.assoc g H (S.src n)) (congrArg (fun t => C.comp g t) h.left),
    Eq.trans (C.assoc g H (S.tgt n)) (congrArg (fun t => C.comp g t) h.right)⟩

/-- **Homotopy lifting for balls** (blueprint `def:ball-lifting`): a morphism `f : X → Y` lies in
the class `W(S)` if for every `n ≥ 0`, every `u : S^n → X` and every `b : B^n → Y` with
`b ∘ δ_n = f ∘ u` there are `a : B^n → X` with `a ∘ δ_n = u`, a cell from `b` to `f ∘ a` and a
cell from `f ∘ a` to `b`. -/
def HasBallLifting {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ (n : Nat) (u : C.Hom (S.sphere n) X) (b : C.Hom (S.ball n) Y),
    C.comp b (S.bdry n) = C.comp f u →
      ∃ a : C.Hom (S.ball n) X, C.comp a (S.bdry n) = u ∧
        (∃ H : C.Hom (S.ball (n + 1)) Y, S.IsCellFromTo H b (C.comp f a)) ∧
        (∃ H' : C.Hom (S.ball (n + 1)) Y, S.IsCellFromTo H' (C.comp f a) b)

/-- **The two halves of homotopy lifting for balls** (blueprint `def:ball-lifting-halves`), cells
to the image: a morphism `f : X → Y` lies in the class `W^→(S)` if for every `n ≥ 0`, every
`u : S^n → X` and every `b : B^n → Y` with `b ∘ δ_n = f ∘ u` there are `a : B^n → X` with
`a ∘ δ_n = u` and a cell from `b` to `f ∘ a`. -/
def HasBallLiftingToImage {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ (n : Nat) (u : C.Hom (S.sphere n) X) (b : C.Hom (S.ball n) Y),
    C.comp b (S.bdry n) = C.comp f u →
      ∃ a : C.Hom (S.ball n) X, C.comp a (S.bdry n) = u ∧
        ∃ H : C.Hom (S.ball (n + 1)) Y, S.IsCellFromTo H b (C.comp f a)

/-- **The two halves of homotopy lifting for balls** (blueprint `def:ball-lifting-halves`), cells
from the image: a morphism `f : X → Y` lies in the class `W^←(S)` if for every `n ≥ 0`, every
`u : S^n → X` and every `b : B^n → Y` with `b ∘ δ_n = f ∘ u` there are `a : B^n → X` with
`a ∘ δ_n = u` and a cell from `f ∘ a` to `b`. -/
def HasBallLiftingFromImage {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ (n : Nat) (u : C.Hom (S.sphere n) X) (b : C.Hom (S.ball n) Y),
    C.comp b (S.bdry n) = C.comp f u →
      ∃ a : C.Hom (S.ball n) X, C.comp a (S.bdry n) = u ∧
        ∃ H' : C.Hom (S.ball (n + 1)) Y, S.IsCellFromTo H' (C.comp f a) b

end BallShapes

end HomotopyHypothesis.CategoryTheory
