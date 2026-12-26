import HomotopyHypothesis.BallLifting.Shapes

/-!
# Cylinders on ball shapes, and prescribed-end lifting

This file formalizes the first part of the section "Cylinders and the key lemma"
(`sec:balllifting-cylinders`) of the blueprint chapter "Homotopy lifting for balls"
(`ch:balllifting`): cylinders on ball shapes (`BallCylinders`, `def:ball-cylinders`) and the
property that a homotopy of a ball lifts against a `J(S)`-injective morphism once its top end and
its restriction to the boundary are lifted compatibly
(`BallCylinders.HasPrescribedEndLifting`, `def:prescribed-end-lifting`). The relation of morphisms
connected by sphere homotopies is in `SphereChains.lean`.

The formalization follows the blueprint. The cylinders are data: the objects `Cyl(B^n)` and
`Cyl(S^n)` and the morphisms between them are fields, and the equations, the pushout and the
homotopy extension are conditions on them. Prescribed-end lifting is a property of cylinders,
stated separately, so that the results that do not use it (`SphereChains.lean`) assume only the
cylinders.

## Background

Recall from `Shapes.lean` that ball shapes `S` (`BallShapes`, `def:ball-shapes`) have spheres
`S^n` (`sphere n`), balls `B^n` (`ball n`), boundary inclusions `δ_n : S^n → B^n` (`bdry n`),
source and target inclusions `σ_n, τ_n : B^n → B^{n+1}` (`src n`, `tgt n`) and hemispheres
`h^σ_n, h^τ_n : B^n → S^{n+1}` (`hemiSrc n`, `hemiTgt n`), and that `S.srcFamily` is the family
`J(S)` of the source inclusions (`def:ball-families`). Recall from `Prerequisites/Squares.lean`
that `IsPushout f g i j`, for `f : A → B`, `g : A → D`, `i : B → P` and `j : D → P`, says that
`i ∘ f = j ∘ g` and that every pair `u : B → Z`, `w : D → Z` with `u ∘ f = w ∘ g` is
`(m ∘ i, m ∘ j)` for exactly one `m : P → Z` (`def:pushout`), and from `Lifting/Lifting.lean`
that `A.Inj q` says that `q` has the right lifting property against every member of the family
`A` (`def:injective`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

/-- **Cylinders on ball shapes** (blueprint `def:ball-cylinders`). For ball shapes `S` in `C`,
for every `n ≥ 0`: objects `Cyl(B^n)` (`cylBall n`) and `Cyl(S^n)` (`cylSphere n`); the bottom and
top inclusions `ι^B_{n,0}, ι^B_{n,1} : B^n → Cyl(B^n)` (`ballBot n`, `ballTop n`) and
`ι^S_{n,0}, ι^S_{n,1} : S^n → Cyl(S^n)` (`sphereBot n`, `sphereTop n`); the cylinder on the
boundary inclusion `Cyl(δ_n) : Cyl(S^n) → Cyl(B^n)` (`cylBdry n`); the cylinders on the hemispheres
`Cyl(h^σ_n), Cyl(h^τ_n) : Cyl(B^n) → Cyl(S^{n+1})` (`cylHemiSrc n`, `cylHemiTgt n`); the projection
`ϖ_n : Cyl(S^n) → S^n` (`proj n`); and the collapse `ζ_n : Cyl(B^n) → B^{n+1}` (`collapse n`).
The conditions, for `e ∈ {0, 1}` and `ε ∈ {σ, τ}`:
(1) `Cyl(δ_n) ∘ ι^S_{n,e} = ι^B_{n,e} ∘ δ_n` and `Cyl(h^ε_n) ∘ ι^B_{n,e} = ι^S_{n+1,e} ∘ h^ε_n`;
(2) `Cyl(S^{n+1})` with `Cyl(h^σ_n)` and `Cyl(h^τ_n)` is a pushout of `Cyl(δ_n)` and `Cyl(δ_n)`;
(3) `ζ_n ∘ ι^B_{n,0} = σ_n`, `ζ_n ∘ ι^B_{n,1} = τ_n` and `ζ_n ∘ Cyl(δ_n) = σ_n ∘ δ_n ∘ ϖ_n`;
(4) homotopy extension (`extension`): for every `b : B^n → Z` and `K : Cyl(S^n) → Z` with
`K ∘ ι^S_{n,0} = b ∘ δ_n` there is `G : Cyl(B^n) → Z` with `G ∘ ι^B_{n,0} = b` and
`G ∘ Cyl(δ_n) = K`. -/
structure BallCylinders {C : Category.{u}} (S : BallShapes C) where
  cylBall : Nat → C.Obj
  cylSphere : Nat → C.Obj
  ballBot : (n : Nat) → C.Hom (S.ball n) (cylBall n)
  ballTop : (n : Nat) → C.Hom (S.ball n) (cylBall n)
  sphereBot : (n : Nat) → C.Hom (S.sphere n) (cylSphere n)
  sphereTop : (n : Nat) → C.Hom (S.sphere n) (cylSphere n)
  cylBdry : (n : Nat) → C.Hom (cylSphere n) (cylBall n)
  cylHemiSrc : (n : Nat) → C.Hom (cylBall n) (cylSphere (n + 1))
  cylHemiTgt : (n : Nat) → C.Hom (cylBall n) (cylSphere (n + 1))
  proj : (n : Nat) → C.Hom (cylSphere n) (S.sphere n)
  collapse : (n : Nat) → C.Hom (cylBall n) (S.ball (n + 1))
  cylBdry_comp_sphereBot : ∀ n : Nat,
    C.comp (cylBdry n) (sphereBot n) = C.comp (ballBot n) (S.bdry n)
  cylBdry_comp_sphereTop : ∀ n : Nat,
    C.comp (cylBdry n) (sphereTop n) = C.comp (ballTop n) (S.bdry n)
  cylHemiSrc_comp_ballBot : ∀ n : Nat,
    C.comp (cylHemiSrc n) (ballBot n) = C.comp (sphereBot (n + 1)) (S.hemiSrc n)
  cylHemiSrc_comp_ballTop : ∀ n : Nat,
    C.comp (cylHemiSrc n) (ballTop n) = C.comp (sphereTop (n + 1)) (S.hemiSrc n)
  cylHemiTgt_comp_ballBot : ∀ n : Nat,
    C.comp (cylHemiTgt n) (ballBot n) = C.comp (sphereBot (n + 1)) (S.hemiTgt n)
  cylHemiTgt_comp_ballTop : ∀ n : Nat,
    C.comp (cylHemiTgt n) (ballTop n) = C.comp (sphereTop (n + 1)) (S.hemiTgt n)
  isPushout : ∀ n : Nat, IsPushout (cylBdry n) (cylBdry n) (cylHemiSrc n) (cylHemiTgt n)
  collapse_comp_ballBot : ∀ n : Nat, C.comp (collapse n) (ballBot n) = S.src n
  collapse_comp_ballTop : ∀ n : Nat, C.comp (collapse n) (ballTop n) = S.tgt n
  collapse_comp_cylBdry : ∀ n : Nat,
    C.comp (collapse n) (cylBdry n) = C.comp (C.comp (S.src n) (S.bdry n)) (proj n)
  extension : ∀ (n : Nat) {Z : C.Obj} (b : C.Hom (S.ball n) Z) (K : C.Hom (cylSphere n) Z),
    C.comp K (sphereBot n) = C.comp b (S.bdry n) →
      ∃ G : C.Hom (cylBall n) Z, C.comp G (ballBot n) = b ∧ C.comp G (cylBdry n) = K

namespace BallCylinders

variable {C : Category.{u}} {S : BallShapes C}

/-- **Prescribed-end lifting** (blueprint `def:prescribed-end-lifting`): cylinders `Cy` on ball
shapes `S` have prescribed-end lifting if for every `J(S)`-injective morphism `q : E → Y`, every
`n ≥ 0` and all morphisms `G : Cyl(B^n) → Y`, `K : Cyl(S^n) → E` and `a : B^n → E` with
`q ∘ K = G ∘ Cyl(δ_n)`, `q ∘ a = G ∘ ι^B_{n,1}` and `K ∘ ι^S_{n,1} = a ∘ δ_n`, there is
`G' : Cyl(B^n) → E` with `q ∘ G' = G`, `G' ∘ Cyl(δ_n) = K` and `G' ∘ ι^B_{n,1} = a`. -/
def HasPrescribedEndLifting (Cy : BallCylinders S) : Prop :=
  ∀ {E Y : C.Obj} (q : C.Hom E Y), S.srcFamily.Inj q →
    ∀ (n : Nat) (G : C.Hom (Cy.cylBall n) Y) (K : C.Hom (Cy.cylSphere n) E)
      (a : C.Hom (S.ball n) E),
      C.comp q K = C.comp G (Cy.cylBdry n) → C.comp q a = C.comp G (Cy.ballTop n) →
        C.comp K (Cy.sphereTop n) = C.comp a (S.bdry n) →
          ∃ G' : C.Hom (Cy.cylBall n) E, C.comp q G' = G ∧ C.comp G' (Cy.cylBdry n) = K ∧
            C.comp G' (Cy.ballTop n) = a

end BallCylinders

end HomotopyHypothesis.CategoryTheory
