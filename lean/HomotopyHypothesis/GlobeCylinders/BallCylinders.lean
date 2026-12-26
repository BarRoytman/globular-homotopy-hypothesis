import HomotopyHypothesis.GlobeCylinders.CollapseEquations
import HomotopyHypothesis.GlobeCylinders.BoundaryPushoutUniv
import HomotopyHypothesis.GlobeCylinders.ExtensionEquations
import HomotopyHypothesis.BallLifting.Cylinders

/-!
# The cylinders of models

This file formalizes `def:model-ball-cylinders`, the first node of the section "The ball cylinders of
models" (`sec:globecylinders-ballcylinders`). Let `Θ` be a globular completion, `E` a presented
extension over `Θ` with composition operations `O` on its globular extension, `Φ` a consistent
filler set on `E` defined at every marked generator, and `χ` a family of constant cells. The
cylinders of the globes and of the boundaries, with their bottoms and tops, the maps of cylinders
along the boundary inclusions and the hemispheres, the constant homotopies of the boundaries and the
collapses, are cylinders on the ball shapes of models (`modelBallCylinders`). The conditions are
results of the chapter, read field by field: the equations of the bottoms and tops are
`lem:complex-cylinder-maps` (a), the pushout is `lem:sphere-cylinder-pushout`, the equations of the
collapse are `lem:globe-collapse`, and homotopy extension is `lem:globe-homotopy-extension`.

## Background

`BallCylinders S` (`BallLifting/Cylinders.lean`, `def:ball-cylinders`) is a structure: for every
`n` the objects `Cyl(B^n)` (`cylBall n`) and `Cyl(S^n)` (`cylSphere n`), the bottom and top
inclusions `ballBot n`, `ballTop n`, `sphereBot n`, `sphereTop n`, the cylinder on the boundary
inclusion `cylBdry n`, the cylinders on the hemispheres `cylHemiSrc n`, `cylHemiTgt n`, the
projection `proj n` and the collapse `collapse n`, with the equations, the pushout and homotopy
extension as further fields. `modelBallShapes E` (`WeakEquivalences/Shapes.lean`,
`def:model-ball-shapes`) are the ball shapes of models: spheres the boundary models `∂D^n`, balls
the globe models `D^n`, boundary inclusions `b_n`, source and target inclusions `j_n`, `k_n`, and the
hemispheres naming the members of the universal boundary datum of `∂D^{n+1}`. `globeCyl` and
`bdryCyl` are the cylinders `Cyl(D^n, ∅)` and `Cyl(∂D^n, ∅)` (`def:globe-cylinders`),
`complexCylMap … f` the map of cylinders `f_♯` along a morphism of complexes
(`def:complex-cylinders`), `bdryCylIncl` the map `(b_n)_♯` (`def:globe-cylinder-generic`),
`bdryHemi E n ε` the hemisphere with label `ε` (`def:hemispheres-by-label`), `constHomotopy` the
constant homotopy (`def:sphere-constant-homotopy`) and `collapse` the collapse (`def:globe-collapse`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular FillerSet GlobeCylinders

variable {Θ : GlobularExtension} {E : PresentedExt Θ} {O : CompositionOps E.ext}

/-- **The cylinders of models** (blueprint `def:model-ball-cylinders`). Let `Θ` be a globular
completion, `E` a presented extension over `Θ` with composition operations `O` on its globular
extension, `Φ` a consistent filler set on `E` defined at every marked generator (`hΦ`, `htot`), and
`χ` a family of constant cells (`hχ`, `def:constant-cells`). The cylinders on the ball shapes of
models with `Cyl(B^n) = Cyl(D^n, ∅)` and `Cyl(S^n) = Cyl(∂D^n, ∅)`, the bottoms and tops of these
cylinders as bottom and top inclusions, `Cyl(δ_n) = (b_n)_♯`, `Cyl(h^ε_n) = (h^ε_n)_♯`, the
constant homotopy `ϖ_{∂D^n}` as projection and the collapse `ζ_n`. The conditions: (1) is
`lem:complex-cylinder-maps` (a), (2) `lem:sphere-cylinder-pushout`, (3) `lem:globe-collapse`, and
(4) `lem:globe-homotopy-extension`, with the homotopy extension `Ξ_{b,K}` as the extension. -/
noncomputable def modelBallCylinders (hΘ : IsCompletion Θ) (Φ : FillerSet E O)
    (hΦ : IsConsistent hΘ Φ) (htot : Φ.IsTotal) (χ : (k : Nat) → (globeModel E.ext k).val.Cell (k + 1))
    (hχ : IsConstantCells O χ) : BallCylinders (modelBallShapes E.ext) where
  cylBall n := (globeCyl hΘ Φ hΦ htot n).cx.model
  cylSphere n := (bdryCyl hΘ Φ hΦ htot n).cx.model
  ballBot n := (globeCyl hΘ Φ hΦ htot n).datum.bot
  ballTop n := (globeCyl hΘ Φ hΦ htot n).datum.top
  sphereBot n := (bdryCyl hΘ Φ hΦ htot n).datum.bot
  sphereTop n := (bdryCyl hΘ Φ hΦ htot n).datum.top
  cylBdry n := bdryCylIncl hΘ Φ hΦ htot n
  cylHemiSrc n := complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
    (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n Globe.Face.sigma)
  cylHemiTgt n := complexCylMap hΘ Φ hΦ htot (Z := tableRepComplex E.ext (Table.point n))
    (Z' := bdryComplex E.ext (n + 1)) (bdryHemi E.ext n Globe.Face.tau)
  proj n := constHomotopy hΘ Φ hΦ htot χ hχ (bdryComplex_isFaceClosed n)
  collapse n := GlobeCylinders.collapse hΘ Φ hΦ htot χ hχ n
  cylBdry_comp_sphereBot _ := complexCylMap_comp_bot hΘ Φ hΦ htot _
  cylBdry_comp_sphereTop _ := complexCylMap_comp_top hΘ Φ hΦ htot _
  cylHemiSrc_comp_ballBot _ := complexCylMap_comp_bot hΘ Φ hΦ htot _
  cylHemiSrc_comp_ballTop _ := complexCylMap_comp_top hΘ Φ hΦ htot _
  cylHemiTgt_comp_ballBot _ := complexCylMap_comp_bot hΘ Φ hΦ htot _
  cylHemiTgt_comp_ballTop _ := complexCylMap_comp_top hΘ Φ hΦ htot _
  isPushout n := isPushout_bdryCyl hΘ Φ hΦ htot n
  collapse_comp_ballBot n := collapse_comp_bot hΘ Φ hΦ htot χ hχ n
  collapse_comp_ballTop n := collapse_comp_top hΘ Φ hΦ htot χ hχ n
  collapse_comp_cylBdry n := collapse_comp_bdry hΘ Φ hΦ htot χ hχ n
  extension _ _ b K hK := ⟨globeExtension hΘ Φ hΦ htot b K hK,
    globeExtension_comp_bot hΘ Φ hΦ htot b K hK, globeExtension_comp_bdry hΘ Φ hΦ htot b K hK⟩

end HomotopyHypothesis.Model
