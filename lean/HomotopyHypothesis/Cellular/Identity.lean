import HomotopyHypothesis.Prerequisites.ChainOfSteps
import HomotopyHypothesis.Cellular.Tower

/-!
# The identity is relative cellular, and every completion is cellular

This file formalizes def:empty-filler-data, lem:empty-filling-id, def:const-tower,
def:id-rel-cellular, lem:id-rel-cellular and thm:completion-cellular of the section "Towers and
cellular extensions" (`sec:towers`, chapter/cellular/towers.tex) of the blueprint chapter
"Cellular globular extensions". The form `isCellular_of_isCompletion` of thm:completion-cellular
that the blueprint's tag names is in Cellular/Main.lean; it is proved by
`IsCompletion.isCellular` from this file.

For a globular extension `E`, the identity of `E` adjoins exactly the empty family of
fillers: a morphism out of `E` with fillers for no pairs extends along the identity in
exactly one way, by itself (`isFillingBy_empty_id`). So the constant chain `E → E → ⋯` of
identities (`ChainFrom.const`, Prerequisites/ChainSteps.lean), each step adjoining the
empty family, is a cellular tower (`constTower`), and `E` with identity legs is its colimit
in the category of globular extensions (`ChainFrom.constCocone_isColimit`). This presents
the identity of `E` as a relative cellular morphism (`relCellularId`). A completion `Θ` is
cellular over itself (`IsCompletion.isCellular`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- The empty filler data (blueprint def:empty-filler-data). For a morphism `F : E → E'` of
globular extensions, the filler data `(∅, p, h)` over `F` with the empty set of indices and the
empty families `p` and `h`. -/
def FillerData.empty {E E' : GlobularExtension} (F : GlobularFunctor E E') : FillerData F where
  Index := Empty
  pair i := Empty.elim i
  filler i := Empty.elim i

/-- The identity adjoins exactly the empty family of fillers (blueprint lem:empty-filling-id).
For every globular extension `E`, the identity `id_E` adjoins exactly the fillers of the empty
filler data over `id_E`. A morphism `G : E → D`, with fillers for no pairs, extends along the
identity by `G` itself, and every extension `U` satisfies `U = U ∘ id_E = G`. -/
theorem isFillingBy_empty_id (E : GlobularExtension) :
    IsFillingBy (FillerData.empty (GlobularFunctor.id E)) := by
  intro D G k
  refine ⟨⟨G, rfl, fun i => Empty.elim i⟩, fun U U' hU hU' => ?_⟩
  refine Exists.elim hU (fun h _ => Exists.elim hU' (fun h' _ => ?_))
  exact GlobularFunctor.ext (Eq.trans h h'.symm)

/-- The constant tower (blueprint def:const-tower). For a globular extension `E`, the cellular
tower from `E` whose chain is the constant chain `E → E → ⋯` in the category of globular
extensions, with all steps `id_E` (`ChainFrom.const`, def:const-chain), and whose filler data at
every step are the empty filler data over that step; each step adjoins exactly their fillers by
lem:empty-filling-id. The steps of the constant chain are defined by cases on the index, so this
proof is made by cases too. -/
def constTower (E : GlobularExtension) : CellularTower E where
  chain := ChainFrom.const (C := extCat) E
  fillers n := FillerData.empty ((ChainFrom.const (C := extCat) E).step n)
  free n := match n with
    | 0 => isFillingBy_empty_id E
    | _ + 1 => isFillingBy_empty_id E

/-- The presentation of an identity (blueprint def:id-rel-cellular). For a globular extension
`E`, the presentation of `id_E` as a relative cellular morphism by the constant tower of `E` and
the cocone of identities under its chain, with vertex `E` and all legs `id_E`; this cocone is a
colimit in the category of globular extensions (lem:const-chain-colimit). -/
def relCellularId (E : GlobularExtension) : RelCellular (GlobularFunctor.id E) where
  tower := constTower E
  cocone := ChainFrom.constCocone (C := extCat) E
  leg_zero := rfl
  isColimit := ChainFrom.constCocone_isColimit (C := extCat) E

/-- The identity is relative cellular (blueprint lem:id-rel-cellular). For every globular
extension `E`, the identity `id_E` is a relative cellular morphism; the constant tower of `E`
presents it (`relCellularId`). -/
theorem isRelativeCellular_id (E : GlobularExtension) :
    IsRelativeCellular (GlobularFunctor.id E) :=
  ⟨relCellularId E⟩

/-- Globular completions are cellular (blueprint thm:completion-cellular). A globular
completion `Θ` is cellular over itself, by its identity, which is relative cellular
(`isRelativeCellular_id`). The form that the blueprint's tag names is
`isCellular_of_isCompletion` (Cellular/Main.lean). -/
theorem IsCompletion.isCellular {Θ : GlobularExtension} (hΘ : IsCompletion Θ) :
    IsCellular Θ :=
  ⟨Θ, hΘ, GlobularFunctor.id Θ, isRelativeCellular_id Θ⟩

end HomotopyHypothesis.Globular
