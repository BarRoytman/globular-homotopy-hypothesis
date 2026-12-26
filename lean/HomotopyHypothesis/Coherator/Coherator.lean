import HomotopyHypothesis.Cellular.Main

/-!
# Coherators and global contractions

This file formalizes the blueprint section "Coherators and global contractions"
(`sec:coherators`, chapter/coherators/coherators.tex) of the chapter "Coherators":
`def:coherator`, `def:global-contraction`, `lem:global-contraction-exists` and
`def:contraction-fillers`.

Being a coherator is a property of a globular extension: it is cellular, and every parallel pair
has a filler. A global contraction is data: a choice of a filler for every parallel pair. The
two are kept apart: constructions take the global contraction as an argument, and nothing
bundles it with the property.

Fillers are asked for every parallel pair, in every dimension and at every object, with no
restriction on the pair (`rem:coherator-unfolded`). Every weakly cellular globular extension is
equivalent to one that is cellular over the same completion, since a completion is tabular
(`thm:completion-tabular`, `thm:weak-strict`, `prop:iso-up-to-equiv` (2)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

/-- **Coherator** (blueprint `def:coherator`). A cellular globular extension in which every
parallel pair has a filler. -/
def IsCoherator (C : GlobularExtension) : Prop :=
  IsCellular C ∧ HasFillers C

/-- The defining equivalence of `IsCoherator` (no blueprint node of its own). -/
theorem isCoherator_def (C : GlobularExtension) :
    IsCoherator C ↔ IsCellular C ∧ HasFillers C := Iff.rfl

/-- **Global contraction** (blueprint `def:global-contraction`). A global contraction of a
globular extension assigns to every parallel pair a filler of it. -/
def GlobalContraction (C : GlobularExtension) : Type :=
  (p : ParallelPair C) → Filler C p

/-- **Existence of global contractions** (blueprint `lem:global-contraction-exists`). A
globular extension has a global contraction if and only if every parallel pair has a filler. The
forward direction applies the contraction; the converse chooses a filler for each pair. -/
theorem nonempty_globalContraction_iff (C : GlobularExtension) :
    Nonempty (GlobalContraction C) ↔ HasFillers C :=
  ⟨fun ⟨κ⟩ p => ⟨κ p⟩, fun h => ⟨fun p => Classical.choice (h p)⟩⟩

/-- **The fillers of a global contraction along a morphism** (blueprint `def:contraction-fillers`). Let `κ` be a
global contraction of a globular extension `C`, let `K = (I, p, h)` be filler data over a morphism `F : E → E'` of
globular extensions, and let `G : E → C` be a morphism of globular extensions. The fillers of `κ` along `G` for `K`
form the family of fillers `κ(G(p)) = (κ(G(p_i)))_{i ∈ I}` for `K` along `G`. -/
def GlobalContraction.fillerFamily {C : GlobularExtension} (κ : GlobalContraction C) {E E' : GlobularExtension}
    {F : GlobularFunctor E E'} (K : FillerData F) (G : GlobularFunctor E C) : FillerFamily K G :=
  fun i => κ (ParallelPair.map G (K.pair i))

/-- The fillers of `κ` along `G` at the index `i` are `κ(G(p_i))`, by definition; stated for rewriting. -/
theorem GlobalContraction.fillerFamily_apply {C : GlobularExtension} (κ : GlobalContraction C)
    {E E' : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F) (G : GlobularFunctor E C)
    (i : K.Index) : κ.fillerFamily K G i = κ (ParallelPair.map G (K.pair i)) := rfl

end HomotopyHypothesis.Globular
