import HomotopyHypothesis.Coherator.Coherator
import HomotopyHypothesis.Coherator.PairSum
import HomotopyHypothesis.Coherator.PairSumFaces
import HomotopyHypothesis.Coherator.WhiskerPairs
import HomotopyHypothesis.Coherator.ReversalIdentityPairs
import HomotopyHypothesis.Coherator.CompositionOps
import HomotopyHypothesis.Coherator.FacesAndElements
import HomotopyHypothesis.Coherator.Composites
import HomotopyHypothesis.Coherator.IdentityCells
import HomotopyHypothesis.Coherator.CompositeFaces
import HomotopyHypothesis.Coherator.CompositesSubmodels

/-!
# Coherators

This is the front file of the blueprint chapter "Coherators" (`ch:coherators`).

Principal definitions (in the files imported above):
- coherators `IsCoherator`, global contractions `GlobalContraction` and the fillers
  `GlobalContraction.fillerFamily` of a global contraction along a morphism (Coherator/Coherator.lean);
- the binary tables `Table.pair`, their chosen globular sums `pairSum` with legs `pairLeg0`,
  `pairLeg1`, the morphisms out of them `pairDesc`, and the extensions `pairExt1`, `pairExt0`
  (Coherator/PairSum.lean);
- the pairs that composition operations fill: the first pairs `whiskerBasePairL`,
  `whiskerBasePairR`, the extendable cells `WhiskerGoodL`, `WhiskerStepL` with their successor pairs
  `whiskerPairL`, and the same on the right (Coherator/WhiskerPairs.lean), and the reversal and
  identity pairs `reversalPair`, `identityPair` (Coherator/ReversalIdentityPairs.lean);
- composition operations `CompositionOps` on a globular extension (Coherator/CompositionOps.lean);
- on the cells of a model: the iterated faces `cellFace` and the elements of a binary sum
  `pairElt` (Coherator/FacesAndElements.lean), and the composites `CompositionOps.whiskerL`,
  `CompositionOps.whiskerR`, reversals `CompositionOps.reversal` and identity cells
  `CompositionOps.identity` computed with composition operations (Coherator/Composites.lean,
  Coherator/IdentityCells.lean), with their faces in every dimension (Coherator/CompositeFaces.lean).

Headline results, stated in their own files under top-level names, to which the blueprint's
`\lean` tags point; none is restated here, since a restatement in the same namespace would need
a second name:
- a globular extension has a global contraction if and only if every parallel pair has a
  filler (`nonempty_globalContraction_iff`, `lem:global-contraction-exists`,
  Coherator/Coherator.lean);
- two consecutive extensions of a binary sum at the same position do not depend on the label of
  the outer one (`pairExt1_comp`, `pairExt0_comp`; `lem:pair-sum-extend`, Coherator/PairSum.lean);
- a face of a face is a face, and morphisms of presheaves commute with faces
  (`cellFace_cellFace`, `cellFace_map`; `lem:iterated-face-face`); the elements of a binary sum are
  determined by their components, are carried by morphisms of models to the elements of the
  images, and restrict along the extensions to the elements of the faces (`pairElt_ext`,
  `pairElt_map`, `pairElt_restrict_ext1`, `pairElt_restrict_ext0`; `lem:pair-element`,
  `lem:pair-element-extend`), both in Coherator/FacesAndElements.lean;
- composition operations are determined by their cells (`CompositionOps.ext`,
  `lem:composition-ops-ext`); the faces of composites, reversals and identity cells and their
  preservation by morphisms of models (`lem:ops-composites-faces`, `lem:ops-composites-faces-right`,
  `lem:ops-reversal-faces`, `lem:ops-identity-faces`, `lem:ops-composites-all-faces`,
  `lem:ops-composites-all-faces-right`, `cor:ops-composites-faces-below`,
  `lem:ops-composites-natural`), in Coherator/Composites.lean, IdentityCells.lean and
  CompositeFaces.lean;
- a submodel contains the composites of two of its cells, and a sub-presheaf the reversals and the
  identity cells of its cells (`CompositionOps.whiskerL_mem`, `CompositionOps.whiskerR_mem`,
  `CompositionOps.reversal_mem`, `CompositionOps.identity_mem`; `lem:composites-in-submodel`,
  `lem:reversals-in-sub-presheaf`), in Coherator/CompositesSubmodels.lean.
-/

set_option autoImplicit false
