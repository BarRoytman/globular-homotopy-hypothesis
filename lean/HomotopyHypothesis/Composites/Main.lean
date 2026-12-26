import HomotopyHypothesis.Composites.ComposeChain

/-!
# Composites of relative cellular morphisms

Front file of the blueprint chapter "Composites of relative cellular morphisms" (`ch:composites`).

The chapter proves that relative cellular morphisms compose, in two forms: the composite of two
relative cellular morphisms is relative cellular, and, for an omega-chain of globular extensions
whose steps are relative cellular, the leg out of the first object of a colimit cocone of the chain
is relative cellular. The route: insert the steps of a presentation of the second morphism into a
presentation of the first, one at a time, above thresholds that grow with the step
(Composites/Insert.lean to Composites/InsertColimit.lean), and read the double chain of the
resulting presentations along its diagonal (Composites/Diagonal.lean, Composites/Compose.lean,
Composites/ComposeChain.lean). The insertion needs that every parallel pair of the target of a
presentation comes from a stage at or above any given one, together with the companion facts on
morphisms (Composites/UnionStage.lean, Composites/UnionPairs.lean). These are proved from the
gluing of models along the tower of a presentation, which is used only through its existence and
its universal property (thm:glue-exists, thm:glue-universal); filling extensions enter only through
the theorem that they exist (`exists_filling`, thm:filling-exists).

Two points are not standard. First, the colimit of a chain of globular extensions is given, not
constructed: the results take a colimit cocone as given. Every such chain has a colimit, computed
by the colimit of the underlying categories (`exists_chain_colimit_extCat`, thm:chain-ext-colimit,
Globular/ExtColimChain.lean), but the consequences at the finite stages of a presentation that the
insertion needs are proved from the gluing of models, not from that theorem (rem:union-lemma).
Second, the insertion is a construction with choices: it takes its filling extensions from
`exists_filling`, through the chosen filling extensions of def:chosen-filling, not from the
construction that proves that theorem.

Principal definitions (in the files imported above): the lax system of representables along a
presentation (`yonedaLax`, `yonedaLaxLeg`, def:yoneda-lax-system); the insertion of a filling step
into a presentation above a threshold (`RelCellular.insert`, def:insertion-presentation, with its
tower `RelCellular.insTower` and its comparisons `RelCellular.insTheta`, def:insertion); and the
diagonal presentation of a double chain of presentations (`RelCellular.diagonal`, with its tower
`diagTower`, def:diagonal-presentation) and its comparisons with the first row (`diagTheta`,
lem:diagonal-comparison).

Headline results, restated here with one-line proofs; the blueprint's `\lean` tags for them point
at these names: the composite of two relative cellular morphisms is relative cellular
(`isRelativeCellular_comp`, thm:rel-cellular-comp); and the target of a relative cellular morphism
out of a globular extension cellular over a completion `Θ` is cellular over `Θ`
(`isCellularOver_of_isRelativeCellular`, cor:cellular-target).

Further results, cited from their files with no restatement here: for a presentation of
`F : A → B` with legs `λ_ℓ`, every morphism `F(a) → F(b)` is the image under some `λ_ℓ` of a
morphism of the stage `ℓ` (`RelCellular.exists_stage_hom`, lem:union-stage-hom,
Composites/UnionStage.lean), two morphisms of a stage with the same image agree at a later stage
(`RelCellular.stage_hom_eq_eventually'`, lem:union-stage-eq), and every parallel pair of `B` is the
image of a parallel pair of a stage at or above any given one (`RelCellular.exists_stage_pair`,
lem:union-stage-pair), both in Composites/UnionPairs.lean; a filling step can be inserted into a
presentation above any threshold (`RelCellular.exists_insert`, thm:insert-filling,
Composites/InsertColimit.lean), and so can a relative cellular morphism
(`RelCellular.exists_insert_rel`, thm:insert-rel-cellular, Composites/Compose.lean); for an
omega-chain of globular extensions whose steps are relative cellular, the leg out of the first
object of every colimit cocone is relative cellular (`isRelativeCellular_leg_zero`,
thm:rel-cellular-chain, Composites/ComposeChain.lean); and the target of a relative cellular
morphism out of a cellular extension is cellular (`IsCellular.of_isRelativeCellular`,
cor:cellular-target, Composites/ComposeChain.lean). The one new lemma about models the chapter uses
is in the Models chapter (`IsChainColimit.eq_eventually`, lem:model-chain-steps-eventually,
Models/ChainColimitEventually.lean).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-- Composites of relative cellular morphisms (blueprint thm:rel-cellular-comp). For relative
cellular morphisms `F : A → B` and `G : B → C` of globular extensions (def:is-rel-cellular), the
composite `G ∘ F` is relative cellular. The proof is `IsRelativeCellular.comp`
(Composites/Compose.lean). -/
theorem isRelativeCellular_comp {A B C : GlobularExtension} {F : GlobularFunctor A B}
    {G : GlobularFunctor B C} (hG : IsRelativeCellular G) (hF : IsRelativeCellular F) :
    IsRelativeCellular (GlobularFunctor.comp G F) :=
  hG.comp hF

/-- Cellular targets (blueprint cor:cellular-target (1)). Let `F : C → D` be a relative cellular
morphism of globular extensions. If `C` is cellular over a globular extension `Θ`
(def:cellular-over), then `D` is cellular over `Θ`. The proof is
`IsCellularOver.of_isRelativeCellular` (Composites/ComposeChain.lean). -/
theorem isCellularOver_of_isRelativeCellular {Θ C D : GlobularExtension}
    (hC : IsCellularOver Θ C) {F : GlobularFunctor C D} (hF : IsRelativeCellular F) :
    IsCellularOver Θ D :=
  hC.of_isRelativeCellular hF

end HomotopyHypothesis.Globular
