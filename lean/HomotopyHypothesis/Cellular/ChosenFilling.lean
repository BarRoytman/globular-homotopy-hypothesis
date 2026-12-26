import HomotopyHypothesis.Cellular.FillUniversal

/-!
# Chosen filling extensions

This file formalizes `def:chosen-filling` of the section "Filling extensions exist"
(`sec:filling-exists`, chapter/cellular/fillexists.tex) of the chapter "Cellular globular
extensions". For a globular extension `E` and a family `(p_j)_{j ∈ I}` of parallel pairs of `E`, the
theorem that filling extensions exist (`exists_filling`, thm:filling-exists) gives a globular
extension, a morphism into it from `E` and fillers of the image pairs such that the morphism adjoins
exactly these fillers. The chosen filling extension is one such choice, made once: the globular
extension `chosenFillExt`, the morphism `chosenFillGlobular`, the fillers `chosenFillFiller`, and
the property `isFillingBy_chosenFillGlobular` that the morphism adjoins exactly these fillers.
Nothing about the construction that proves `exists_filling` is used.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section ChosenFill

variable {E : GlobularExtension} {I : Type}

/-- The chosen filling extension (blueprint def:chosen-filling). For a globular extension `E` and
a family `p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the globular extension `E_p`, the target
of a morphism out of `E` that adjoins exactly fillers of the pairs `p_j`; it is chosen from the
theorem that filling extensions exist (`exists_filling`, thm:filling-exists). -/
noncomputable def chosenFillExt (pair : I → ParallelPair E) : GlobularExtension :=
  Classical.choose (exists_filling E pair)

/-- The chosen filling morphism (blueprint def:chosen-filling). For a globular extension `E` and a
family `p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the morphism `ι_p : E → E_p` of globular
extensions chosen, together with `E_p`, from `exists_filling` (thm:filling-exists). -/
noncomputable def chosenFillGlobular (pair : I → ParallelPair E) :
    GlobularFunctor E (chosenFillExt pair) :=
  Classical.choose (Classical.choose_spec (exists_filling E pair))

/-- The chosen adjoined fillers (blueprint def:chosen-filling). For a globular extension `E`, a
family `p = (p_j)_{j ∈ I}` of parallel pairs of `E` and an index `j ∈ I`, the filler `χ_{p,j}` of
the image pair `ι_p(p_j)` chosen, together with `E_p` and `ι_p`, from `exists_filling`
(thm:filling-exists). -/
noncomputable def chosenFillFiller (pair : I → ParallelPair E) (j : I) :
    Filler (chosenFillExt pair) (ParallelPair.map (chosenFillGlobular pair) (pair j)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_filling E pair))) j

/-- The chosen filling morphism adjoins exactly the chosen fillers: for a globular extension `E`
and a family `p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the morphism `ι_p : E → E_p` adjoins
exactly the fillers of the filler data `(I, p, χ_p)` (def:is-filling-by). This is the property
with which the data of blueprint def:chosen-filling are chosen; it has no blueprint node of its
own. -/
theorem isFillingBy_chosenFillGlobular (pair : I → ParallelPair E) :
    IsFillingBy (⟨I, pair, chosenFillFiller pair⟩ : FillerData (chosenFillGlobular pair)) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_filling E pair)))

end ChosenFill

end HomotopyHypothesis.Globular
