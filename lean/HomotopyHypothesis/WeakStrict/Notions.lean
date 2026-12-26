import HomotopyHypothesis.Globular.ClassCat
import HomotopyHypothesis.Cellular.Filling

/-!
# The weak notions

This file formalizes the definitions of the blueprint section "The weak notions"
(`sec:weak-notions`, chapter/weakstrict/notions.tex) of the chapter "Weak and strict": two-cells
carrying fillers (`def:carries-fillers`), weak filling extensions (`def:weak-filling`), weak
colimits (`def:weak-colimit`), weakly relative cellular classes (`def:weakly-rel-cellular`) and
weakly cellular globular extensions (`def:weakly-cellular`), with `rem:weak-filling-tabular`.

Let `K` be filler data over a morphism `F : E → E'` of globular extensions: parallel pairs `p_j`
of `E` at objects `S_j`, and fillers `φ_j` of the image pairs `F(p_j)`. For a morphism
`G : E → D`, a family `k` of fillers `k_j` of the image pairs `G(p_j)`, a morphism `U : E' → D`
and a two-cell `α : U ∘ F ⇒ G`, the two-cell `α` carries the fillers of `K` to `k` when
`α_{S_j} ∘ U(φ_j) = k_j` for every `j` (`CarriesFillers`). The morphism `F` adjoins the fillers
of `K` up to two-cells, or is a weak filling extension (`IsWeakFillingBy K`), when for every
globular extension `D`, every morphism `G : E → D` and every family `k` of fillers of the image
pairs `G(p_j)`, some morphism `U : E' → D` has a two-cell `U ∘ F ⇒ G` carrying the fillers of `K`
to `k`, and any two such morphisms are joined. It is the universal property of adjoining exactly
the fillers of `K` (`def:is-filling-by`), with the equations `U ∘ F = G` and `U(φ_j) = k_j`
replaced by a two-cell that carries the fillers, and the uniqueness of `U` replaced by "joined".

A weak colimit (`IsWeakColimit cc`, `def:weak-colimit`) is a colimit cocone `cc`, in the category of
globular extensions up to two-cells, of an omega-chain of that category: the colimit of chains of
the Prerequisites chapter taken in the category `extClassCat`. A class `f : E → E'` of morphisms up
to two-cells is weakly relative cellular (`ExtClass.IsWeaklyRelCellular f`) when it is the leg at
`0` of a weak colimit, with vertex `E'`, of an omega-chain up to two-cells starting at `E` whose
every step is the class of a weak filling extension. A globular extension `C` is weakly cellular
(`IsWeaklyCellular C`) when, for some globular completion `Θ`, the class of some morphism `Θ → C` is
weakly relative cellular.

The definitions are made for every source, with no hypothesis on `E`. When `E` is tabular, a
two-cell `U ∘ F ⇒ G` is unique when it exists (`lem:two-cell-unique`), so that carrying the fillers
is then a property of the morphism `U` alone (`rem:weak-filling-tabular`); the results that need a
tabular source assume it.

## Background

Recall from Cellular/Filling.lean that filler data `K` over `F : E → E'` (`FillerData F`,
`def:filler-data`) consists of an index type `K.Index`, parallel pairs `K.pair j` of `E` at the
objects `(K.pair j).obj`, and fillers `K.filler j` of the image pairs `F(K.pair j)`
(`def:image-pair`); that for a morphism `G : E → D` a family of fillers for `K` along `G`
(`FillerFamily K G`, `def:filler-family`) is a filler `k j` of the image pair `G(K.pair j)` for
every index `j`; and that `F` adjoins exactly the fillers of `K` (`IsFillingBy K`,
`def:is-filling-by`) when every morphism `G` out of `E` with such a family extends along `F` in
exactly one way carrying the fillers of `K` to the family. A filler `φ` (`def:filler`) has a cell
`φ.cell`, and `U.cell c` is the image under `U` of a cell `c` (`def:image-cell`), read through
`U(ι(D_n)) = ι(D_n)`. Two-cells (`TwoCell`, `def:two-cell`) are those of Globular/TwoCell.lean,
with components `α.app x`, and two morphisms are joined (`Joined`, `def:joined`) when there is a
two-cell between them (Globular/Whisker.lean). The category of globular extensions up to two-cells
(`extClassCat`, `def:ext-up-to`), its morphisms `ExtClass E E'` and the classes `[F]` (`F.cls`) are
those of Globular/ClassCat.lean; chains (`ChainFrom`, `def:chain`), their cocones (`CoconeAt`,
`def:chain-cocone`) and colimit cocones (`IsColimit`, `def:chain-colimit`) are those of
Prerequisites/Chain.lean; and a globular completion (`IsCompletion`, `def:completion`) is that of
Globular/Completion.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### The weak notions -/

/-- **Two-cells carrying fillers** (blueprint `def:carries-fillers`). Let `K` be filler data
over a morphism `F : E → E'` of globular extensions, with pairs `p_j` of `E` at the objects `S_j`
and fillers `φ_j` of the image pairs `F(p_j)`. Let `G : E → D` be a morphism, `k` a family of
fillers `k_j` of the image pairs `G(p_j)`, `U : E' → D` a morphism and `α : U ∘ F ⇒ G` a two-cell.
Then `α` carries the fillers of `K` to `k` when `α_{S_j} ∘ U(φ_j) = k_j` for every index `j`, an
equation of cells at `G(S_j)` in which `U(φ_j)` is the image cell. -/
def CarriesFillers {E E' D : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F)
    {G : GlobularFunctor E D} (k : FillerFamily K G) {U : GlobularFunctor E' D}
    (α : TwoCell (GlobularFunctor.comp U F) G) : Prop :=
  ∀ j : K.Index, D.cat.comp (α.app (K.pair j).obj) (U.cell (K.filler j).cell) = (k j).cell

/-- **Adjoining fillers up to two-cells** (blueprint `def:weak-filling`). For filler data `K`
over a morphism `F : E → E'` of globular extensions, with pairs `p_j` of `E` and fillers `φ_j` of
the image pairs `F(p_j)`, the morphism `F` adjoins the fillers of `K` up to two-cells (is a weak
filling extension) when for every globular extension `D`, every morphism `G : E → D` and every
family `k` of fillers `k_j` of the image pairs `G(p_j)`:
(1) there are a morphism `U : E' → D` and a two-cell `α : U ∘ F ⇒ G` that carries the fillers of
`K` to `k` (`def:carries-fillers`); and (2) any two morphisms `U, U' : E' → D` with two-cells
`α : U ∘ F ⇒ G` and `α' : U' ∘ F ⇒ G` that both carry the fillers of `K` to `k` are joined. There
is no hypothesis on `E`. -/
def IsWeakFillingBy {E E' : GlobularExtension} {F : GlobularFunctor E E'} (K : FillerData F) :
    Prop :=
  ∀ (D : GlobularExtension) (G : GlobularFunctor E D) (k : FillerFamily K G),
    (∃ (U : GlobularFunctor E' D) (α : TwoCell (GlobularFunctor.comp U F) G),
        CarriesFillers K k α) ∧
      ∀ (U U' : GlobularFunctor E' D) (α : TwoCell (GlobularFunctor.comp U F) G)
        (α' : TwoCell (GlobularFunctor.comp U' F) G),
        CarriesFillers K k α → CarriesFillers K k α' → Joined U U'

/-- **Weak colimit** (blueprint `def:weak-colimit`). For a globular extension `E`, an
omega-chain `c` of the category of globular extensions up to two-cells starting at `E` and a
cocone `cc` under `c` with vertex `E'`, the cocone `cc` is a weak colimit when it is a colimit
cocone of `c` in that category (`def:chain-colimit`): for every cocone `δ` under `c` with vertex
`W` there is exactly one morphism `m : E' → W` of that category with `m ∘ cc_n = δ_n` for every
`n`. -/
def IsWeakColimit {E E' : GlobularExtension} {c : ChainFrom extClassCat E} (cc : c.CoconeAt E') :
    Prop :=
  cc.IsColimit

/-- **Weakly relative cellular morphism** (blueprint `def:weakly-rel-cellular`). For globular
extensions `E` and `E'`, a class `f : E → E'` of morphisms up to two-cells is weakly relative
cellular when there are an omega-chain `c` of the category of globular extensions up to
two-cells starting at `E`, whose step `c_n → c_{n+1}` is, for every `n`, the class `[G]` of a
morphism `G` that adjoins the fillers of some filler data `K` over `G` up to two-cells
(`def:weak-filling`), and a weak colimit cocone of `c` with vertex `E'` (`def:weak-colimit`)
whose leg at `0` is `f`. -/
def ExtClass.IsWeaklyRelCellular {E E' : GlobularExtension} (f : ExtClass E E') : Prop :=
  ∃ (c : ChainFrom extClassCat E) (cc : c.CoconeAt E'),
    (∀ n : Nat, ∃ (G : GlobularFunctor (c.obj n) (c.next n)) (K : FillerData G),
      IsWeakFillingBy K ∧ c.step n = G.cls) ∧ IsWeakColimit cc ∧ cc.leg 0 = f

/-- **Weakly cellular globular extension** (blueprint `def:weakly-cellular`). A globular
extension `C` is weakly cellular when there are a globular completion `Θ` and a morphism
`F : Θ → C` of globular extensions whose class `[F]` is weakly relative cellular
(`def:weakly-rel-cellular`). There is exactly one class `Θ → C` (`prop:completion-initial`), and
the choice of the completion does not matter (`prop:weakly-cellular-any-completion`). -/
def IsWeaklyCellular (C : GlobularExtension) : Prop :=
  ∃ (Θ : GlobularExtension) (F : GlobularFunctor Θ C), IsCompletion Θ ∧
    F.cls.IsWeaklyRelCellular

end HomotopyHypothesis.Globular
