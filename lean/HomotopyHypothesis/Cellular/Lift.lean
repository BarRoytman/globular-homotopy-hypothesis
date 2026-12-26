import HomotopyHypothesis.Cellular.Tower
import HomotopyHypothesis.Globular.Indiscrete
import HomotopyHypothesis.Globular.Completion

/-!
# Carrying fillers along a morphism, and extending along a relative cellular morphism

This file formalizes def:carried-fillers, lem:extends-image-fillers and lem:extends-postcomp of
the section "Adjoining fillers" (`sec:adjoining-fillers`, chapter/cellular/filling.tex), and the
proof of thm:lift-rel-cellular (with rem:lift-no-uniqueness) of the section "Extending along
relative cellular morphisms" (`sec:lift-rel-cellular`, chapter/cellular/lift.tex), of the
blueprint chapter "Cellular globular extensions".

Carried fillers. A filler `φ` of the image of a parallel pair under `G : A → W`, carried along
`V : W → W'`, is a filler `V(φ)` of the image under `V ∘ G` (`Filler.mapAlong`, and
`FillerFamily.mapAlong` for families). For filler data `K = (I, p, h)` over `F : E → E'`, every
morphism `V : E' → W` extends `V ∘ F` along `F`, carrying `h` to the image fillers `V(h)`
(`imageFillers`, `extends_imageFillers`); and if `U` extends `G` along `F`, carrying `h` to `k`,
then `V ∘ U` extends `V ∘ G`, carrying `h` to `V(k)` (`Extends.postcomp`). Along a morphism into
an indiscrete extension (Globular/Indiscrete.lean) the fillers of any pairs are the unique
morphisms from the globes (`indiscreteFillers`).

The lifting lemma (`IsRelativeCellular.exists_extension`; the form that the blueprint's tag of
thm:lift-rel-cellular names is `exists_extension_of_isRelativeCellular`, Cellular/Main.lean). Let
`F : C → D` be a relative cellular morphism and `W` a globular extension in which every parallel
pair has a filler. Every morphism `G : C → W` then satisfies `G = U ∘ F` for some `U : D → W`. Fix a
presentation of `F`, with stages `C_n` and steps `F_n : C_n → C_{n+1}`. By recursion on `n`, the
functor at stage `n + 1` is an extension of the functor at stage `n` along `F_n`, carrying the
fillers adjoined at that step to fillers chosen in `W` (`RelCellular.liftStage`). The stage functors
form a cocone over the tower (`RelCellular.liftCocone`), and the colimit property of `D` in the
category of globular extensions gives `U`. The fillers are chosen, so `U` need not be unique
(rem:lift-no-uniqueness).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Fillers

variable {E E' : GlobularExtension} {F : GlobularFunctor E E'}

/-- A filler carried along a morphism (blueprint def:carried-fillers (1)). For morphisms of
globular extensions `G : A → W` and `V : W → W'`, a parallel pair `p = (a, b)` of `A` and a
filler `φ` of its image `G(p)`, the image cell `V(φ)` is a filler of the image `(V ∘ G)(p)`. Its
source and target are `V(G(a))` and `V(G(b))` (cor:image-src-tgt), and these are the images of
`a` and `b` under the composite (lem:image-cell-composite). -/
def Filler.mapAlong {A W W' : GlobularExtension} (V : GlobularFunctor W W')
    (G : GlobularFunctor A W) {p : ParallelPair A} (φ : Filler W (ParallelPair.map G p)) :
    Filler W' (ParallelPair.map (GlobularFunctor.comp V G) p) where
  cell := V.cell φ.cell
  is_filler :=
    ⟨Eq.trans (V.cell_src φ.cell).symm
        (Eq.trans (congrArg V.cell φ.is_filler.left) (GlobularFunctor.comp_cell V G p.src).symm),
      Eq.trans (V.cell_tgt φ.cell).symm
        (Eq.trans (congrArg V.cell φ.is_filler.right) (GlobularFunctor.comp_cell V G p.tgt).symm)⟩

/-- A family of fillers carried along a morphism (blueprint def:carried-fillers (2)). For filler
data `K` over `F : E → E'`, morphisms `G : E → W` and `V : W → W'`, and a family `k` of fillers
for `K` along `G` (def:filler-family), the family `V(k) = (V(k_j))_j` of fillers for `K` along
`V ∘ G`. -/
def FillerFamily.mapAlong (K : FillerData F) {W W' : GlobularExtension}
    (V : GlobularFunctor W W') {G : GlobularFunctor E W} (k : FillerFamily K G) :
    FillerFamily K (GlobularFunctor.comp V G) :=
  fun j => Filler.mapAlong V G (k j)

/-- The image fillers (blueprint def:carried-fillers (3)). For filler data `K = (I, p, h)` over
`F : E → E'` and a morphism `V : E' → W`, the family `V(h) = (V(h_j))_j` of fillers for `K`
along `V ∘ F`. -/
def imageFillers (K : FillerData F) {W : GlobularExtension} (V : GlobularFunctor E' W) :
    FillerFamily K (GlobularFunctor.comp V F) :=
  fun j => Filler.mapAlong V F (K.filler j)

/-- A morphism out of the target extends its composite (blueprint lem:extends-image-fillers).
For filler data `K = (I, p, h)` over `F : E → E'` and a morphism `V : E' → W`, `V` extends
`V ∘ F` along `F`, carrying `h` to the image fillers `V(h)` (def:extends). Condition (i) is the
equation `V ∘ F = V ∘ F`, and in condition (ii) the transport morphism is an identity. -/
theorem extends_imageFillers (K : FillerData F) {W : GlobularExtension}
    (V : GlobularFunctor E' W) : Extends K (imageFillers K V) V :=
  ⟨rfl, fun j => W.cat.id_comp (V.cell (K.filler j).cell)⟩

/-- Composing an extension with a morphism on the left (blueprint lem:extends-postcomp). Let
`K = (I, p, h)` be filler data over `F : E → E'`, `G : E → W` a morphism, `k` a family of
fillers for `K` along `G`, and `U : E' → W` a morphism that extends `G` along `F`, carrying `h`
to `k`. Then for every morphism `V : W → W'`, the composite `V ∘ U` extends `V ∘ G` along `F`,
carrying `h` to `V(k)` (def:carried-fillers (2)). Condition (i) is `V ∘ U ∘ F = V ∘ G`. For
(ii), the image under `V` of the composite of a transport morphism with a cell is the image of
the transport morphism after the image of the cell (lem:cell-postcomp), and `V` carries
transport morphisms to transport morphisms. -/
theorem Extends.postcomp (K : FillerData F) {W W' : GlobularExtension}
    {G : GlobularFunctor E W} {k : FillerFamily K G} {U : GlobularFunctor E' W}
    (hU : Extends K k U) (V : GlobularFunctor W W') :
    Extends K (FillerFamily.mapAlong K V k) (GlobularFunctor.comp V U) := by
  refine Exists.elim hU (fun h hfill => ?_)
  refine ⟨congrArg (fun t => Functor.comp V.functor t) h, fun j => ?_⟩
  have e₂ : U.obj (F.obj (K.pair j).obj) = G.obj (K.pair j).obj :=
    Functor.obj_eq_of_eq h (K.pair j).obj
  have hc : V.cell (W.cat.comp (eqToHom e₂) (U.cell (K.filler j).cell))
      = W'.cat.comp (eqToHom (congrArg V.functor.obj e₂)) (V.cell (U.cell (K.filler j).cell)) :=
    Eq.trans (GlobularFunctor.cell_postcomp V (eqToHom e₂) (U.cell (K.filler j).cell))
      (congrArg (fun t => W'.cat.comp t (V.cell (U.cell (K.filler j).cell)))
        (Functor.map_eqToHom V.functor e₂))
  refine Eq.trans ?_ (congrArg V.cell (hfill j))
  refine Eq.trans ?_ hc.symm
  exact congrArg (fun t => W'.cat.comp (eqToHom (congrArg V.functor.obj e₂)) t)
    (GlobularFunctor.comp_cell V U (K.filler j).cell)

/-- The fillers along a morphism into an indiscrete extension. For filler data `K` over
`F : E → E'`, a set `A`, a function `g : ℕ → A` and a morphism `G : E → Ind(A, g)`, the family
of fillers for `K` along `G` in which the filler of each image pair is the unique morphism from
the globe one dimension up; its source and target conditions hold because any two parallel
morphisms of `Ind(A, g)` are equal (lem:indiscrete-has-fillers). It has no blueprint node of its
own; it is used in the proof of lem:filling-object-functions. -/
def indiscreteFillers (K : FillerData F) {A : Type} {g : Nat → A}
    (G : GlobularFunctor E (indiscreteExt A g)) : FillerFamily K G :=
  fun _ => ⟨(), ⟨rfl, rfl⟩⟩

end Fillers

section Tower

variable {C D : GlobularExtension} {F : GlobularFunctor C D}

/-- The stage morphisms `U_n : C_n → W` of the proof of blueprint thm:lift-rel-cellular. For a
presentation of a relative cellular morphism `F : C → D`, with stages `C_n` and steps
`F_n : C_n → C_{n+1}`, a globular extension `W` that has fillers and a morphism `G : C → W`:
`U_0 = G`, and `U_{n+1}` is a chosen morphism that extends `U_n` along `F_n` (def:extends),
carrying the fillers adjoined by `F_n` to fillers `k_{n,i}` chosen in `W`. The extension exists
because `F_n` adjoins exactly those fillers (def:is-filling-by), and the fillers in `W` exist
because `W` has fillers (def:has-fillers). It has no blueprint node of its own. -/
noncomputable def RelCellular.liftStage (P : RelCellular F) {W : GlobularExtension}
    (hW : HasFillers W) (G : GlobularFunctor C W) :
    (n : Nat) → GlobularFunctor (P.tower.chain.obj n) W
  | 0 => G
  | n + 1 => Classical.choose ((P.tower.free n W (P.liftStage hW G n)
      (fun _ => Classical.choice (hW _))).left)

/-- The stage morphisms are compatible with the steps (proof of blueprint
thm:lift-rel-cellular): `U_{n+1} ∘ F_n = U_n` for every `n`. This is condition (i) of the chosen
extension (def:extends), an equation of underlying functors. -/
theorem RelCellular.liftStage_step (P : RelCellular F) {W : GlobularExtension}
    (hW : HasFillers W) (G : GlobularFunctor C W) (n : Nat) :
    GlobularFunctor.comp (P.liftStage hW G (n + 1)) (P.tower.chain.step n)
      = P.liftStage hW G n :=
  Exists.elim (Classical.choose_spec ((P.tower.free n W (P.liftStage hW G n)
      (fun _ => Classical.choice (hW _))).left))
    (fun h _ => GlobularFunctor.ext h)

/-- The stage morphisms `U_n` as a cocone with vertex `W` under the chain of the tower of the
presentation, in the category of globular extensions (def:chain-cocone); part of the proof of
blueprint thm:lift-rel-cellular. -/
noncomputable def RelCellular.liftCocone (P : RelCellular F) {W : GlobularExtension}
    (hW : HasFillers W) (G : GlobularFunctor C W) :
    P.tower.chain.CoconeAt (C := extCat) W where
  leg := P.liftStage hW G
  leg_step := P.liftStage_step hW G

/-- Extending along a relative cellular morphism (blueprint thm:lift-rel-cellular). Let
`F : C → D` be a relative cellular morphism (def:is-rel-cellular), `W` a globular extension that
has fillers (def:has-fillers), and `G : C → W` a morphism of globular extensions. Then there is a
morphism `U : D → W` with `U ∘ F = G`. Fix a presentation of `F`. Its target is a colimit of its
tower in the category of globular extensions, so the cocone of stage morphisms
(`RelCellular.liftCocone`) factors through it by a morphism `U : D → W`, whose composite with the
leg at stage `0` is `U_0 = G`; that leg is `F`. The fillers are chosen, so `U` need not be unique
(rem:lift-no-uniqueness). -/
theorem IsRelativeCellular.exists_extension (hF : IsRelativeCellular F) {W : GlobularExtension}
    (hW : HasFillers W) (G : GlobularFunctor C W) :
    ∃ U : GlobularFunctor D W, GlobularFunctor.comp U F = G := by
  refine Nonempty.elim hF (fun P => ?_)
  refine Exists.elim (P.isColimit W (P.liftCocone hW G)) (fun m hm => ⟨m, ?_⟩)
  have h0 : extCat.comp m (P.cocone.leg 0) = P.liftStage hW G 0 := hm.left 0
  rw [P.leg_zero] at h0
  exact h0

end Tower

end HomotopyHypothesis.Globular
