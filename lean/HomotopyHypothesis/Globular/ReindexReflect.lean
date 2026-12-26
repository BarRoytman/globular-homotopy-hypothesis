import HomotopyHypothesis.Globular.Reindex
import HomotopyHypothesis.Globular.Whisker

/-!
# The comparison of a re-indexing, and the image of a morphism

This file formalizes the second half of the section "Re-indexing" (`sec:reindexing`) of the
blueprint chapter on globular extensions: the comparison of a re-indexing reflects two-cells and
fillers (`lem:reindex-reflects-two-cells`, `lem:reindex-reflects-fillers`) and is an isomorphism up
to two-cells when it has a right inverse up to two-cells (`lem:reindex-iso`); and the image
factorization of a morphism (`def:image-factorization`, `lem:image-factor`,
`lem:image-comparison`).

Let `o^*D` be the re-indexing of a globular extension `D` along a function `o` from a type `X` to
the objects of `D`, with comparison `P : o^*D → D` (`Globular/Reindex.lean`). The comparison
reflects two-cells: for morphisms `A, B : Y → o^*D`, every two-cell `P ∘ A ⇒ P ∘ B` is, with the
same components, a two-cell `A ⇒ B` (`TwoCell.ofReindex`, `Joined.of_reindex`). It reflects fillers:
for a parallel pair `q` of `o^*D`, every filler of the image pair `P(q)` is the image of a filler
of `q` (`Filler.ofReindex`, `Filler.ofReindex_map`). If `P ∘ Q` is joined to `id_D` for a morphism
`Q : D → o^*D`, then `Q ∘ P` is joined to `id_{o^*D}`, so that the class `[P]` is an isomorphism up
to two-cells with inverse `[Q]` (`reindex_iso_of_rightInverse`). Indeed `P ∘ (Q ∘ P)` is
`(P ∘ Q) ∘ P`, which is joined to `P`, and `P` reflects two-cells.

For a morphism `F : E → E'` of globular extensions, the image `im F` (`imageExt F`) is the
re-indexing of `E'` along the object function of `F`: its objects are those of `E`, its morphisms
`a → b` the morphisms `F(a) → F(b)` of `E'`, and its globes those of `E`. The table condition of the
re-indexing holds because `F` carries a colimit cocone of every table diagram of `E` to one of `E'`
(`image_tables`). Then `F = P ∘ I` by definition (`imageComparison_comp_imageIncl`), with
`I : E → im F` the identity on objects and `F` on morphisms (`imageIncl`), and `P : im F → E'` the
comparison (`imageComparison`). The factor `I` is injective and surjective on objects
(`imageIncl_obj_injective`, `imageIncl_obj_surjective`). As the comparison of a re-indexing, `P`
reflects fillers and is an isomorphism up to two-cells when it has a right inverse up to two-cells
(`imageComparison_reflectsFillers`, `imageComparison_iso_of_rightInverse`). Outside this file the
image, its factor and its comparison are used only through these statements and
`imageComparison_comp_imageIncl`.

## Background

Recall from `Globular/Reindex.lean` the re-indexing `o^*D` (`reindexExt ι hι hT`, `def:reindex`) for
a function `ι_X : ℕ → X` with `o(ι_X(n)) = ι(D_n)` for every `n` (`hι`) and the condition `hT` that
for every table `T` some colimit cocone under the diagram of `T` in `D` has a vertex isomorphic to
some `o(x)`, and its comparison `P` (`reindexGlobular ι hι hT`). Recall from `Globular/Cell.lean`
that a parallel pair `q` (`ParallelPair`, `def:parallel-pair`) is a dimension `q.dim`, an object
`q.obj` and two parallel `q.dim`-cells `q.src` and `q.tgt` there; that a filler of `q` (`Filler`,
`def:filler`) is a `(q.dim + 1)`-cell with source `q.src` and target `q.tgt`; that a morphism `F`
carries `q` to the image pair `ParallelPair.map F q` (`def:image-pair`) and a filler `φ` to the
image filler `Filler.map F φ`, with cell `F(φ)` (`def:image-filler`); and that
`D.globeFace d e : ι(D_d) → ι(D_{d+1})` is the image of the face `e_{d,d+1}` for a label `e`
(`def:cell-face`). Two-cells and joined morphisms are those of `Globular/TwoCell.lean` and
`Globular/Whisker.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Reflect

variable {D : GlobularExtension} {X : Type} {o : X → D.cat.Obj} {ι : Nat → X}
  {hι : ∀ n : Nat, o (ι n) = D.incl.obj n}
  {hT : ∀ T : Table, ∃ (x : X) (c : Cocone (Functor.comp D.incl T.functor)),
    IsColimit c ∧ Nonempty (Iso (C := D.cat) c.pt (o x))}

/-- The image of a cell under the comparison of a re-indexing. It has no blueprint node of its own;
the proof of `lem:reindex-reflects-two-cells` uses it. For an element `x` of `X` and an `n`-cell `z`
of `o^*D` at `x`, that is, a morphism `o(ι_X(n)) → o(x)` of `D`, the image cell `P(z)` is `z` after
the transport morphism of the equation `ι(D_n) = o(ι_X(n))`. -/
theorem reindexGlobular_cell {n : Nat} {x : X} (z : (reindexExt ι hι hT).Cell n x) :
    (reindexGlobular ι hι hT).cell z = D.cat.comp z (eqToHom (hι n).symm) := rfl

/-- **The comparison reflects two-cells** (blueprint `lem:reindex-reflects-two-cells` (1)): for a
globular extension `Y`, morphisms `A, B : Y → o^*D` and a two-cell `α : P ∘ A ⇒ P ∘ B`, the two-cell
`A ⇒ B` with the same components as `α`. The morphisms of `o^*D` are those of `D`, so the
components of `α` form a natural isomorphism from `A` to `B`; its condition at a cell is that of `α`
with the transport morphism of the comparison cancelled. -/
def TwoCell.ofReindex {Y : GlobularExtension} {A B : GlobularFunctor Y (reindexExt ι hι hT)}
    (α : TwoCell (GlobularFunctor.comp (reindexGlobular ι hι hT) A)
      (GlobularFunctor.comp (reindexGlobular ι hι hT) B)) : TwoCell A B where
  iso :=
    { app := fun y =>
        { hom := (α.iso.app y).hom
          inv := (α.iso.app y).inv
          inv_hom := (α.iso.app y).inv_hom
          hom_inv := (α.iso.app y).hom_inv }
      naturality := fun f => α.iso.naturality f }
  cell {n Z} y := by
    have h := α.cell y
    rw [GlobularFunctor.comp_cell, GlobularFunctor.comp_cell] at h
    exact comp_eqToHom_inj (C := D.cat) (hι n).symm _ _ (Eq.trans (D.cat.assoc _ _ _) h)

/-- **Joined after the comparison means joined** (blueprint `lem:reindex-reflects-two-cells` (2)):
for a globular extension `Y` and morphisms `A, B : Y → o^*D`, if `P ∘ A` and `P ∘ B` are joined,
then `A` and `B` are joined. -/
theorem Joined.of_reindex {Y : GlobularExtension} {A B : GlobularFunctor Y (reindexExt ι hι hT)}
    (h : Joined (GlobularFunctor.comp (reindexGlobular ι hι hT) A)
      (GlobularFunctor.comp (reindexGlobular ι hι hT) B)) : Joined A B :=
  Nonempty.elim h (fun α => ⟨TwoCell.ofReindex α⟩)

/-- The face condition of a cell moved into the re-indexing. It has no blueprint node of its own;
the proof of `lem:reindex-reflects-fillers` uses it. For an element `x` of `X`, a `(d + 1)`-cell `φ`
of `D` at `o(x)`, a morphism `s : o(ι_X(d)) → o(x)` and a label `e`: if the face `φ ∘ ι(e_{d,d+1})`
of `φ` is `s` read through `ι(D_d) = o(ι_X(d))`, then `φ` read through
`o(ι_X(d + 1)) = ι(D_{d+1})`, composed with the image of `e_{d,d+1}` in `o^*D`, is `s`. -/
theorem reindex_face_cond {d : Nat} {x : X} (φ : D.Cell (d + 1) (o x))
    (s : D.cat.Hom (o (ι d)) (o x))
    (e : Globe.Face) (hφ : D.cat.comp φ (D.globeFace d e) = D.cat.comp s (eqToHom (hι d).symm)) :
    D.cat.comp (D.cat.comp φ (eqToHom (hι (d + 1))))
        (D.cat.comp (eqToHom (hι (d + 1)).symm) (D.cat.comp (D.globeFace d e)
          (eqToHom (hι d).symm.symm))) = s := by
  refine Eq.trans (D.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp φ t) (Eq.trans (D.cat.assoc _ _ _).symm
    (Eq.trans (congrArg (fun t => D.cat.comp t _) (eqToHom_comp_symm (hι (d + 1))))
      (D.cat.id_comp _)))) ?_
  refine Eq.trans (D.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => D.cat.comp t (eqToHom (hι d).symm.symm)) hφ) ?_
  refine Eq.trans (D.cat.assoc _ _ _) ?_
  exact Eq.trans (congrArg (fun t => D.cat.comp s t) (eqToHom_symm_comp (hι d))) (D.cat.comp_id _)

/-- **The comparison reflects fillers** (blueprint `lem:reindex-reflects-fillers`, the filler `ψ`):
for a parallel pair `q` of `o^*D` of dimension `n` and a filler `φ` of the image pair `P(q)` in `D`,
the filler `ψ` of `q` whose cell is the cell of `φ` read through `o(ι_X(n + 1)) = ι(D_{n+1})`. -/
def Filler.ofReindex {q : ParallelPair (reindexExt ι hι hT)}
    (φ : Filler D (ParallelPair.map (reindexGlobular ι hι hT) q)) :
    Filler (reindexExt ι hι hT) q where
  cell := D.cat.comp φ.cell (eqToHom (hι (q.dim + 1)))
  is_filler := ⟨reindex_face_cond (o := o) (ι := ι) (hι := hι) φ.cell q.src Globe.Face.sigma
      φ.is_filler.left,
    reindex_face_cond (o := o) (ι := ι) (hι := hι) φ.cell q.tgt Globe.Face.tau φ.is_filler.right⟩

/-- **The reflected filler maps back** (blueprint `lem:reindex-reflects-fillers`, the equation
`P(ψ) = φ`): for a parallel pair `q` of `o^*D` and a filler `φ` of `P(q)`, the image cell under `P`
of the cell of the filler `ψ = Filler.ofReindex φ` is the cell of `φ`, since the two transport
morphisms cancel. -/
theorem Filler.ofReindex_map {q : ParallelPair (reindexExt ι hι hT)}
    (φ : Filler D (ParallelPair.map (reindexGlobular ι hι hT) q)) :
    (reindexGlobular ι hι hT).cell (Filler.ofReindex φ).cell = φ.cell := by
  show D.cat.comp (D.cat.comp φ.cell (eqToHom (hι (q.dim + 1)))) (eqToHom (hι (q.dim + 1)).symm)
    = φ.cell
  exact Eq.trans (D.cat.assoc _ _ _) (Eq.trans (congrArg (fun t => D.cat.comp φ.cell t)
    (eqToHom_comp_symm _)) (D.cat.comp_id _))

/-- **A comparison with a right inverse up to two-cells** (blueprint `lem:reindex-iso`): for a
morphism of globular extensions `Q : D → o^*D` with `P ∘ Q` joined to `id_D`, the composite `Q ∘ P`
is joined to `id_{o^*D}`. So `[P]` and `[Q]` are inverse isomorphisms up to two-cells.

The proof is that of the blueprint: `P ∘ (Q ∘ P)` is `(P ∘ Q) ∘ P`, which is joined to
`id_D ∘ P = P ∘ id_{o^*D}` (`lem:joined-comp`), and `P` reflects joined morphisms
(`lem:reindex-reflects-two-cells` (2)). -/
theorem reindex_iso_of_rightInverse (Q : GlobularFunctor D (reindexExt ι hι hT))
    (hQ : Joined (GlobularFunctor.comp (reindexGlobular ι hι hT) Q) (GlobularFunctor.id D)) :
    Joined (GlobularFunctor.comp Q (reindexGlobular ι hι hT)) (GlobularFunctor.id _) := by
  refine Joined.of_reindex ?_
  -- `P ∘ (Q ∘ P) = (P ∘ Q) ∘ P` is joined to `id_D ∘ P`.
  show Joined (GlobularFunctor.comp (GlobularFunctor.comp (reindexGlobular ι hι hT) Q)
      (reindexGlobular ι hι hT))
    (GlobularFunctor.comp (GlobularFunctor.id D) (reindexGlobular ι hι hT))
  exact Joined.comp hQ (Joined.refl (reindexGlobular ι hι hT))

end Reflect

/-! ### The image factorization of a morphism -/

section Image

variable {E E' : GlobularExtension} (F : GlobularFunctor E E')

/-- The table condition of the image (proof of blueprint `def:image-factorization`): for a morphism
`F : E → E'` of globular extensions and a table `T`, there are an object `x` of `E` and a colimit
cocone under the diagram of `T` in `E'` whose vertex is isomorphic to `F(x)`. It is the image
under `F` of a colimit cocone of the diagram of `T` in `E`, with `x` its vertex. -/
theorem image_tables (T : Table) : ∃ (x : E.cat.Obj) (c : Cocone (Functor.comp E'.incl T.functor)),
    IsColimit c ∧ Nonempty (Iso (C := E'.cat) c.pt (F.obj x)) :=
  Exists.elim (E.table_colimit T) (fun c hc =>
    ⟨c.pt, F.mapCocone c, F.mapCocone_isColimit hc, ⟨Iso.refl _⟩⟩)

/-- **The image of a morphism** (blueprint `def:image-factorization`): for a morphism `F : E → E'`
of globular extensions, the globular extension `im F`, the re-indexing of `E'` along the object
function of `F`, with the globes `n ↦ ι(D_n)` of `E`. Its objects are the objects of `E`, and its
morphisms `a → b` are the morphisms `F(a) → F(b)` of `E'`. -/
def imageExt : GlobularExtension :=
  reindexExt (D := E') (o := F.functor.obj) E.incl.obj F.obj_incl (image_tables F)

/-- The comparison of the image (blueprint `def:image-factorization`): for a morphism `F : E → E'`
of globular extensions, the morphism of globular extensions `P : im F → E'` that is `F` on objects
and the identity on morphisms, the comparison of the re-indexing. -/
def imageComparison : GlobularFunctor (imageExt F) E' :=
  reindexGlobular (D := E') (o := F.functor.obj) E.incl.obj F.obj_incl (image_tables F)

/-- The factor of the image (blueprint `def:image-factorization`): for a morphism `F : E → E'` of
globular extensions, the morphism of globular extensions `I : E → im F` that is the identity on
objects and `F` on morphisms. It commutes with the functors from the globes because `F` does. It
carries colimit cocones of table diagrams to colimit cocones because their images under the
comparison are their images under `F`, and the comparison reflects colimits
(`lem:reindex-ext` (1)). -/
def imageIncl : GlobularFunctor E (imageExt F) where
  functor :=
    { obj := fun a => a
      map := fun f => F.functor.map f
      map_id := fun a => F.functor.map_id a
      map_comp := fun g f => F.functor.map_comp g f }
  globes := Functor.ext _ _ rfl (fun {n m} g => heq_of_eq (by
    show F.functor.map (E.incl.map g)
      = conj (C := E'.cat) (F.obj_incl n).symm (F.obj_incl m).symm (E'.incl.map g)
    exact (conj_of_comp (F.obj_incl n).symm (F.obj_incl m).symm (E'.incl.map g)
      (F.functor.map (E.incl.map g)) (F.map_incl g).symm).symm))
  preserves T c hc := reindex_isColimit_of_map _ (F.preserves T c hc)

/-- **The image factorization** (blueprint `lem:image-factor` (1)): for a morphism `F : E → E'` of
globular extensions, `P ∘ I = F`. It holds by definition. -/
theorem imageComparison_comp_imageIncl :
    GlobularFunctor.comp (imageComparison F) (imageIncl F) = F := rfl

/-- **The factor of the image is injective on objects** (blueprint `lem:image-factor` (2)): for a
morphism `F : E → E'` of globular extensions, the factor `I : E → im F` is injective on objects,
being the identity on objects. -/
theorem imageIncl_obj_injective : Function.Injective (imageIncl F).functor.obj :=
  fun _ _ h => h

/-- **The factor of the image is surjective on objects** (blueprint `lem:image-factor` (3)): for a
morphism `F : E → E'` of globular extensions, the factor `I : E → im F` is surjective on objects,
being the identity on objects. -/
theorem imageIncl_obj_surjective : Function.Surjective (imageIncl F).functor.obj :=
  fun b => ⟨b, rfl⟩

/-- **The comparison of the image reflects fillers** (blueprint `lem:image-comparison` (1)): for a
morphism `F : E → E'` of globular extensions with comparison `P : im F → E'`, a parallel pair `q` of
`im F` and a filler `φ` of `P(q)` in `E'`, there is a filler `ψ` of `q` whose image filler `P(ψ)`
has the cell of `φ`; since a filler is determined by its cell, this says `P(ψ) = φ`. It is
`lem:reindex-reflects-fillers` for the re-indexing `im F`. -/
theorem imageComparison_reflectsFillers (q : ParallelPair (imageExt F))
    (φ : Filler E' (ParallelPair.map (imageComparison F) q)) :
    ∃ ψ : Filler (imageExt F) q, (Filler.map (imageComparison F) ψ).cell = φ.cell :=
  ⟨Filler.ofReindex φ, Filler.ofReindex_map φ⟩

/-- **The comparison of the image with a right inverse up to two-cells** (blueprint
`lem:image-comparison` (2)): for a morphism `F : E → E'` of globular extensions with comparison
`P : im F → E'` and a morphism of globular extensions `Q : E' → im F` with `P ∘ Q` joined to
`id_{E'}`, the composite `Q ∘ P` is joined to `id_{im F}`. It is `lem:reindex-iso` for the
re-indexing `im F`. -/
theorem imageComparison_iso_of_rightInverse (Q : GlobularFunctor E' (imageExt F))
    (hQ : Joined (GlobularFunctor.comp (imageComparison F) Q) (GlobularFunctor.id E')) :
    Joined (GlobularFunctor.comp Q (imageComparison F)) (GlobularFunctor.id (imageExt F)) :=
  reindex_iso_of_rightInverse (hT := image_tables F) Q hQ

end Image

end HomotopyHypothesis.Globular
