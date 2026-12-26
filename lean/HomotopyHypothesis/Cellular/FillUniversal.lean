import HomotopyHypothesis.Cellular.FillLift
import HomotopyHypothesis.Cellular.Filling

/-!
# Filling extensions exist: the universal property of the filling extension

This file formalizes lem:fill-unique, lem:fill-is-filling and thm:filling-exists of the section
"Filling extensions exist" (`sec:filling-exists`, chapter/cellular/fillexists.tex) of the
blueprint chapter "Cellular globular extensions".

Fix a globular extension `E` and a family `(p_j)_{j ∈ I}` of parallel pairs of `E`, the pair
`p_j` of dimension `n_j` at the object `S_j`, and let `E → E[p]` be the morphism to the filling
extension, with the adjoined fillers `φ_j` of the image pairs (Cellular/FillExt.lean). Let
`G : E → D` be a morphism of globular extensions and `k_j` a filler of `G(p_j)` for each `j`. A
morphism `U : E[p] → D` that extends `G` along `E → E[p]`, carrying the `φ_j` to the `k_j`,
agrees with the reading in `(D, G, k)` on every total term (`fill_map_eq`). The proof is an
induction on terms: a term `mor(f)` by the equation `U ∘ (E → E[p]) = G`, a formal filler by the
condition on fillers, a composite by functoriality, and a formal mediating term `med_T(u)` by the
uniqueness of mediating morphisms out of the image `G(c^E_T)` of the chosen colimit cocone of a
table, a colimit cocone in `D`. So the reading (lem:fill-lift, Cellular/FillLift.lean) is the
only such extension, and `E → E[p]` adjoins exactly the fillers `φ_j`
(`isFillingBy_fillGlobular`).

The theorem that filling extensions exist (`exists_filling`, thm:filling-exists) follows: for
every globular extension `X` and every family of parallel pairs of `X` there are a morphism
`H : X → Y` of globular extensions and fillers of the image pairs such that `H` adjoins exactly
these fillers. Apart from the choice made from it in Cellular/ChosenFilling.lean
(def:chosen-filling), it is the only declaration of the construction of Cellular/FillTerms.lean,
Cellular/FillExt.lean, Cellular/FillLift.lean and this file that the rest of the library uses.
The identities `comp_eqToHom_cancel` and `comp_eqToHom_cancel'` on transports have no blueprint
node of their own; they serve the proof of lem:fill-unique.

## Background

Recall from Cellular/Filling.lean the filler data `FillerData F` over a morphism `F`, written
`K = (I, p, h)` (def:filler-data); the condition `Extends K k U` that `U` extends `G` along `F`,
carrying `h` to `k` (def:extends): `U ∘ F = G` as functors, and for every `i` the image cell
`U(h_i)`, followed by the transport of the equation `U(F(X_i)) = G(X_i)`, is `k_i`; and the
property `IsFillingBy K` that `F` adjoins exactly the fillers of `K` (def:is-filling-by). Recall
from Cellular/FillTerms.lean and Cellular/FillLift.lean the terms, the triples `(D, G, k)`
(`FillModel`), the reading `FillTerm.readVal M t ht` of a total term and the reading morphism
`fillLift M`; and from Prerequisites/Iso.lean that `eqToHom h : X → Y` is the transport of an
equation `h : X = Y` of objects (rem:transport).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

variable {E : GlobularExtension} {I : Type} {pair : I → ParallelPair E}

/-- A transport followed by the transport back cancels. In a small category, for an equation
`h : X = Y` of objects with transport morphism `e_h : X → Y` and a morphism `x : Y → Z`,
`(x ∘ e_h) ∘ e_h⁻¹ = x`, where `e_h⁻¹ : Y → X` is the transport morphism of the reversed
equation. It has no blueprint node of its own; it is used in the proof of lem:fill-unique. -/
theorem comp_eqToHom_cancel {C : SmallCategory} {X Y Z : C.Obj} (x : C.Hom Y Z) (h : X = Y) :
    C.comp (C.comp x (eqToHom h)) (eqToHom h.symm) = x :=
  Eq.trans (C.assoc _ _ _) (Eq.trans (congrArg (fun t => C.comp x t) (eqToHom_comp_symm h))
    (C.comp_id x))

/-- The transport back followed by the transport cancels. In a small category, for an equation
`h : X = Y` of objects with transport morphism `e_h : X → Y` and a morphism `x : X → Z`,
`(x ∘ e_h⁻¹) ∘ e_h = x`, where `e_h⁻¹ : Y → X` is the transport morphism of the reversed
equation. It has no blueprint node of its own; it is used in the proof of lem:fill-unique. -/
theorem comp_eqToHom_cancel' {C : SmallCategory} {X Y Z : C.Obj} (x : C.Hom X Z) (h : X = Y) :
    C.comp (C.comp x (eqToHom h.symm)) (eqToHom h) = x :=
  Eq.trans (C.assoc _ _ _) (Eq.trans (congrArg (fun t => C.comp x t) (eqToHom_symm_comp h))
    (C.comp_id x))

/-- Extensions agree with the reading (blueprint lem:fill-unique). Let `E` be a globular
extension, `p = (p_j)_{j ∈ I}` a family of parallel pairs of `E`, `G : E → D` a morphism of
globular extensions, `k_j` a filler of the image pair `G(p_j)` for each `j ∈ I`, and
`U : E[p] → D` a morphism of globular extensions that extends `G` along `F : E → E[p]`, carrying
the adjoined fillers `φ_j` to the `k_j` (def:extends, for the filler data `(I, p, φ)`). Then for
every total term `t : a → b`, `e_b ∘ U([t]) = r_M(t) ∘ e_a`, where `M = (D, G, k)` and
`e_a : U(a) → G(a)` is the transport morphism of the equation `U(a) = G(a)` (`Extends.obj_eq`);
this is the blueprint's `U([t]) = r_M(t)`, read through these equations. The proof is by
induction on `t`: `mor(f)` by condition (i) of def:extends; `fill_j` by condition (ii); a
composite by functoriality; `med_T(u)` because the two sides have the same composites with the
legs of the colimit cocone `G(c^E_T)`, by the induction hypothesis at the components `u_X`. -/
theorem fill_map_eq {D : GlobularExtension} {G : GlobularFunctor E D}
    (k : (j : I) → Filler D (ParallelPair.map G (pair j))) (U : GlobularFunctor (fillExt pair) D)
    (hU : Extends (⟨I, pair, fillFiller pair⟩ : FillerData (fillGlobular pair)) k U) :
    ∀ {a b : E.cat.Obj} (t : FillTerm pair a b) (ht : t.Total),
      D.cat.comp (eqToHom (hU.obj_eq b)) (U.functor.map (FillTerm.cls t ht))
        = D.cat.comp (FillTerm.readVal ⟨D, G, k⟩ t ht) (eqToHom (hU.obj_eq a)) := by
  obtain ⟨hUF, hfill⟩ := hU
  intro a b t
  induction t with
  | mor f =>
    intro ht
    have hr : FillTerm.readVal ⟨D, G, k⟩ (FillTerm.mor f) ht = G.functor.map f :=
      Option.some.inj ((FillTerm.read_readVal _ _ ht).symm.trans (FillTerm.read_mor _ f))
    rw [hr]
    exact Functor.map_eq_of_eq hUF f
  | fill j =>
    intro ht
    have hr : FillTerm.readVal ⟨D, G, k⟩ (FillTerm.fill j) ht
        = D.cat.comp (k j).cell (eqToHom (G.obj_incl ((pair j).dim + 1))) :=
      Option.some.inj ((FillTerm.read_readVal _ _ ht).symm.trans rfl)
    rw [hr, ← hfill j]
    show _ = D.cat.comp (D.cat.comp (D.cat.comp (eqToHom _) (D.cat.comp (U.functor.map _)
      (eqToHom (U.obj_incl ((pair j).dim + 1)).symm))) (eqToHom _)) (eqToHom _)
    refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun x => D.cat.comp _ x) (eqToHom_trans _ _)).symm
    refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
    exact (congrArg (fun x => D.cat.comp (eqToHom _) x)
      (comp_eqToHom_cancel' (U.functor.map _) (U.obj_incl ((pair j).dim + 1)))).symm
  | comp g f ihg ihf =>
    intro ht
    have hg := (FillTerm.Total.of_comp ht).left
    have hf := (FillTerm.Total.of_comp ht).right
    have hr : FillTerm.readVal ⟨D, G, k⟩ (FillTerm.comp g f) ht
        = D.cat.comp (FillTerm.readVal ⟨D, G, k⟩ g hg) (FillTerm.readVal ⟨D, G, k⟩ f hf) :=
      Option.some.inj ((FillTerm.read_readVal _ _ ht).symm.trans
        (FillTerm.read_comp _ g f (FillTerm.read_readVal _ g hg) (FillTerm.read_readVal _ f hf)))
    rw [hr]
    show D.cat.comp (eqToHom _) (U.functor.map ((fillExt pair).cat.comp (FillTerm.cls g hg)
      (FillTerm.cls f hf))) = _
    refine Eq.trans (congrArg (fun x => D.cat.comp (eqToHom _) x)
      (U.functor.map_comp (FillTerm.cls g hg) (FillTerm.cls f hf))) ?_
    refine Eq.trans (D.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun x => D.cat.comp x _) (ihg hg)) ?_
    refine Eq.trans (D.cat.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun x => D.cat.comp _ x) (ihf hf)) ?_
    exact (D.cat.assoc _ _ _).symm
  | med T z u ih =>
    intro ht
    obtain ⟨hv, hval⟩ := FillTerm.readVal_med ⟨D, G, k⟩ ht
    let ez := Functor.obj_eq_of_eq hUF z
    let ec := Functor.obj_eq_of_eq hUF (chosenCocone E T).pt
    let m :=
      D.cat.comp (D.cat.comp (eqToHom ez) (U.functor.map (FillTerm.cls _ ht))) (eqToHom ec.symm)
    have hm : m = FillTerm.readVal ⟨D, G, k⟩ (FillTerm.med T z u) ht := by
      rw [hval]
      refine (G.preserves T (chosenCocone E T) (chosenCocone_isColimit E T)).desc_unique
        (medCocone ⟨D, G, k⟩ T z _ hv) m (fun X => ?_)
      have hleg := Functor.map_eq_of_eq hUF ((chosenCocone E T).leg X)
      have hG : G.functor.map ((chosenCocone E T).leg X)
          = D.cat.comp (D.cat.comp (eqToHom ec) (U.functor.map ((fillIncl pair).map
            ((chosenCocone E T).leg X)))) (eqToHom (Functor.obj_eq_of_eq hUF _).symm) :=
        Eq.trans (comp_eqToHom_cancel _ _).symm
          (congrArg (fun x => D.cat.comp x (eqToHom (Functor.obj_eq_of_eq hUF _).symm)) hleg.symm)
      show D.cat.comp m (G.functor.map ((chosenCocone E T).leg X))
        = FillTerm.readVal ⟨D, G, k⟩ (u X) (ht.of_med X)
      rw [hG]
      refine Eq.trans (D.cat.assoc _ _ _).symm ?_
      have h1 : D.cat.comp m (D.cat.comp (eqToHom ec) (U.functor.map ((fillIncl pair).map
          ((chosenCocone E T).leg X))))
          = D.cat.comp (eqToHom ez) (U.functor.map (FillTerm.cls (u X) (ht.of_med X))) := by
        show D.cat.comp (D.cat.comp (D.cat.comp (eqToHom ez) (U.functor.map (FillTerm.cls _ ht)))
          (eqToHom ec.symm)) (D.cat.comp (eqToHom ec) (U.functor.map ((fillIncl pair).map
            ((chosenCocone E T).leg X)))) = _
        refine Eq.trans (D.cat.assoc _ _ _) ?_
        refine Eq.trans (congrArg (fun x => D.cat.comp (D.cat.comp (eqToHom ez)
          (U.functor.map (FillTerm.cls _ ht))) x) (Eq.trans (D.cat.assoc _ _ _).symm
            (Eq.trans (congrArg (fun x => D.cat.comp x _) (eqToHom_symm_comp ec))
              (D.cat.id_comp _)))) ?_
        refine Eq.trans (D.cat.assoc _ _ _) ?_
        refine congrArg (fun x => D.cat.comp (eqToHom ez) x) ?_
        refine Eq.trans (U.functor.map_comp _ _).symm ?_
        exact congrArg U.functor.map (fill_med_leg ht X)
      refine Eq.trans (congrArg (fun x => D.cat.comp x (eqToHom _)) h1) ?_
      refine Eq.trans (congrArg (fun x => D.cat.comp x (eqToHom _)) (ih X (ht.of_med X))) ?_
      exact comp_eqToHom_cancel _ _
    rw [← hm]
    exact (comp_eqToHom_cancel' _ ec).symm

/-- The filling extension adjoins exactly the adjoined fillers (blueprint lem:fill-is-filling).
For a globular extension `E` and a family `p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the
morphism `F : E → E[p]` adjoins exactly the fillers of the filler data `(I, p, φ)`, where `φ_j` is
the adjoined filler of `p_j` (def:is-filling-by). For a morphism `G : E → D` and fillers `k_j` of
the pairs `G(p_j)`, the reading `L_M` in `M = (D, G, k)` extends `G` along `F`, carrying the
`φ_j` to the `k_j` (lem:fill-lift); two morphisms that do so agree with the reading on every total
term (lem:fill-unique), hence are equal. -/
theorem isFillingBy_fillGlobular (pair : I → ParallelPair E) :
    IsFillingBy (⟨I, pair, fillFiller pair⟩ : FillerData (fillGlobular pair)) := by
  intro D G k
  let M : FillModel pair := ⟨D, G, k⟩
  refine ⟨⟨fillLift M, fillLiftFunctor_comp M, fun j => ?_⟩, fun U U' hU hU' => ?_⟩
  · refine Eq.trans (congrArg (fun t => D.cat.comp t _) (eqToHom_of_refl _)) ?_
    refine Eq.trans (D.cat.id_comp _) ?_
    show D.cat.comp (FillTerm.readVal M (FillTerm.fill j) _) (eqToHom _) = (k j).cell
    have h := FillTerm.read_readVal M (FillTerm.fill j) (fun _ => ⟨_, rfl⟩)
    have h2 : FillTerm.readVal M (FillTerm.fill j) (fun _ => ⟨_, rfl⟩)
        = D.cat.comp (k j).cell (eqToHom (G.obj_incl ((pair j).dim + 1))) :=
      (Option.some.inj h).symm
    refine Eq.trans (congrArg (fun t => D.cat.comp t _) h2) ?_
    refine Eq.trans (D.cat.assoc _ _ _) ?_
    exact Eq.trans (congrArg (fun t => D.cat.comp (k j).cell t) (eqToHom_comp_symm _))
      (D.cat.comp_id _)
  · obtain ⟨hUF, hfill⟩ := hU
    obtain ⟨hUF', hfill'⟩ := hU'
    have hobj : ∀ x, U.functor.obj x = U'.functor.obj x := fun x =>
      (Functor.obj_eq_of_eq hUF x).trans (Functor.obj_eq_of_eq hUF' x).symm
    refine GlobularFunctor.ext (Functor.ext_eqToHom _ _ hobj (fun {x y} f => ?_))
    revert f
    refine fun f => Quotient.inductionOn f (fun t => ?_)
    have h := fill_map_eq k U ⟨hUF, hfill⟩ t.val t.property
    have h' := fill_map_eq k U' ⟨hUF', hfill'⟩ t.val t.property
    refine eqToHom_comp_inj (Functor.obj_eq_of_eq hUF' y) _ _ ?_
    refine Eq.trans (D.cat.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun z => D.cat.comp z _) (eqToHom_trans _ _)) ?_
    refine Eq.trans h ?_
    refine Eq.trans ?_ (D.cat.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (fun z => D.cat.comp z _) h'.symm)
    refine Eq.trans ?_ (D.cat.assoc _ _ _).symm
    exact congrArg (fun z => D.cat.comp _ z) (eqToHom_trans _ _).symm

/-- Filling extensions exist (blueprint thm:filling-exists). For every globular extension `X` and
every family `p = (p_j)_{j ∈ I}` of parallel pairs of `X`, there are a globular extension `Y`, a
morphism `H : X → Y` of globular extensions and, for each `j ∈ I`, a filler `ψ_j` of the image
pair `H(p_j)`, such that `H` adjoins exactly the fillers of the filler data `(I, p, ψ)`
(def:is-filling-by). The witnesses are the filling extension `X[p]`, its morphism from `X` and the
adjoined fillers (`isFillingBy_fillGlobular`). Outside Cellular/FillTerms.lean,
Cellular/FillExt.lean, Cellular/FillLift.lean and this file, the construction is used only
through this theorem. -/
theorem exists_filling (X : GlobularExtension) {I : Type} (pair : I → ParallelPair X) :
    ∃ (Y : GlobularExtension) (H : GlobularFunctor X Y)
      (ψ : (j : I) → Filler Y (ParallelPair.map H (pair j))),
      IsFillingBy (⟨I, pair, ψ⟩ : FillerData H) :=
  ⟨fillExt pair, fillGlobular pair, fillFiller pair, isFillingBy_fillGlobular pair⟩

end HomotopyHypothesis.Globular
