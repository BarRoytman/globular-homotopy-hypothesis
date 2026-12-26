import HomotopyHypothesis.Cellular.FillTerms

/-!
# Filling extensions exist: the filling extension as a globular extension, and its fillers

This file formalizes def:fill-cat (its functor from `E`), lem:fill-colimit, def:fill-ext and
def:fill-filler of the section "Filling extensions exist" (`sec:filling-exists`,
chapter/cellular/fillexists.tex) of the blueprint chapter "Cellular globular extensions", and the
class of a total term of def:fill-hom.

Fix a globular extension `E` and a family `(p_j)_{j ∈ I}` of parallel pairs of `E`, the pair `p_j`
of dimension `n_j` at the object `S_j`, and let `E[p]` be the category of the filling extension of
Cellular/FillTerms.lean. The functor `E → E[p]` is the identity on objects and sends a morphism `f`
to the class `[mor(f)]` of its term (`fillIncl`). For every table `T`, the image of the chosen
colimit cocone `c^E_T` is a colimit cocone in `E[p]` (`fill_isColimit`): the legs of a cocone in
`E[p]` are classes of total terms `u_X`, whose readings satisfy the cocone condition in every triple
`(D, G, k)`, so the formal mediating term `med_T(u)` is total and its class is a mediating morphism;
it is the only one, because in every triple the reading of a morphism out of the vertex is
determined by its composites with the legs of a colimit cocone. So `E[p]`, with the globes of `E`
and these colimits, is a globular extension (`fillExt`), and `E → E[p]` is a morphism of globular
extensions (`fillGlobular`).

The class `[fill_j]` of the formal filler is a filler of the image of `p_j` in `E[p]`
(`fillFiller`): its source and target are the classes of the terms of the source and target cells
of `p_j`, because, `k_j` being a filler of `G(p_j)`, the readings agree in every triple
(`fill_face`).

## Background

Recall from Cellular/FillTerms.lean the terms `FillTerm p a b` (def:fill-term), the triples
`M = (D, G, k)` of a globular extension `D`, a morphism `G : E → D` and fillers `k_j` of the image
pairs `G(p_j)` (`FillModel`, def:fill-term, with fields `tgt`, `map`, `fill`), the readings
`FillTerm.read M t` (def:fill-reading), total terms `FillTerm.Total`, the cocone condition
`IsMedFamily` for a family of readings and its cocone `medCocone`, and the category `fillCat` of
classes of total terms (def:fill-cat). Recall from Globular/Globe.lean the face maps
`Globe.face n (n + 1) h e : D_n → D_{n+1}` of the globes, for the faces `e = σ, τ`
(def:globe-face), and from Globular/Cell.lean the image cell `G.cell c` of a cell `c`
(def:image-cell). A cocone `c` (`Cocone`, def:cocone) has a vertex `c.pt` and legs `c.leg X`, and
`Cocone.map M c` is its image under a functor `M`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

variable {E : GlobularExtension} {I : Type} {pair : I → ParallelPair E}

/-- The functor from `E` to the category of the filling extension (blueprint def:fill-cat). For
a globular extension `E` and a family `p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the functor
`E → E[p]` that is the identity on objects and sends a morphism `f` of `E` to `[mor(f)]`. It
preserves identities by definition, and composites because `G(g ∘ f) = G(g) ∘ G(f)` in every
triple `(D, G, k)`. -/
def fillIncl (pair : I → ParallelPair E) : Functor E.cat (fillCat (pair := pair)) where
  obj a := a
  map f := Quotient.mk _ ⟨FillTerm.mor f, fun _ => ⟨_, rfl⟩⟩
  map_id _ := rfl
  map_comp g f := Quotient.sound (fun M => by
    rw [FillTerm.read_comp M _ _ rfl rfl]
    exact congrArg some (M.map.functor.map_comp g f))

/-- The factors of a total composite term are total: for terms `f : a → b` and `g : b → c` such
that the composite term `g ∘ f` is total, `g` and `f` are total, since a composite has a reading
only when both factors have one (clause (3) of def:fill-reading). It has no blueprint node of its
own; it is used in the proof of lem:fill-unique. -/
theorem FillTerm.Total.of_comp {a b c : E.cat.Obj} {g : FillTerm pair b c}
    {f : FillTerm pair a b} (h : (FillTerm.comp g f).Total) : g.Total ∧ f.Total := by
  refine ⟨fun M => ?_, fun M => ?_⟩
  · refine Exists.elim (h M) (fun m hm => ?_)
    rw [FillTerm.read_comp_unfold] at hm
    cases hg : FillTerm.read M g with
    | none => rw [hg] at hm; exact absurd hm.symm (Option.some_ne_none m)
    | some g' => exact ⟨g', rfl⟩
  · refine Exists.elim (h M) (fun m hm => ?_)
    rw [FillTerm.read_comp_unfold] at hm
    cases hf : FillTerm.read M f with
    | none =>
      cases hg : FillTerm.read M g with
      | none => rw [hg] at hm; exact absurd hm.symm (Option.some_ne_none m)
      | some g' => rw [hg, hf] at hm; exact absurd hm.symm (Option.some_ne_none m)
    | some f' => exact ⟨f', rfl⟩

/-- The class of a total term (blueprint def:fill-hom). For a total term `t : a → b`, its class
`[t]`, a morphism `a → b` of the category `E[p]` of the filling extension. -/
def FillTerm.cls {a b : E.cat.Obj} (t : FillTerm pair a b) (ht : t.Total) :
    FillHom (pair := pair) a b :=
  Quotient.mk _ ⟨t, ht⟩

/-- Clause (1) of blueprint def:fill-reading, unfolded. For a triple `M = (D, G, k)` and a
morphism `f : a → b` of `E`, `r_M(mor(f)) = G(f)`. The equation holds by definition; it has no
blueprint node of its own. -/
theorem FillTerm.read_mor (M : FillModel pair) {a b : E.cat.Obj} (f : E.cat.Hom a b) :
    FillTerm.read M (FillTerm.mor (pair := pair) f) = some (M.map.functor.map f) := rfl

/-- The reading of a formal mediating term over a cocone (clause (4) of blueprint
def:fill-reading). For a triple `M = (D, G, k)`, a table `T`, an object `z` of `E`, terms
`u_X : ι(D_{T(X)}) → z` for the vertices `X` of the zigzag graph of `T`, and morphisms
`v_X : G(ι(D_{T(X)})) → G(z)` of `D` with `r_M(u_X) = v_X` for every `X` and satisfying the
cocone condition, `r_M(med_T(u))` is the mediating morphism, out of the image `G(c^E_T)` of the
chosen colimit cocone, to the cocone with legs `v_X`. It has no blueprint node of its own; it is
used in the proofs of lem:fill-colimit, lem:fill-lift and lem:fill-unique. -/
theorem FillTerm.read_med (M : FillModel pair) (T : Table) (z : E.cat.Obj)
    (u : (X : Zigzag.Vert T.width) → FillTerm pair (E.incl.obj (T.label X)) z)
    (v : (X : Zigzag.Vert T.width) →
      M.tgt.cat.Hom (M.map.obj (E.incl.obj (T.label X))) (M.map.obj z))
    (hu : ∀ X, FillTerm.read M (u X) = some (v X)) (hv : IsMedFamily M T z v) :
    FillTerm.read M (FillTerm.med T z u) = some
      ((M.map.preserves T (chosenCocone E T) (chosenCocone_isColimit E T)).desc
        (medCocone M T z v hv)) := by
  have hex : ∃ v : (X : Zigzag.Vert T.width) → M.tgt.cat.Hom
      (M.map.obj (E.incl.obj (T.label X))) (M.map.obj z),
      (∀ X, FillTerm.read M (u X) = some (v X)) ∧ IsMedFamily M T z v := ⟨v, hu, hv⟩
  have hc : Classical.choose hex = v := funext (fun X =>
    Option.some.inj (Eq.trans ((Classical.choose_spec hex).left X).symm (hu X)))
  rw [FillTerm.read_med_unfold]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  refine congrArg some ?_
  subst hc
  rfl

/-- The chosen colimits stay colimits (blueprint lem:fill-colimit). For a globular extension `E`,
a family `p = (p_j)_{j ∈ I}` of parallel pairs of `E` and a table `T`, the image of the chosen
colimit cocone `c^E_T` under the functor `E → E[p]` is a colimit cocone. For a cocone `d` in
`E[p]`, choose total terms `u_X` representing its legs. The cocone equations of `d` say that the
readings of the `u_X` satisfy the cocone condition in every triple `(D, G, k)`, so the formal
mediating term `med_T(u)` is total, and its class is a mediating morphism. A morphism `m` with the
same composites with the legs is the class of a total term whose reading in each triple has the
same composites as the reading of `med_T(u)` with the legs of the colimit cocone `G(c^E_T)`; so
the two readings agree in every triple, and `m = [med_T(u)]`. -/
theorem fill_isColimit (T : Table) :
    IsColimit (Cocone.map (fillIncl pair) (chosenCocone E T)) := by
  intro d
  let t : (X : Zigzag.Vert T.width) →
      {u : FillTerm pair (E.incl.obj (T.label X)) d.pt // u.Total} :=
    fun X => Classical.choose (Quotient.exists_rep (d.leg X))
  have ht : ∀ X, Quotient.mk _ (t X) = d.leg X := fun X =>
    Classical.choose_spec (Quotient.exists_rep (d.leg X))
  -- The cocone equations of `d`, read in a triple: the readings of the chosen terms `u_X`
  -- satisfy the cocone condition in every triple.
  have hcone : ∀ (M : FillModel pair) {X Y : Zigzag.Vert T.width}
      (p : (Zigzag.category T.width).Hom X Y),
      FillTerm.read M (FillTerm.comp (t Y).val (FillTerm.mor (E.incl.map (T.mapPath p))))
        = FillTerm.read M (t X).val := by
    intro M X Y p
    have h := d.leg_comp p
    rw [← ht Y, ← ht X] at h
    exact Quotient.exact h M
  let v : (M : FillModel pair) → (X : Zigzag.Vert T.width) →
      M.tgt.cat.Hom (M.map.obj (E.incl.obj (T.label X))) (M.map.obj d.pt) :=
    fun M X => Classical.choose ((t X).property M)
  have hv : ∀ M X, FillTerm.read M (t X).val = some (v M X) := fun M X =>
    Classical.choose_spec ((t X).property M)
  have hfam : ∀ M, IsMedFamily M T d.pt (v M) := by
    intro M X Y p
    have h := hcone M p
    rw [FillTerm.read_comp M _ _ (hv M Y) rfl, hv M X] at h
    exact Option.some.inj h
  let med := FillTerm.med T d.pt (fun X => (t X).val)
  have hmed : ∀ M, FillTerm.read M med = some
      ((M.map.preserves T (chosenCocone E T) (chosenCocone_isColimit E T)).desc
        (medCocone M T d.pt (v M) (hfam M))) := fun M =>
    FillTerm.read_med M T d.pt _ (v M) (hv M) (hfam M)
  have htot : med.Total := fun M => ⟨_, hmed M⟩
  refine ⟨FillTerm.cls med htot, fun X => ?_, fun m hm => ?_⟩
  · refine Eq.trans ?_ (ht X)
    refine Quotient.sound (fun M => ?_)
    show FillTerm.read M (FillTerm.comp med (FillTerm.mor ((chosenCocone E T).leg X)))
      = FillTerm.read M (t X).val
    rw [FillTerm.read_comp M _ _ (hmed M) rfl, hv M X]
    exact congrArg some ((M.map.preserves T (chosenCocone E T)
      (chosenCocone_isColimit E T)).desc_leg (medCocone M T d.pt (v M) (hfam M)) X)
  · revert hm
    refine Quotient.inductionOn m (fun s hs => Quotient.sound (fun M => ?_))
    refine Exists.elim (s.property M) (fun s' hs' => ?_)
    show FillTerm.read M s.val = FillTerm.read M med
    rw [hs', hmed M]
    refine congrArg some ((M.map.preserves T (chosenCocone E T)
      (chosenCocone_isColimit E T)).desc_unique (medCocone M T d.pt (v M) (hfam M)) s'
        (fun X => ?_))
    have h := hs X
    rw [← ht X] at h
    have h2 := Quotient.exact h M
    show M.tgt.cat.comp s' (M.map.functor.map ((chosenCocone E T).leg X)) = v M X
    have h3 : FillTerm.read M (FillTerm.comp s.val (FillTerm.mor ((chosenCocone E T).leg X)))
        = FillTerm.read M (t X).val := h2
    rw [FillTerm.read_comp M _ _ hs' rfl, hv M X] at h3
    exact Option.some.inj h3

/-- The filling extension (blueprint def:fill-ext). For a globular extension `E` and a family
`p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the globular extension `E[p]` formed by the category
`E[p]` of def:fill-cat and the functor from the globes `ι` of `E` followed by the functor
`E → E[p]`; the diagram of a table `T` has the colimit cocone given by the image of `c^E_T`
(lem:fill-colimit). -/
def fillExt (pair : I → ParallelPair E) : GlobularExtension where
  cat := fillCat (pair := pair)
  incl := Functor.comp (fillIncl pair) E.incl
  table_colimit T := ⟨Cocone.map (fillIncl pair) (chosenCocone E T), fill_isColimit T⟩

/-- The morphism to the filling extension (blueprint def:fill-ext). For a globular extension `E`
and a family `p = (p_j)_{j ∈ I}` of parallel pairs of `E`, the morphism of globular extensions
`F : E → E[p]` whose underlying functor is `E → E[p]` of def:fill-cat. It commutes with the
globes by definition, and it carries every colimit cocone of the diagram of a table to a colimit
cocone, since it carries the chosen one to a colimit cocone (lem:fill-colimit,
lem:colimit-map-of-map). -/
def fillGlobular (pair : I → ParallelPair E) : GlobularFunctor E (fillExt pair) where
  functor := fillIncl pair
  globes := rfl
  preserves T c hc := IsColimit.map_of_map (fillIncl pair) (chosenCocone E T) c
    (chosenCocone_isColimit E T) hc (fill_isColimit T)

/-- The faces of a formal filler, read in a triple. For a triple `M = (D, G, k)`, an index
`j ∈ I` and a face `e ∈ {σ, τ}` of the globes, the reading `r_M(fill_j) = k_j ∘ e_j` followed by
the image under `G` of the face map `ι(D_{n_j}) → ι(D_{n_j+1})` of `e` is `G(a_j)` for `e = σ`
and `G(b_j)` for `e = τ`, where `p_j = (a_j, b_j)`. It holds because `k_j` is a filler of
`G(p_j)`. It has no blueprint node of its own; it is used to show that the adjoined fillers of
def:fill-filler are fillers. -/
theorem fill_face (M : FillModel pair) (j : I) (e : Globe.Face) :
    M.tgt.cat.comp (M.tgt.cat.comp (M.fill j).cell (eqToHom (M.map.obj_incl ((pair j).dim + 1))))
        (M.map.functor.map (E.incl.map (Globe.face (pair j).dim ((pair j).dim + 1)
          (Nat.lt_succ_self _) e)))
      = M.map.functor.map (match e with
          | Globe.Face.sigma => (pair j).src
          | Globe.Face.tau => (pair j).tgt) := by
  have hf : M.tgt.cat.comp (M.fill j).cell (M.tgt.globeFace (pair j).dim e)
      = M.map.cell (match e with
          | Globe.Face.sigma => (pair j).src
          | Globe.Face.tau => (pair j).tgt) := by
    cases e with
    | sigma => exact (M.fill j).is_filler.left
    | tau => exact (M.fill j).is_filler.right
  refine Eq.trans (M.tgt.cat.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun t => M.tgt.cat.comp (M.fill j).cell t)
    (Functor.map_eq_of_eq M.map.globes _)) ?_
  refine Eq.trans (M.tgt.cat.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => M.tgt.cat.comp t _) hf) ?_
  refine Eq.trans (M.tgt.cat.assoc _ _ _) ?_
  exact Eq.trans (congrArg (fun t => M.tgt.cat.comp _ t) (eqToHom_symm_comp _))
    (M.tgt.cat.comp_id _)

/-- The adjoined fillers (blueprint def:fill-filler). For a globular extension `E`, a family
`p = (p_j)_{j ∈ I}` of parallel pairs of `E` and an index `j ∈ I`, the adjoined filler
`φ_j = [fill_j]`, a filler of the image pair `F(p_j)` in `E[p]`. Its source and target are the
classes of the terms of the source and target cells of `p_j`, because the readings of the two
sides agree in every triple `(D, G, k)` (`fill_face`). -/
def fillFiller (pair : I → ParallelPair E) (j : I) :
    Filler (fillExt pair) (ParallelPair.map (fillGlobular pair) (pair j)) where
  cell := FillTerm.cls (FillTerm.fill j) (fun _ => ⟨_, rfl⟩)
  is_filler := by
    have key : ∀ (e : Globe.Face) (s : E.Cell (pair j).dim (pair j).obj),
        (∀ M : FillModel pair, M.tgt.cat.comp (M.tgt.cat.comp (M.fill j).cell
          (eqToHom (M.map.obj_incl ((pair j).dim + 1)))) (M.map.functor.map (E.incl.map
            (Globe.face (pair j).dim ((pair j).dim + 1) (Nat.lt_succ_self _) e)))
          = M.map.functor.map s) →
        (fillExt pair).cat.comp (FillTerm.cls (FillTerm.fill j) (fun _ => ⟨_, rfl⟩))
            ((fillExt pair).globeFace (pair j).dim e)
          = (fillGlobular pair).cell s := by
      intro e s hs
      show _ = (fillExt pair).cat.comp ((fillIncl pair).map s) (eqToHom _)
      refine Eq.trans ?_ (congrArg (fun t => (fillExt pair).cat.comp ((fillIncl pair).map s) t)
        (eqToHom_of_refl _).symm)
      refine Quotient.sound (fun M => ?_)
      show FillTerm.read M (FillTerm.comp (FillTerm.fill j) (FillTerm.mor _))
        = FillTerm.read M (FillTerm.comp (FillTerm.mor s) (FillTerm.mor (E.cat.id _)))
      rw [FillTerm.read_comp M _ _ rfl rfl, FillTerm.read_comp M _ _ rfl rfl]
      refine congrArg some (Eq.trans (hs M) ?_)
      rw [M.map.functor.map_id]
      exact (M.tgt.cat.comp_id _).symm
    exact ⟨key Globe.Face.sigma (pair j).src (fun M => fill_face M j Globe.Face.sigma),
      key Globe.Face.tau (pair j).tgt (fun M => fill_face M j Globe.Face.tau)⟩

end HomotopyHypothesis.Globular
