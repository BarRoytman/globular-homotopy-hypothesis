import HomotopyHypothesis.Cellular.FillExt

/-!
# Filling extensions exist: the reading as a morphism out of the filling extension

This file formalizes lem:fill-lift of the section "Filling extensions exist"
(`sec:filling-exists`, chapter/cellular/fillexists.tex) of the blueprint chapter "Cellular
globular extensions", the reading of a total term as a morphism (def:fill-reading), and three
lemmas on formal mediating terms used in the proof of lem:fill-unique.

Fix a globular extension `E`, a family `(p_j)_{j ∈ I}` of parallel pairs of `E`, the pair `p_j` of
dimension `n_j` at the object `S_j`, and a triple `(D, G, k)` of a globular extension `D`, a
morphism `G : E → D` and fillers `k_j` of the image pairs `G(p_j)`. The reading of total terms in
`M = (D, G, k)` is a functor from the filling extension `E[p]` to `D` (`fillLiftFunctor`): it is
well defined on classes, since identified terms have equal readings, and it preserves identities
and composites, since the readings of the term of an identity and of a composite term are an
identity and a composite. Its composite with the functor `E → E[p]` is the functor of `G`
(`fillLiftFunctor_comp`), and it is a morphism of globular extensions `L_M : E[p] → D`
(`fillLift`): it
commutes with the globes because `G` does, and it carries the image of the chosen colimit cocone of
a table `T` to the image under `G` of that cocone, a colimit cocone. This is the existence half of
the universal property of `E → E[p]` (lem:fill-is-filling).

For a total formal mediating term `med_T(u)`, the components `u_X` are total
(`FillTerm.Total.of_med`), the reading of `med_T(u)` is the mediating morphism of the readings of
the `u_X` (`FillTerm.readVal_med`), and the class of `med_T(u)` after the class of the term of a
leg of the chosen colimit cocone is the class of the component (`fill_med_leg`). These are used in
the proof of the uniqueness half (lem:fill-unique, Cellular/FillUniversal.lean).

## Background

Recall from Cellular/FillTerms.lean the terms `FillTerm p a b` (def:fill-term) with the formal
mediating terms `FillTerm.med T z u`, the triples `FillModel p` (fields `tgt`, `map`, `fill` for
`D`, `G`, `k`), the readings `FillTerm.read M t` with values in `Option` (def:fill-reading), total
terms `FillTerm.Total`, the cocone condition `IsMedFamily` and the cocone `medCocone` of a family
satisfying it, and the category `fillCat` of classes of total terms; and from
Cellular/FillExt.lean the functor `fillIncl p : E → E[p]`, the classes `FillTerm.cls t ht`, the
filling extension `fillExt p` and the colimit cocones of lem:fill-colimit (`fill_isColimit`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

variable {E : GlobularExtension} {I : Type} {pair : I → ParallelPair E}

/-- The reading of a total term, as a morphism (blueprint def:fill-reading, last sentence). For a
triple `M = (D, G, k)` and a total term `t : a → b`, the reading `r_M(t)`, a morphism
`G(a) → G(b)` of `D`. It is chosen from the proof that the reading is defined; there is only one
choice, since it is the value of `FillTerm.read M t`. -/
noncomputable def FillTerm.readVal (M : FillModel pair) {a b : E.cat.Obj} (t : FillTerm pair a b)
    (ht : t.Total) : M.tgt.cat.Hom (M.map.obj a) (M.map.obj b) :=
  Classical.choose (ht M)

/-- For a triple `M = (D, G, k)` and a total term `t`, the reading `FillTerm.read M t` is defined
and equals the morphism `FillTerm.readVal M t ht`. It has no blueprint node of its own. -/
theorem FillTerm.read_readVal (M : FillModel pair) {a b : E.cat.Obj} (t : FillTerm pair a b)
    (ht : t.Total) : FillTerm.read M t = some (FillTerm.readVal M t ht) :=
  Classical.choose_spec (ht M)

/-- The reading as a functor (blueprint lem:fill-lift (1), the underlying functor). For a triple
`M = (D, G, k)`, the functor `E[p] → D` that is `G` on objects and sends the class `[t]` of a
total term to its reading `r_M(t)`. It is well defined because identified terms have equal
readings, and it preserves identities and composites because the term of an identity reads as an
identity and a composite term as the composite of the readings. -/
noncomputable def fillLiftFunctor (M : FillModel pair) : Functor (fillExt pair).cat M.tgt.cat where
  obj := M.map.obj
  map {a b} f := Quotient.lift (fun t : {t : FillTerm pair a b // t.Total} =>
      FillTerm.readVal M t.val t.property)
    (fun t t' h => Option.some.inj (Eq.trans (FillTerm.read_readVal M _ _).symm
      (Eq.trans ((show ∀ M' : FillModel pair, FillTerm.read M' t.val = FillTerm.read M' t'.val
        from h) M) (FillTerm.read_readVal M _ _)))) f
  map_id a := Option.some.inj (Eq.trans (FillTerm.read_readVal M _ _).symm
    (Eq.trans rfl (congrArg some (M.map.functor.map_id a))))
  map_comp g f := Quotient.inductionOn₂ g f (fun _ _ => Option.some.inj (Eq.trans
    (FillTerm.read_readVal M _ _).symm (FillTerm.read_comp M _ _ (FillTerm.read_readVal M _ _)
      (FillTerm.read_readVal M _ _))))

/-- The reading after the functor from `E` is `G` (blueprint lem:fill-lift (2)). For a triple
`M = (D, G, k)`, `L_M ∘ F = G` as an equation of underlying functors, where `F : E → E[p]`; it
holds because `r_M(mor(f)) = G(f)` for every morphism `f` of `E`. -/
theorem fillLiftFunctor_comp (M : FillModel pair) :
    Functor.comp (fillLiftFunctor M) (fillIncl pair) = M.map.functor :=
  Functor.ext _ _ rfl (fun f => heq_of_eq (Option.some.inj (Eq.trans
    (FillTerm.read_readVal M (FillTerm.mor f) _).symm (FillTerm.read_mor M f))))

/-- The reading is a morphism of globular extensions (blueprint lem:fill-lift (1)). For a triple
`M = (D, G, k)`, the morphism of globular extensions `L_M : E[p] → D` whose underlying functor is
`fillLiftFunctor M`. It commutes with the globes because its composite with `E → E[p]` is the
functor of `G`, which does; and it carries every colimit cocone of the diagram of a table `T` to a
colimit cocone, since it carries the image of `c^E_T` in `E[p]` (a colimit cocone by
lem:fill-colimit) to the colimit cocone `G(c^E_T)` (lem:colimit-map-of-map). -/
noncomputable def fillLift (M : FillModel pair) : GlobularFunctor (fillExt pair) M.tgt where
  functor := fillLiftFunctor M
  globes :=
    Eq.trans (congrArg (fun G => Functor.comp G E.incl) (fillLiftFunctor_comp M)) M.map.globes
  preserves T c hc := by
    have key : ∀ (Gf : Functor E.cat M.tgt.cat),
        Functor.comp (fillLiftFunctor M) (fillIncl pair) = Gf →
        IsColimit (Cocone.map Gf (chosenCocone E T)) →
        IsColimit
          (Cocone.map (fillLiftFunctor M) (Cocone.map (fillIncl pair) (chosenCocone E T))) := by
      intro Gf h hG
      subst h
      exact hG
    exact IsColimit.map_of_map (fillLiftFunctor M) (Cocone.map (fillIncl pair) (chosenCocone E T)) c
      (fill_isColimit T) hc (key M.map.functor (fillLiftFunctor_comp M)
        (M.map.preserves T (chosenCocone E T) (chosenCocone_isColimit E T)))

/-- The components of a total formal mediating term are total. For a table `T`, an object `z` of
`E` and terms `u_X : ι(D_{T(X)}) → z` for the vertices `X` of the zigzag graph of `T` such that
`med_T(u)` is total, every `u_X` is total, since `med_T(u)` has a reading only when every `u_X`
has one (clause (4) of def:fill-reading). It has no blueprint node of its own; it is used in the
proof of lem:fill-unique. -/
theorem FillTerm.Total.of_med {T : Table} {z : E.cat.Obj}
    {u : (X : Zigzag.Vert T.width) → FillTerm pair (E.incl.obj (T.label X)) z}
    (h : (FillTerm.med T z u).Total) (X : Zigzag.Vert T.width) : (u X).Total := by
  intro M
  refine Exists.elim (h M) (fun m hm => ?_)
  by_cases hc : ∃ v : (X : Zigzag.Vert T.width) → M.tgt.cat.Hom
      (M.map.obj (E.incl.obj (T.label X))) (M.map.obj z),
      (∀ X, FillTerm.read M (u X) = some (v X)) ∧ IsMedFamily M T z v
  · exact Exists.elim hc (fun v hv => ⟨v X, hv.left X⟩)
  · rw [FillTerm.read_med_unfold, dite_eq_right_of_eq_false (eq_false hc)] at hm
    exact absurd hm.symm (Option.some_ne_none m)

/-- The reading of a total formal mediating term. For a triple `M = (D, G, k)`, a table `T`, an
object `z` of `E` and terms `u_X : ι(D_{T(X)}) → z` for the vertices `X` of the zigzag graph of
`T` such that `med_T(u)` is total, the readings `r_M(u_X)` satisfy the cocone condition, and
`r_M(med_T(u))` is the mediating morphism, out of `G(c^E_T)`, to the cocone with these legs. It
has no blueprint node of its own; it is used in the proof of lem:fill-unique. -/
theorem FillTerm.readVal_med (M : FillModel pair) {T : Table} {z : E.cat.Obj}
    {u : (X : Zigzag.Vert T.width) → FillTerm pair (E.incl.obj (T.label X)) z}
    (h : (FillTerm.med T z u).Total) :
    ∃ hv : IsMedFamily M T z (fun X => FillTerm.readVal M (u X) (h.of_med X)),
      FillTerm.readVal M (FillTerm.med T z u) h
        = (M.map.preserves T (chosenCocone E T) (chosenCocone_isColimit E T)).desc
          (medCocone M T z _ hv) := by
  refine Exists.elim (h M) (fun m hm => ?_)
  by_cases hc : ∃ v : (X : Zigzag.Vert T.width) → M.tgt.cat.Hom
      (M.map.obj (E.incl.obj (T.label X))) (M.map.obj z),
      (∀ X, FillTerm.read M (u X) = some (v X)) ∧ IsMedFamily M T z v
  · refine Exists.elim hc (fun v hv => ?_)
    have hvv : v = fun X => FillTerm.readVal M (u X) (h.of_med X) := funext (fun X =>
      Option.some.inj (Eq.trans (hv.left X).symm (FillTerm.read_readVal M _ _)))
    subst hvv
    refine ⟨hv.right, Option.some.inj ?_⟩
    exact Eq.trans (FillTerm.read_readVal M _ _).symm
      (FillTerm.read_med M T z u _ hv.left hv.right)
  · rw [FillTerm.read_med_unfold, dite_eq_right_of_eq_false (eq_false hc)] at hm
    exact absurd hm.symm (Option.some_ne_none m)

/-- A formal mediating term after a leg is the component. For a table `T`, an object `z` of `E`,
terms `u_X : ι(D_{T(X)}) → z` for the vertices `X` of the zigzag graph of `T` such that
`med_T(u)` is total, and a vertex `X`, the equation `[med_T(u)] ∘ [mor(c_X)] = [u_X]` holds in
`E[p]`, where `c_X` is the leg at `X` of the chosen colimit cocone `c^E_T`. It has no blueprint
node of its own; it is used in the proof of lem:fill-unique. -/
theorem fill_med_leg {T : Table} {z : E.cat.Obj}
    {u : (X : Zigzag.Vert T.width) → FillTerm pair (E.incl.obj (T.label X)) z}
    (h : (FillTerm.med T z u).Total) (X : Zigzag.Vert T.width) :
    (fillExt pair).cat.comp (FillTerm.cls (FillTerm.med T z u) h)
        ((fillIncl pair).map ((chosenCocone E T).leg X)) = FillTerm.cls (u X) (h.of_med X) := by
  refine Quotient.sound (fun M => ?_)
  obtain ⟨hv, hval⟩ := FillTerm.readVal_med M h
  show FillTerm.read M (FillTerm.comp (FillTerm.med T z u) (FillTerm.mor _)) = FillTerm.read M (u X)
  rw [FillTerm.read_comp M _ _ (FillTerm.read_readVal M _ h) rfl,
    FillTerm.read_readVal M _ (h.of_med X), hval]
  exact congrArg some ((M.map.preserves T (chosenCocone E T) (chosenCocone_isColimit E T)).desc_leg
    (medCocone M T z _ hv) X)

end HomotopyHypothesis.Globular
